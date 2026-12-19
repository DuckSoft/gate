# Compare the Rust fixture with the replayed mathematical model.
{ pkgs, comparison, spec }:
pkgs.runCommand "gate-policy-proof" {
  nativeBuildInputs = [ pkgs.lean4 pkgs.jq ];
} ''
  cp ${./Check.lean} Check.lean
  cp ${./Runner.lean} Runner.lean
  export LEAN_PATH=.:${spec}
  # Reuse one elaboration across all positive and negative fixtures.
  lean -DwarningAsError=true -o Check.olean Check.lean
  echo 'import Check' > Main.lean
  lean -DwarningAsError=true --run Runner.lean >answers
  cmp answers ${comparison}/answers
  cp ${comparison}/{source,candidate}.json .
  lean --run Main.lean source.json candidate.json | grep -x accepted

  # The penultimate row contains two short-circuiting disjunctions.
  # Even a legal forward branch or a legal slot can have the wrong meaning.
  reject() {
    jq "$1" candidate.json >bad.json
    if lean --run Main.lean source.json bad.json >result 2>&1; then
      echo "accepted changed tape $1" >&2
      exit 1
    fi
    grep -Fq 'tape mismatch' result
  }
  reject '.[2][-2][1] = 0'
  reject '.[2][-2][2][1][2][0][1] = 2'
  reject '.[2][-2][2][1][0][1] = ["skip",0]'
  reject '.[2][-2][2][1][-1][2] = ["stop",true]'
  reject '.[2] += [.[2][-1]]'
  reject '.[1] = 2'
  jq '.[4][-2][3] = "outPath"' source.json >bad.json
  if lean --run Main.lean bad.json candidate.json >result 2>&1; then exit 1; fi
  grep -Fq 'wrong binding' result
  echo "Rejected all seven mutations"
  cp ${spec}/audit "$out"
''
