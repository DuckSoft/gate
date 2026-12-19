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
  cp ${comparison}/{source.json,candidate.json,policies.rs} .
  lean --run Main.lean source.json policies.rs candidate.json | grep -x accepted
  for fixture in ${comparison}/{example,empty}; do
    lean --run Main.lean "$fixture/source.json" "$fixture/policies.rs" | grep -x accepted
    lean --run Main.lean --emit "$fixture/source.json" reference.rs
    cmp reference.rs "$fixture/policies.rs"
  done

  expect_rejection() {
    error="$1"
    shift
    if lean --run Main.lean "$@" >result 2>&1; then
      echo "expected rejection: $error" >&2
      exit 1
    fi
    grep -Fq "$error" result || { cat result >&2; exit 1; }
  }

  # The penultimate row contains two short-circuiting disjunctions.
  # Even a legal forward branch or a legal slot can have the wrong meaning.
  reject() {
    jq "$1" candidate.json >bad.json
    expect_rejection 'tape mismatch' source.json policies.rs bad.json
  }
  reject '.[2][-2][1] = 0'
  reject '.[2][-2][2][1][2][0][1] = 2'
  reject '.[2][-2][2][1][0][1] = ["skip",0]'
  reject '.[2][-2][2][1][-1][2] = ["stop",true]'
  reject '.[2] += [.[2][-1]]'
  reject '.[1] = 2'
  # Change valid Rust in ways an instruction-list comparison cannot see.
  reject_native() {
    sed "$1" ${comparison}/example/policies.rs >bad.rs
    expect_rejection 'native mismatch' ${comparison}/example/source.json bad.rs
  }
  reject_native 's/contains(1,/contains(0,/'
  reject_native 's/ops/admins/'
  reject_native 's/||/\&\&/'
  reject_native 's/(1, 0)/(1, 1)/'
  reject_native 's/(2, 0)/(0, 0)/'
  reject_native 's/=> true/=> false/'
  reject_native 's/_ => false/_ => true/'
  reject_native '/_ => false/i (9, 9) => true,'

  reject_source() {
    jq "$1" source.json >bad.json
    expect_rejection "$2" bad.json policies.rs
  }
  reject_source '.[3][-2][1][1] = "third"' 'unknown provider'
  reject_source '.[2][1][2] = ["openid"]' 'invalid schema'
  reject_source '.[2][1][1] = "outPath"' 'invalid schema'
  reject_source '.[2][1][3][0][0] = "different"' 'invalid claim reference'
  reject_source '.[2][1][3] |= reverse' 'native mismatch'
  reject_source '.[3][-2][1][2] = ["require",["all",[]]]' 'empty operator'

  echo "Rejected changed native code, source and comparison tapes"
  cp ${spec}/audit "$out"
''
