# Resolve only sockets explicitly referenced by an upstream. Gate connects as
# a client. The socket owner decides who may access it and what service to run.
{ lib, config, groups }:
name:
let
  unit = config.systemd.sockets.${name} or null;
  socket = unit.socketConfig;
  # nixpkgs emits socketConfig before listenStreams. An empty ListenStream
  # resets previous addresses in systemd.
  streams = lib.foldl' (xs: s: if s == "" then [ ] else xs ++ [ s ]) [ ]
    (lib.toList (socket.ListenStream or [ ]) ++ unit.listenStreams);
  path = builtins.head streams;
  owner = toString (socket.SocketUser or "root");
  group = toString (socket.SocketGroup or (config.users.users.${owner}.group or ""));
  mode = builtins.match "0?([0-7])([0-7])([0-7])" (toString (socket.SocketMode or "0666"));
  # Reading gate.serviceConfig here would force ExecStart and hence this same site.
  inGroup = group == "gate" || builtins.elem group groups
    || builtins.elem "gate" (config.users.groups.${group}.members or [ ]);
  # Linux checks the write bit of the first applicable class on connect.
  class = if owner == "gate" then 0 else if inGroup then 1 else 2;
  writable = builtins.elem (builtins.elemAt mode class) [ "2" "3" "6" "7" ];
  fail = reason: { error = "systemdSocket ${lib.showOption [ name ]} ${reason}"; };
in
if unit == null || !unit.enable then
  fail "must name an enabled systemd.sockets entry (omit the .socket suffix)"
else if builtins.match "[a-zA-Z0-9_:.-]+(@[a-zA-Z0-9_:@.-]+)?" name == null then
  fail "requires a literal unit name or an instantiated socket"
else if builtins.length streams != 1 then
  fail "needs exactly one ListenStream in socketConfig.ListenStream or listenStreams"
else if !builtins.isString path || builtins.match "/[^%\\\\[:cntrl:]]+" path == null
  || lib.hasSuffix " " path || builtins.stringLength path > 107 then
  fail "requires a literal absolute Unix socket path of at most 107 bytes, without systemd specifiers or escapes"
else if mode == null then
  fail "requires an octal SocketMode such as 0660"
else if !writable then
  fail "does not grant Gate write access. Check SocketUser, SocketGroup and SocketMode, or grant a dedicated group via services.gate.supplementaryGroups"
else
  { unix = path; socketUnit = unit.name; }
