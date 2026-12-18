// arena: --lower
// rewrite-log: --lower
// expect: unsat
// a + i and a + j compare equal exactly when i = j.
sea.program @main {
  %c64 = sea.const 64 : i64
  %a = sea.malloc %c64 align 8 [0] : i64 -> !sea.ptr<64>
  %i = sea.nondet "i" [1] : i64
  %j = sea.nondet "j" [2] : i64
  %pi = sea.ptr.add %a, %i : !sea.ptr<64>, i64
  %pj = sea.ptr.add %a, %j : !sea.ptr<64>, i64
  %q = sea.ptr.cmp eq, %pi, %pj : !sea.ptr<64>
  %e = sea.icmp eq, %i, %j : i64
  %c = sea.icmp eq, %q, %e : i1
  sea.assert %c
  sea.halt
}
