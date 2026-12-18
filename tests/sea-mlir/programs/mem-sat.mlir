// arena: --lower --seam
// rewrite-log: --lower
// rewrite-log-arrays: --lower --ackermannize=off
// expect: sat
// expect-solve: rewrite-log=uninterpreted-sat
// Two loads at the independent offsets i and j of one heap object can differ.
!m = !sea.mem<!sea.ptr<64>, i8>
sea.program @main {
  %m0 = sea.mem.nondet "m" [0] : !m
  %c64 = sea.const 64 : i64
  %a = sea.malloc %c64 align 8 [1] : i64 -> !sea.ptr<64>
  %c16 = sea.const 16 : i64
  %i = sea.nondet "i" [2] : i64
  %il = sea.icmp ult, %i, %c16 : i64
  sea.assume %il
  %j = sea.nondet "j" [3] : i64
  %jl = sea.icmp ult, %j, %c16 : i64
  sea.assume %jl
  %pi = sea.ptr.add %a, %i : !sea.ptr<64>, i64
  %pj = sea.ptr.add %a, %j : !sea.ptr<64>, i64
  %x1 = sea.load %m0[%pi] : !m -> i8
  %x2 = sea.load %m0[%pj] : !m -> i8
  %e = sea.icmp eq, %x1, %x2 : i8
  sea.assert %e
  sea.halt
}
