// arena: --lower --seam
// rewrite-log: --lower
// rewrite-log-arrays: --lower --ackermannize=off
// expect: unsat
// Two loads of one heap cell through the pointers a + k + j and a + k + j2,
// with j2 = j, read the same value.
!m = !sea.mem<!sea.ptr<64>, i8>
sea.program @main {
  %m0 = sea.mem.nondet "m" [0] : !m
  %c64 = sea.const 64 : i64
  %a = sea.malloc %c64 align 8 [1] : i64 -> !sea.ptr<64>
  %c16 = sea.const 16 : i64
  %k = sea.nondet "k" [2] : i64
  %kl = sea.icmp ult, %k, %c16 : i64
  sea.assume %kl
  %j = sea.nondet "j" [3] : i64
  %jl = sea.icmp ult, %j, %c16 : i64
  sea.assume %jl
  %j2 = sea.nondet "j2" [4] : i64
  %jj = sea.icmp eq, %j2, %j : i64
  sea.assume %jj
  %pk = sea.ptr.add %a, %k : !sea.ptr<64>, i64
  %p1 = sea.ptr.add %pk, %j : !sea.ptr<64>, i64
  %p2 = sea.ptr.add %pk, %j2 : !sea.ptr<64>, i64
  %x1 = sea.load %m0[%p1] : !m -> i8
  %x2 = sea.load %m0[%p2] : !m -> i8
  %e = sea.icmp eq, %x1, %x2 : i8
  sea.assert %e
  sea.halt
}
