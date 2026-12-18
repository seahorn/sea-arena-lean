// arena: --lower
// rewrite-log: --lower
// expect: unsat
// abs(x) >= 0 when x is not the minimum of i8.
sea.program @main {
  %x = sea.nondet "x" [0] : i8
  %z = sea.const 0 : i8
  %m = sea.const -128 : i8
  %ne = sea.icmp ne, %x, %m : i8
  sea.assume %ne
  %a = sea.abs %x : i8
  %c = sea.icmp sge, %a, %z : i8
  sea.assert %c
  sea.halt
}
