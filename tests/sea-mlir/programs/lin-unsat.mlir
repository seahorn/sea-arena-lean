// arena: --lower
// rewrite-log: --lower
// expect: unsat
// x = 5 and x + y = 7 over i8, then y = 2 must hold (the README's example).
sea.program @main {
  %x = sea.nondet "x" [0] : i8
  %y = sea.nondet "y" [1] : i8
  %c5 = sea.const 5 : i8
  %c7 = sea.const 7 : i8
  %c2 = sea.const 2 : i8
  %ex = sea.icmp eq, %x, %c5 : i8
  sea.assume %ex
  %s = sea.add %x, %y : i8
  %es = sea.icmp eq, %s, %c7 : i8
  sea.assume %es
  %ey = sea.icmp eq, %y, %c2 : i8
  sea.assert %ey
  sea.halt
}
