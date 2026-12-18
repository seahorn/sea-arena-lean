// arena: --lower
// rewrite-log: --lower
// expect: sat
// y ^ y is 0, so x + (y ^ y) != 5 fails at x = 5; the rewrite removes y.
sea.program @main {
  %x = sea.nondet "x" [0] : i8
  %y = sea.nondet "y" [1] : i8
  %t = sea.xor %y, %y : i8
  %s = sea.add %x, %t : i8
  %k = sea.const 5 : i8
  %c = sea.icmp ne, %s, %k : i8
  sea.assert %c
  sea.halt
}
