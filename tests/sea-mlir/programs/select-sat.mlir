// arena: --lower
// rewrite-log: --lower
// expect: sat
// select(b, x, x) is x; x + 1 = x + 2 never holds, x < 10 can fail.
sea.program @main {
  %b = sea.nondet "b" [0] : i1
  %x = sea.nondet "x" [1] : i16
  %s = sea.select %b, %x, %x : i16
  %c1 = sea.const 1 : i16
  %c10 = sea.const 10 : i16
  %a = sea.add %s, %c1 : i16
  %l = sea.icmp ult, %a, %c10 : i16
  sea.assert %l
  sea.halt
}
