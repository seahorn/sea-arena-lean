// arena: --lower
// rewrite-log: --lower
// expect: unsat
// The low byte of zext(x) and of sext(x) is x.
sea.program @main {
  %x = sea.nondet "x" [0] : i8
  %z = sea.zext %x : i8 to i32
  %s = sea.sext %x : i8 to i32
  %tz = sea.trunc %z : i32 to i8
  %ts = sea.extract %s[0] : i32 -> i8
  %e1 = sea.icmp eq, %tz, %ts : i8
  %e2 = sea.icmp eq, %tz, %x : i8
  %c = sea.and %e1, %e2 : i1
  sea.assert %c
  sea.halt
}
