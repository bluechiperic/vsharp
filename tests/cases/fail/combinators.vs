// expect: TN3007
module Combinators

fn bad_take(xs: Array[Int]) -> Array[Int] {
  return take(xs, -1)
}

fn bad_skip(xs: Array[Int]) -> Array[Int] {
  return skip(xs, -1)
}

fn bad_zip() -> Array[Int] {
  return zip([1], [2, 3], (x, y) => x)
}
