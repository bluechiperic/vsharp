// expect: TN2002
module CombinatorTypes

fn bad_flat(xs: Array[Int]) -> Array[Int] {
  return flat_map(xs, x => x)
}

fn bad_distinct(xs: Array[Float]) -> Array[Float] {
  return distinct(xs)
}
