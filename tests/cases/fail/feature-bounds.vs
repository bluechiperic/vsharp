// expect: TN3007
module FeatureBounds

fn past(xs: Array[Int]) -> Array[Int] {
  return xs[0..len(xs) + 1]
}

fn before(xs: Array[Int]) -> Int
  requires len(xs) > 0
{
  return xs[^0]
}
