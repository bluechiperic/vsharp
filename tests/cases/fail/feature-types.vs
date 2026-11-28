// expect: TN2002 TN2013 TN2016
module FeatureTypes

fn equal[T](a: T, b: T) -> Bool {
  return a == b
}

fn less[T](a: T, b: T) -> Bool {
  return a < b
}

fn not_ordered(a: Float, b: Float) -> Bool {
  return bigger(a: a, b: b)
}

fn bigger[T](a: T, b: T) -> Bool
  where T: ordered
{
  return a < b
}

fn captures(n: Int) -> Int {
  var v = n
  fn plus(y: Int) -> Int {
    return v + y
  }
  return plus(1)
}

fn arms(xs: Array[Int]) -> Int {
  match xs {
    [a] { return a }
  }
}
