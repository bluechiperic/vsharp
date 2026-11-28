module Features

type Point = { x: Int, y: Int }

type Day from "System.DayOfWeek"

interface Measure {
  fn amount(self) -> Int
    ensures result >= 0
}

class Box(n: Int) implements Measure {
  invariant self.n >= 0

  fn amount(self) -> Int
    ensures result >= 0
  {
    return self.n
  }
}

fn pair(x: Int, y: Int) -> (Int, Int)
  ensures result.0 == x && result.1 == y
{
  return (x, y)
}

fn swapped(p: (Int, Int)) -> (Int, Int)
  ensures result.0 == p.1 && result.1 == p.0
{
  let (a, b) = p
  return (b, a)
}

fn last(xs: Array[Int]) -> Int
  requires len(xs) > 0
  ensures result == xs[len(xs) - 1]
{
  return xs[^1]
}

fn mid(xs: Array[Int]) -> Array[Int]
  requires len(xs) >= 2
  ensures len(result) == len(xs) - 2
{
  return xs[1..len(xs) - 1]
}

fn spread(xs: Array[Int]) -> Array[Int]
  ensures len(result) == len(xs) + 1
{
  return [0, ..xs]
}

fn bigger[T](a: T, b: T) -> Bool
  where T: ordered
{
  return a < b
}

fn same[T](a: T, b: T) -> Bool
  where T: equatable
{
  return a == b
}

fn measured[T](s: T) -> Int
  where T: Measure
  ensures result >= 0
{
  return s.amount()
}

fn classify(n: Int) -> Int {
  match n {
    > 0 { return 1 }
    < 0 { return -1 }
    _ { return 0 }
  }
}

fn point_x(p: Point) -> Int {
  match p {
    Point(x: > 0, y: _) { return p.x }
    _ { return 0 }
  }
}

fn head(xs: Array[Int]) -> Int
  requires len(xs) > 0
  ensures result == xs[0]
{
  match xs {
    [a, ..rest] { return a }
    _ { return 0 }
  }
}

fn weekday(d: Day) -> Int {
  match d {
    Day.Sunday { return 1 }
    _ { return 0 }
  }
}

fn doubled(xs: Array[Int]) -> Array[Int]
  ensures len(result) == len(xs)
{
  return xs.map(x => x * 2)
}

fn renamed(v: String) -> String
  ensures result == "Cy"
{
  return v.rename(who: "Cy")
}

fn rename(v: String, who: String) -> String
  ensures result == who
{
  return who
}

fn add_n(n: Int, x: Int) -> Int
  ensures result == n + x
{
  fn plus(y: Int) -> Int
    ensures result == n + y
  {
    return n + y
  }
  return plus(x)
}

fn positive(xs: Array[Int]) -> Array[Int] {
  return from x in xs where x > 0 select x
}

fn descending(xs: Array[Int]) -> Array[Int] {
  return from x in xs orderby x descending select x
}

fn both(xs: Array[Int], ys: Array[Int]) -> Array[Int] {
  return from x in xs from y in ys select x + y
}

fn grouped(xs: Array[Int]) -> Map[Int, Array[Int]] {
  return from x in xs group x by x
}

fn main() -> Unit effects io {
  print pair(x: 2, y: 3)
  print swapped((2, 3))
  print last([1, 2, 9])
  print mid([1, 2, 3, 4])
  print spread([7])
  print bigger(a: 1, b: 2)
  print same(a: 1, b: 1)
  print measured(Box(n: 6))
  print classify(3)
  print classify(0)
  print point_x(Point(x: 2, y: 4))
  print head([8, 9])
  print weekday(Day.Sunday)
  print doubled([1, 2, 3])
  print renamed("no")
  print add_n(n: 3, x: 4)
  print positive([-1, 4, 0, 5])
  print descending([1, 3, 2])
  print both(xs: [1], ys: [10, 20])
  print grouped([1, 1, 2])
}
