// The proved core of a C# entity. WidgetEntity keeps the columns Entity Framework
// tracks, rebuilds a Widget from them, and calls these methods. The constructor
// checks the invariants, so a row that cannot be a widget never reaches a method.
module Widgets

class Widget(sku: String, on_hand: Int, price: Decimal) {
  invariant str_len(self.sku) > 0
  invariant self.on_hand >= 0
  invariant self.price >= 0m

  fn worth(self) -> Decimal
    ensures result == self.price * to_decimal(self.on_hand)
    ensures result >= 0m
  {
    return self.price * to_decimal(self.on_hand)
  }

  fn repriced(self, price: Decimal) -> Widget
    requires price >= 0m
    ensures result.sku == self.sku
    ensures result.on_hand == self.on_hand
    ensures result.price == price
  {
    return self with { price: price }
  }

  fn restocked(self, amount: Int) -> Widget
    requires amount >= 0
    ensures result.sku == self.sku
    ensures result.price == self.price
    ensures result.on_hand == self.on_hand + amount
  {
    return self with { on_hand: self.on_hand + amount }
  }
}

fn main() -> Unit effects io {
  let bolt = Widget(sku: "bolt", on_hand: 4, price: 1.25m)
  print bolt.worth()
  print bolt.repriced(2m)
  print bolt.restocked(3).on_hand
}
