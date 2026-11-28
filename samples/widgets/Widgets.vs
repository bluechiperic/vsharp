// The proved core of a C# entity. WidgetEntity loads a row with widget_of and
// decides with apply. Both return a Result, so a bad row or a refused command
// is an outcome rather than a precondition. The class methods keep the per-command
// proofs; C# does not call them.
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

  fn shipped(self, quantity: Int) -> Widget
    requires 0 <= quantity && quantity <= self.on_hand
    ensures result.sku == self.sku
    ensures result.price == self.price
    ensures result.on_hand == self.on_hand - quantity
  {
    return self with { on_hand: self.on_hand - quantity }
  }
}

type Command = | Reprice(price: Decimal) | Restock(amount: Int) | Ship(quantity: Int)

type Rejection = | NegativePrice | NegativeAmount | InsufficientStock(short_by: Int)

type RowError = | BlankSku | NegativeOnHand | NegativeRowPrice

spec fn accepts(w: Widget, cmd: Command) -> Bool {
  match cmd { Reprice(p) => p >= 0m, Restock(n) => n >= 0, Ship(q) => 0 <= q && q <= w.on_hand }
}

spec fn step(w: Widget, cmd: Command, next: Widget) -> Bool {
  next.sku == w.sku
  && match cmd { Reprice(p) => next.price == p && next.on_hand == w.on_hand, Restock(n) => next.on_hand == w.on_hand + n && next.price == w.price, Ship(q) => next.on_hand == w.on_hand - q && next.price == w.price }
}

fn apply(w: Widget, cmd: Command) -> Result[Widget, Rejection]
  ensures match result { Ok(next) => accepts(w, cmd) && step(w: w, cmd: cmd, next: next), Err(why) => !accepts(w, cmd) }
{
  match cmd {
    Reprice(price) {
      if price < 0m { return Err(NegativePrice) }
      return Ok(w.repriced(price))
    }
    Restock(amount) {
      if amount < 0 { return Err(NegativeAmount) }
      return Ok(w.restocked(amount))
    }
    Ship(quantity) {
      if quantity < 0 { return Err(NegativeAmount) }
      if quantity > w.on_hand { return Err(InsufficientStock(quantity - w.on_hand)) }
      return Ok(w.shipped(quantity))
    }
  }
}

spec fn valid_row(sku: String, on_hand: Int, price: Decimal) -> Bool {
  str_len(sku) > 0 && on_hand >= 0 && price >= 0m
}

fn widget_of(sku: String, on_hand: Int, price: Decimal) -> Result[Widget, RowError]
  ensures match result { Ok(w) => valid_row(sku, on_hand, price)
                                  && w.sku == sku
                                  && w.on_hand == on_hand
                                  && w.price == price, Err(e) => !valid_row(sku, on_hand, price) }
{
  if str_len(sku) == 0 { return Err(BlankSku) }
  if on_hand < 0 { return Err(NegativeOnHand) }
  if price < 0m { return Err(NegativeRowPrice) }
  return Ok(Widget(sku: sku, on_hand: on_hand, price: price))
}

fn main() -> Unit effects io {
  let bolt = Widget(sku: "bolt", on_hand: 4, price: 1.25m)
  print bolt.worth()
  print apply(bolt, Reprice(2m))
  print apply(bolt, Reprice(-1m))
  print apply(bolt, Restock(3))
  print apply(bolt, Restock(-1))
  print apply(bolt, Ship(1))
  print apply(bolt, Ship(5))
  print apply(bolt, Ship(-1))
  print widget_of("bolt", 4, 1.25m)
  print widget_of("", 4, 1.25m)
  print widget_of("bolt", -1, 1.25m)
  print widget_of("bolt", 4, -1m)
}
