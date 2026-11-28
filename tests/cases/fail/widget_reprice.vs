// expect: TN3001
// Reprice writes on_hand instead of price. The widget stays valid, and the postcondition is what fails.
module BadReprice

class Widget(sku: String, on_hand: Int, price: Decimal) {
  invariant str_len(self.sku) > 0
  invariant self.on_hand >= 0
  invariant self.price >= 0m
}

type Command = | Reprice(price: Decimal)

type Rejection = | NegativePrice

spec fn accepts(w: Widget, cmd: Command) -> Bool {
  match cmd { Reprice(p) => p >= 0m }
}

spec fn step(w: Widget, cmd: Command, next: Widget) -> Bool {
  match cmd { Reprice(p) => next.sku == w.sku && next.on_hand == w.on_hand && next.price == p }
}

fn apply(w: Widget, cmd: Command) -> Result[Widget, Rejection]
  ensures match result { Ok(next) => accepts(w, cmd) && step(w: w, cmd: cmd, next: next), Err(why) => !accepts(w, cmd) }
{
  match cmd {
    Reprice(price) {
      if price < 0m { return Err(NegativePrice) }
      return Ok(w with { on_hand: 0 })
    }
  }
}
