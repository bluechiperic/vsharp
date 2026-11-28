// Entity Framework stays in C#. This module is the verified side of that boundary.
// An adapter implements OrderStore and is trusted to meet its contracts, the way an
// extern is trusted. The functions are proved from those contracts and from Order's
// invariants. The proof does not cover SQL or the change tracker.
module Orders

class Order(id: Int, sku: String, quantity: Int, unit_price: Decimal) {
  invariant self.quantity >= 0
  invariant self.unit_price >= 0m
  invariant str_len(self.sku) > 0
}

interface OrderStore {
  fn find(self, id: Int) -> Option[Order] effects io
    ensures match result { Some(o) => o.id == id, None => true }

  fn open_orders(self) -> Array[Order] effects io
    ensures all(result, o => o.quantity > 0)

  fn save(self, order: Order) -> Unit effects io
}

fn line_total(order: Order) -> Decimal
  ensures result == order.unit_price * to_decimal(order.quantity)
  ensures result >= 0m
{
  return order.unit_price * to_decimal(order.quantity)
}

fn priced(order: Order, price: Decimal) -> Order
  requires price >= 0m
  ensures result.id == order.id
          && result.sku == order.sku
          && result.quantity == order.quantity
  ensures result.unit_price == price
{
  return order with { unit_price: price }
}

fn book_total(orders: Array[Order]) -> Decimal
  ensures result >= 0m
{
  return sum_by(orders, o => line_total(o))
}

fn first_open_quantity(orders: Array[Order]) -> Int
  requires all(orders, o => o.quantity > 0)
  ensures result >= 0
  ensures len(orders) > 0 ==> result > 0
{
  if len(orders) == 0 { return 0 }
  return orders[0].quantity
}

fn quote(store: OrderStore, id: Int) -> Option[Decimal] effects io
  ensures match result { Some(total) => total >= 0m, None => true }
{
  match store.find(id) {
    None { return None }
    Some(order) { return Some(line_total(order)) }
  }
}

fn reprice(store: OrderStore, id: Int, price: Decimal) -> Option[Order] effects io
  requires price >= 0m
  ensures match result { Some(o) => o.id == id && o.unit_price == price, None => true }
{
  match store.find(id) {
    None { return None }
    Some(order) {
      let next = priced(order, price)
      do store.save(next)
      return Some(next)
    }
  }
}

fn open_revenue(store: OrderStore) -> Decimal effects io
  ensures result >= 0m
{
  return book_total(store.open_orders())
}

fn first_open(store: OrderStore) -> Int effects io
  ensures result >= 0
{
  return first_open_quantity(store.open_orders())
}

fn main() -> Unit effects io {
  let pen = Order(id: 1, sku: "pen", quantity: 3, unit_price: 1.50m)
  let book = Order(id: 2, sku: "book", quantity: 1, unit_price: 4m)
  print line_total(pen)
  print priced(pen, 2m)
  print book_total([pen, book])
  print first_open_quantity([pen, book])
}
