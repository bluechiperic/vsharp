namespace VSharp.Samples;

/// <summary>
/// Implements <see cref="OrderStore"/> with Entity Framework. The V# module trusts
/// this class to meet the interface contracts. Rows that cannot be an <see cref="Order"/>
/// are absent: <c>find</c> returns none, and <c>open_orders</c> skips them.
/// </summary>
public sealed class EfOrderStore : OrderStore
{
    private readonly OrdersDb _db;

    public EfOrderStore(OrdersDb db) => _db = db;

    public Option<Order> find(long id)
    {
        var row = _db.Orders.SingleOrDefault(r => r.Id == id);
        return TryOrder(row, out var order) ? new Some<Order>(order) : new None<Order>();
    }

    public Order[] open_orders()
    {
        var orders = new List<Order>();
        foreach (var row in _db.Orders.Where(row => row.Quantity > 0).OrderBy(row => row.Id).AsEnumerable())
        {
            if (TryOrder(row, out var order)) orders.Add(order);
        }
        return orders.ToArray();
    }

    public void save(Order order)
    {
        var row = _db.Orders.Find(order.id);
        if (row == null)
        {
            _db.Orders.Add(new OrderRow
            {
                Id = order.id,
                Sku = order.sku,
                Quantity = order.quantity,
                UnitPrice = order.unit_price,
            });
        }
        else
        {
            row.Sku = order.sku;
            row.Quantity = order.quantity;
            row.UnitPrice = order.unit_price;
        }
        _db.SaveChanges();
    }

    /// <summary>A row is an order only when its fields meet the class invariants.</summary>
    private static bool TryOrder(OrderRow? row, out Order order)
    {
        order = null!;
        if (row == null || row.Quantity < 0 || row.UnitPrice < 0m) return false;
        if (row.Sku is not { Length: > 0 } sku) return false;
        order = new Order(row.Id, sku, row.Quantity, row.UnitPrice);
        return true;
    }
}
