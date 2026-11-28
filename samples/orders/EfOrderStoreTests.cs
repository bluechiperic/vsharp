using Microsoft.Data.Sqlite;
using Microsoft.EntityFrameworkCore;
using VSharp.Runtime;

namespace VSharp.Samples;

public sealed class EfOrderStoreTests : IDisposable
{
    private readonly SqliteConnection _connection;
    private readonly DbContextOptions<OrdersDb> _options;

    public EfOrderStoreTests()
    {
        _connection = new SqliteConnection("Data Source=:memory:");
        _connection.Open();
        _options = new DbContextOptionsBuilder<OrdersDb>().UseSqlite(_connection).Options;
        using var db = new OrdersDb(_options);
        db.Database.EnsureCreated();
        db.Orders.AddRange(
            new OrderRow { Id = 1, Sku = "pen", Quantity = 3, UnitPrice = 1.50m },
            new OrderRow { Id = 2, Sku = "book", Quantity = 1, UnitPrice = 4.00m },
            new OrderRow { Id = 3, Sku = "free", Quantity = 0, UnitPrice = 0m },
            new OrderRow { Id = 4, Sku = "bad", Quantity = -5, UnitPrice = 9m },
            new OrderRow { Id = 5, Sku = null, Quantity = 2, UnitPrice = 1m },
            new OrderRow { Id = 6, Sku = "", Quantity = 2, UnitPrice = 1m },
            new OrderRow { Id = 7, Sku = "owed", Quantity = 2, UnitPrice = -1m });
        db.SaveChanges();
    }

    public void Dispose() => _connection.Dispose();

    [Fact]
    public void Quote_reads_an_order_and_refuses_a_row_that_cannot_be_one()
    {
        using var db = Open();
        var store = new EfOrderStore(db);
        Assert.Equal(4.50m, Value(Orders.quote(store, 1)));
        Assert.Equal(0m, Value(Orders.quote(store, 3)));
        Assert.IsType<None<decimal>>(Orders.quote(store, 4));
        Assert.IsType<None<decimal>>(Orders.quote(store, 5));
        Assert.IsType<None<decimal>>(Orders.quote(store, 6));
        Assert.IsType<None<decimal>>(Orders.quote(store, 7));
        Assert.IsType<None<decimal>>(Orders.quote(store, 99));
    }

    [Fact]
    public void Open_revenue_sums_the_positive_quantities_only()
    {
        using var db = Open();
        var store = new EfOrderStore(db);
        Assert.Equal(8.50m, Orders.open_revenue(store));
        Assert.Equal(3L, Orders.first_open(store));
    }

    [Fact]
    public void Reprice_writes_the_order_back_and_leaves_a_refused_row_alone()
    {
        using (var db = Open())
        {
            var store = new EfOrderStore(db);
            Assert.Throws<ContractViolationException>(() => Orders.reprice(store, 1, -1m));
            var updated = Assert.IsType<Some<Order>>(Orders.reprice(store, 1, 2.00m)).value;
            Assert.Equal(1L, updated.id);
            Assert.Equal("pen", updated.sku);
            Assert.Equal(3L, updated.quantity);
            Assert.Equal(2.00m, updated.unit_price);
            Assert.IsType<None<Order>>(Orders.reprice(store, 4, 2.00m));
            Assert.IsType<None<Order>>(Orders.reprice(store, 99, 1.00m));
        }

        using var check = Open();
        var pen = check.Orders.Single(row => row.Id == 1);
        Assert.Equal("pen", pen.Sku);
        Assert.Equal(3L, pen.Quantity);
        Assert.Equal(2.00m, pen.UnitPrice);
        Assert.Equal(-5L, check.Orders.Single(row => row.Id == 4).Quantity);
        Assert.Null(check.Orders.SingleOrDefault(row => row.Id == 99));
        Assert.Equal(6.00m, Value(Orders.quote(new EfOrderStore(check), 1)));
    }

    [Fact]
    public void Save_inserts_the_order_the_module_built()
    {
        using (var db = Open())
            new EfOrderStore(db).save(new Order(8, "clip", 2, 0.25m));

        using var check = Open();
        var row = check.Orders.Single(r => r.Id == 8);
        Assert.Equal("clip", row.Sku);
        Assert.Equal(2L, row.Quantity);
        Assert.Equal(0.25m, row.UnitPrice);
        Assert.Equal(0.50m, Value(Orders.quote(new EfOrderStore(check), 8)));
    }

    [Fact]
    public void A_caller_cannot_build_an_order_that_breaks_the_invariant()
    {
        var quantity = Assert.Throws<ContractViolationException>(() => new Order(1, "pen", -1, 1m));
        Assert.Contains("self.quantity >= 0", quantity.Message);
        var sku = Assert.Throws<ContractViolationException>(() => new Order(1, "", 1, 1m));
        Assert.Contains("str_len(self.sku) > 0", sku.Message);
        var price = Assert.Throws<ContractViolationException>(() => Orders.priced(new Order(1, "pen", 1, 1m), -1m));
        Assert.Contains("price >= 0m", price.Message);
    }

    private OrdersDb Open() => new(_options);

    private static T Value<T>(Option<T> option) => Assert.IsType<Some<T>>(option).value;
}
