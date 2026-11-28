using Microsoft.Data.Sqlite;
using Microsoft.EntityFrameworkCore;
using VSharp.Runtime;

namespace VSharp.Samples;

public sealed class WidgetEntityTests : IDisposable
{
    private readonly SqliteConnection _connection;
    private readonly DbContextOptions<WidgetsDb> _options;

    public WidgetEntityTests()
    {
        _connection = new SqliteConnection("Data Source=:memory:");
        _connection.Open();
        _options = new DbContextOptionsBuilder<WidgetsDb>().UseSqlite(_connection).Options;
        using var db = new WidgetsDb(_options);
        db.Database.EnsureCreated();
        db.Widgets.AddRange(
            new WidgetEntity { Id = 1, Sku = "bolt", OnHand = 4, Price = 1.25m },
            new WidgetEntity { Id = 2, Sku = "bad", OnHand = 4, Price = -1m },
            new WidgetEntity { Id = 3, Sku = "", OnHand = 1, Price = 1m });
        db.SaveChanges();
    }

    public void Dispose() => _connection.Dispose();

    [Fact]
    public void Worth_is_the_proved_product_of_the_columns()
    {
        using var db = Open();
        var bolt = db.Widgets.Single(w => w.Id == 1);
        Assert.Equal(5.00m, bolt.Worth());
    }

    [Fact]
    public void Reprice_copies_the_proved_widget_back_onto_the_row()
    {
        using (var db = Open())
        {
            var bolt = db.Widgets.Single(w => w.Id == 1);
            var rejected = Assert.Throws<ContractViolationException>(() => bolt.Reprice(-1m));
            Assert.Contains("price >= 0m", rejected.Message);
            Assert.Equal(1.25m, bolt.Price);

            bolt.Reprice(2.00m);
            Assert.Equal(2.00m, bolt.Price);
            Assert.Equal(4L, bolt.OnHand);
            Assert.Equal(8.00m, bolt.Worth());
            db.SaveChanges();
        }

        using var check = Open();
        var saved = check.Widgets.Single(w => w.Id == 1);
        Assert.Equal("bolt", saved.Sku);
        Assert.Equal(4L, saved.OnHand);
        Assert.Equal(2.00m, saved.Price);
    }

    [Fact]
    public void Restock_adds_the_proved_amount_and_rejects_a_negative_one()
    {
        using var db = Open();
        var bolt = db.Widgets.Single(w => w.Id == 1);
        var rejected = Assert.Throws<ContractViolationException>(() => bolt.Restock(-1));
        Assert.Contains("amount >= 0", rejected.Message);
        Assert.Equal(4L, bolt.OnHand);

        bolt.Restock(3);
        Assert.Equal(7L, bolt.OnHand);
        Assert.Equal(1.25m, bolt.Price);
        Assert.Equal(8.75m, bolt.Worth());
    }

    [Fact]
    public void A_row_that_breaks_an_invariant_fails_before_the_method_runs()
    {
        using var db = Open();
        var negative = db.Widgets.Single(w => w.Id == 2);
        var price = Assert.Throws<ContractViolationException>(() => negative.Worth());
        Assert.Contains("self.price >= 0m", price.Message);

        var blank = db.Widgets.Single(w => w.Id == 3);
        var sku = Assert.Throws<ContractViolationException>(() => blank.Worth());
        Assert.Contains("str_len(self.sku) > 0", sku.Message);

        var bolt = db.Widgets.Single(w => w.Id == 1);
        bolt.OnHand = -1;
        var onHand = Assert.Throws<ContractViolationException>(() => bolt.Worth());
        Assert.Contains("self.on_hand >= 0", onHand.Message);
    }

    private WidgetsDb Open() => new(_options);
}
