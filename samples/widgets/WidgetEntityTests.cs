using Microsoft.Data.Sqlite;
using Microsoft.EntityFrameworkCore;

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
            new WidgetEntity(1, "bolt", 4, 1.25m),
            new WidgetEntity(2, "bad", 4, -1m),
            new WidgetEntity(3, "", 1, 1m),
            new WidgetEntity(4, "bolt", -2, 1m));
        db.SaveChanges();
    }

    public void Dispose() => _connection.Dispose();

    [Fact]
    public void Worth_is_the_proved_product_of_a_valid_row()
    {
        using var db = Open();
        Assert.Equal(5.00m, db.Widgets.Single(w => w.Id == 1).Worth());
    }

    [Fact]
    public void Reprice_stores_the_accepted_widget()
    {
        using (var db = Open())
        {
            var bolt = db.Widgets.Single(w => w.Id == 1);
            Assert.Null(bolt.Handle(new Reprice(2.00m)));
            Assert.Equal(2.00m, bolt.Price);
            Assert.Equal(4L, bolt.OnHand);
            Assert.Equal("bolt", bolt.Sku);
            Assert.Equal(8.00m, bolt.Worth());
            db.SaveChanges();
        }

        using var check = Open();
        var saved = check.Widgets.Single(w => w.Id == 1);
        Assert.Equal(2.00m, saved.Price);
        Assert.Equal(4L, saved.OnHand);
        Assert.Equal("bolt", saved.Sku);
    }

    [Fact]
    public void Restock_stores_the_accepted_widget()
    {
        using (var db = Open())
        {
            var bolt = db.Widgets.Single(w => w.Id == 1);
            Assert.Null(bolt.Handle(new Restock(3)));
            Assert.Equal(7L, bolt.OnHand);
            Assert.Equal(1.25m, bolt.Price);
            db.SaveChanges();
        }

        using var check = Open();
        Assert.Equal(7L, check.Widgets.Single(w => w.Id == 1).OnHand);
    }

    [Fact]
    public void Ship_stores_the_accepted_widget()
    {
        using (var db = Open())
        {
            var bolt = db.Widgets.Single(w => w.Id == 1);
            Assert.Null(bolt.Handle(new Ship(1)));
            Assert.Equal(3L, bolt.OnHand);
            Assert.Equal(1.25m, bolt.Price);
            db.SaveChanges();
        }

        using var check = Open();
        Assert.Equal(3L, check.Widgets.Single(w => w.Id == 1).OnHand);
    }

    [Fact]
    public void A_rejected_command_leaves_the_columns_unchanged()
    {
        using (var db = Open())
        {
            var bolt = db.Widgets.Single(w => w.Id == 1);
            Assert.IsType<NegativePrice>(bolt.Handle(new Reprice(-1m)));
            Assert.IsType<NegativeAmount>(bolt.Handle(new Restock(-1)));
            var shortBy = Assert.IsType<InsufficientStock>(bolt.Handle(new Ship(5)));
            Assert.Equal(1L, shortBy.short_by);
            Assert.IsType<NegativeAmount>(bolt.Handle(new Ship(-1)));
            Assert.Equal("bolt", bolt.Sku);
            Assert.Equal(4L, bolt.OnHand);
            Assert.Equal(1.25m, bolt.Price);
            db.SaveChanges();
        }

        using var check = Open();
        var saved = check.Widgets.Single(w => w.Id == 1);
        Assert.Equal("bolt", saved.Sku);
        Assert.Equal(4L, saved.OnHand);
        Assert.Equal(1.25m, saved.Price);
    }

    [Fact]
    public void A_bad_row_surfaces_the_row_error_and_is_not_rewritten()
    {
        using var db = Open();
        var negativePrice = db.Widgets.Single(w => w.Id == 2);
        var price = Assert.Throws<WidgetRowException>(() => negativePrice.Handle(new Reprice(1m)));
        Assert.IsType<NegativeRowPrice>(price.Error);
        Assert.Equal(-1m, negativePrice.Price);

        var blank = db.Widgets.Single(w => w.Id == 3);
        var sku = Assert.Throws<WidgetRowException>(() => blank.Worth());
        Assert.IsType<BlankSku>(sku.Error);
        Assert.Equal("", blank.Sku);

        var negativeOnHand = db.Widgets.Single(w => w.Id == 4);
        var onHand = Assert.Throws<WidgetRowException>(() => negativeOnHand.Handle(new Restock(1)));
        Assert.IsType<NegativeOnHand>(onHand.Error);
        Assert.Equal(-2L, negativeOnHand.OnHand);
    }

    private WidgetsDb Open() => new(_options);
}
