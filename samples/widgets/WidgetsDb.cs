using Microsoft.EntityFrameworkCore;

namespace VSharp.Samples;

/// <summary>
/// The mutable row Entity Framework tracks. <see cref="Handle"/> is the only writer:
/// it loads through <c>widget_of</c>, decides through <c>apply</c>, and stores the
/// value from an <c>Ok</c>. A row that is not a widget throws <see cref="WidgetRowException"/>
/// carrying the <see cref="RowError"/>. A refused command returns the <see cref="Rejection"/>
/// and leaves the columns as they were.
/// </summary>
public sealed class WidgetEntity
{
    public int Id { get; private set; }
    public string Sku { get; private set; } = "";
    public long OnHand { get; private set; }
    public decimal Price { get; private set; }

    public WidgetEntity(int id, string sku, long onHand, decimal price)
    {
        Id = id;
        Sku = sku;
        OnHand = onHand;
        Price = price;
    }

    public decimal Worth() => Loaded().worth();

    public Rejection? Handle(Command cmd)
    {
        switch (Widgets.apply(Loaded(), cmd))
        {
            case Ok<Widget, Rejection> ok:
                Store(ok.value);
                return null;
            case Err<Widget, Rejection> err:
                return err.error;
            default:
                throw new InvalidOperationException($"Unexpected apply result {cmd.GetType().Name}.");
        }
    }

    private Widget Loaded()
    {
        switch (Widgets.widget_of(Sku, OnHand, Price))
        {
            case Ok<Widget, RowError> ok:
                return ok.value;
            case Err<Widget, RowError> err:
                throw new WidgetRowException(err.error);
            default:
                throw new InvalidOperationException("Unexpected widget_of result.");
        }
    }

    private void Store(Widget next)
    {
        Sku = next.sku;
        OnHand = next.on_hand;
        Price = next.price;
    }
}

/// <summary>A stored row failed <c>widget_of</c>. The columns are left unchanged.</summary>
public sealed class WidgetRowException : Exception
{
    public WidgetRowException(RowError error) : base($"Row is not a widget: {error}")
    {
        Error = error;
    }

    public RowError Error { get; }
}

public sealed class WidgetsDb : DbContext
{
    public WidgetsDb(DbContextOptions<WidgetsDb> options) : base(options) { }

    public DbSet<WidgetEntity> Widgets => Set<WidgetEntity>();

    protected override void OnModelCreating(ModelBuilder model)
    {
        model.Entity<WidgetEntity>(row => row.HasKey(r => r.Id));
    }
}
