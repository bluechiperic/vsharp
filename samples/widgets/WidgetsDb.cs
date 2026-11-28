using Microsoft.EntityFrameworkCore;

namespace VSharp.Samples;

/// <summary>
/// The mutable row Entity Framework tracks. Decisions go through <see cref="Widget"/>.
/// </summary>
public sealed class WidgetEntity
{
    public long Id { get; set; }
    public string? Sku { get; set; }
    public long OnHand { get; set; }
    public decimal Price { get; set; }

    public decimal Worth() => Verified().worth();

    public void Reprice(decimal price) => Apply(Verified().repriced(price));

    public void Restock(long amount) => Apply(Verified().restocked(amount));

    /// <summary>A missing sku is an empty one, which the Widget constructor rejects.</summary>
    private Widget Verified() => new(Sku ?? "", OnHand, Price);

    private void Apply(Widget next)
    {
        Sku = next.sku;
        OnHand = next.on_hand;
        Price = next.price;
    }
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
