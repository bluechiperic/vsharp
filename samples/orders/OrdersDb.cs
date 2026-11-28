using Microsoft.EntityFrameworkCore;

namespace VSharp.Samples;

/// <summary>
/// The mutable row Entity Framework tracks. A row can be missing, blank, or negative.
/// An <see cref="Order"/> cannot, so the adapter never constructs one from such a row.
/// </summary>
public sealed class OrderRow
{
    public long Id { get; set; }
    public string? Sku { get; set; }
    public long Quantity { get; set; }
    public decimal UnitPrice { get; set; }
}

public sealed class OrdersDb : DbContext
{
    public OrdersDb(DbContextOptions<OrdersDb> options) : base(options) { }

    public DbSet<OrderRow> Orders => Set<OrderRow>();

    protected override void OnModelCreating(ModelBuilder model)
    {
        model.Entity<OrderRow>(row => row.HasKey(r => r.Id));
    }
}
