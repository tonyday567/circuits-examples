"""Generate high-precision scalar and diagonal adelic expectations."""

from decimal import Decimal, getcontext

getcontext().prec = 60


def diagonal(p, m, scale):
    p = Decimal(p)
    m = Decimal(m)
    scale = Decimal(scale)
    geometric = Decimal(2).ln()
    local = (1 + (-m * scale * p.ln()).exp()).ln()
    height = (1 + (2 * m * p.ln()).exp()).ln() / 2
    infinite_scale = 1 + scale / 2
    infinite = infinite_scale * (1 + (scale * m * p.ln() / infinite_scale).exp()).ln()
    infinite_gap = geometric + scale * height - infinite
    return local, geometric - local, height, scale * height, infinite, infinite_gap


def main():
    values = {
        "scalar_224_9_infinity": (Decimal(224) / Decimal(9)).ln(),
        "scalar_224_9_2": -5 * Decimal(2).ln(),
        "scalar_224_9_3": 2 * Decimal(3).ln(),
        "scalar_224_9_7": -Decimal(7).ln(),
    }
    values.update(
        {
            "height_6_9_12": Decimal(29).ln() / 2,
            "height_6_9_12_infinity": (3 * Decimal(29).sqrt() / 7).ln(),
            "height_6_9_12_3": -Decimal(3).ln(),
            "height_6_9_12_7": Decimal(7).ln(),
            "advantage_2_3_5": -Decimal(30).ln(),
            "smith_6_local": -Decimal(6).ln(),
            "smith_6_bound": Decimal(6).ln(),
            "smith_1_4_local": Decimal(5).ln() - 3 * Decimal(2).ln(),
            "smith_1_4_bound": Decimal(17).ln() / 2,
        }
    )
    gamma = Decimal(1) / 42
    values["choice_1_1.5_penalty"] = Decimal("1.5") * (Decimal(3) / ((Decimal(2).ln() * gamma).exp() - 1)).ln()
    for p, m, scale in ((2, 1, 1), (2, 5, 1), (3, 2, "0.5"), (3, 4, 2), (5, 3, "0.25")):
        for name, value in zip(("local", "gap", "height", "bound", "infinite", "infinite_gap"), diagonal(p, m, scale)):
            values[f"diag_{p}_{m}_{scale}_" + name] = value
    print("# Independent Python Decimal expectations, precision 60.")
    for key, value in values.items():
        print(f"{key} {float(value):.15f}")


if __name__ == "__main__":
    main()
