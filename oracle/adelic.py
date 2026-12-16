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
    return local, geometric - local, height, scale * height


def main():
    values = {
        "scalar_224_9_infinity": (Decimal(224) / Decimal(9)).ln(),
        "scalar_224_9_2": -5 * Decimal(2).ln(),
        "scalar_224_9_3": 2 * Decimal(3).ln(),
        "scalar_224_9_7": -Decimal(7).ln(),
    }
    for p, m, scale in ((2, 1, 1), (2, 5, 1), (3, 2, "0.5"), (3, 4, 2), (5, 3, "0.25")):
        for name, value in zip(("local", "gap", "height", "bound"), diagonal(p, m, scale)):
            values[f"diag_{p}_{m}_{scale}_" + name] = value
    print("# Independent Python Decimal expectations, precision 60.")
    for key, value in values.items():
        print(f"{key} {float(value):.15f}")


if __name__ == "__main__":
    main()
