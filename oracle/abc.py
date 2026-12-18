"""Generate independent exact-radical and Decimal abc-quality expectations."""

from decimal import Decimal, getcontext

getcontext().prec = 60

TRIPLES = {
    "unit": (1, 1, 2),
    "small": (1, 8, 9),
    "reyssat": (2, 3**10 * 109, 23**5),
    "power": (1, 3**8 - 1, 3**8),
}


def radical(value):
    result = 1
    prime = 2
    while prime * prime <= value:
        if value % prime == 0:
            result *= prime
            while value % prime == 0:
                value //= prime
        prime = 3 if prime == 2 else prime + 2
    return result * value if value > 1 else result


def main():
    print("# Independent Python exact-radical and Decimal expectations, precision 60.")
    for name, (a, b, c) in TRIPLES.items():
        rad = radical(a * b * c)
        quality = Decimal(c).ln() / Decimal(rad).ln()
        print(f"{name}_radical {rad}")
        print(f"{name}_quality {float(quality):.15f}")


if __name__ == "__main__":
    main()
