"""Regenerate input/tensor-functional-oracles.txt.

Usage: python oracle/tensor_functionals.py /path/to/tensor_moment_polytopes
Requires NumPy and SciPy. The repository is only a source of exact vertices;
optimization and support calculations are independent of its plotting code.
"""

from fractions import Fraction
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
import scipy
from scipy.optimize import linprog, minimize

REVISION = "3de02e880e9eab442a3bdd23914758a2e6dc3b12"
UNIFORM = [1 / 3] * 3
AXIS2 = [0, 1 / 2, 1 / 2]


def maximize(theta, vertices):
    theta = np.asarray(theta, dtype=float)
    vertices = np.asarray(vertices, dtype=float)

    def marginals(alpha):
        return np.tensordot(alpha, vertices, axes=1)

    def objective(alpha):
        p = marginals(alpha)
        terms = np.where(p > 1e-300, -p * np.log2(np.maximum(p, 1e-300)), 0)
        return -float(np.sum(theta[:, None] * terms))

    def gradient(alpha):
        p = marginals(alpha)
        gp = np.where(p > 1e-14, -np.log2(np.maximum(p, 1e-300)) - 1 / np.log(2), 0)
        return -np.einsum("lj,vlj->v", theta[:, None] * gp, vertices)

    count = len(vertices)
    result = minimize(
        objective,
        np.full(count, 1 / count),
        jac=gradient,
        method="SLSQP",
        bounds=[(0, 1)] * count,
        constraints={
            "type": "eq",
            "fun": lambda alpha: np.sum(alpha) - 1,
            "jac": lambda alpha: np.ones(count),
        },
        options={"ftol": 1e-13, "maxiter": 2000},
    )
    if not result.success:
        raise RuntimeError(result.message)
    return -result.fun, marginals(result.x)


def linear_support(vertices, direction):
    vertices = np.asarray(vertices, dtype=float)
    direction = np.asarray(direction, dtype=float)
    scores = np.einsum("lj,vlj->v", direction, vertices)
    result = linprog(-scores, A_eq=np.ones((1, len(vertices))), b_eq=[1], bounds=(0, 1), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    return float(np.max(scores))


def support_vertices(support, dimension):
    return [
        [[float(index == point[leg]) for index in range(dimension)] for leg in range(3)]
        for point in support
    ]


def small_cw(q):
    return (
        [(0, i, i) for i in range(1, q + 1)]
        + [(i, 0, i) for i in range(1, q + 1)]
        + [(i, i, 0) for i in range(1, q + 1)]
    )


def big_cw(q):
    return small_cw(q) + [(0, 0, q + 1), (0, q + 1, 0), (q + 1, 0, 0)]


def small_formula(q):
    return np.log2(3) - 2 / 3 + (2 / 3) * np.log2(q)


def big_formula(q):
    def g(b):
        return (
            -(2 * b * q * np.log2(2 * b))
            - ((1 - 3 * b * q) * np.log2((1 - 3 * b * q) / 3)) / 3
            - (b * q + 2 * (1 - 3 * b * q) / 3)
            * np.log2(b * q + 2 * (1 - 3 * b * q) / 3)
        )

    if q == 1:
        b = q / (2 * (-4 + q * q)) + np.sqrt(32 + q * q) / (6 * abs(-4 + q * q))
    elif q == 2:
        b = 1 / 9
    else:
        b = -((-3 * q + np.sqrt(32 + q * q)) / (6 * (-4 + q * q)))
    return g(b)


def sage_vertices(root, key):
    text = (root / "data/tensors/polytopes_3x3x3.sage").read_text()
    match = re.search(rf"(?ms)^\s*{key}:\s*\[(.*?)^\s*\],", text)
    if not match:
        raise ValueError(f"missing tensor {key}")
    rows = []
    for row in re.findall(r"\(([^()]*)\)", match.group(1)):
        values = [float(Fraction(item.strip())) for item in row.split(",")]
        if len(values) != 9:
            raise ValueError(f"unexpected vertex for tensor {key}")
        rows.append(np.array(values).reshape(3, 3))
    return np.array(rows)


def close(actual, expected):
    if not np.isclose(actual, expected, atol=1e-9, rtol=1e-9):
        raise AssertionError((actual, expected))


def main():
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else None
    if root is None:
        raise SystemExit(__doc__)
    revision = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION:
        raise SystemExit(f"expected revision {REVISION}, found {revision}")

    w = np.array(
        [
            [[1, 0], [1, 0], [1, 0]],
            [[0.5, 0.5], [1, 0], [0.5, 0.5]],
            [[1, 0], [0.5, 0.5], [0.5, 0.5]],
            [[0.5, 0.5], [0.5, 0.5], [1, 0]],
        ],
        dtype=float,
    )
    ghz = np.array(
        [
            [[0.5, 0.5], [1, 0], [0.5, 0.5]],
            [[0.5, 0.5], [0.5, 0.5], [1, 0]],
            [[1, 0], [0.5, 0.5], [0.5, 0.5]],
            [[1, 0], [1, 0], [1, 0]],
            [[0.5, 0.5], [0.5, 0.5], [0.5, 0.5]],
        ],
        dtype=float,
    )

    values = {}
    values["w_quantum_uniform"], w_point = maximize(UNIFORM, w)
    close(values["w_quantum_uniform"], np.log2(3) - 2 / 3)
    values["w_marginal"] = w_point[0, 1]
    values["ghz_quantum_uniform"], _ = maximize(UNIFORM, ghz)
    close(values["ghz_quantum_uniform"], 1)
    values["ghz_linear_support"] = linear_support(ghz, [[1, 0], [0, 0], [0, 0]])
    close(values["ghz_linear_support"], 1)

    for q in (1, 2, 5, 31):
        values[f"small_cw_{q}"], _ = maximize(UNIFORM, support_vertices(small_cw(q), q + 1))
        close(values[f"small_cw_{q}"], small_formula(q))
    for q in range(1, 7):
        values[f"big_cw_{q}"], _ = maximize(UNIFORM, support_vertices(big_cw(q), q + 2))
        close(values[f"big_cw_{q}"], big_formula(q))
        values[f"big_cw_barrier_{q}"] = 2 * np.log2(q + 2) / big_formula(q)

    for key in (10, 11):
        polytope = sage_vertices(root, key)
        values[f"t{key}_uniform"], _ = maximize(UNIFORM, polytope)
        values[f"t{key}_axis2"], _ = maximize(AXIS2, polytope)

    close(values["t10_uniform"], big_formula(1))
    close(values["t10_axis2"], np.log2(3))
    close(values["t11_axis2"], 1.5)

    print(f"# Frozen SciPy {scipy.__version__} / NumPy {np.__version__} expectations.")
    print(f"# Polytope source: qi-rub/tensor_moment_polytopes@{REVISION}.")
    print("# CW support formulas: arXiv:1812.06952v4, sections 4.2 and 5 and Appendix A.")
    for key, value in values.items():
        print(f"{key} {value:.15f}")


if __name__ == "__main__":
    main()
