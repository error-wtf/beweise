"""Exakte endliche Kontrollen zur harmonischen V18-Notiz.

Nur Python-Standardbibliothek. Die Wurzel 2 wird nicht numerisch approximiert:
Fuer die Skalarprodukte wird 2*f_i*f_j + 2*g_i*g_j + h_i*h_j verwendet.
Die Kontrollen sind endliche Algebra, kein Lean-Beweis und keine physikalische
Validierung.
"""
from fractions import Fraction as F

PHASES = tuple(range(4))
F_VALUES = (F(1), F(0), F(-1), F(0))
G_VALUES = (F(0), F(1), F(0), F(-1))
H_VALUES = (F(1), F(-1), F(1), F(-1))


def dot(i, j):
    """Skalarprodukt der normierten Vektoren (sqrt(2)f, sqrt(2)g, h)/sqrt(3)."""
    return (2*F_VALUES[i]*F_VALUES[j] + 2*G_VALUES[i]*G_VALUES[j]
            + H_VALUES[i]*H_VALUES[j]) / 3


def gram(shift=0):
    """4x4-Grammatrix; shift verschiebt die zweite Phase zyklisch."""
    return tuple(tuple(dot(i, (j+shift) % 4) for j in PHASES) for i in PHASES)


def matmul(a, b):
    return tuple(tuple(sum((a[i][k]*b[k][j] for k in range(len(b))), F(0))
                         for j in range(len(b[0]))) for i in range(len(a)))


def projector_data():
    """G = (4/3)P mit P = I-J/4; P ist ein Rang-3-Projektor."""
    g = gram()
    p = tuple(tuple(F(i == j) - F(1, 4) for j in PHASES) for i in PHASES)
    scaled = tuple(tuple(F(4, 3)*x for x in row) for row in p)
    return g, p, scaled


def determinant3(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
            - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
            + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))


def run_checks():
    assert all(H_VALUES[j] == F_VALUES[j]**2-G_VALUES[j]**2 for j in PHASES)
    assert all(F_VALUES[j]*G_VALUES[j] == 0 for j in PHASES)
    assert all(F_VALUES[j]**2+G_VALUES[j]**2 == 1 for j in PHASES)

    g, p, scaled = projector_data()
    assert g == scaled
    assert matmul(p, p) == p
    assert sum(p[i][i] for i in PHASES) == 3
    assert all(g[i][i] == 1 for i in PHASES)
    assert all(g[i][j] == F(-1, 3) for i in PHASES for j in PHASES if i != j)

    shifted = tuple(gram(k) for k in PHASES)
    base = gram(0)
    assert shifted[1][0] == (F(-1, 3), F(-1, 3), F(-1, 3), F(1))
    for k, matrix in enumerate(shifted):
        assert matrix == tuple(base[(i-k) % 4] for i in PHASES)
        assert sum(x == 1 for row in matrix for x in row) == 4
        assert sum(x == F(-1, 3) for row in matrix for x in row) == 12

    # Die drei Moden f,g,h sind auf den vier diskreten Zuständen linear unabhängig.
    minor = ((F_VALUES[0], G_VALUES[0], H_VALUES[0]),
             (F_VALUES[1], G_VALUES[1], H_VALUES[1]),
             (F_VALUES[2], G_VALUES[2], H_VALUES[2]))
    assert determinant3(minor) != 0
    return {
        "quadrature_identities": 12,
        "gram_entries": 16,
        "shifted_gram_entries": 64,
        "projector_rank": 3,
        "spectrum": (F(0), F(4, 3), F(4, 3), F(4, 3)),
        "mode_minor_determinant": str(determinant3(minor)),
        "status": "FINITE_EXACT_CHECK_ONLY",
    }


if __name__ == "__main__":
    for key, value in run_checks().items():
        print(f"{key}: {value}")
