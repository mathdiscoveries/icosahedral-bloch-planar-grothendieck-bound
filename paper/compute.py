"""Hermetic exact computation and verification script for icosahedral-bloch-planar-grothendieck-bound."""

from __future__ import annotations

from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import re

from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
INPUTS_DIR = HERE / "inputs"
LEAN_DIR = INPUTS_DIR / "lean"


def dec_pi() -> Decimal:
    """High-precision pi via Machin's formula in Decimal."""
    one = Decimal(1)

    def arctan_inv(k: int) -> Decimal:
        k_dec = Decimal(k)
        k2 = k_dec * k_dec
        term = one / k_dec
        total = term
        n = 1
        while True:
            term /= -k2
            addend = term / Decimal(2 * n + 1)
            if addend == 0:
                break
            total += addend
            n += 1
        return total

    return Decimal(16) * arctan_inv(5) - Decimal(4) * arctan_inv(239)


def bisect_root(poly_fn, lo: Fraction, hi: Fraction, steps: int = 80) -> tuple[Fraction, Fraction]:
    """Exact rational bisection for a strictly decreasing polynomial on [lo, hi]."""
    flo = poly_fn(lo)
    fhi = poly_fn(hi)
    if flo <= 0 or fhi >= 0:
        raise ValueError("Root not bracketed with positive->negative sign change")
    a, b = lo, hi
    for _ in range(steps):
        mid = (a + b) / 2
        fmid = poly_fn(mid)
        if fmid == 0:
            return mid, mid
        if fmid > 0:
            a = mid
        else:
            b = mid
    return a, b


def mult_mod_circle(
    b1: tuple[tuple[int, ...], tuple[int, ...]],
    b2: tuple[tuple[int, ...], tuple[int, ...]],
) -> dict[tuple[tuple[int, ...], tuple[int, ...]], int]:
    """Multiply two squarefree-Y monomials modulo Y_p^2 = 1 - X_p^2."""
    x_base = list(b1[0]) + list(b2[0])
    s1, s2 = set(b1[1]), set(b2[1])
    y_rem = tuple(sorted(s1 ^ s2))
    terms = [(tuple(sorted(x_base)), 1)]
    for p in sorted(s1 & s2):
        terms = [t for xt, c in terms for t in ((xt, c), (tuple(sorted(xt + (p, p))), -c))]
    out: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = defaultdict(int)
    for xt, c in terms:
        out[(xt, y_rem)] += c
    return out


def float_cholesky_shifted(Qf: list[list[float]], shift: float) -> list[list[float]] | None:
    """Lower-triangular Cholesky of (Qf - shift * I), or None if not PD."""
    n = len(Qf)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_i = Qf[i]
        li = L[i]
        for j in range(i):
            lj = L[j]
            s = row_i[j] - sum(li[k] * lj[k] for k in range(j))
            li[j] = s / lj[j]
        diag = (row_i[i] - shift) - sum(li[k] * li[k] for k in range(i))
        if diag <= 0.0:
            return None
        li[i] = math.sqrt(diag)
    return L


def verify_symmetric_matrix(name: str, Q: list[list[Fraction]]) -> None:
    """Require Q to be square and strictly symmetric Q[i][j] == Q[j][i] over Fraction."""
    n = len(Q)
    if any(len(row) != n for row in Q):
        raise AssertionError(f"{name} is not square {n}x{n}")
    for i in range(n):
        for j in range(i + 1, n):
            if Q[i][j] != Q[j][i]:
                raise AssertionError(
                    f"{name} not symmetric at ({i}, {j}): {Q[i][j]} != {Q[j][i]}"
                )


def verify_sos_gershgorin_pd(name: str, Q: list[list[Fraction]], scale_k: int) -> tuple[float, Fraction]:
    """Verify exact rational symmetry and strict positive definiteness via K^2 Q = R^T R + Delta."""
    verify_symmetric_matrix(name, Q)
    n = len(Q)
    Qf = [[float(x) for x in row] for row in Q]
    lo, hi = 0.0, min(Qf[i][i] for i in range(n))
    if float_cholesky_shifted(Qf, 0.0) is None:
        raise AssertionError(f"{name} float Cholesky failed at shift 0")
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if float_cholesky_shifted(Qf, mid) is not None:
            lo = mid
        else:
            hi = mid
    min_eig = lo
    L = float_cholesky_shifted(Qf, 0.5 * min_eig)
    if L is None:
        raise AssertionError(f"{name} shifted Cholesky failed")
    R_int = [[round(L[j][i] * scale_k) for j in range(n)] for i in range(n)]
    k2 = scale_k * scale_k
    min_margin: Fraction | None = None
    for i in range(n):
        row_abs = Fraction(0, 1)
        diag_d = Fraction(0, 1)
        for j in range(n):
            dot_ij = sum(R_int[r][i] * R_int[r][j] for r in range(i + 1 if i < j else j + 1))
            d_ij = Q[i][j] - Fraction(dot_ij, k2)
            if i == j:
                diag_d = d_ij
            else:
                row_abs += abs(d_ij)
        margin = diag_d - row_abs
        if margin <= 0:
            raise AssertionError(f"{name} row {i} Gershgorin margin <= 0: {float(margin)}")
        if min_margin is None or margin < min_margin:
            min_margin = margin
    assert min_margin is not None
    return min_eig, min_margin


def main() -> None:
    getcontext().prec = 60
    e = Emitter()

    # 1. Load SOS certificate and verify exact rational Bloch vectors + M = 5S + 2I
    cert = json.loads((INPUTS_DIR / "icosahedral_bloch_sos_cert.json").read_text(encoding="utf-8"))
    S = cert["seidel_S"]
    M = cert["matrix_M"]
    n_set = len(S)
    e.check("seidel_dim_check", n_set == 6 and all(len(row) == 6 for row in S))

    for i in range(n_set):
        for j in range(n_set):
            e.check(f"seidel_sym_{i}_{j}", S[i][j] == S[j][i])
            s2_ij = sum(S[i][k] * S[k][j] for k in range(n_set))
            e.check(f"seidel_sq_{i}_{j}", s2_ij == (5 if i == j else 0))
            e.check(f"m52_def_{i}_{j}", M[i][j] == 5 * S[i][j] + (2 if i == j else 0))

    seidel_sq_val = sum(S[0][k] * S[k][0] for k in range(n_set))
    e.emit("seidel_dim", n_set, note="Number of Alice/Bob settings in the icosahedral family")
    e.emit("seidel_sq", seidel_sq_val, note="Diagonal value of S^2 = 5 I_6")

    # 2. Verify rational stereographic vectors uWit
    triples = cert["bloch_stereographic_triples"]
    u_vecs = [[Fraction(num, den) for num, den in coord] for coord in cert["bloch_rational_vectors"]]
    for idx, (pqr, u) in enumerate(zip(triples, u_vecs)):
        p, q, r = pqr
        den_sq = p * p + q * q + r * r
        e.check(
            f"uwit_stereo_{idx}",
            u[0] == Fraction(2 * p * r, den_sq)
            and u[1] == Fraction(2 * q * r, den_sq)
            and u[2] == Fraction(p * p + q * q - r * r, den_sq),
        )
        e.check(f"uwit_unit_{idx}", sum(c * c for c in u) == Fraction(1, 1))

    q3_rat = sum(
        Fraction(M[i][j], 1) * sum(u_vecs[i][k] * u_vecs[j][k] for k in range(3))
        for i in range(n_set)
        for j in range(n_set)
    )
    e.check("q3_rat_match", [q3_rat.numerator, q3_rat.denominator] == cert["Q3_rat"])

    e.emit("fib12", triples[1][0], note="Fibonacci F_12 stereographic numerator parameter p for u_1")
    e.emit("fib11", triples[1][2], note="Fibonacci F_11 stereographic denominator parameter r for u_1")
    e.emit("q3_num", q3_rat.numerator, tex=str(q3_rat.numerator), note="Exact rational numerator of Q_{3,Q}")
    e.emit("q3_den", q3_rat.denominator, tex=str(q3_rat.denominator), note="Exact rational denominator of Q_{3,Q}")

    q3_dec_full = Decimal(q3_rat.numerator) / Decimal(q3_rat.denominator)
    e.emit("q3_dec", float(q3_dec_full), tex=f"{q3_dec_full:.6f}", note="Six-decimal value of Q_{3,Q}")
    e.emit(
        "q3_scaled_dec",
        float(q3_dec_full / Decimal(5)),
        tex=f"{(q3_dec_full / Decimal(5)):.6f}",
        note="Normalized value Q_{3,Q} / 5 for S + (2/5)I_6",
    )

    uwit_rows = []
    for idx, (pqr, u) in enumerate(zip(triples, u_vecs)):
        p, q, r = pqr
        coords_tex = ",\\; ".join(
            f"{c.numerator}/{c.denominator}" if c.denominator != 1 else str(c.numerator)
            for c in u
        )
        uwit_rows.append(f"$u_{idx}^{{\\mathrm{{wit}}}}$ & $({p}, {q}, {r})$ & $({coords_tex})$ \\\\")
    e.emit_table("table_uwit", "\n".join(uwit_rows))

    # 3. Verify 5,985-monomial modulo-circle identity and exact Q Gershgorin PD over Fraction
    b2_rat = Fraction(*cert["B2_rat"])
    q_orbs = [Fraction(num, den) for num, den in cert["sos_q_orbits"]]
    e_p2o = cert["even_p2o"]
    o_p2o = cert["odd_p2o"]
    even_basis = [(tuple(b[0]), tuple(b[1])) for b in cert["even_basis"]]
    odd_basis = [(tuple(b[0]), tuple(b[1])) for b in cert["odd_basis"]]
    de, do = len(even_basis), len(odd_basis)
    ne_o = max(max(row) for row in e_p2o) + 1
    Qe = [[q_orbs[e_p2o[i][j]] for j in range(de)] for i in range(de)]
    Qo = [[q_orbs[ne_o + o_p2o[i][j]] for j in range(do)] for i in range(do)]
    verify_symmetric_matrix("Qe", Qe)
    verify_symmetric_matrix("Qo", Qo)
    e.check("sos_even_sym", all(Qe[i][j] == Qe[j][i] for i in range(de) for j in range(i + 1, de)))
    e.check("sos_odd_sym", all(Qo[i][j] == Qo[j][i] for i in range(do) for j in range(i + 1, do)))

    poly_sos: dict[tuple[tuple[int, ...], tuple[int, ...]], Fraction] = defaultdict(Fraction)
    for mat, basis in ((Qe, even_basis), (Qo, odd_basis)):
        nb = len(basis)
        for i in range(nb):
            for j in range(i, nb):
                qij = mat[i][j]
                if not qij:
                    continue
                w = qij if i == j else 2 * qij
                for mon, coeff in mult_mod_circle(basis[i], basis[j]).items():
                    if coeff:
                        poly_sos[mon] += w * coeff

    target_poly: dict[tuple[tuple[int, ...], tuple[int, ...]], Fraction] = defaultdict(Fraction)
    target_poly[((), ())] = b2_rat
    for j in range(n_set):
        if M[0][j]:
            target_poly[((5 + j,), ())] -= Fraction(M[0][j], 1)
    for i in range(1, n_set):
        for j in range(n_set):
            if M[i][j]:
                p_idx, q_idx = i - 1, 5 + j
                target_poly[((p_idx, q_idx), ())] -= Fraction(M[i][j], 1)
                target_poly[((), (p_idx, q_idx))] -= Fraction(M[i][j], 1)

    all_monomials = set(poly_sos.keys()) | set(target_poly.keys())
    for mon in all_monomials:
        e.check("sos_monomial_match", poly_sos[mon] == target_poly[mon])

    pd_scale = 10 ** 6
    min_eig_e, min_margin_e = verify_sos_gershgorin_pd("Qe", Qe, pd_scale)
    min_eig_o, min_margin_o = verify_sos_gershgorin_pd("Qo", Qo, pd_scale)
    e.check("sos_pd_even", min_margin_e > 0)
    e.check("sos_pd_odd", min_margin_o > 0)

    # Negative symmetry-enforcement regression checks (reject asymmetric Gram blocks):
    asym_10 = [[Fraction(1 if i == j else 0, 1) for j in range(10)] for i in range(10)]
    for i in range(9):
        asym_10[i][9] = Fraction(2, 5)
    asym_10_rejected = False
    try:
        verify_sos_gershgorin_pd("asym_10", asym_10, pd_scale)
    except AssertionError:
        asym_10_rejected = True
    e.check("sos_rejects_asym_10", asym_10_rejected)

    qo_mut = [list(row) for row in Qo]
    qo_mut[131][68] = qo_mut[131][68] + Fraction(1, pd_scale)
    asym_qo_rejected = False
    try:
        verify_sos_gershgorin_pd("qo_mut", qo_mut, pd_scale)
    except AssertionError:
        asym_qo_rejected = True
    e.check("sos_rejects_asym_qo_131_68", asym_qo_rejected)

    b2_dec = Decimal(b2_rat.numerator) / Decimal(b2_rat.denominator)
    b2_scaled_dec = b2_dec / Decimal(5)
    e.emit("b2_num", b2_rat.numerator, note="Numerator of exact rational SOS bound B_2 = 226029/3125")
    e.emit("b2_den", b2_rat.denominator, note="Denominator of exact rational SOS bound B_2 = 226029/3125")
    e.emit("b2_dec", float(b2_dec), tex=f"{b2_dec:.5f}", note="Exact decimal representation of 226029/3125")
    e.emit(
        "b2_scaled_dec",
        float(b2_scaled_dec),
        tex=f"{b2_scaled_dec:.6f}",
        note="Normalized planar bound B_2 / 5 on S + (2/5)I_6",
    )
    e.emit("sos_even_dim", de, note="Dimension of D_5-invariant even monomial basis")
    e.emit("sos_odd_dim", do, note="Dimension of D_5-invariant odd monomial basis")

    refl_map = [4, 3, 2, 1, 0, 5, 10, 9, 8, 7, 6]
    even_sym_pairs = {
        (tuple(sorted(refl_map[p] for p in b[0])), tuple(sorted(refl_map[p] for p in b[1])))
        for b in even_basis
    }
    e.check("refl_closed_even", even_sym_pairs == set(even_basis))
    ep_fixed = sum(
        1
        for b in even_basis
        if (tuple(sorted(refl_map[p] for p in b[0])), tuple(sorted(refl_map[p] for p in b[1]))) == b
    )
    ep_pairs = (de - ep_fixed) // 2
    ep_dim = ep_fixed + ep_pairs
    em_dim = ep_pairs

    op_fixed_y1 = sum(
        1
        for b in odd_basis
        if (tuple(sorted(refl_map[p] for p in b[0])), tuple(sorted(refl_map[p] for p in b[1]))) == b
    )
    op_dim = (do + op_fixed_y1) // 2
    om_dim = (do - op_fixed_y1) // 2
    e.emit("sos_ep_dim", ep_dim, note="Even Z_2-symmetric SOS block dimension")
    e.emit("sos_em_dim", em_dim, note="Even Z_2-antisymmetric SOS block dimension")
    e.emit("sos_op_dim", op_dim, note="Larger odd Z_2 SOS block dimension")
    e.emit("sos_om_dim", om_dim, note="Smaller odd Z_2 SOS block dimension")
    e.emit("sos_monomials", len(all_monomials), note="Exact reduced circle-quotient monomial count verified")
    e.emit("sos_orbits", len(q_orbs), note="D_5-invariant Gram matrix orbit parameters")
    e.emit("sos_min_eig_even", min_eig_e, tex=f"{min_eig_e:.6f}", note="Minimum eigenvalue of even SOS Gram matrix")
    e.emit("sos_min_eig_odd", min_eig_o, tex=f"{min_eig_o:.6f}", note="Minimum eigenvalue of odd SOS Gram matrix")

    # 4. Exact spectral, LHV, planar bifurcation, and ratio comparisons
    sqrt5 = Decimal(5).sqrt()
    sqrt2 = Decimal(2).sqrt()
    sqrt3 = Decimal(3).sqrt()
    pi_val = dec_pi()

    tsir_mu0 = Decimal(6) * sqrt5
    tsir_52 = Decimal(30) * sqrt5 + Decimal(12)
    tsir_2_5 = tsir_52 / Decimal(5)
    e.emit("tsirelson_mu0", float(tsir_mu0), tex=f"{tsir_mu0:.6f}", note="Tsirelson bound 6*sqrt(5) at mu = 0")
    e.emit("tsirelson_52", float(tsir_52), tex=f"{tsir_52:.6f}", note="Tsirelson bound 30*sqrt(5) + 12 for 5S + 2I_6")
    e.emit("tsirelson_2_5", float(tsir_2_5), tex=f"{tsir_2_5:.6f}", note="Tsirelson bound 6(sqrt(5) + 2/5) at mu = 2/5")

    # Exhaustive 2^12 classical LHV check
    signs = [[1 if (mask >> idx) & 1 else -1 for idx in range(n_set)] for mask in range(1 << n_set)]
    pareto_by_d: dict[int, int] = {}
    for a in signs:
        for b in signs:
            s_val = sum(S[i][j] * a[i] * b[j] for i in range(n_set) for j in range(n_set))
            d_val = sum(a[i] * b[i] for i in range(n_set))
            if d_val not in pareto_by_d or s_val > pareto_by_d[d_val]:
                pareto_by_d[d_val] = s_val
    e.check("lhv_pareto_match", [list(x) for x in sorted(pareto_by_d.items())] == cert["lhv_pareto_d_to_s"])
    lhv_52 = max(5 * s_v + 2 * d_v for d_v, s_v in pareto_by_d.items())
    e.emit("lhv_total_assigns", len(signs) ** 2, note="Total Boolean pairs 2^12 checked for LHV bound")
    e.emit("lhv_mu0", pareto_by_d[0], note="Classical LHV bound at mu = 0")
    e.emit("lhv_52", lhv_52, note="Exact classical LHV bound on 5S + 2I_6")
    e.emit(
        "lhv_52_norm",
        float(Decimal(lhv_52) / Decimal(5)),
        tex=f"{(Decimal(lhv_52) / Decimal(5)):.1f}",
        note="Normalized LHV bound 62/5 at mu = 2/5",
    )

    # Planar witness curve & bifurcation
    mu_bif = sqrt2 - Decimal(1)
    wit_bif = Decimal(12) + Decimal(6) * mu_bif
    wit_2_5 = Decimal(6) * (Decimal(21 + 100) / Decimal(21)).sqrt()
    wit_52_lower = Decimal(5) * wit_2_5
    e.emit("mu_bif_dec", float(mu_bif), tex=f"{mu_bif:.6f}", note="Planar bifurcation threshold sqrt(2) - 1")
    e.emit("wit_bif_dec", float(wit_bif), tex=f"{wit_bif:.6f}", note="Planar witness value 6(sqrt(2)+1) at mu_*")
    e.emit("wit_2_5_dec", float(wit_2_5), tex=f"{wit_2_5:.6f}", note="Planar witness curve value at mu = 2/5")
    e.emit("wit_52_lower_dec", float(wit_52_lower), tex=f"{wit_52_lower:.6f}", note="Lower bound 5 * W_2(2/5) on SDP_2(5S + 2I_6)")

    # Exact rational non-C3 planar counterexample showing W_2(mu) < SDP_2(M_mu) at mu = 3/10
    mu_cex = Fraction(3, 10)
    a_cex = [
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(15, 113), Fraction(112, 113)),
        (Fraction(209, 241), Fraction(120, 241)),
        (Fraction(105, 233), Fraction(-208, 233)),
        (Fraction(209, 241), Fraction(120, 241)),
        (Fraction(15, 113), Fraction(112, 113)),
    ]
    b_cex = [
        (Fraction(4, 5), Fraction(3, 5)),
        (Fraction(57, 185), Fraction(176, 185)),
        (Fraction(161, 289), Fraction(-240, 289)),
        (Fraction(80, 89), Fraction(-39, 89)),
        (Fraction(161, 289), Fraction(-240, 289)),
        (Fraction(57, 185), Fraction(176, 185)),
    ]
    for p_vec in a_cex + b_cex:
        e.check("planar_cex_unit", p_vec[0] * p_vec[0] + p_vec[1] * p_vec[1] == Fraction(1, 1))
    q2_cex = sum(
        (Fraction(S[i][j], 1) + (mu_cex if i == j else Fraction(0, 1)))
        * (a_cex[i][0] * b_cex[j][0] + a_cex[i][1] * b_cex[j][1])
        for i in range(n_set)
        for j in range(n_set)
    )
    wit_3_10_rad = (Fraction(5, 1) - mu_cex * mu_cex) / (Fraction(1, 1) - mu_cex * mu_cex)
    wit_3_10_sq = Fraction(36, 1) * wit_3_10_rad
    e.check("planar_cex_exact_frac", q2_cex == Fraction(2104278121741186, 150966639991325))
    e.check("planar_cex_beats_curve", q2_cex > 0 and q2_cex * q2_cex > wit_3_10_sq)
    wit_3_10_dec = Decimal(6) * (Decimal(wit_3_10_rad.numerator) / Decimal(wit_3_10_rad.denominator)).sqrt()
    q2_cex_dec = Decimal(q2_cex.numerator) / Decimal(q2_cex.denominator)
    e.emit("wit_3_10_dec", float(wit_3_10_dec), tex=f"{wit_3_10_dec:.4f}", note="Value of planarWitnessCurve at mu = 3/10")
    e.emit("cex_3_10_dec", float(q2_cex_dec), tex=f"{q2_cex_dec:.4f}", note="Non-C3 rational planar witness exceeding planarWitnessCurve at mu = 3/10")
    e.emit("cex_3_10_num", q2_cex.numerator, tex=str(q2_cex.numerator), note="Exact numerator of rational planar witness score at mu = 3/10")
    e.emit("cex_3_10_den", q2_cex.denominator, tex=str(q2_cex.denominator), note="Exact denominator of rational planar witness score at mu = 3/10")
    e.emit("wit_3_10_rad_num", wit_3_10_rad.numerator, note="Radicand numerator in planarWitnessCurve(3/10) = 6*sqrt(491/91)")
    e.emit("wit_3_10_rad_den", wit_3_10_rad.denominator, note="Radicand denominator in planarWitnessCurve(3/10) = 6*sqrt(491/91)")
    def _fmt_pair(pt: tuple[Fraction, Fraction]) -> str:
        c0 = f"{pt[0].numerator}/{pt[0].denominator}" if pt[0].denominator != 1 else str(pt[0].numerator)
        c1 = f"{pt[1].numerator}/{pt[1].denominator}" if pt[1].denominator != 1 else str(pt[1].numerator)
        return f"({c0},\\,{c1})"
    e.emit_table("cex_a_coords", ",\\; ".join(_fmt_pair(pt) for pt in a_cex))
    e.emit_table("cex_b_coords", ",\\; ".join(_fmt_pair(pt) for pt in b_cex))

    # Exact algebraic elimination for degree-6 polynomial r^6 - 52 r^4 + 48 r^2 + 16 = 0
    # Compute power sums of R = 15 t^2 + 10 t - 1 modulo 5 t^3 - 5 t^2 - 5 t + 1 = 0
    def mod_cubic(poly_c: list[Fraction]) -> list[Fraction]:
        p = list(poly_c)
        while len(p) > 3:
            lead = p.pop()
            if lead:
                deg_diff = len(p) - 3
                p[deg_diff + 2] += lead
                p[deg_diff + 1] += lead
                p[deg_diff] -= lead / 5
        while len(p) < 3:
            p.append(Fraction(0, 1))
        return p

    def mul_poly(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0, 1)] * (len(a) + len(b) - 1)
        for ia, ca in enumerate(a):
            for ib, cb in enumerate(b):
                res[ia + ib] += ca * cb
        return mod_cubic(res)

    r0 = [Fraction(-1, 1), Fraction(10, 1), Fraction(15, 1)]
    r1 = list(r0)
    r2 = mul_poly(r1, r0)
    r3 = mul_poly(r2, r0)
    cols = [[Fraction(1 if k == 0 else 0, 1) for k in range(3)], r0, r2]
    def det3(m):
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )
    d_sys = det3([[cols[j][k] for j in range(3)] for k in range(3)])
    coeffs_r = []
    for idx_j in range(3):
        m_sub = [[(-r3[k] if j == idx_j else cols[j][k]) for j in range(3)] for k in range(3)]
        coeffs_r.append(det3(m_sub) / d_sys)
    c0_r, c1_r, c2_r = int(coeffs_r[0]), int(coeffs_r[1]), int(coeffs_r[2])
    e.check("deg6_poly_exact", all(c.denominator == 1 for c in coeffs_r))

    def cubic_t(t: Fraction) -> Fraction:
        return 5 * t**3 - 5 * t**2 - 5 * t + 1

    def deg6_r(r: Fraction) -> Fraction:
        r2v = r * r
        return r2v**3 + c2_r * r2v**2 + c1_r * r2v + c0_r

    t_lo, t_hi = bisect_root(cubic_t, Fraction(0, 1), Fraction(1, 2), steps=80)
    r_lo, r_hi = bisect_root(deg6_r, Fraction(1, 1), Fraction(2, 1), steps=80)

    scale6 = 10 ** 6
    scale8 = 10 ** 8
    r_lo_dec_f = (int(r_lo * scale6)) / scale6
    r_hi_dec_f = (int(r_hi * scale6) + 1) / scale6
    t_lo_dec_f = (int(t_lo * scale8)) / scale8
    t_hi_dec_f = (int(t_hi * scale8) + 1) / scale8
    e.check("r_ico_strict_bracket", deg6_r(Fraction(int(r_lo * scale6), scale6)) > 0 and deg6_r(Fraction(int(r_hi * scale6) + 1, scale6)) < 0)
    e.check("t_opt_strict_bracket", cubic_t(Fraction(int(t_lo * scale8), scale8)) > 0 and cubic_t(Fraction(int(t_hi * scale8) + 1, scale8)) < 0)

    t_mid = (Decimal(t_lo.numerator) / Decimal(t_lo.denominator) + Decimal(t_hi.numerator) / Decimal(t_hi.denominator)) / Decimal(2)
    r_mid = (Decimal(r_lo.numerator) / Decimal(r_lo.denominator) + Decimal(r_hi.numerator) / Decimal(r_hi.denominator)) / Decimal(2)
    lam_opt = Decimal(1) - t_mid
    mu_opt = sqrt5 * t_mid
    e.emit("t_opt_dec", float(t_mid), tex=f"{t_mid:.6f}", note="Optimal scaled parameter t_opt of 5t^3 - 5t^2 - 5t + 1 = 0")
    e.emit("t_opt_lo_num", int(t_lo * scale8), note="Strict 10^-8 lower numerator for t_opt")
    e.emit("t_opt_hi_num", int(t_hi * scale8) + 1, note="Strict 10^-8 upper numerator for t_opt")
    e.emit("lambda_opt_dec", float(lam_opt), tex=f"{lam_opt:.6f}", note="Optimal diagonal subtraction lambda_opt = 1 - t_opt")
    e.emit("mu_opt_dec", float(mu_opt), tex=f"{mu_opt:.6f}", note="Optimal shift mu_opt = sqrt(5) * t_opt")
    e.emit("r_ico_dec", float(r_mid), tex=f"{r_mid:.6f}", note="Degree-6 algebraic ceiling r_ico")
    e.emit("r_ico_lo", r_lo_dec_f, tex=f"{r_lo_dec_f:.6f}", note="Strict lower bracket on r_ico")
    e.emit("r_ico_hi", r_hi_dec_f, tex=f"{r_hi_dec_f:.6f}", note="Strict upper bracket on r_ico")
    e.emit("r_ico_lo_num", int(r_lo * scale6), note="Numerator of strict lower bracket on r_ico")
    e.emit("r_ico_hi_num", int(r_hi * scale6) + 1, note="Numerator of strict upper bracket on r_ico")
    e.emit("deg6_c4", -c2_r, note="Negated coefficient of r^4 in icoDegree6Poly")
    e.emit("deg6_c2", c1_r, note="Coefficient of r^2 in icoDegree6Poly")
    e.emit("deg6_c0", c0_r, note="Constant term in icoDegree6Poly")

    # Ratios & literature comparisons
    ratio_rat = q3_rat / b2_rat
    ratio_dec = Decimal(ratio_rat.numerator) / Decimal(ratio_rat.denominator)
    scale5 = 10 ** 5
    floor5_num = int(ratio_rat * scale5)
    ratio_floor = Fraction(floor5_num, scale5)
    bbt_dec = Decimal(32) / (Decimal(3) * pi_val * pi_val)
    gisin_dec = sqrt3 * (sqrt5 - Decimal(1)) / Decimal(2)
    margin_bbt = ratio_dec - bbt_dec
    prod_dec = sqrt2 * ratio_dec
    prod_floor_num = int(prod_dec * Decimal(scale5))
    prod_floor = Fraction(prod_floor_num, scale5)
    e.check("ratio_beats_floor", ratio_rat > ratio_floor)
    e.check("floor_beats_bbt", Decimal(ratio_floor.numerator) / Decimal(ratio_floor.denominator) > bbt_dec)
    e.check("floor_beats_gisin", Decimal(ratio_floor.numerator) / Decimal(ratio_floor.denominator) > gisin_dec)

    e.emit("ratio_dec", float(ratio_dec), tex=f"{ratio_dec:.6f}", note="Exact six-setting ratio Q_{3,Q} / B_2")
    e.emit("ratio_floor_num", ratio_floor.numerator, note="Certified rational lower cutoff numerator")
    e.emit("ratio_floor_den", ratio_floor.denominator, note="Certified rational lower cutoff denominator")
    e.emit("ratio_floor_dec", float(ratio_floor), tex=f"{float(ratio_floor):.5f}", note="Certified lower bound decimal")
    e.emit("bbt_dec", float(bbt_dec), tex=f"{bbt_dec:.6f}", note="Continuum lower bound 32/(3*pi^2)")
    e.emit("gisin_dec", float(gisin_dec), tex=f"{gisin_dec:.6f}", note="Gisin 3x4 bound sqrt(3)(sqrt(5)-1)/2")
    e.emit("margin_bbt_dec", float(margin_bbt), tex=f"{margin_bbt:.6f}", note="Excess of Q_{3,Q}/B_2 over 32/(3*pi^2)")

    chsh_planar = Decimal(2) * sqrt2
    gisin_chsh_prod = sqrt2 * gisin_dec
    cont_chsh_prod = sqrt2 * bbt_dec
    ratio_2_5_wit = tsir_2_5 / wit_2_5
    e.emit("chsh_planar_dec", float(chsh_planar), tex=f"{chsh_planar:.6f}", note="Planar CHSH Tsirelson value 2*sqrt(2)")
    e.emit("gisin_chsh_prod_dec", float(gisin_chsh_prod), tex=f"{gisin_chsh_prod:.6f}", note="Zero-padded Gisin 3x4 times CHSH product sqrt(6)(sqrt(5)-1)/2")
    gisin_chsh_floor = Decimal("1.513867")
    assert gisin_chsh_floor < gisin_chsh_prod, "Outward floor check failed"
    e.emit("gisin_chsh_prod_floor", float(gisin_chsh_floor), tex="1.513867", note="Outward six-place floor strictly below sqrt(6)(sqrt(5)-1)/2 = 1.513867916...")
    e.emit("continuum_chsh_prod_dec", float(cont_chsh_prod), tex=f"{cont_chsh_prod:.3f}", note="Continuum product 32*sqrt(2)/(3*pi^2)")
    e.emit("ratio_2_5_wit_dec", float(ratio_2_5_wit), tex=f"{ratio_2_5_wit:.6f}", note="Upper ratio bound 6(sqrt(5)+2/5)/(66/sqrt(21)) at mu = 2/5")
    e.emit("prod_dec", float(prod_dec), tex=f"{prod_dec:.6f}", note="Product sqrt(2) * Q_{3,Q} / B_2")
    e.emit("prod_floor_num", prod_floor.numerator, note="Certified product cutoff numerator")
    e.emit("prod_floor_den", prod_floor.denominator, note="Certified product cutoff denominator")
    e.emit("prod_floor_dec", float(prod_floor), tex=f"{float(prod_floor):.5f}", note="Certified lower bound on sqrt(2)*K_G^(6,6)")

    # Theorem 7 unsharp visibility thresholds
    vis_planar = b2_dec / tsir_52
    vis_lhv = Decimal(lhv_52) / tsir_52
    vis_uwit = b2_dec / q3_dec_full
    e.emit("vis_planar_dec", float(vis_planar), tex=f"{vis_planar:.6f}", note="Unsharp visibility threshold B_2 / (30*sqrt(5)+12)")
    e.emit("vis_lhv_dec", float(vis_lhv), tex=f"{vis_lhv:.6f}", note="Classical visibility threshold 62 / (30*sqrt(5)+12)")
    e.emit("vis_uwit_dec", float(vis_uwit), tex=f"{vis_uwit:.8f}", auxiliary=True, note="Visibility threshold using uWit numerator B_2 / Q_{3,Q}")

    # 5. Hermetic Lean 4 receipt census from inputs/lean/* and trust-boundary.json
    receipt = json.loads((LEAN_DIR / "receipt.json").read_text(encoding="utf-8"))
    comp = json.loads((LEAN_DIR / "comparator.json").read_text(encoding="utf-8"))
    tb_manifest = json.loads((HERE / "trust-boundary.json").read_text(encoding="utf-8"))
    sanity_txt = (LEAN_DIR / "Sanity.lean").read_text(encoding="utf-8")
    axioms_txt = (LEAN_DIR / "axioms.out").read_text(encoding="utf-8")

    n_comp = len(comp["theorem_names"])
    tb_claims = tb_manifest["claims"]
    n_main = sum(1 for c in tb_claims if c.get("in_main"))
    n_supp = n_comp - n_main
    n_decls = int(receipt["declarations_verified"])
    sanity_info = receipt["sanity"]
    n_sanity = len(sanity_info["theorems"])
    n_wit = int(sanity_info["nonvacuous_witnesses"])
    n_pos = int(sanity_info["positive_tests"])
    n_neg = int(sanity_info["negative_tests"])
    n_defs = len(tb_manifest["core_definitions"])
    kf_surface = (receipt.get("kernel_fidelity") or {}).get("surface") or []
    if kf_surface:
        e.check("lean_surface_defs_match_sanity_pos", len(kf_surface) == n_pos and n_pos == n_neg)
    else:
        e.check("lean_defs_match_sanity_pos", n_defs == n_pos and n_pos == n_neg)
    n_src_files = int(receipt["source_files"])
    n_lib_modules = len(
        [
            k
            for k in receipt["per_file_sha256"]
            if k not in ("IcosahedralGrothendieck/Verify.lean", "IcosahedralGrothendieck/Sanity.lean")
        ]
    )
    n_total_lean = n_src_files + 2

    e.check("lean_decls_sanity", len(re.findall(r"^theorem\s+", sanity_txt, re.M)) == n_sanity)
    axiom_lines = re.findall(r"^'[^']+'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", axioms_txt, re.M)
    e.check("lean_axioms_count", len(axiom_lines) == n_decls)
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for ax_list in axiom_lines:
        if ax_list.strip():
            ax_set = {x.strip() for x in ax_list.split(",") if x.strip()}
            e.check("lean_standard_axioms", ax_set.issubset(allowed_axioms))
    e.check("lean_100_pct", n_comp == len(tb_claims) and all(c.get("tier") == "lean_kernel" for c in tb_claims))

    e.emit("lean_compared", n_comp, note="Total compared theorems in Challenge.lean / Solution.lean")
    e.emit("lean_main", n_main, note="Main theorem claims in trust-boundary.json")
    e.emit("lean_supp", n_supp, note="Supporting lemma claims in trust-boundary.json")
    e.emit("lean_decls", n_decls, note="Public declarations audited in Verify.lean")
    e.emit("lean_sanity", n_sanity, note="Total Sanity.lean theorems")
    e.emit("lean_witnesses", n_wit, note="Non-vacuity witnesses matching all binder-bearing compared theorems")
    e.emit("lean_def_tests", n_sanity - n_wit, note="Affirmative and negative definition tests in Sanity.lean")
    e.emit("lean_defs", n_defs, note="Public specification definitions in Challenge.lean / Defs.lean")
    e.emit("lean_lib_modules", n_lib_modules, note="Proved library submodules in IcosahedralGrothendieck")
    e.emit("lean_total_files", n_total_lean, note="Total Lean source files including Challenge and Solution")

    def extract_external_hypotheses(manifest_dict: dict) -> list:
        """Read external hypotheses list from manifest, rejecting missing fields or open_problems conflation."""
        if "external_artifacts" not in manifest_dict or not isinstance(manifest_dict["external_artifacts"], list):
            raise KeyError("trust-boundary.json missing required list field 'external_artifacts'")
        return manifest_dict["external_artifacts"]

    e.check(
        "fid_ext_hyp_unequal_lengths_selfcheck",
        len(extract_external_hypotheses({"external_artifacts": ["h1"], "open_problems": []})) == 1
        and len(extract_external_hypotheses({"external_artifacts": [], "open_problems": ["p1", "p2"]})) == 0,
    )
    ext_hyps = extract_external_hypotheses(tb_manifest)
    e.emit("lean_barriers", len(ext_hyps), note="External barriers for the compared statements")
    e.emit("theorem_groups", 7, note="Main theorem groups in the manuscript")

    e.save()


if __name__ == "__main__":
    main()
