# -*- coding: utf-8 -*-
"""Bernstein certificates for the 37 polynomials of Lemma 12.11 (not part of the proof).

Input: scripts/polys.txt, the polynomials as Lean computes them from the definitions
(see DumpPolys.lean). Output: Separatrix/Certificate/Data.lean.

For a polynomial q of degree n we look for a partition 0 = x_0 < ... < x_m = 1 such that on
each piece [a, b] the Bernstein coefficients beta_k of q are nonnegative (and, for a strict
inequality, beta_0 = q(a) > 0 and beta_n = q(b) > 0). Pieces are found by bisection with de
Casteljau's algorithm, as in verify_bernstein.py. The certificate lists the coefficients
c_k = beta_k * C(n, k) / (b - a)^n of q in the basis (s - a)^k (b - s)^(n - k).
The kernel of Lean checks every certificate; an error here can only make the proof fail.

Optionally, the polynomials are compared with those of the published verification program
(https://doi.org/10.5281/zenodo.24615549):
    python -I scripts/gen_certificate.py <path to the folder with verify_bernstein.py>
"""
import importlib.util
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
POLYS = ROOT / "scripts" / "polys.txt"
OUT = ROOT / "Separatrix" / "Certificate" / "Data.lean"


def parse_list(text):
    text = text.strip()
    assert text[0] == "[" and text[-1] == "]"
    body = text[1:-1].strip()
    if not body:
        return []
    return [F(int(x.split("/")[0]), int(x.split("/")[1])) for x in body.split(",")]


def read_polys():
    polys, dropped, integral = {}, {}, None
    for line in POLYS.read_text(encoding="utf-8").splitlines():
        if line.startswith("POLY "):
            _, name, kind, rest = line.split(" ", 3)
            polys[name] = (parse_list(rest), kind == "strict")
        elif line.startswith("DROPPED "):
            _, name, rest = line.split(" ", 2)
            dropped[name] = parse_list(rest)
        elif line.startswith("INTEGRAL_U1 "):
            a, b = line.split()[1].split("/")
            integral = F(int(a), int(b))
    return polys, dropped, integral


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def bernstein01(p, n):
    """Bernstein coefficients of p (degree <= n) on [0, 1]."""
    a = p + [F(0)] * (n + 1 - len(p))
    return [sum(F(comb(k, j), comb(n, j)) * a[j] for j in range(k + 1)) for k in range(n + 1)]


def split(b):
    """de Casteljau at the midpoint: Bernstein coefficients on the two halves."""
    left, right, cur = [], [], list(b)
    for _ in range(len(b)):
        left.append(cur[0])
        right.append(cur[-1])
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
    right.reverse()
    return left, right


def good(b, strict):
    if any(x < 0 for x in b):
        return False
    return not strict or (b[0] > 0 and b[-1] > 0)


def pieces(p, strict, depth=12):
    n = len(p) - 1
    out = []

    def rec(a, w, b, d):
        if good(b, strict):
            out.append((a, a + w, b))
            return True
        if d == 0 or b[0] < 0 or b[-1] < 0 or (strict and (b[0] == 0 or b[-1] == 0)):
            return False
        l, r = split(b)
        return rec(a, w / 2, l, d - 1) and rec(a + w / 2, w / 2, r, d - 1)

    if not rec(F(0), F(1), bernstein01(p, n), depth):
        raise SystemExit("no certificate found")
    return n, out


def lean_q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def lean_list(xs, indent=6, width=98):
    """A Lean list literal, wrapped so that no line is longer than `width`."""
    items = [lean_q(x) for x in xs]
    lines, cur = [], "["
    for k, it in enumerate(items):
        piece = it + ("," if k < len(items) - 1 else "]")
        if len(cur) + len(piece) + 1 > width - indent and cur != "[":
            lines.append(cur.rstrip())
            cur = " " + piece + " "
        else:
            cur += piece + " "
    if not items:
        cur = "[]"
    lines.append(cur.rstrip())
    return ("\n" + " " * indent).join(lines)


def cert(p, strict):
    q = trim(p)
    n, ps = pieces(q, strict)
    breaks = [ps[0][0]] + [b for (_, b, _) in ps]
    coeffs = []
    for (a, b, beta) in ps:
        coeffs.append([beta[k] * comb(n, k) / (b - a) ** n for k in range(n + 1)])
    return n, breaks, coeffs


def cert_lean(c):
    n, breaks, coeffs = c
    inner = ",\n      ".join(lean_list(cs) for cs in coeffs)
    return f"⟨{n}, {lean_list(breaks)},\n    [{inner}]⟩"


def compare_with_published(zenodo_dir, polys):
    """Recompute the 37 polynomials with the functions of verify_bernstein.py and compare."""
    spec = importlib.util.spec_from_file_location("vb", Path(zenodo_dir) / "verify_bernstein.py")
    vb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vb)
    import json
    c = json.load(open(Path(zenodo_dir) / "certificate.json"))
    den = c["den"]
    gD = [[F(x, den) for x in row] for row in c["gD"]]
    gN = [[F(x, den) for x in row] for row in c["gN"]]
    gS = [F(x, den) for x in c["gS"]]
    RP, RM, KF, P = vb.RP, vb.RM, vb.KF, vb.P
    Bh1, Bh5, dh, dl = vb.majorants()
    q4 = [F(16), F(0), F(-8), F(0), F(1)]
    num = [F(0), F(0), F(12), F(0), F(-1)]
    ref = {
        "M1": vb.psub(vb.pmul(Bh1, [F(4), F(-4), F(1)]), [RP]),
        "M5": vb.psub(vb.pmul(Bh5, [F(4), F(4), F(1)]), [RP]),
        "Md": vb.pdivs(vb.psub(vb.pscale(vb.pmul(dh, q4), 2), vb.pscale(num, RP)), 2),
        "Mdm": vb.pdivs(vb.psub(vb.pscale(num, RM), vb.pscale(vb.pmul(dl, q4), 2)), 2),
        "gS": gS,
    }
    Bh = [[F(0)], Bh1, [F(0)], [F(0)], [F(0)], Bh5]
    D = [vb.pshift(gD[i], P[i]) for i in range(6)]
    N = [vb.pshift(gN[i], P[i]) for i in range(6)]
    S = vb.pshift(gS, 1)
    W = [vb.padd(vb.padd(Bh[i], D[i]), S if i == 0 else [F(0)]) for i in range(6)]
    U = [vb.padd(W[i], N[i]) for i in range(6)]
    R = vb.padd(vb.padd(D[1], D[5]), vb.padd(N[1], N[5]))
    for i in range(6):
        ref[f"gD{i}"] = gD[i]
        ref[f"gN{i}"] = gN[i]
        k = KF[i]
        lhs = vb.pmul([F(k * k), F(-2 * k), F(1)], D[i])
        rhs = vb.pscale(vb.pint(vb.padd(U[(i - 1) % 6], U[(i + 1) % 6])), RP)
        ref[f"QD{i}"] = vb.pdivs(vb.psub(lhs, rhs), P[i])
        rhs = [F(0)]
        for h in range(6):
            rhs = vb.padd(rhs, vb.pconv(vb.pshift(W[h], 1), U[(i - h) % 6]))
        ref[f"QN{i}"] = vb.pdivs(vb.psub(vb.pshift(N[i], 1), rhs), P[i] + 1)
        diff = vb.psub(vb.pscale(vb.padd(U[(i - 1) % 6], U[(i + 1) % 6]), RM / 2), vb.pint(U[i]))
        ref[f"T{i}"] = vb.pdivs(diff, 1) if i % 2 == 1 else diff
    ref["QS"] = vb.pdivs(vb.psub(vb.pshift(S, 2), vb.pscale(vb.pint(vb.padd(dh, R)), RP)), 3)
    ref["TS"] = vb.pdivs(vb.psub(vb.pscale(vb.padd(dl, R), RM / 2), vb.pint(U[0])), 2)
    bad = [name for name in polys if trim(polys[name][0]) != trim(ref[name])]
    integral = vb.peval(vb.pint(U[1]), F(1))
    return bad, integral


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    polys, dropped, integral = read_polys()
    assert len(polys) == 37, len(polys)
    assert all(all(x == 0 for x in d) for d in dropped.values()), "a dropped coefficient is not zero"
    if len(sys.argv) > 1:
        bad, integral_ref = compare_with_published(sys.argv[1], polys)
        print("comparison with verify_bernstein.py:",
              "all 37 polynomials coincide" if not bad else f"DIFFER: {bad}",
              "| integral:", "same" if integral_ref == integral else "DIFFERS")
    certs = {}
    for name, (p, strict) in polys.items():
        certs[name] = cert(p, strict)
        n, breaks, _ = certs[name]
        print(f"{name:4s} {'strict' if strict else 'nonneg'} degree {n:2d}, pieces {len(breaks) - 1}")

    def fam(prefix):
        return "![" + ",\n  ".join(cert_lean(certs[f"{prefix}{i}"]) for i in range(6)) + "]"

    lines = [
        "module",
        "",
        "public import Separatrix.Poly",
        "",
        "/-!",
        "# Bernstein certificates for Lemma 12.11",
        "",
        "Generated by `scripts/gen_certificate.py` from the polynomials that Lean computes from the",
        "definitions (`scripts/polys.txt`). Each certificate is a partition of `[0, 1]` and, on each",
        "piece `[a, b]`, the coefficients of the polynomial in the basis `(s - a)ᵏ (b - s)ⁿ⁻ᵏ`.",
        "These are hints only: the kernel checks every certificate (`Poly.Cert.check`).",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace Separatrix.Certificate",
        "",
        "open Separatrix.Poly",
        "",
    ]
    for name in ["M1", "M5", "Md", "Mdm", "gS", "QS", "TS"]:
        lines.append(f"def cert{name} : Cert :=\n  {cert_lean(certs[name])}\n")
    for prefix in ["gD", "gN", "QD", "QN", "T"]:
        lines.append(f"def cert{prefix} : Fin 6 → Cert :=\n  {fam(prefix)}\n")
    lines.append("end Separatrix.Certificate")
    OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("written", OUT)


if __name__ == "__main__":
    main()
