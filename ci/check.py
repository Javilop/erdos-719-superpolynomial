"""Reproducible spot checks for the paper. No search data or float arithmetic."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--axioms", type=Path)
opts = parser.parse_args()
if opts.axioms:
    names = {"normalize", "conditional_sum", "isolation", "rounding"}
    pattern = r"'SuperSauer\.(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]"
    lines = [line.strip() for line in opts.axioms.read_text().splitlines() if line.strip()]
    assert len(lines) == len(names)
    assert all(re.fullmatch(pattern, line) for line in lines), lines
    assert {re.fullmatch(pattern, line)[1] for line in lines} == names
    print("All four axiom reports match.")
    raise SystemExit

imports = set()
for file in sorted((root / "formal").glob("*.lean")):
    source = file.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), file
    imports.update(re.findall(r"^import (Mathlib\.\S+)", source, re.M))
assert sorted(imports) == (root / "formal/MathlibModules.txt").read_text().splitlines()

# Independent finite checks for the two local counts in Lemma 3.
pairs = external = 0
for k in range(3, 8):
    n = k + 4
    def layer(j):
        return [sum(1 << i for i in c) for c in combinations(range(n), j)]
    sets = layer(k)
    faces = layer(k - 1)
    near = {c: {d for d in sets if (c & d).bit_count() >= k - 1} for c in sets}
    for c, d in combinations(sets, 2):
        if d not in near[c]:
            assert len(near[c] & near[d]) <= 4
            pairs += 1
    for c in sets:
        for f in faces:
            if f & c != f:
                assert sum(f & d == f for d in near[c]) <= 2
                external += 1
print(f"Geometry: {pairs} packing pairs and {external} external incidences.")

# Test both sides of changes in the dyadic scale, including nonintegral x.
trials = 0
for t in [2, 3, 4, 5, 6, 8, 11, 16, 24, 32, 48, 64]:
    L = 1024 * t
    minimum = L ** (t + 1)
    for k in (minimum, minimum + 1, 23 * minimum + 7):
        assert k >= (512 * t * (t + 1)) ** 2
        q = Q(16, k)
        assert Q(1024 * (t - 1), L) <= 1
        assert Q(7, 8) * k * q == 14
        assert Q(4 * comb(t, 2) * 32, L**2) <= Q(1, 16)
        for j in sorted({0, 1, t-2, t-1, t, 2*t-3, 2*t-2, 5*(t-1)+1}):
            a = 2 ** (j // (t-1))
            s = q / (L * a)
            for x in (Q(2**j), Q(2**(j+1)) - Q(1, 37)):
                assert 1 <= a**(t-1) <= x < 2**(j+1)
                assert 2*s/x * k*x*L*a/256 == Q(1, 8)
                assert 2/x * t*x/(16*t) == Q(1, 8)
                assert 2/x * t*k*q*q <= Q(1, 8)
                for b in sorted({2, (t+2)//2, t}):
                    coin = 2*s/x * (L*a)**b
                    assert 0 < coin <= Q(32, L**2) < 1
                    assert coin * s**b == 2*s/x * q**b
                    trials += 1
print(f"Exact normalization and budget checks: {trials} parameter tuples.")
