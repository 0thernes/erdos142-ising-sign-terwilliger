#!/usr/bin/env python3
"""
Independent Non-Lean Verification Oracle for Pillar 7:
  Frustrated-Ising Random-Current Sign Barrier (Anomaly #12) and
  Exact AGL(1, F_p) Cross-Ratio Terwilliger Reduction (Anomalies #28 & #36).

Verifies without relying on Lean 4:
  1. Exact Fourier spectrum of (2*cos(2*pi*v/M))^3 on Z/M Z for odd M = 3..99:
     confirms negative cos(2*pi*k/M) at k=(M-1)//2 and nontrivial/DC ratio = 3/2 on Z/3Z.
  2. Exact AGL(1, F_p) triple orbit enumeration by direct group action for p = 5, 7, 11, 13, 17, 19, 23,
     matching exact cross-ratio orbit formula (p-5)/6 (p=5 mod 6) and (p-1)/6 (p=1 mod 6).
  3. Exact cross-ratio orbit partition across ALL primes 5 <= p <= 199 (44 primes).

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
"""
from __future__ import annotations

import cmath
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def verify_ising_sign_barrier() -> None:
    # 1. Exact DFT of f(v) = (2*cos(2*pi*v/3))^3 on Z/3Z
    vals = [(2.0 * math.cos(2.0 * math.pi * v / 3.0)) ** 3 for v in range(3)]
    w = cmath.exp(2j * math.pi / 3.0)
    fhat = [sum(vals[v] * (w ** (-k * v)) for v in range(3)) / 3.0 for k in range(3)]
    assert abs(fhat[0].real - 2.0) < 1e-12 and abs(fhat[0].imag) < 1e-12
    assert abs(fhat[1].real - 3.0) < 1e-12 and abs(fhat[1].imag) < 1e-12
    assert abs(fhat[2].real - 3.0) < 1e-12 and abs(fhat[2].imag) < 1e-12
    assert abs(fhat[1].real / fhat[0].real - 1.5) < 1e-12  # Refutes every nonnegative measure on Z/3Z

    # 2. Universal odd-cyclic negativity across odd M = 3..99
    for M in range(3, 100, 2):
        k = (M - 1) // 2
        assert M < 4 * k < 3 * M
        c = math.cos(2.0 * math.pi * k / M)
        assert c < 0.0 and c**3 < 0.0


def verify_agl1_direct_orbits() -> None:
    """Direct brute-force AGL(1, F_p) orbit enumeration on unordered 3-subsets for p = 5..23."""
    for p in [5, 7, 11, 13, 17, 19, 23]:
        # Enumerate ALL unordered 3-subsets {x, y, z} of F_p
        triples = [frozenset((x, y, z)) for x in range(p) for y in range(x + 1, p) for z in range(y + 1, p)]
        seen: set[frozenset[int]] = set()
        orbits: list[set[frozenset[int]]] = []
        for t in triples:
            if t in seen:
                continue
            orb = {frozenset(((a * x + b) % p) for x in t) for a in range(1, p) for b in range(p)}
            seen |= orb
            orbits.append(orb)
        # Exactly 1 orbit is the 3-AP orbit; check sizes and count of non-AP orbits!
        ap_orbs = [o for o in orbits if frozenset((0, 1, 2)) in o]
        assert len(ap_orbs) == 1
        assert len(ap_orbs[0]) == p * (p - 1) // 2
        non_ap_orbs = [o for o in orbits if frozenset((0, 1, 2)) not in o]
        expected = (p - 1) // 6 if p % 6 == 1 else (p - 5) // 6
        assert len(non_ap_orbs) == expected, f"p={p}: got {len(non_ap_orbs)}, expected {expected}"
        # Check orbit sizes: equianharmonic has size p*(p-1)/3 (stabilizer S_3-subgroup C_3 of order 3),
        # generic non-AP orbit has size p*(p-1) (trivial stabilizer)!
        sizes = sorted(len(o) for o in non_ap_orbs)
        if p % 6 == 1:
            assert sizes == [p * (p - 1) // 3] + [p * (p - 1)] * (expected - 1)
        else:
            assert sizes == [p * (p - 1)] * expected


def verify_cross_ratio_primes_199() -> int:
    primes = [p for p in range(5, 200) if is_prime(p)]
    for p in primes:
        inv2 = pow(2, p - 2, p)
        ap_set = {2, inv2, p - 1}
        assert len(ap_set) == 3
        rem = [r for r in range(2, p) if r not in ap_set]
        seen: set[int] = set()
        orb_sizes: list[int] = []
        for r in rem:
            if r in seen:
                continue
            r1 = (1 - r) % p
            r_inv = pow(r, p - 2, p)
            r1_inv = pow(r1, p - 2, p)
            orb = {
                r,
                r1,
                r_inv,
                r1_inv,
                ((r - 1) * r_inv) % p,
                (r * pow((r - 1) % p, p - 2, p)) % p,
            }
            seen |= orb
            orb_sizes.append(len(orb))
        orb_sizes.sort()
        expected = (p - 1) // 6 if p % 6 == 1 else (p - 5) // 6
        assert len(orb_sizes) == expected
        if p % 6 == 1:
            assert orb_sizes == [2] + [6] * (expected - 1)
        else:
            assert orb_sizes == [6] * expected
    return len(primes)


def main() -> None:
    print("=== Pillar 7 Independent Oracle: Ising Sign Barrier & AGL(1, F_p) Cross-Ratio Terwilliger Reduction ===")
    verify_ising_sign_barrier()
    print("[PASS] Z/3Z cubic Fourier ratio 3/2 > 1 & odd-cyclic cos^3 negativity verified for odd M = 3..99.")
    verify_agl1_direct_orbits()
    print("[PASS] Direct brute-force AGL(1, F_p) triple orbit enumeration matched formula for p = 5, 7, 11, 13, 17, 19, 23 (p=13 -> 2, p=23 -> 3).")
    n_p = verify_cross_ratio_primes_199()
    print(f"[PASS] Exact S_3 cross-ratio orbit partition verified across all {n_p} primes 5 <= p <= 199.")
    print("ALL PILLAR 7 ORACLE CHECKS PASSED!")


if __name__ == "__main__":
    main()
