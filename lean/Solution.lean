/-
  Palomar Benchmark Verified Solution: Pillar 7 (IsingTerwilliger)
-/
import IsingTerwilliger

namespace IsingTerwilligerSolution

theorem challenge_z3_sign_barrier (μ0 μ1 μ2 c : Int)
    (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2) (hc : 0 < c)
    (hdc : IsingTerwilliger.ZOmega.z3FourierDC μ0 μ1 μ2 = 2 * c)
    (hm1 : IsingTerwilliger.ZOmega.z3FourierMode1DoubleRe μ0 μ1 μ2 = 6 * c) :
    False :=
  IsingTerwilliger.ZOmega.z3_sign_barrier_refutes_pos_measure μ0 μ1 μ2 c h0 h1 h2 hc hdc hm1

theorem challenge_crossRatio_agl1_invariant (p a b x y z : Nat)
    (hp : IsingTerwilliger.IsPrimeP p)
    (ha : a < p) (ha0 : a ≠ 0) (hb : b < p)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsingTerwilliger.crossRatio p ((a * x + b) % p) ((a * y + b) % p) ((a * z + b) % p) =
      IsingTerwilliger.crossRatio p x y z ∧
    IsingTerwilliger.crossRatio p x y z < p ∧
    IsingTerwilliger.crossRatio p x y z ≠ 0 ∧
    IsingTerwilliger.crossRatio p x y z ≠ 1 :=
  IsingTerwilliger.crossRatio_agl1_invariant p a b x y z hp ha ha0 hb hx hy hz hxy hxz hyz

theorem challenge_is3AP_iff_crossRatio (p x y z : Nat)
    (hp : IsingTerwilliger.IsPrimeP p) (hp5 : 5 ≤ p)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((x + z) % p = (2 * y) % p ↔ IsingTerwilliger.crossRatio p x y z = 2) ∧
    ((x + y) % p = (2 * z) % p ↔ IsingTerwilliger.crossRatio p x y z = IsingTerwilliger.invP p 2) ∧
    ((y + z) % p = (2 * x) % p ↔ IsingTerwilliger.crossRatio p x y z = p - 1) ∧
    (2 ≠ IsingTerwilliger.invP p 2 ∧ 2 ≠ p - 1 ∧ IsingTerwilliger.invP p 2 ≠ p - 1) :=
  IsingTerwilliger.is3AP_iff_crossRatio p x y z hp hp5 hx hy hz hxy hxz hyz

theorem challenge_terwilliger_dimension_collapse_mod6 (p fullOrbits equiOrbits : Nat)
    (hp : IsingTerwilliger.IsPrimeP p) (hp5 : 5 ≤ p)
    (hequi : equiOrbits = 0 ∨ equiOrbits = 1)
    (hpart : p - 5 = 6 * fullOrbits + 2 * equiOrbits) :
    (p % 6 = 5 ∧ equiOrbits = 0 ∧ fullOrbits + equiOrbits = (p - 5) / 6) ∨
    (p % 6 = 1 ∧ equiOrbits = 1 ∧ fullOrbits + equiOrbits = (p - 1) / 6) :=
  IsingTerwilliger.terwilliger_dimension_collapse_mod6 p fullOrbits equiOrbits hp hp5 hequi hpart

end IsingTerwilligerSolution
