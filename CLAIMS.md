# Claims Ledger — `IsingTerwilliger`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #12, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Universal F_2^n random-current switching positivity for all n, all character lists, and all nonnegative weights | Lean 4.35.0 kernel (`f2Char_sq`, `f2Char_add`, `f2_switching_prod_nonneg`) | Kernel-proved (zero Classical.choice) |
| C2 | Exact Eisenstein ring Z[omega] identity (2cos(2pi v/3))^3 = 2 + 3(omega^v + omega^-v), refuting EVERY nonnegative measure on Z/3Z at every scale c > 0 | Lean 4.35.0 kernel (`ZOmega.twoCos3_cube_fourier`, `z3_nonneg_bochner_bound`, `z3_sign_barrier_refutes_pos_measure`) | Kernel-proved |
| C3 | Universal odd-cyclic negative quadrant M < 4*floor(M/2) < 3M for all odd M >= 3 | Lean 4.35.0 kernel (`odd_cyclic_cos_negative_quadrant`) | Kernel-proved |
| C4 | Sharp 2-transitivity of AGL(1, F_p), exact cross-ratio invariance, S_3 anharmonic action, and exact 3-AP characterization {2, 2^-1, p-1} for all primes p >= 5 | Lean 4.35.0 kernel (`agl1_sharp_two_transitive`, `crossRatio_agl1_invariant`, `anharmonic_s3_action`, `is3AP_iff_crossRatio`) | Kernel-proved |
| C5 | Equianharmonic stabilizer classification (r^2 - r + 1 = 0 mod p), uniqueness (<= 1 orbit), and zero-reciprocity mod-6 Terwilliger collapse ((p-5)/6 vs (p-1)/6) plus primes 5..43 | Lean 4.35.0 kernel (`equianharmonic_stabilizer_classification`, `terwilliger_dimension_collapse_mod6`, `terwilliger_exact_orbits_primes_5_to_43`) | Kernel-proved |
| C6 | Independent verification of odd M = 3..99, brute-force AGL(1, F_p) triple orbits (p = 5..23), and exact cross-ratio partition for all 44 primes 5 <= p <= 199 | Independent Python oracle (`scripts/verify_ising_terwilliger_oracle.py`) | Computationally cross-checked (100% PASS) |
