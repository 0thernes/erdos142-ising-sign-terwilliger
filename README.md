# Frustrated-Ising Sign Barrier & AGL(1, F_p) Terwilliger Collapse

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-ising-sign-terwilliger](https://github.com/0thernes/erdos142-ising-sign-terwilliger)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #12, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true IsingTerwilliger/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh IsingTerwilliger
```

Verbatim `#print axioms` output (`IsingTerwilliger/VerifyAxioms.lean`):
```text
'IsingTerwilliger.f2Char_sq' does not depend on any axioms
'IsingTerwilliger.f2Char_add' does not depend on any axioms
'IsingTerwilliger.f2_switching_prod_nonneg' depends on axioms: [propext]
'IsingTerwilliger.ZOmega.omega_cyclotomic' does not depend on any axioms
'IsingTerwilliger.ZOmega.omega_cube' does not depend on any axioms
'IsingTerwilliger.ZOmega.twoCos3_cube_fourier' does not depend on any axioms
'IsingTerwilliger.ZOmega.z3_nonneg_bochner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.ZOmega.z3_sign_barrier_refutes_pos_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.ZOmega.z3_nonneg_modulus_sq_le' depends on axioms: [propext, Quot.sound]
'IsingTerwilliger.odd_cyclic_cos_negative_quadrant' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.odd_modulus_two_inv' depends on axioms: [propext, Quot.sound]
'IsingTerwilliger.agl1_sharp_two_transitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.crossRatio_agl1_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.anharmonic_s3_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.is3AP_iff_crossRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.equianharmonic_stabilizer_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.equianharmonic_at_most_one_orbit' depends on axioms: [propext, Quot.sound]
'IsingTerwilliger.terwilliger_dimension_collapse_mod6' depends on axioms: [propext, Classical.choice, Quot.sound]
'IsingTerwilliger.terwilliger_exact_orbits_primes_5_to_43' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `IsingTerwilliger.lean` and `IsingTerwilliger/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_ising_sign_terwilliger.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
