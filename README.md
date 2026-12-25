# Quantum Tensor Error Correction (`QTEQEC`): Contracted Holographic Tensor Networks, Exact Harlow QEC, Non-Commuting JLMS, and the Perturbed Non-Commuting JLMS Gap Theorem

**Author:** Edwin Jongsma  
**Stack:** 100% standalone Lean 4 (`v4.35.0-rc2`) + Mathlib (`0 sorry` in `Solution.lean`, zero external Lean imports beyond Mathlib, standard axioms `[propext, Quot.sound, Classical.choice]` only).

## Overview

This repository provides a self-contained Lean 4 + Mathlib formalization of **5 public theorems** under `namespace QTEQEC` unifying finite-dimensional contracted holographic tensor networks, exact Harlow quantum error correction (QEC), non-commuting Jafferis–Lewkowycz–Maldacena–Suh (JLMS) relative entropy, modular Hamiltonian splitting, and a quantitative **Perturbed Non-Commuting JLMS Gap Theorem** under an explicit 4-Kraus Pauli Stinespring depolarizing isometry.

Built directly on Mathlib's Hermitian matrix spectrum (`Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.eigenvectorBasis`) and finite graph min-cuts (`TensorNetwork`, `homologousCuts`, `rtMinCutArea`, carried forward verbatim from Stage I `quantum-tensor-entropy-palomar`), every bridge between Stage I tensor-network geometry and non-commuting matrix quantum information theory is proved inside Lean's kernel with zero custom axioms.

## Formalized Theorems (`namespace QTEQEC`)

All 5 public theorems in [Challenge.lean](Challenge.lean) are proved in [Solution.lean](Solution.lean) (via `Solution/Defs.lean`, `Solution/Part1.lean`, and `Solution/Part2.lean`) and listed in [comparator.json](comparator.json).

### Part I — Contracted Tensor-Network Min-Cut, Exact Harlow QEC & Non-Commuting JLMS

| Manuscript Ref | Lean 4 Identifier (`QTEQEC.*`) | Exact Hypotheses & Verified Conclusions |
|---|---|---|
| **Theorem 3.1** | `QTEQEC.tn_mincut_and_harlow_qrt` | **(1)** For any finite `TensorNetwork V E d` with `Function.Injective N.bdry`, `tensorNormSq (tnContract N) ≠ 0`, and any `L : Finset (Fin 4)`: `IsDensityMatrix (reducedDensityMatrix (tnContract N) L)`, `vnEntropy = cutEntropy * Real.log 2`, and `vnEntropy ≤ rtMinCutArea N L * Real.log 2`. **(2)** For any finite-dimensional `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`) and any bulk density matrix `ρ` (`IsDensityMatrix ρ`): `IsIsometry (harlowIsometry code)`, `IsDensityMatrix (harlowEncode code ρ)`, `IsDensityMatrix (partialTraceB (harlowEncode code ρ))`, exact boundary reduction `ρ_A = code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose`, and exact Quantum Ryu–Takayanagi `vnEntropy ρ_A _ = vnEntropy ρ _ + Real.log (Fintype.card H_χ : ℝ)`. |
| **Theorem 3.2** | `QTEQEC.harlow_recon_recovery_and_noncomm_jlms` | For any finite-dimensional `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`): **(1)** exact subregion operator reconstruction (`∀ O, ∃ O_A, kronMat O_A 1 * harlowIsometry code = harlowIsometry code * O`); **(2)** exact erasure recovery (`∀ ρ, partialTraceB (code.U_A.conjTranspose * partialTraceB (harlowEncode code ρ) * code.U_A) = ρ`); and **(3)** exact non-commuting JLMS (`qRelEntropy ρ_A σ_A _ _ = qRelEntropy ρ σ _ _`) for all bulk density matrices `ρ, σ` with `∀ j, 0 < hσ.1.eigenvalues j`. |
| **Theorem 3.3** | `QTEQEC.noncomm_mod_splitting_klein_and_witness` | **(1)** For any `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`) and bulk density matrices `ρ, σ` with `∀ j, 0 < hσ.1.eigenvalues j`: non-commuting modular Hamiltonian splitting `modEnergy ρ_A σ_A _ _ = Real.log (Fintype.card H_χ : ℝ) + modEnergy ρ σ _ _`, exact modular-entropy decomposition `qRelEntropy ρ_A σ_A = (modEnergy ρ_A σ_A - modEnergy σ_A σ_A) - (vnEntropy ρ_A - vnEntropy σ_A)`, Klein nonnegativity `0 ≤ qRelEntropy ρ_A σ_A`, and Klein rigidity `qRelEntropy ρ_A σ_A = 0 ↔ ρ = σ`. **(2)** Explicit non-commuting $2 \times 2$ bulk witness `ρ * σ ≠ σ * ρ` with `∀ j, 0 < hσ.1.eigenvalues j` and `0 < qRelEntropy ρ σ _ _`, preserved identically by every `HarlowHolographicCode (Fin 2) H_A H_Ac H_χ` (`[Nonempty H_χ]`). |
| **Theorem 3.4** | `QTEQEC.ame43_and_qutrit_harlow_code` | **(1)** Concrete non-zero-tensor Stage I `AME(4,3)` `TensorNetwork (Fin 4) (Fin 3) (fun _ => 3)` with injective `bdry`, `tensorNormSq (tnContract N) ≠ 0`, `rtMinCutArea N {1, 2} = Real.log 9 / Real.log 2`, and exact saturation `vnEntropy = rtMinCutArea N {1, 2} * Real.log 2`. **(2)** Concrete `[[3,1,2]]_3` qutrit `HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3)` with explicit ternary isometry entries `(1 / Real.sqrt 3)` on `a₁ = b + a₃ ∧ a₂ = b + 2 * a₃`, realizing exact Quantum RT (`+ Real.log 3`) and exact single-qutrit erasure recovery for every bulk qutrit density matrix `ρ`. |

### Part II — Perturbed Non-Commuting JLMS Gap Theorem & Certified Quantitative Table

| Manuscript Ref | Lean 4 Identifier (`QTEQEC.*`) | Exact Hypotheses & Verified Conclusions |
|---|---|---|
| **Theorem 4.1** | `QTEQEC.perturbed_noncomm_jlms_gap_and_benchmarks` | **(1)** For every `p ∈ [0, 1]`, `pauliStinespring p` satisfies `IsIsometry (pauliStinespring p)` and for every $2 \times 2$ density matrix `ρ`, `partialTraceB (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) = depolChannel p ρ` and `IsDensityMatrix (depolChannel p ρ)`. **(2)** For every `HarlowHolographicCode (Fin 2) H_A H_Ac H_χ` (`[Nonempty H_χ]`), `r ∈ (0, 1]`, `q ∈ (0, 1)`, and `p ∈ [0, 1]`, letting `ρ = cohState r`, `σ = diagRefState q`, `q_p = (1 - p) * q + p / 2`, `ρ_A(p) = partialTraceB (harlowEncode code (depolChannel p ρ))`, and `σ_A(p) = partialTraceB (harlowEncode code (depolChannel p σ))`: non-commutativity `q ≠ 1/2 → ρ * σ ≠ σ * ρ`, density-matrix certificates, exact closed-form `qRelEntropy ρ_A(p) σ_A(p) = -(1/2) * Real.log (4 * q_p * (1 - q_p)) + (Real.log 2 - binaryEntropy ((1 + (1 - p) * r) / 2))`, exact modular-energy defect `Δ_mod(p) = (1/2) * Real.log ((q_p * (1 - q_p)) / (q * (1 - q)))` (100% blind to coherence `r`, equal to the commuting defect), and exact decomposition `Δ_JLMS(p) = Δ_mod(p) + (binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2))`. **(3)** Strict non-commuting separation `0 < Δ_nc(p)` (hence `Δ_mod(p) < Δ_JLMS(p)`) for all `r ∈ (0, 1]`, `p ∈ (0, 1]`. **(4)** Certified rational benchmarks at `r = 1, q = 3/4` proving `5 * Δ_mod < Δ_nc` at `p = 1/4, 1/2` (>83% pure non-commuting coherence leakage) and `4 * Δ_mod < Δ_nc` at `p = 3/4, 1` (`Δ_nc(1) = Real.log 2`, `4 * (1/2) * Real.log (4/3) < Real.log 2`). |

## Honest Scope & Literature Attribution

- **Formalized foundational physics baselines (Theorems 3.1–3.4):** Finite-dimensional tensor-network min-cut bounds, exact Harlow holographic QEC, Quantum Ryu–Takayanagi, subregion operator reconstruction, erasure recovery, non-commuting JLMS relative-entropy equality, modular Hamiltonian splitting, Klein's inequality, `AME(4,3)`, and the `[[3,1,2]]_3` qutrit holographic code are foundational results of Almheiri–Dong–Harlow (2015), Pastawski–Yoshida–Harlow–Preskill (2015), Jafferis–Lewkowycz–Maldacena–Suh (2016), Harlow (2017), and Klein (1931). This repository provides a self-contained, zero-sorry Lean 4 + Mathlib formalization unifying all of them on exact finite-dimensional complex matrices (`Matrix n n ℂ`).
- **Quantitative Perturbed Non-Commuting JLMS Gap & Companion Benchmarks (Theorem 4.1 + Paper Section 5):** Theorem 4.1 establishes exact closed-form non-commuting vs. modular-energy defect separation under an explicit Pauli Stinespring depolarizing isometry across all `HarlowHolographicCode (Fin 2)` codes, with certified rational inequalities (`5 * Δ_mod < Δ_nc` at `p = 1/4, 1/2`). Section 5 of `paper/main.tex` adds a companion numerical sweep across Willow-scale physical depolarizing error rates (`p ∈ [10⁻⁴, 10⁻¹]`, clearly separated from the Lean-checked theorems). Wider literature priority beyond the cited references is unknown and not claimed.
- **Outside scope:** Infinite-dimensional von Neumann algebras (Type $\mathrm{II}_1$ / Type $\mathrm{III}_1$), Tomita–Takesaki modular theory, continuum spacetime metrics, Einstein's field equations, and hardware QEC decoders are outside the scope of this finite-dimensional formalization.

## Verification

Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (`065356127b1dc0016f66b7283ce0ce2c4055aa55`).

- `Challenge.lean` compiles cleanly (only the 5 deliberate `sorry` placeholders in the theorem bodies; `0` sorry in definitions).
- `Solution/Defs.lean`, `Solution/Part1.lean`, `Solution/Part2.lean`, and `Solution.lean` compile with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`).
- All 5 public theorems in `comparator.json` depend strictly on Lean's three core axioms (`[propext, Quot.sound, Classical.choice]`).

## License

MIT License — Copyright (c) 2026 Edwin Jongsma. See [LICENSE](LICENSE).
