module

public import Solution.Defs
import Solution.Part1
import Solution.Part2

@[expose] public section

namespace QTEQEC

open scoped BigOperators ComplexOrder Matrix

/-- **Theorem 1.1 (Contracted Tensor-Network Min-Cut Bound & Exact Harlow Quantum Ryu-Takayanagi)** -/
theorem tn_mincut_and_harlow_qrt :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)),
        Function.Injective N.bdry →
        tensorNormSq (tnContract N) ≠ 0 →
        IsDensityMatrix (reducedDensityMatrix (tnContract N) L) ∧
        vnEntropy (reducedDensityMatrix (tnContract N) L)
          (reducedDensityMatrix_isHermitian (tnContract N) L) =
          cutEntropy (tnContract N) L * Real.log 2 ∧
        vnEntropy (reducedDensityMatrix (tnContract N) L)
          (reducedDensityMatrix_isHermitian (tnContract N) L) ≤
          rtMinCutArea N L * Real.log 2) ∧
    (∀ {H_bulk H_A H_Ac H_χ : Type}
        [Fintype H_bulk] [DecidableEq H_bulk]
        [Fintype H_A] [DecidableEq H_A]
        [Fintype H_Ac] [DecidableEq H_Ac]
        [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
        (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
        (ρ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ),
        IsIsometry (harlowIsometry code) ∧
        IsDensityMatrix (harlowEncode code ρ) ∧
        ∃ hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)),
          partialTraceB (harlowEncode code ρ) =
            code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose ∧
          vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 =
            vnEntropy ρ hρ.1 + Real.log (Fintype.card H_χ : ℝ)) :=
  qteqec_thm_1_1

/-- **Theorem 1.2 (Harlow Exact Subregion Reconstruction, Erasure Recovery & Non-Commuting JLMS)** -/
theorem harlow_recon_recovery_and_noncomm_jlms :
    ∀ {H_bulk H_A H_Ac H_χ : Type}
      [Fintype H_bulk] [DecidableEq H_bulk]
      [Fintype H_A] [DecidableEq H_A]
      [Fintype H_Ac] [DecidableEq H_Ac]
      [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
      (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ),
      (∀ (O : Matrix H_bulk H_bulk ℂ),
        let O_A : Matrix H_A H_A ℂ :=
          code.U_A * kronMat O (1 : Matrix H_χ H_χ ℂ) * code.U_A.conjTranspose
        kronMat O_A (1 : Matrix H_Ac H_Ac ℂ) * harlowIsometry code =
          harlowIsometry code * O) ∧
      (∀ (ρ : Matrix H_bulk H_bulk ℂ),
        partialTraceB (code.U_A.conjTranspose *
          partialTraceB (harlowEncode code ρ) * code.U_A) = ρ) ∧
      (∀ (ρ σ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
        (∀ j, 0 < hσ.1.eigenvalues j) →
        ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
          (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
          qRelEntropy (partialTraceB (harlowEncode code ρ))
            (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
            qRelEntropy ρ σ hρ.1 hσ.1) :=
  qteqec_thm_1_2

/-- **Theorem 1.3 (Non-Commuting Modular Hamiltonian Splitting, Klein Rigidity & Explicit Witness)** -/
theorem noncomm_mod_splitting_klein_and_witness :
    (∀ {H_bulk H_A H_Ac H_χ : Type}
        [Fintype H_bulk] [DecidableEq H_bulk]
        [Fintype H_A] [DecidableEq H_A]
        [Fintype H_Ac] [DecidableEq H_Ac]
        [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
        (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
        (ρ σ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
        (∀ j, 0 < hσ.1.eigenvalues j) →
        ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
          (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
          modEnergy (partialTraceB (harlowEncode code ρ))
            (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
            Real.log (Fintype.card H_χ : ℝ) + modEnergy ρ σ hρ.1 hσ.1 ∧
          (modEnergy (partialTraceB (harlowEncode code ρ))
              (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 -
            modEnergy (partialTraceB (harlowEncode code σ))
              (partialTraceB (harlowEncode code σ)) hσA.1 hσA.1) -
            (vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 -
              vnEntropy (partialTraceB (harlowEncode code σ)) hσA.1) =
            qRelEntropy ρ σ hρ.1 hσ.1 ∧
          0 ≤ qRelEntropy (partialTraceB (harlowEncode code ρ))
            (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 ∧
          (qRelEntropy (partialTraceB (harlowEncode code ρ))
            (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 = 0 ↔ ρ = σ)) ∧
    (∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
        (∀ j, 0 < hσ.1.eigenvalues j) ∧
        ρ * σ ≠ σ * ρ ∧
        0 < qRelEntropy ρ σ hρ.1 hσ.1 ∧
        ∀ {H_A H_Ac H_χ : Type}
          [Fintype H_A] [DecidableEq H_A]
          [Fintype H_Ac] [DecidableEq H_Ac]
          [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
          (code : HarlowHolographicCode (Fin 2) H_A H_Ac H_χ),
          ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
            (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
            qRelEntropy (partialTraceB (harlowEncode code ρ))
              (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
              qRelEntropy ρ σ hρ.1 hσ.1 ∧
            0 < qRelEntropy (partialTraceB (harlowEncode code ρ))
              (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1) :=
  qteqec_thm_1_3

/-- **Theorem 1.4 (Concrete `AME(4,3)` Tensor Network & `[[3,1,2]]_3` Qutrit Holographic Code)** -/
theorem ame43_and_qutrit_harlow_code :
    (∃ N : TensorNetwork (Fin 4) (Fin 3) (fun _ => 3),
      Function.Injective N.bdry ∧
      tensorNormSq (tnContract N) ≠ 0 ∧
      rtMinCutArea N ({1, 2} : Finset (Fin 4)) = Real.log 9 / Real.log 2 ∧
      vnEntropy (reducedDensityMatrix (tnContract N) ({1, 2} : Finset (Fin 4)))
        (reducedDensityMatrix_isHermitian (tnContract N) ({1, 2} : Finset (Fin 4))) =
        rtMinCutArea N ({1, 2} : Finset (Fin 4)) * Real.log 2) ∧
    (∃ code : HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3),
      (∀ (a₁ a₂ a₃ b : Fin 3),
        harlowIsometry code ((a₁, a₂), a₃) b =
          if a₁ = b + a₃ ∧ a₂ = b + 2 * a₃ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) ∧
      (∀ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensityMatrix ρ),
        ∃ hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)),
          vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 =
            vnEntropy ρ hρ.1 + Real.log 3 ∧
          partialTraceB (code.U_A.conjTranspose *
            partialTraceB (harlowEncode code ρ) * code.U_A) = ρ)) :=
  qteqec_thm_1_4

/-- **Theorem 2.1 (Perturbed Non-Commuting JLMS Gap Theorem & Certified Quantitative Benchmarks)** -/
theorem perturbed_noncomm_jlms_gap_and_benchmarks :
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        IsIsometry (pauliStinespring p) ∧
          (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ →
            partialTraceB (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) =
              depolChannel p ρ ∧
            IsDensityMatrix (depolChannel p ρ))) ∧
    (∀ {H_A H_Ac H_χ : Type}
        [Fintype H_A] [DecidableEq H_A]
        [Fintype H_Ac] [DecidableEq H_Ac]
        [Fintype H_χ] [DecidableEq H_χ]
        [Nonempty H_χ]
        (code : HarlowHolographicCode (Fin 2) H_A H_Ac H_χ)
        (r q p : ℝ),
        0 < r → r ≤ 1 → 0 < q → q < 1 → 0 ≤ p → p ≤ 1 →
          (q ≠ 1 / 2 → cohState r * diagRefState q ≠ diagRefState q * cohState r) ∧
          ∃ (hρ : IsDensityMatrix (cohState r))
            (hσ : IsDensityMatrix (diagRefState q))
            (hρA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannel p (cohState r)))))
            (hσA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannel p (diagRefState q))))),
            let q_p : ℝ := (1 - p) * q + p / 2
            qRelEntropy
                (partialTraceB (harlowEncode code (depolChannel p (cohState r))))
                (partialTraceB (harlowEncode code (depolChannel p (diagRefState q))))
                hρA.1 hσA.1 =
              -(1 / 2 : ℝ) * Real.log (4 * q_p * (1 - q_p)) +
                (Real.log 2 - binaryEntropy ((1 + (1 - p) * r) / 2)) ∧
            modEnergy (cohState r) (diagRefState q) hρ.1 hσ.1 -
              (modEnergy
                (partialTraceB (harlowEncode code (depolChannel p (cohState r))))
                (partialTraceB (harlowEncode code (depolChannel p (diagRefState q))))
                hρA.1 hσA.1 - Real.log (Fintype.card H_χ : ℝ)) =
              (1 / 2 : ℝ) * Real.log ((q_p * (1 - q_p)) / (q * (1 - q))) ∧
            qRelEntropy (cohState r) (diagRefState q) hρ.1 hσ.1 -
              qRelEntropy
                (partialTraceB (harlowEncode code (depolChannel p (cohState r))))
                (partialTraceB (harlowEncode code (depolChannel p (diagRefState q))))
                hρA.1 hσA.1 =
              (1 / 2 : ℝ) * Real.log ((q_p * (1 - q_p)) / (q * (1 - q))) +
                (binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2))) ∧
    (∀ (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
        0 < binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2)) ∧
    (5 * ((1 / 2 : ℝ) * Real.log (((((1 - 1 / 4 : ℝ) * (3 / 4) + (1 / 4) / 2) *
          (1 - ((1 - 1 / 4 : ℝ) * (3 / 4) + (1 / 4) / 2))) / ((3 / 4 : ℝ) * (1 - 3 / 4))))) <
        binaryEntropy ((1 + (1 - 1 / 4 : ℝ) * 1) / 2) - binaryEntropy ((1 + (1 : ℝ)) / 2) ∧
     5 * ((1 / 2 : ℝ) * Real.log (((((1 - 1 / 2 : ℝ) * (3 / 4) + (1 / 2) / 2) *
          (1 - ((1 - 1 / 2 : ℝ) * (3 / 4) + (1 / 2) / 2))) / ((3 / 4 : ℝ) * (1 - 3 / 4))))) <
        binaryEntropy ((1 + (1 - 1 / 2 : ℝ) * 1) / 2) - binaryEntropy ((1 + (1 : ℝ)) / 2) ∧
     4 * ((1 / 2 : ℝ) * Real.log (((((1 - 3 / 4 : ℝ) * (3 / 4) + (3 / 4) / 2) *
          (1 - ((1 - 3 / 4 : ℝ) * (3 / 4) + (3 / 4) / 2))) / ((3 / 4 : ℝ) * (1 - 3 / 4))))) <
        binaryEntropy ((1 + (1 - 3 / 4 : ℝ) * 1) / 2) - binaryEntropy ((1 + (1 : ℝ)) / 2) ∧
     binaryEntropy ((1 + (1 - (1 : ℝ)) * 1) / 2) - binaryEntropy ((1 + (1 : ℝ)) / 2) = Real.log 2 ∧
     4 * ((1 / 2 : ℝ) * Real.log (4 / 3 : ℝ)) < Real.log 2) :=
  qteqec_thm_2_1

end QTEQEC
