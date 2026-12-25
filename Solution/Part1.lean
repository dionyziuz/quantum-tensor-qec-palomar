module

public import Solution.Defs

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace QTEQEC

open scoped BigOperators ComplexOrder Matrix

private lemma h1_000_conj_isHermitian {m n : Type*} [Fintype m] [Fintype n] (U : Matrix m n ℂ)
    (A : Matrix n n ℂ) (hA : Matrix.conjTranspose A = A) :
    Matrix.conjTranspose (U * A * Matrix.conjTranspose U) = U * A * Matrix.conjTranspose U := by
  simp [Matrix.conjTranspose_mul, hA, Matrix.mul_assoc]

private lemma h1_001_log_two_ne_zero : Real.log 2 ≠ 0 := by
  have h : Real.log 2 > 0 := Real.log_pos (by norm_num)
  exact ne_of_gt h

private lemma h1_002_card_pos {χ : Type*} [Fintype χ] [Nonempty χ] : (0 : ℝ) < (Fintype.card χ : ℝ) := by
  exact_mod_cast Fintype.card_pos

private lemma h1_003_rdm_isHermitian {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) (L : Finset (Fin n)) :
    (reducedDensityMatrix T L).IsHermitian := reducedDensityMatrix_isHermitian T L

private lemma h1_004_card_ne_zero {χ : Type*} [Fintype χ] [Nonempty χ] :
    (Fintype.card χ : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt (h1_002_card_pos (χ := χ))

private noncomputable def h1_005_evalPolyMat {n : Type*} [Fintype n] [DecidableEq n]
    (p : Polynomial ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  p.sum (fun k c => (c : ℂ) • A ^ k)

private lemma h1_006_iso_mul_cancel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1) (X : Matrix n n ℂ) :
    Matrix.conjTranspose U * (U * X) = X := by
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma h1_007_sum_card_inv {χ : Type*} [Fintype χ] [Nonempty χ] :
    ∑ _c : χ, (Fintype.card χ : ℂ)⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp
  <;> simp [Fintype.card_ne_zero]

private lemma h1_008_iso_conj_isHermitian {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : Matrix.conjTranspose ρ = ρ) :
    Matrix.conjTranspose (U * ρ * Matrix.conjTranspose U) = U * ρ * Matrix.conjTranspose U :=
  h1_000_conj_isHermitian U ρ hρ

private lemma h1_009_iso_conj_trace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1) (ρ : Matrix n n ℂ) :
    Matrix.trace (U * ρ * Matrix.conjTranspose U) = Matrix.trace ρ := by
  calc Matrix.trace (U * ρ * Matrix.conjTranspose U)
      = Matrix.trace (Matrix.conjTranspose U * (U * ρ)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Matrix.conjTranspose U * U) * ρ) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (1 * ρ) := by rw [hU]
    _ = Matrix.trace ρ := by rw [Matrix.one_mul]

private lemma h1_010_star_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    star (∑ i : ι, f i) = ∑ i : ι, star (f i) := by
  rw [← starRingEnd_apply, map_sum]
  simp only [starRingEnd_apply]

private lemma h1_011_iso_pow_succ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A : Matrix n n ℂ) (k : ℕ) :
    (U * A * Matrix.conjTranspose U) ^ (k + 1) =
      U * A ^ (k + 1) * Matrix.conjTranspose U := by
  induction k with
  | zero =>
      rw [pow_one, pow_one]
  | succ k ih =>
      rw [pow_succ, ih]
      have h3 : (U * A ^ (k + 1) * Matrix.conjTranspose U) *
          (U * A * Matrix.conjTranspose U) =
          U * (A ^ (k + 1) * (Matrix.conjTranspose U * U)) *
            (A * Matrix.conjTranspose U) := by
        simp only [Matrix.mul_assoc]
      rw [h3, hU, Matrix.mul_one]
      rw [show A ^ (k + 1 + 1) = A ^ (k + 1) * A from pow_succ A (k + 1)]
      simp only [Matrix.mul_assoc]

private lemma h1_012_iso_conj_isDensityMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (U * ρ * Matrix.conjTranspose U) := by
  refine ⟨h1_008_iso_conj_isHermitian U ρ hρ.1, ?_, ?_⟩
  · intro v
    have h1 : (U * ρ * Matrix.conjTranspose U).mulVec v
        = U.mulVec (ρ.mulVec ((Matrix.conjTranspose U).mulVec v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h2 : star v ⬝ᵥ U.mulVec (ρ.mulVec ((Matrix.conjTranspose U).mulVec v))
        = star ((Matrix.conjTranspose U).mulVec v)
            ⬝ᵥ ρ.mulVec ((Matrix.conjTranspose U).mulVec v) := by
      let w := ρ.mulVec ((Matrix.conjTranspose U).mulVec v)
      change star v ⬝ᵥ U.mulVec w = star ((Matrix.conjTranspose U).mulVec v) ⬝ᵥ w
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply]
      trans (∑ i : m, ∑ j : n, star (v i) * (U i j * w j))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1_010_star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul, star_star, mul_assoc]
    rw [h1, h2]
    exact hρ.2.1 ((Matrix.conjTranspose U).mulVec v)
  · rw [Matrix.trace_mul_comm, h1_006_iso_mul_cancel U hU ρ]
    exact hρ.2.2

private lemma h1_013_inv_sqrt_mul {χ : Type*} [Fintype χ] [Nonempty χ] :
    star ((Real.sqrt (Fintype.card χ : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt (Fintype.card χ : ℝ) : ℂ)⁻¹) =
      (Fintype.card χ : ℂ)⁻¹ := by
  have h : (0 : ℝ) ≤ (Fintype.card χ : ℝ) := Nat.cast_nonneg _
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv_rev,
    ← Complex.ofReal_mul, Real.mul_self_sqrt h, Complex.ofReal_natCast]

private lemma h1_014_iso_conj_trace_evalPoly {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A : Matrix n n ℂ) (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) :
    Matrix.trace (h1_005_evalPolyMat p (U * A * Matrix.conjTranspose U)) =
      Matrix.trace (h1_005_evalPolyMat p A) := by
  have hcoeff0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hp0
  unfold h1_005_evalPolyMat
  try rw [Polynomial.aeval_def]
  try rw [Polynomial.aeval_def]
  try rw [Polynomial.eval₂_eq_sum]
  try rw [Polynomial.eval₂_eq_sum]
  try rw [Polynomial.sum_def]
  try rw [Polynomial.sum_def]
  rw [Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    exact (Polynomial.mem_support_iff.mp hk) hcoeff0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [h1_011_iso_pow_succ U hU A j]
  try rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  try rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [Matrix.trace_smul, Matrix.trace_smul, h1_009_iso_conj_trace U hU (A ^ (j + 1))]

private lemma h1_015_trace_evalPolyMat_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : Matrix.IsHermitian A) (p : Polynomial ℝ) :
    Matrix.trace (h1_005_evalPolyMat p A) =
      ((∑ i : n, p.eval (hA.eigenvalues i) : ℝ) : ℂ) := by
  have hpow : ∀ k : ℕ,
      Matrix.trace (A ^ k) =
        ((∑ i : n, (hA.eigenvalues i) ^ k : ℝ) : ℂ) := by
    intro k
    let U : Matrix n n ℂ := hA.eigenvectorUnitary
    let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      try rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hApow : ∀ m : ℕ, A ^ m = U * D ^ m * star U := by
      intro m
      induction m with
      | zero =>
          rw [pow_zero, pow_zero, Matrix.mul_one, hU1]
      | succ m ih =>
          rw [pow_succ, ih, hspec]
          calc
            (U * D ^ m * star U) * (U * D * star U)
                = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
            _ = U * D ^ m * 1 * D * star U := by rw [hU2]
            _ = U * (D ^ m * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = U * D ^ (m + 1) * star U := by rw [pow_succ]
    rw [hApow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    dsimp only [D]
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.pow_apply, Function.comp_apply, Complex.ofReal_pow]
    rfl
  unfold h1_005_evalPolyMat
  try rw [Polynomial.aeval_def]
  try rw [Polynomial.eval₂_eq_sum]
  try rw [Polynomial.sum_def]
  rw [Matrix.trace_sum]
  trans (∑ k ∈ p.support, ((p.coeff k : ℂ) * ((∑ i : n, (hA.eigenvalues i) ^ k : ℝ) : ℂ)))
  · refine Finset.sum_congr rfl fun k _ => ?_
    try rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [Matrix.trace_smul, hpow k]
    try rw [Complex.real_smul]
    try rw [smul_eq_mul]
  · simp only [Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul]

private lemma h1_016_poly_agree (S : Finset ℝ) (f : ℝ → ℝ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ S, p.eval x = f x := by
  refine ⟨∑ c ∈ S, Polynomial.C (f c / ∏ d ∈ S.erase c, (c - d)) *
      ∏ d ∈ S.erase c, (Polynomial.X - Polynomial.C d), ?_⟩
  intro a ha
  have hne : ∏ d ∈ S.erase a, (a - d) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    have hda : d ≠ a := (Finset.mem_erase.mp hd).1
    intro h
    exact hda (sub_eq_zero.mp h).symm
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
  rw [Finset.sum_eq_single_of_mem a ha]
  · exact div_mul_cancel₀ _ hne
  · intro b hb hba
    have hprod : ∏ x ∈ S.erase b, (a - x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩) (by simp)
    rw [hprod]
    exact mul_zero _

private lemma h1_017_vnEntropy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    vnEntropy A hA = vnEntropy B hB := by
  subst hAB; rfl

private lemma h1_018_vnEntropy_iso_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian)
    (hUρ : (U * ρ * Matrix.conjTranspose U).IsHermitian) :
    vnEntropy (U * ρ * Matrix.conjTranspose U) hUρ = vnEntropy ρ hρ := by
  have hf0 : (fun x : ℝ => -(x * Real.log x)) 0 = 0 := by simp
  let S : Finset ℝ :=
    insert 0 (Finset.image hρ.eigenvalues Finset.univ ∪
      Finset.image hUρ.eigenvalues Finset.univ)
  obtain ⟨p, hp⟩ := h1_016_poly_agree S (fun x : ℝ => -(x * Real.log x))
  have hp0 : p.eval 0 = 0 := by
    have h := hp 0 (Finset.mem_insert_self 0 _)
    simpa using h
  have htr : Matrix.trace (h1_005_evalPolyMat p (U * ρ * Matrix.conjTranspose U)) =
      Matrix.trace (h1_005_evalPolyMat p ρ) :=
    h1_014_iso_conj_trace_evalPoly U hU ρ p hp0
  have hlhs : Matrix.trace (h1_005_evalPolyMat p (U * ρ * Matrix.conjTranspose U)) =
      ((∑ i : m, p.eval (hUρ.eigenvalues i) : ℝ) : ℂ) :=
    h1_015_trace_evalPolyMat_eq_sum_eigenvalues (U * ρ * Matrix.conjTranspose U) hUρ p
  have hrhs : Matrix.trace (h1_005_evalPolyMat p ρ) =
      ((∑ j : n, p.eval (hρ.eigenvalues j) : ℝ) : ℂ) :=
    h1_015_trace_evalPolyMat_eq_sum_eigenvalues ρ hρ p
  have hsum : (∑ i : m, p.eval (hUρ.eigenvalues i)) =
      (∑ j : n, p.eval (hρ.eigenvalues j)) := by
    have h := htr
    rw [hlhs, hrhs] at h
    exact_mod_cast h
  have hsum' : (∑ i : m, (-(hUρ.eigenvalues i * Real.log (hUρ.eigenvalues i)))) =
      (∑ j : n, (-(hρ.eigenvalues j * Real.log (hρ.eigenvalues j)))) := by
    have hmemU : ∀ i : m, hUρ.eigenvalues i ∈ S := by
      intro i
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    have hmemρ : ∀ j : n, hρ.eigenvalues j ∈ S := by
      intro j
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
    calc (∑ i : m, (-(hUρ.eigenvalues i * Real.log (hUρ.eigenvalues i))))
        = ∑ i : m, p.eval (hUρ.eigenvalues i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact (hp _ (hmemU i)).symm
      _ = ∑ j : n, p.eval (hρ.eigenvalues j) := hsum
      _ = ∑ j : n, (-(hρ.eigenvalues j * Real.log (hρ.eigenvalues j))) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact hp _ (hmemρ j)
  simp only [vnEntropy]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, hsum']

private lemma h1_019_iso_conj_isHermitian
    {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : Matrix.conjTranspose ρ = ρ) :
    (U * ρ * Matrix.conjTranspose U).IsHermitian :=
  h1_008_iso_conj_isHermitian U ρ hρ

private lemma h1_020_kronMat_apply
    {m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ)
    (i : m₁ × m₂) (j : n₁ × n₂) :
    kronMat A B i j = A i.1 j.1 * B i.2 j.2 := rfl

private lemma h1_021_maxMixed_apply
    {χ : Type*} [Fintype χ] [DecidableEq χ] [Nonempty χ]
    (i j : χ) :
    maxMixed χ i j = if i = j then (Fintype.card χ : ℂ)⁻¹ else 0 := by
  simp only [maxMixed]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma h1_022_kronMat_maxMixed_eq_smul_one
    {n χ : Type*} [Fintype n] [Fintype χ] [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (ρ : Matrix n n ℂ) :
    kronMat ρ (maxMixed χ) =
      kronMat (((Fintype.card χ : ℂ)⁻¹) • ρ) (1 : Matrix χ χ ℂ) := by
  have h1 : ∀ i j : n × χ,
      kronMat ρ (maxMixed χ) i j =
        kronMat (((Fintype.card χ : ℂ)⁻¹) • ρ) (1 : Matrix χ χ ℂ) i j := by
    intro i j
    simp only [h1_020_kronMat_apply, h1_021_maxMixed_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h : i.2 = j.2 <;> simp [h] <;> ring
  exact Matrix.ext h1

private lemma h1_023_trace_kronMat_one
    {n χ : Type*} [Fintype n] [Fintype χ] [DecidableEq n] [DecidableEq χ]
    (B : Matrix n n ℂ) :
    Matrix.trace (kronMat B (1 : Matrix χ χ ℂ)) =
      (Fintype.card χ : ℂ) * Matrix.trace B := by
  have h : Matrix.trace (kronMat B (1 : Matrix χ χ ℂ))
      = ∑ i : n × χ, B i.1 i.1 := by
    simp only [Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [h1_020_kronMat_apply]
  rw [h, Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← Finset.mul_sum]
  simp [Matrix.trace]

private lemma h1_024_maxMixed_trace
    {χ : Type*} [Fintype χ] [DecidableEq χ] [Nonempty χ] :
    Matrix.trace (maxMixed χ) = 1 := by
  have h : Matrix.trace (maxMixed χ) = ∑ _i : χ, (Fintype.card χ : ℂ)⁻¹ := by
    simp only [Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.diag, h1_021_maxMixed_apply]
    simp
  rw [h]
  exact h1_007_sum_card_inv

private lemma h1_025_re_star_mul_self (z : ℂ) : (star z * z).re = z.re * z.re + z.im * z.im := by
    simp [Complex.ext_iff, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma h1_026_ptB_kronMat {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceB (kronMat A B) = (Matrix.trace B) • A := by
  ext i j
  simp only [partialTraceB, Matrix.of_apply, Matrix.smul_apply, h1_020_kronMat_apply,
    Matrix.trace, Matrix.diag]
  rw [← Finset.mul_sum]
  exact mul_comm _ _

private def h1_027_of : (m → n → α) ≃ (Matrix m n α) where
  toFun := id
  invFun := id

private lemma h1_028_alpha_eq {χ : Type*} [Fintype χ] [Nonempty χ] :
    ((1 / Real.sqrt (Fintype.card χ : ℝ) : ℝ) : ℂ) =
      (Real.sqrt (Fintype.card χ : ℝ) : ℂ)⁻¹ := by
  simp [one_div]

private lemma h1_029_kronMat_conjTranspose {m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (kronMat A B).conjTranspose = kronMat A.conjTranspose B.conjTranspose := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, h1_020_kronMat_apply]
  rw [star_mul', mul_comm]

private lemma h1_030_kronMat_one_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    kronMat (1 : Matrix m m ℂ) (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [h1_020_kronMat_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i₁ = i₂ <;> by_cases h₂ : j₁ = j₂
  · simp only [h₁, h₂, and_self, ite_true, mul_one]
  · simp only [h₁, h₂, and_false, ite_true, ite_false, mul_zero]
  · simp only [h₁, h₂, false_and, ite_true, ite_false, zero_mul]
  · simp only [h₁, h₂, and_self, ite_false, mul_zero]

private lemma h1_031_kronMat_mul {m₁ k₁ n₁ m₂ k₂ n₂ : Type*} [Fintype k₁] [Fintype k₂]
    (A₁ : Matrix m₁ k₁ ℂ) (B₁ : Matrix m₂ k₂ ℂ) (A₂ : Matrix k₁ n₁ ℂ) (B₂ : Matrix k₂ n₂ ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, h1_020_kronMat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm]

private lemma h1_032_harlowIsometry_factor {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) :
    harlowIsometry code = (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ •
      (kronMat code.U_A code.U_Ac * Matrix.of (fun (p : (H_bulk × H_χ) × H_χ) (b : H_bulk) =>
        if p.1.1 = b then (if p.1.2 = p.2 then (1 : ℂ) else 0) else 0)) := by
  ext ⟨a₁, a₂⟩ b
  simp only [harlowIsometry, Matrix.smul_apply, Matrix.mul_apply, h1_020_kronMat_apply,
    Matrix.of_apply, Fintype.sum_prod_type, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · rw [h1_028_alpha_eq]
    congr 1
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp only [ite_true, mul_one]
    · intro c₂ _ hc₂; simp only [ite_true, Ne.symm hc₂, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by
      simp only [hb', ite_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma h1_033_harlowBell_gram (H_bulk H_χ : Type*) [Fintype H_bulk] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_χ] :
    (Matrix.of (fun (p : (H_bulk × H_χ) × H_χ) (b : H_bulk) =>
      if p.1.1 = b then (if p.1.2 = p.2 then (1 : ℂ) else 0) else 0)).conjTranspose *
    Matrix.of (fun (p : (H_bulk × H_χ) × H_χ) (b : H_bulk) =>
      if p.1.1 = b then (if p.1.2 = p.2 then (1 : ℂ) else 0) else 0) =
    (Fintype.card H_χ : ℂ) • (1 : Matrix H_bulk H_bulk ℂ) := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type, smul_eq_mul]
  rw [Finset.sum_eq_single b₁]
  · by_cases h : b₁ = b₂
    · subst h
      simp only [ite_true, mul_one]
      have hinner : ∀ c₁ : H_χ,
          (∑ c₂ : H_χ, star (if c₁ = c₂ then (1 : ℂ) else 0) * (if c₁ = c₂ then 1 else 0)) = 1 := by
        intro c₁; rw [Finset.sum_eq_single c₁]
        · simp only [ite_true, star_one, mul_one]
        · intro c₂ _ hc₂; simp only [Ne.symm hc₂, ite_false, star_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ c₁) hm
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by
      simp only [hb', ite_false, star_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ b₁) hm

private lemma h1_034_harlow_isIsometry {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) : IsIsometry (harlowIsometry code) := by
  unfold IsIsometry
  rw [h1_032_harlowIsometry_factor, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h1_013_inv_sqrt_mul, Matrix.conjTranspose_mul, h1_029_kronMat_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (kronMat code.U_A.conjTranspose code.U_Ac.conjTranspose),
    h1_031_kronMat_mul, code.hUA, code.hUAc, h1_030_kronMat_one_one, Matrix.one_mul,
    h1_033_harlowBell_gram, smul_smul, inv_mul_cancel₀ h1_004_card_ne_zero, one_smul]

private def h1_035_bellRaw (H_bulk H_χ : Type*) [DecidableEq H_bulk] [DecidableEq H_χ] :
    Matrix ((H_bulk × H_χ) × H_χ) H_bulk ℂ :=
  Matrix.of (fun (p : (H_bulk × H_χ) × H_χ) (b : H_bulk) =>
    if p.1.1 = b then (if p.1.2 = p.2 then (1 : ℂ) else 0) else 0)

private lemma h1_036_bellRaw_push_op {H_bulk H_χ : Type*} [Fintype H_bulk] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_χ] (O : Matrix H_bulk H_bulk ℂ) :
    kronMat (kronMat O (1 : Matrix H_χ H_χ ℂ)) (1 : Matrix H_χ H_χ ℂ) * h1_035_bellRaw H_bulk H_χ =
    h1_035_bellRaw H_bulk H_χ * O := by
  ext ⟨⟨b₁, c₁⟩, c₂⟩ b
  simp only [Matrix.mul_apply, h1_020_kronMat_apply, h1_035_bellRaw, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single c₂]
      · rw [Finset.sum_eq_single b₁]
        · by_cases h : c₁ = c₂ <;> simp [h]
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro c₂' _ hc₂'; simp [Ne.symm hc₂']
      · intro h; exact absurd (Finset.mem_univ c₂) h
    · intro c₁' _ hc₁'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc₁']
    · intro h; exact absurd (Finset.mem_univ c₁) h
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb']
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma h1_037_harlow_op_recon {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) (O : Matrix H_bulk H_bulk ℂ) :
    kronMat (code.U_A * kronMat O (1 : Matrix H_χ H_χ ℂ) * code.U_A.conjTranspose)
      (1 : Matrix H_Ac H_Ac ℂ) * harlowIsometry code = harlowIsometry code * O := by
  have hfac : harlowIsometry code = (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ •
      (kronMat code.U_A code.U_Ac * h1_035_bellRaw H_bulk H_χ) := h1_032_harlowIsometry_factor code
  have hsplit : kronMat (code.U_A * kronMat O (1 : Matrix H_χ H_χ ℂ)) code.U_Ac =
      kronMat code.U_A code.U_Ac * kronMat (kronMat O (1 : Matrix H_χ H_χ ℂ)) (1 : Matrix H_χ H_χ ℂ) := by
    rw [h1_031_kronMat_mul, Matrix.mul_one]
  rw [hfac, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, h1_031_kronMat_mul, Matrix.mul_assoc (code.U_A * kronMat O 1),
    code.hUA, Matrix.mul_one, Matrix.one_mul, hsplit, Matrix.mul_assoc,
    h1_036_bellRaw_push_op, ← Matrix.mul_assoc]

private lemma h1_038_ptB_smul {m n : Type*} [Fintype n] (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceB (c • M) = c • partialTraceB M := by
  ext i j
  simp only [partialTraceB, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma h1_039_ptB_kron_conj {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (U_A : Matrix m₁ n₁ ℂ) (U_Ac : Matrix m₂ n₂ ℂ) (X : Matrix (n₁ × n₂) (n₁ × n₂) ℂ)
    (hAc : U_Ac.conjTranspose * U_Ac = 1) :
    partialTraceB (kronMat U_A U_Ac * X * kronMat U_A.conjTranspose U_Ac.conjTranspose) =
    U_A * partialTraceB X * U_A.conjTranspose := by
  ext a₁ a₂
  simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, h1_020_kronMat_apply,
    Finset.sum_mul, Finset.mul_sum]
  trans ∑ q : n₁ × n₂, ∑ p : n₁ × n₂,
      U_A a₁ p.1 * X p q * U_A.conjTranspose q.1 a₂ *
        (∑ b : m₂, U_Ac.conjTranspose q.2 b * U_Ac b p.2)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · have hstep : ∀ p q : n₁ × n₂,
        ∑ b : m₂, U_Ac.conjTranspose q.2 b * U_Ac b p.2 = if q.2 = p.2 then 1 else 0 := fun p q => by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hAc q.2) p.2
    simp_rw [hstep, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one, mul_assoc]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma h1_040_ptB_bellRaw_conj {H_bulk H_χ : Type*} [Fintype H_bulk] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_χ] (ρ : Matrix H_bulk H_bulk ℂ) :
    partialTraceB (h1_035_bellRaw H_bulk H_χ * ρ * (h1_035_bellRaw H_bulk H_χ).conjTranspose) =
    kronMat ρ (1 : Matrix H_χ H_χ ℂ) := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    h1_035_bellRaw, h1_020_kronMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single b₁]
      · by_cases h : c₁ = c₂ <;> simp [h, eq_comm]
      · intro x₁ _ hx₁; simp [Ne.symm hx₁]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · intro x₂ _ hx₂; simp [Ne.symm hx₂]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun x₂ _ => by
      have h0 : (∑ x₁ : H_bulk, (if b₁ = x₁ then if c₁ = c then (1 : ℂ) else 0 else 0) * ρ x₁ x₂) = 0 :=
        Finset.sum_eq_zero fun x₁ _ => by simp [Ne.symm hc]
      rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c₁) h

private lemma h1_041_harlow_encode_ptB {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) (ρ : Matrix H_bulk H_bulk ℂ) :
    partialTraceB (harlowEncode code ρ) =
    code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose := by
  have hfac : harlowIsometry code = (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ •
      (kronMat code.U_A code.U_Ac * h1_035_bellRaw H_bulk H_χ) := h1_032_harlowIsometry_factor code
  have hsmul : ((Fintype.card H_χ : ℂ)⁻¹) • kronMat ρ (1 : Matrix H_χ H_χ ℂ) =
      kronMat ρ (maxMixed H_χ) := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [Matrix.smul_apply, smul_eq_mul, h1_020_kronMat_apply, Matrix.one_apply, h1_021_maxMixed_apply]
    split_ifs <;> ring
  change partialTraceB (harlowIsometry code * ρ * (harlowIsometry code).conjTranspose) = _
  rw [hfac, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm _ (star _), h1_013_inv_sqrt_mul, h1_038_ptB_smul,
    Matrix.conjTranspose_mul, h1_029_kronMat_conjTranspose]
  have hassoc :
      kronMat code.U_A code.U_Ac * h1_035_bellRaw H_bulk H_χ * ρ *
        ((h1_035_bellRaw H_bulk H_χ).conjTranspose * kronMat code.U_A.conjTranspose code.U_Ac.conjTranspose) =
      kronMat code.U_A code.U_Ac *
        (h1_035_bellRaw H_bulk H_χ * ρ * (h1_035_bellRaw H_bulk H_χ).conjTranspose) *
        kronMat code.U_A.conjTranspose code.U_Ac.conjTranspose := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, h1_039_ptB_kron_conj _ _ _ code.hUAc, h1_040_ptB_bellRaw_conj,
    ← Matrix.smul_mul, ← Matrix.mul_smul, hsmul]

private lemma h1_042_c1_t14_recon_recovery {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) :
    (∀ O : Matrix H_bulk H_bulk ℂ,
      kronMat (code.U_A * kronMat O (1 : Matrix H_χ H_χ ℂ) * code.U_A.conjTranspose)
        (1 : Matrix H_Ac H_Ac ℂ) * harlowIsometry code = harlowIsometry code * O) ∧
    (∀ ρ : Matrix H_bulk H_bulk ℂ,
      partialTraceB (code.U_A.conjTranspose * partialTraceB (harlowEncode code ρ) * code.U_A) = ρ) := by
  refine ⟨fun O => h1_037_harlow_op_recon code O, fun ρ => ?_⟩
  have hassoc :
      code.U_A.conjTranspose * (code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose) * code.U_A =
      (code.U_A.conjTranspose * code.U_A) * kronMat ρ (maxMixed H_χ) * (code.U_A.conjTranspose * code.U_A) := by
    simp only [Matrix.mul_assoc]
  rw [h1_041_harlow_encode_ptB, hassoc, code.hUA, Matrix.one_mul, Matrix.mul_one,
    h1_026_ptB_kronMat, h1_024_maxMixed_trace, one_smul]

private lemma h1_043_iso_conj_trace_pow_mul_pow {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A B : Matrix n n ℂ) (j k : ℕ) :
    Matrix.trace ((U * A * Matrix.conjTranspose U) ^ (j + 1) *
      (U * B * Matrix.conjTranspose U) ^ (k + 1)) =
    Matrix.trace (A ^ (j + 1) * B ^ (k + 1)) := by
  rw [h1_011_iso_pow_succ U hU A j, h1_011_iso_pow_succ U hU B k]
  have hassoc :
      U * A ^ (j + 1) * Matrix.conjTranspose U * (U * B ^ (k + 1) * Matrix.conjTranspose U) =
      U * (A ^ (j + 1) * (Matrix.conjTranspose U * U) * B ^ (k + 1)) * Matrix.conjTranspose U := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hU, Matrix.mul_one, h1_009_iso_conj_trace U hU]

private lemma h1_044_kronMat_one_pow_mul_pow {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ]
    (A B : Matrix n n ℂ) (j k : ℕ) :
    Matrix.trace (kronMat A (1 : Matrix χ χ ℂ) ^ j * kronMat B (1 : Matrix χ χ ℂ) ^ k) =
    (Fintype.card χ : ℂ) * Matrix.trace (A ^ j * B ^ k) := by
  have hpow : ∀ (M : Matrix n n ℂ) (r : ℕ),
      kronMat M (1 : Matrix χ χ ℂ) ^ r = kronMat (M ^ r) (1 : Matrix χ χ ℂ) := by
    intro M r
    induction r with
    | zero =>
      rw [pow_zero, pow_zero]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [h1_020_kronMat_apply, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    | succ r ih =>
      rw [pow_succ, pow_succ, ih, h1_031_kronMat_mul, Matrix.mul_one]
  rw [hpow A j, hpow B k, h1_031_kronMat_mul, Matrix.mul_one, h1_023_trace_kronMat_one]

private lemma h1_045_harlow_encode_isDensityMatrix {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) (ρ : Matrix H_bulk H_bulk ℂ)
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (harlowEncode code ρ) :=
  h1_012_iso_conj_isDensityMatrix (harlowIsometry code) (h1_034_harlow_isIsometry code) ρ hρ

private lemma h1_046_kronMat_one_pow {n χ : Type*} [Fintype n] [Fintype χ] [DecidableEq n] [DecidableEq χ]
    (A : Matrix n n ℂ) (k : ℕ) :
    (kronMat A (1 : Matrix χ χ ℂ)) ^ k = kronMat (A ^ k) (1 : Matrix χ χ ℂ) := by
  induction k with
  | zero => simp only [pow_zero, h1_030_kronMat_one_one]
  | succ k ih => rw [pow_succ, ih, h1_031_kronMat_mul, Matrix.mul_one, pow_succ]

private lemma h1_047_kronMat_smul_left {m₁ n₁ m₂ n₂ : Type*} (c : ℂ) (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [h1_020_kronMat_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private lemma h1_048_kronMat_add_left {m₁ n₁ m₂ n₂ : Type*} (A₁ A₂ : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [h1_020_kronMat_apply, Matrix.add_apply, add_mul]

private lemma h1_049_kronMat_zero_left {m₁ n₁ m₂ n₂ : Type*} (B : Matrix m₂ n₂ ℂ) :
    kronMat (0 : Matrix m₁ n₁ ℂ) B = 0 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [h1_020_kronMat_apply, Matrix.zero_apply, zero_mul]

private lemma h1_050_kronMat_sum_left {ι m₁ n₁ m₂ n₂ : Type*} (s : Finset ι)
    (f : ι → Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    kronMat (∑ i ∈ s, f i) B = ∑ i ∈ s, kronMat (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, h1_049_kronMat_zero_left]
  | insert a s ha ih => simp only [Finset.sum_insert ha, h1_048_kronMat_add_left, ih]

private lemma h1_051_evalPolyMat_kronMat_one {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] (p : Polynomial ℝ) (A : Matrix n n ℂ) :
    h1_005_evalPolyMat p (kronMat A (1 : Matrix χ χ ℂ)) =
    kronMat (h1_005_evalPolyMat p A) (1 : Matrix χ χ ℂ) := by
  unfold h1_005_evalPolyMat
  rw [Polynomial.sum_def, Polynomial.sum_def, h1_050_kronMat_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1_047_kronMat_smul_left, h1_046_kronMat_one_pow]

private lemma h1_052_trace_pow_eq_sum_eig {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A ^ k) = ((∑ i : n, (hA.eigenvalues i) ^ k : ℝ) : ℂ) := by
  have h := h1_015_trace_evalPolyMat_eq_sum_eigenvalues A hA (Polynomial.X ^ k)
  have hev : h1_005_evalPolyMat (Polynomial.X ^ k) A = A ^ k := by
    unfold h1_005_evalPolyMat
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.sum_monomial_index]
    · simp only [Complex.ofReal_one, one_smul]
    · simp only [Complex.ofReal_zero, zero_smul]
  rw [hev] at h
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

private lemma h1_053_trace_evalPolyMat_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix n n ℂ) (hA : A.IsHermitian) (p : Polynomial ℝ) :
    Matrix.trace (h1_005_evalPolyMat p ((c : ℂ) • A)) =
    ((∑ i : n, p.eval (c * hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold h1_005_evalPolyMat
  rw [Polynomial.sum_def, Matrix.trace_sum]
  have hterm : ∀ k ∈ p.support,
      Matrix.trace (((p.coeff k : ℝ) : ℂ) • ((c : ℂ) • A) ^ k) =
      ∑ i : n, ((p.coeff k * (c * hA.eigenvalues i) ^ k : ℝ) : ℂ) := by
    intro k _
    rw [smul_pow, smul_smul, Matrix.trace_smul, smul_eq_mul, h1_052_trace_pow_eq_sum_eig A hA k,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum]

private lemma h1_054_kronMat_maxMixed_isHermitian {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (kronMat ρ (maxMixed χ)).IsHermitian := by
  rw [Matrix.IsHermitian, h1_029_kronMat_conjTranspose, hρ.eq]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, h1_021_maxMixed_apply]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, map_inv₀, Complex.star_def, Complex.conj_natCast]
  · simp only [h, Ne.symm h, ↓reduceIte, star_zero]

private lemma h1_055_vnEntropy_kronMat_maxMixed {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (hkm : (kronMat ρ (maxMixed χ)).IsHermitian) :
    vnEntropy (kronMat ρ (maxMixed χ)) hkm =
    vnEntropy ρ hρ.1 + Real.log (Fintype.card χ : ℝ) := by
  let d : ℝ := (Fintype.card χ : ℝ)
  have hd_pos : (0 : ℝ) < d := h1_002_card_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  let f : ℝ → ℝ := fun x => x * Real.log x
  let S : Finset ℝ :=
    Finset.image hkm.eigenvalues Finset.univ ∪
    Finset.image (fun i => d⁻¹ * hρ.1.eigenvalues i) Finset.univ
  obtain ⟨p, hp⟩ := h1_016_poly_agree S f
  have hL : Matrix.trace (h1_005_evalPolyMat p (kronMat ρ (maxMixed χ))) =
      ((∑ j : n × χ, f (hkm.eigenvalues j) : ℝ) : ℂ) := by
    rw [h1_015_trace_evalPolyMat_eq_sum_eigenvalues _ hkm p]
    congr 1
    refine Finset.sum_congr rfl fun j _ => hp _ ?_
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hR : Matrix.trace (h1_005_evalPolyMat p (kronMat ρ (maxMixed χ))) =
      ((d * ∑ i : n, f (d⁻¹ * hρ.1.eigenvalues i) : ℝ) : ℂ) := by
    rw [h1_022_kronMat_maxMixed_eq_smul_one, h1_051_evalPolyMat_kronMat_one, h1_023_trace_kronMat_one]
    have hinv : ((Fintype.card χ : ℂ)⁻¹) = ((d⁻¹ : ℝ) : ℂ) := by
      simp only [d, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hinv, h1_053_trace_evalPolyMat_smul d⁻¹ ρ hρ.1 p]
    have hsum : ∑ i : n, p.eval (d⁻¹ * hρ.1.eigenvalues i) =
        ∑ i : n, f (d⁻¹ * hρ.1.eigenvalues i) := by
      refine Finset.sum_congr rfl fun i _ => hp _ ?_
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hsum, Complex.ofReal_mul]
    rfl
  have heq : ∑ j : n × χ, f (hkm.eigenvalues j) =
      d * ∑ i : n, f (d⁻¹ * hρ.1.eigenvalues i) :=
    Complex.ofReal_injective (hL.symm.trans hR)
  have htr : ∑ i : n, hρ.1.eigenvalues i = 1 := by
    have h1 := h1_052_trace_pow_eq_sum_eig ρ hρ.1 1
    simp only [pow_one, hρ.2.2] at h1
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using h1.symm)
  have hsimp : d * ∑ i : n, f (d⁻¹ * hρ.1.eigenvalues i) =
      (∑ i : n, f (hρ.1.eigenvalues i)) - Real.log d := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : n, d * f (d⁻¹ * hρ.1.eigenvalues i) =
        f (hρ.1.eigenvalues i) - hρ.1.eigenvalues i * Real.log d := by
      intro i
      simp only [f]
      by_cases hi : hρ.1.eigenvalues i = 0
      · simp [hi]
      · rw [Real.log_mul (inv_ne_zero hd_ne) hi, Real.log_inv]
        field_simp [hd_ne]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htr, one_mul]
  unfold vnEntropy
  change - ∑ j : n × χ, f (hkm.eigenvalues j) = - (∑ i : n, f (hρ.1.eigenvalues i)) + Real.log d
  rw [heq, hsimp]
  ring

private lemma h1_056_c1_t13_harlow_qrt {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
    (ρ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ)
    (hρA : (partialTraceB (harlowEncode code ρ)).IsHermitian) :
    IsIsometry (harlowIsometry code) ∧
    IsDensityMatrix (harlowEncode code ρ) ∧
    partialTraceB (harlowEncode code ρ) =
      code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose ∧
    vnEntropy (partialTraceB (harlowEncode code ρ)) hρA =
      vnEntropy ρ hρ.1 + Real.log (Fintype.card H_χ : ℝ) := by
  refine ⟨h1_034_harlow_isIsometry code, h1_045_harlow_encode_isDensityMatrix code ρ hρ,
    h1_041_harlow_encode_ptB code ρ, ?_⟩
  have hkm : (kronMat ρ (maxMixed H_χ)).IsHermitian :=
    h1_054_kronMat_maxMixed_isHermitian ρ hρ.1
  have hUkm : (code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose).IsHermitian :=
    h1_019_iso_conj_isHermitian code.U_A (kronMat ρ (maxMixed H_χ)) hkm.eq
  rw [h1_017_vnEntropy_congr (h1_041_harlow_encode_ptB code ρ) hρA hUkm,
    h1_018_vnEntropy_iso_conj code.U_A code.hUA _ hkm hUkm,
    h1_055_vnEntropy_kronMat_maxMixed ρ hρ hkm]

private lemma h1_057_eigenvectorUnitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma h1_058_eigenvectorUnitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    Matrix.conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma h1_059_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      Matrix.conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma h1_060_spectral_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i) ^ k : ℂ)) *
      Matrix.conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  cases k with
  | zero =>
    simp only [pow_zero]
    have hdiag : Matrix.diagonal (fun (_ : n) => (1 : ℂ)) = 1 := Matrix.diagonal_one
    rw [hdiag, Matrix.mul_one, h1_057_eigenvectorUnitary_mul_conj A hA]
  | succ m =>
    have hU := h1_058_eigenvectorUnitary_conj_mul A hA
    conv_lhs => rw [h1_059_spectral_decomp A hA]
    rw [h1_011_iso_pow_succ _ hU _ m, Matrix.diagonal_pow]
    have hpow : ((fun i => (hA.eigenvalues i : ℂ)) ^ (m + 1)) =
        fun i => ((hA.eigenvalues i : ℂ) ^ (m + 1)) := by
      funext i
      exact Pi.pow_apply _ _ i
    rw [hpow]

private lemma h1_061_star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]

private lemma h1_062_overlap_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (j i : n) :
    (Matrix.conjTranspose (hB.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)) j i =
      ∑ k : n, star ((hB.eigenvectorBasis j).ofLp k) * (hA.eigenvectorBasis i).ofLp k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma h1_063_iso_conj_trace_mul_pow {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A B : Matrix n n ℂ) (k : ℕ) :
    Matrix.trace ((U * A * Matrix.conjTranspose U) * (U * B * Matrix.conjTranspose U) ^ k) =
      Matrix.trace (A * B ^ k) := by
  cases k with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact h1_009_iso_conj_trace U hU A
  | succ k' =>
    have h := h1_043_iso_conj_trace_pow_mul_pow U hU A B 0 k'
    simpa [pow_one] using h

private lemma h1_064_iso_conj_trace_mul_evalPoly {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A B : Matrix n n ℂ) (q : Polynomial ℝ) :
    Matrix.trace ((U * A * Matrix.conjTranspose U) *
      h1_005_evalPolyMat q (U * B * Matrix.conjTranspose U)) =
      Matrix.trace (A * h1_005_evalPolyMat q B) := by
  unfold h1_005_evalPolyMat Polynomial.sum
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    h1_063_iso_conj_trace_mul_pow U hU A B k]

private lemma h1_065_kronMat_maxMixed_trace_mul_evalPoly {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (A B : Matrix n n ℂ) (q : Polynomial ℝ) :
    Matrix.trace (kronMat A (maxMixed χ) * h1_005_evalPolyMat q (kronMat B (maxMixed χ))) =
      Matrix.trace (A * h1_005_evalPolyMat q (((Fintype.card χ : ℝ)⁻¹ : ℂ) • B)) := by
  rw [h1_022_kronMat_maxMixed_eq_smul_one A, h1_022_kronMat_maxMixed_eq_smul_one B]
  unfold h1_005_evalPolyMat Polynomial.sum
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  have h1 := h1_044_kronMat_one_pow_mul_pow (χ := χ)
    (((Fintype.card χ : ℂ)⁻¹) • A) (((Fintype.card χ : ℂ)⁻¹) • B) 1 k
  rw [pow_one, pow_one] at h1
  rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (h1_004_card_ne_zero (χ := χ)), one_mul]
  simp

private lemma h1_066_overlap_col_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (i : n) :
    ∑ j : n, ‖∑ k : n, star ((hB.eigenvectorBasis j).ofLp k) * (hA.eigenvectorBasis i).ofLp k‖ ^ 2 = 1 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.conjTranspose V * U
  have hM : Matrix.conjTranspose M * M = 1 := by
    change Matrix.conjTranspose (Matrix.conjTranspose V * U) * (Matrix.conjTranspose V * U) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, h1_057_eigenvectorUnitary_mul_conj B hB, Matrix.one_mul,
      h1_058_eigenvectorUnitary_conj_mul A hA]
  have hii : (Matrix.conjTranspose M * M) i i = 1 := by
    rw [hM, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hii
  have hc : ((∑ j : n, ‖M j i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, h1_061_star_mul_self_eq_norm_sq]
  have hreal : ∑ j : n, ‖M j i‖ ^ 2 = 1 := by
    exact Complex.ofReal_injective (by simpa using hc)
  rw [← hreal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hMji : M j i =
      ∑ k : n, star ((hB.eigenvectorBasis j).ofLp k) * (hA.eigenvectorBasis i).ofLp k :=
    h1_062_overlap_apply A B hA hB j i
  rw [hMji]

private lemma h1_067_overlap_row_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (j : n) :
    ∑ i : n, ‖∑ k : n, star ((hB.eigenvectorBasis j).ofLp k) * (hA.eigenvectorBasis i).ofLp k‖ ^ 2 = 1 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.conjTranspose V * U
  have hM : M * Matrix.conjTranspose M = 1 := by
    change (Matrix.conjTranspose V * U) * Matrix.conjTranspose (Matrix.conjTranspose V * U) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, h1_057_eigenvectorUnitary_mul_conj A hA, Matrix.one_mul,
      h1_058_eigenvectorUnitary_conj_mul B hB]
  have hjj : (M * Matrix.conjTranspose M) j j = 1 := by
    rw [hM, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hjj
  have hc : ((∑ i : n, ‖M j i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    rw [← hjj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, h1_061_star_mul_self_eq_norm_sq]
  have hreal : ∑ i : n, ‖M j i‖ ^ 2 = 1 := by
    exact Complex.ofReal_injective (by simpa using hc)
  rw [← hreal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hMji : M j i =
      ∑ k : n, star ((hB.eigenvectorBasis j).ofLp k) * (hA.eigenvectorBasis i).ofLp k :=
    h1_062_overlap_apply A B hA hB j i
  rw [hMji]

private lemma h1_068_trace_mul_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    Matrix.trace (A * B ^ k) =
      ((∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          (hB.eigenvalues j) ^ k : ℝ) : ℂ) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.conjTranspose V * U
  let DA : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let DB : Matrix n n ℂ := Matrix.diagonal (fun j => ((hB.eigenvalues j) ^ k : ℂ))
  have h1 : A * B ^ k = U * (DA * Matrix.conjTranspose M * DB * Matrix.conjTranspose V) := by
    conv_lhs => rw [h1_059_spectral_decomp A hA, h1_060_spectral_pow B hB k]
    have hMt : Matrix.conjTranspose M = Matrix.conjTranspose U * V := by
      change Matrix.conjTranspose (Matrix.conjTranspose V * U) = Matrix.conjTranspose U * V
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hMt]
    simp only [Matrix.mul_assoc]
    rfl
  rw [h1, Matrix.trace_mul_comm]
  have h2 : DA * Matrix.conjTranspose M * DB * Matrix.conjTranspose V * U =
      (DA * Matrix.conjTranspose M) * (DB * M) := by
    change DA * Matrix.conjTranspose M * DB * Matrix.conjTranspose V * U =
      (DA * Matrix.conjTranspose M) * (DB * (Matrix.conjTranspose V * U))
    simp only [Matrix.mul_assoc]
  rw [h2]
  change (∑ i : n, ((DA * Matrix.conjTranspose M) * (DB * M)) i i) = _
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hL : (DA * Matrix.conjTranspose M) i j = (hA.eigenvalues i : ℂ) * star (M j i) := by
    simp [DA, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  have hR : (DB * M) j i = ((hB.eigenvalues j) ^ k : ℂ) * M j i := by
    simp [DB, Matrix.diagonal_mul]
  rw [hL, hR]
  have hMji : M j i =
      ∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l :=
    h1_062_overlap_apply A B hA hB j i
  rw [← hMji]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← h1_061_star_mul_self_eq_norm_sq (M j i),
    Complex.ofReal_pow]
  ring

private lemma h1_069_trace_mul_evalPoly {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (q : Polynomial ℝ) :
    Matrix.trace (A * h1_005_evalPolyMat q B) =
      ((∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval (hB.eigenvalues j) : ℝ) : ℂ) := by
  unfold h1_005_evalPolyMat Polynomial.sum
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hstep : ∀ k ∈ q.support,
      Matrix.trace (A * ((q.coeff k : ℂ) • B ^ k)) =
        ((∑ i : n, ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            (q.coeff k * (hB.eigenvalues j) ^ k) : ℝ) : ℂ) := by
    intro k _
    rw [Matrix.mul_smul, Matrix.trace_smul, h1_068_trace_mul_pow A B hA hB k, smul_eq_mul,
      ← Complex.ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl hstep, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]

private lemma h1_070_trace_mul_evalPoly_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (q : Polynomial ℝ) :
    Matrix.trace (A * h1_005_evalPolyMat q ((c : ℂ) • B)) =
      ((∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval (c * hB.eigenvalues j) : ℝ) : ℂ) := by
  unfold h1_005_evalPolyMat Polynomial.sum
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hstep : ∀ k ∈ q.support,
      Matrix.trace (A * ((q.coeff k : ℂ) • ((c : ℂ) • B) ^ k)) =
        ((∑ i : n, ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            (q.coeff k * (c * hB.eigenvalues j) ^ k) : ℝ) : ℂ) := by
    intro k _
    rw [smul_pow, smul_smul, Matrix.mul_smul, Matrix.trace_smul, h1_068_trace_mul_pow A B hA hB k,
      smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl hstep, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]

private lemma h1_071_trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    Matrix.trace A = ((∑ i : n, hA.eigenvalues i : ℝ) : ℂ) := by
  conv_lhs => rw [h1_059_spectral_decomp A hA]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1_058_eigenvectorUnitary_conj_mul A hA,
    Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.ofReal_sum]

private lemma h1_072_sum_overlap_iso_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Matrix.conjTranspose U * U = 1)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA' : (U * A * Matrix.conjTranspose U).IsHermitian)
    (hB' : (U * B * Matrix.conjTranspose U).IsHermitian)
    (f : ℝ → ℝ) :
    ∑ i : m, ∑ j : m,
      hA'.eigenvalues i *
        ‖∑ l : m, star ((hB'.eigenvectorBasis j).ofLp l) * (hA'.eigenvectorBasis i).ofLp l‖ ^ 2 *
        f (hB'.eigenvalues j) =
    ∑ i : n, ∑ j : n,
      hA.eigenvalues i *
        ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
        f (hB.eigenvalues j) := by
  let S : Finset ℝ :=
    (Finset.univ.image hB'.eigenvalues) ∪ (Finset.univ.image hB.eigenvalues)
  obtain ⟨q, hq⟩ := h1_016_poly_agree S f
  have htr := h1_064_iso_conj_trace_mul_evalPoly U hU A B q
  rw [h1_069_trace_mul_evalPoly _ _ hA' hB' q, h1_069_trace_mul_evalPoly A B hA hB q] at htr
  have hreal := Complex.ofReal_injective htr
  have hL :
      ∑ i : m, ∑ j : m,
        hA'.eigenvalues i *
          ‖∑ l : m, star ((hB'.eigenvectorBasis j).ofLp l) * (hA'.eigenvectorBasis i).ofLp l‖ ^ 2 *
          f (hB'.eigenvalues j) =
      ∑ i : m, ∑ j : m,
        hA'.eigenvalues i *
          ‖∑ l : m, star ((hB'.eigenvectorBasis j).ofLp l) * (hA'.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval (hB'.eigenvalues j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmem : hB'.eigenvalues j ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [hq _ hmem]
  have hR :
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          f (hB.eigenvalues j) =
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval (hB.eigenvalues j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmem : hB.eigenvalues j ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [hq _ hmem]
  rw [hL, hR, hreal]

private lemma h1_073_sum_overlap_kronMat_maxMixed {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAk : (kronMat A (maxMixed χ)).IsHermitian)
    (hBk : (kronMat B (maxMixed χ)).IsHermitian)
    (f : ℝ → ℝ) :
    ∑ i : n × χ, ∑ j : n × χ,
      hAk.eigenvalues i *
        ‖∑ l : n × χ, star ((hBk.eigenvectorBasis j).ofLp l) * (hAk.eigenvectorBasis i).ofLp l‖ ^ 2 *
        f (hBk.eigenvalues j) =
    ∑ i : n, ∑ j : n,
      hA.eigenvalues i *
        ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
        f ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) := by
  let S : Finset ℝ :=
    (Finset.univ.image hBk.eigenvalues) ∪
      (Finset.univ.image (fun j : n => (Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j))
  obtain ⟨q, hq⟩ := h1_016_poly_agree S f
  have htr := h1_065_kronMat_maxMixed_trace_mul_evalPoly (χ := χ) A B q
  rw [← Complex.ofReal_inv] at htr
  rw [h1_069_trace_mul_evalPoly _ _ hAk hBk q,
    h1_070_trace_mul_evalPoly_smul (Fintype.card χ : ℝ)⁻¹ A B hA hB q] at htr
  have hreal := Complex.ofReal_injective htr
  have hL :
      ∑ i : n × χ, ∑ j : n × χ,
        hAk.eigenvalues i *
          ‖∑ l : n × χ, star ((hBk.eigenvectorBasis j).ofLp l) * (hAk.eigenvectorBasis i).ofLp l‖ ^ 2 *
          f (hBk.eigenvalues j) =
      ∑ i : n × χ, ∑ j : n × χ,
        hAk.eigenvalues i *
          ‖∑ l : n × χ, star ((hBk.eigenvectorBasis j).ofLp l) * (hAk.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval (hBk.eigenvalues j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmem : hBk.eigenvalues j ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [hq _ hmem]
  have hR :
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          f ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) =
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          q.eval ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmem : (Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j ∈ S :=
      Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun j : n => (Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j)
          (Finset.mem_univ j))
    rw [hq _ hmem]
  rw [hL, hR, hreal]

private lemma h1_074_sum_overlap_log_smul_inv_card {n χ : Type*} [Fintype n] [Fintype χ]
    [DecidableEq n] [DecidableEq χ] [Nonempty χ]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_tr : ∑ i : n, hA.eigenvalues i = 1)
    (hB_pos : ∀ j : n, 0 < hB.eigenvalues j) :
    -(∑ i : n, ∑ j : n,
      hA.eigenvalues i *
        ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
        Real.log ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j)) =
      Real.log (Fintype.card χ : ℝ) +
      (-(∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hB.eigenvalues j))) := by
  have hcard : (Fintype.card χ : ℝ)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (h1_002_card_pos (χ := χ)))
  have hinner : ∀ i : n,
      ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) =
      -(hA.eigenvalues i * Real.log (Fintype.card χ : ℝ)) +
        ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hB.eigenvalues j) := by
    intro i
    have hsplit :
        ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) =
        (∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            (-Real.log (Fintype.card χ : ℝ))) +
        (∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hB.eigenvalues j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_mul hcard (ne_of_gt (hB_pos j)), Real.log_inv]
      ring
    rw [hsplit]
    congr 1
    have hfac :
        ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            (-Real.log (Fintype.card χ : ℝ)) =
        (hA.eigenvalues i * (-Real.log (Fintype.card χ : ℝ))) *
          ∑ j : n,
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac, h1_066_overlap_col_sum A B hA hB i]
    ring
  have houter :
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log ((Fintype.card χ : ℝ)⁻¹ * hB.eigenvalues j) =
      -Real.log (Fintype.card χ : ℝ) +
        ∑ i : n, ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hB.eigenvalues j) := by
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hA_tr, one_mul]
  rw [houter]
  ring

private lemma h1_075_eq_of_overlap_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ i j : n,
      ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 = 0 ∨
        hA.eigenvalues i = hB.eigenvalues j) :
    A = B := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let M : Matrix n n ℂ := Matrix.conjTranspose V * U
  let DA : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let DB : Matrix n n ℂ := Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))
  have hcomm : DB * M = M * DA := by
    ext j i
    simp only [DB, DA, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases h i j with h0 | heq
    · have hMji : M j i =
          ∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l :=
        h1_062_overlap_apply A B hA hB j i
      rw [← hMji] at h0
      have hM0 : M j i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [hM0, mul_zero, zero_mul]
    · rw [heq, mul_comm]
  have h1 : V * (DB * M) * Matrix.conjTranspose U = V * (M * DA) * Matrix.conjTranspose U := by
    rw [hcomm]
  have hL : V * (DB * M) * Matrix.conjTranspose U = B := by
    change V * (DB * (Matrix.conjTranspose V * U)) * Matrix.conjTranspose U = B
    have hassoc : V * (DB * (Matrix.conjTranspose V * U)) * Matrix.conjTranspose U =
        (V * DB * Matrix.conjTranspose V) * (U * Matrix.conjTranspose U) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, h1_057_eigenvectorUnitary_mul_conj A hA, Matrix.mul_one]
    exact (h1_059_spectral_decomp B hB).symm
  have hR : V * (M * DA) * Matrix.conjTranspose U = A := by
    change V * ((Matrix.conjTranspose V * U) * DA) * Matrix.conjTranspose U = A
    have hassoc : V * ((Matrix.conjTranspose V * U) * DA) * Matrix.conjTranspose U =
        (V * Matrix.conjTranspose V) * (U * DA * Matrix.conjTranspose U) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, h1_057_eigenvectorUnitary_mul_conj B hB, Matrix.one_mul]
    exact (h1_059_spectral_decomp A hA).symm
  rw [hL, hR] at h1
  exact h1.symm

private lemma h1_076_klein_term_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) - (a - b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul]
    linarith
  · have hdiv : 0 < b / a := div_pos hb ha_pos
    have hlog : Real.log (b / a) + 1 ≤ b / a := by
      have h1 := Real.add_one_le_exp (Real.log (b / a))
      rw [Real.exp_log hdiv] at h1
      exact h1
    have hmul : a * (Real.log (b / a) + 1) ≤ a * (b / a) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
    rw [mul_div_cancel₀ b (ne_of_gt ha_pos), Real.log_div (ne_of_gt hb) (ne_of_gt ha_pos)] at hmul
    have hexp : a * (Real.log a - Real.log b) - (a - b) =
        b - a * (Real.log b - Real.log a + 1) := by ring
    linarith

private lemma h1_077_klein_term_eq_zero_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a * (Real.log a - Real.log b) - (a - b) = 0 ↔ a = b := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_mul] at heq
      linarith
    · have hdiv : 0 < b / a := div_pos hb ha_pos
      by_contra hne
      have hlog_ne : Real.log (b / a) ≠ 0 := by
        intro h0
        have h1 : b / a = 1 := by
          rw [← Real.exp_log hdiv, h0, Real.exp_zero]
        have hba : b = a := (div_eq_one_iff_eq (ne_of_gt ha_pos)).mp h1
        exact hne hba.symm
      have hlt : Real.log (b / a) + 1 < b / a := by
        have h1 := Real.add_one_lt_exp hlog_ne
        rw [Real.exp_log hdiv] at h1
        exact h1
      have hmul : a * (Real.log (b / a) + 1) < a * (b / a) :=
        mul_lt_mul_of_pos_left hlt ha_pos
      rw [mul_div_cancel₀ b (ne_of_gt ha_pos), Real.log_div (ne_of_gt hb) (ne_of_gt ha_pos)] at hmul
      have hexp : a * (Real.log a - Real.log b) - (a - b) =
          b - a * (Real.log b - Real.log a + 1) := by ring
      linarith
  · rintro rfl
    ring

private lemma h1_078_sum_overlap_diff_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_tr : ∑ i : n, hA.eigenvalues i = 1)
    (hB_tr : ∑ j : n, hB.eigenvalues j = 1) :
    ∑ i : n, ∑ j : n,
      (hA.eigenvalues i - hB.eigenvalues j) *
        ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 = 0 := by
  have h1 :
      ∑ i : n, ∑ j : n,
        (hA.eigenvalues i - hB.eigenvalues j) *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 =
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2) -
      (∑ i : n, ∑ j : n,
        hB.eigenvalues j *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  have hA_sum :
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 = 1 := by
    have hinner : ∀ i : n,
        ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 =
        hA.eigenvalues i := by
      intro i
      rw [← Finset.mul_sum, h1_066_overlap_col_sum A B hA hB i, mul_one]
    rw [Finset.sum_congr rfl fun i _ => hinner i, hA_tr]
  have hB_sum :
      ∑ i : n, ∑ j : n,
        hB.eigenvalues j *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : n,
        ∑ i : n,
          hB.eigenvalues j *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 =
        hB.eigenvalues j := by
      intro j
      rw [← Finset.mul_sum, h1_067_overlap_row_sum A B hA hB j, mul_one]
    rw [Finset.sum_congr rfl fun j _ => hinner j, hB_tr]
  rw [hA_sum, hB_sum, sub_self]

private lemma h1_079_relEntropy_sum_eq_klein_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_tr : ∑ i : n, hA.eigenvalues i = 1)
    (hB_tr : ∑ j : n, hB.eigenvalues j = 1) :
    (∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hB.eigenvalues j)) =
    ∑ i : n, ∑ j : n,
      (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j)) -
        (hA.eigenvalues i - hB.eigenvalues j)) *
        ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 := by
  have hfirst :
      ∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i) =
      ∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hA.eigenvalues i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfac :
        ∑ j : n,
          hA.eigenvalues i *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hA.eigenvalues i) =
        (hA.eigenvalues i * Real.log (hA.eigenvalues i)) *
          ∑ j : n,
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac, h1_066_overlap_col_sum A B hA hB i, mul_one]
  have hzero := h1_078_sum_overlap_diff_eq_zero A B hA hB hA_tr hB_tr
  rw [hfirst]
  have hsub :
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hA.eigenvalues i)) -
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hB.eigenvalues j)) -
      (∑ i : n, ∑ j : n,
        (hA.eigenvalues i - hB.eigenvalues j) *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2) =
      ∑ i : n, ∑ j : n,
        (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j)) -
          (hA.eigenvalues i - hB.eigenvalues j)) *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hsub, hzero, sub_zero]

private lemma h1_080_relEntropy_sum_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_nonneg : ∀ i : n, 0 ≤ hA.eigenvalues i)
    (hB_pos : ∀ j : n, 0 < hB.eigenvalues j)
    (hA_tr : ∑ i : n, hA.eigenvalues i = 1)
    (hB_tr : ∑ j : n, hB.eigenvalues j = 1) :
    0 ≤ (∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hB.eigenvalues j)) := by
  rw [h1_079_relEntropy_sum_eq_klein_sum A B hA hB hA_tr hB_tr]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (h1_076_klein_term_nonneg _ _ (hA_nonneg i) (hB_pos j)) (sq_nonneg _)

private lemma h1_081_relEntropy_sum_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_nonneg : ∀ i : n, 0 ≤ hA.eigenvalues i)
    (hB_pos : ∀ j : n, 0 < hB.eigenvalues j)
    (hA_tr : ∑ i : n, hA.eigenvalues i = 1)
    (hB_tr : ∑ j : n, hB.eigenvalues j = 1) :
    (∑ i : n, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
      (∑ i : n, ∑ j : n,
        hA.eigenvalues i *
          ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hB.eigenvalues j)) = 0 ↔ A = B := by
  rw [h1_079_relEntropy_sum_eq_klein_sum A B hA hB hA_tr hB_tr]
  constructor
  · intro hsum
    have houter : ∀ i ∈ (Finset.univ : Finset n),
        ∑ j : n,
          (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j)) -
            (hA.eigenvalues i - hB.eigenvalues j)) *
            ‖∑ l : n, star ((hB.eigenvectorBasis j).ofLp l) * (hA.eigenvectorBasis i).ofLp l‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (h1_076_klein_term_nonneg _ _ (hA_nonneg i) (hB_pos j)) (sq_nonneg _)).mp hsum
    apply h1_075_eq_of_overlap_eigenvalues A B hA hB
    intro i j
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      mul_nonneg (h1_076_klein_term_nonneg _ _ (hA_nonneg i) (hB_pos j')) (sq_nonneg _)).mp
      (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hinner with hterm | hoverlap
    · exact Or.inr ((h1_077_klein_term_eq_zero_iff _ _ (hA_nonneg i) (hB_pos j)).mp hterm)
    · exact Or.inl hoverlap
  · rintro rfl
    obtain rfl : hA = hB := Subsingleton.elim hA hB
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hM := h1_062_overlap_apply A A hA hA j i
    rw [h1_058_eigenvectorUnitary_conj_mul A hA] at hM
    rw [← hM]
    by_cases hij : j = i
    · subst hij
      ring
    · rw [Matrix.one_apply_ne hij, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]

private lemma h1_082_densityMatrix_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) (i : n) :
    0 ≤ hρ.1.eigenvalues i := by
  have h1 := hρ.2.1 (hρ.1.eigenvectorBasis i).ofLp
  have hmul : ρ.mulVec (hρ.1.eigenvectorBasis i).ofLp =
      (hρ.1.eigenvalues i : ℂ) • (hρ.1.eigenvectorBasis i).ofLp :=
    hρ.1.mulVec_eigenvectorBasis i
  have hnorm : star (hρ.1.eigenvectorBasis i).ofLp ⬝ᵥ (hρ.1.eigenvectorBasis i).ofLp = 1 := by
    have horth := hρ.1.eigenvectorBasis.orthonormal.1 i
    have hinner : @inner ℂ (EuclideanSpace ℂ n) _ (hρ.1.eigenvectorBasis i) (hρ.1.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth]
      norm_num
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using hinner
  rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one, Complex.ofReal_re] at h1
  exact h1

private lemma h1_083_densityMatrix_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) :
    ∑ i : n, hρ.1.eigenvalues i = 1 := by
  have h : ((∑ i : n, hρ.1.eigenvalues i : ℝ) : ℂ) = 1 :=
    (h1_071_trace_eq_sum_eigenvalues ρ hρ.1).symm.trans hρ.2.2
  exact_mod_cast h

private lemma h1_084_qRelEntropy_eq_relEntropy_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ =
      (∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) -
        (∑ i : n, ∑ j : n,
          hρ.eigenvalues i *
            ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hσ.eigenvalues j)) := by
  unfold qRelEntropy
  have hsplit : ∀ i : n,
      ∑ j : n,
        hρ.eigenvalues i *
          ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 *
          (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)) =
      hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
        ∑ j : n,
          hρ.eigenvalues i *
            ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 *
            Real.log (hσ.eigenvalues j) := by
    intro i
    have h1 : ∀ j : n,
        hρ.eigenvalues i *
          ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 *
          (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)) =
        (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) *
          ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 -
        hρ.eigenvalues i *
          ‖∑ l : n, star ((hσ.eigenvectorBasis j).ofLp l) * (hρ.eigenvectorBasis i).ofLp l‖ ^ 2 *
          Real.log (hσ.eigenvalues j) := by
      intro j
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1_066_overlap_col_sum ρ σ hρ hσ i, mul_one]
  simp_rw [hsplit, Finset.sum_sub_distrib]

private lemma h1_085_qRelEntropy_eq_modEnergy_sub_vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ = modEnergy ρ σ hρ hσ - vnEntropy ρ hρ := by
  rw [h1_084_qRelEntropy_eq_relEntropy_sum]
  unfold modEnergy vnEntropy
  ring

private lemma h1_086_modEnergy_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A A' B B' : Matrix n n ℂ} (hAA' : A = A') (hBB' : B = B')
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA' : A'.IsHermitian) (hB' : B'.IsHermitian) :
    modEnergy A B hA hB = modEnergy A' B' hA' hB' := by
  subst hAA'
  subst hBB'
  rfl

private lemma h1_087_modEnergy_harlow_splitting
    {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ]
    [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
    (ρ σ : Matrix H_bulk H_bulk ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : ∀ j : H_bulk, 0 < hσ.1.eigenvalues j)
    (hρA : (partialTraceB (harlowEncode code ρ)).IsHermitian)
    (hσA : (partialTraceB (harlowEncode code σ)).IsHermitian) :
    modEnergy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA =
      Real.log (Fintype.card H_χ : ℝ) + modEnergy ρ σ hρ.1 hσ.1 := by
  have hρ_eq := h1_041_harlow_encode_ptB code ρ
  have hσ_eq := h1_041_harlow_encode_ptB code σ
  have hρk : (kronMat ρ (maxMixed H_χ)).IsHermitian := h1_054_kronMat_maxMixed_isHermitian ρ hρ.1
  have hσk : (kronMat σ (maxMixed H_χ)).IsHermitian := h1_054_kronMat_maxMixed_isHermitian σ hσ.1
  have hρU : (code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose).IsHermitian :=
    h1_019_iso_conj_isHermitian code.U_A (kronMat ρ (maxMixed H_χ)) hρk
  have hσU : (code.U_A * kronMat σ (maxMixed H_χ) * code.U_A.conjTranspose).IsHermitian :=
    h1_019_iso_conj_isHermitian code.U_A (kronMat σ (maxMixed H_χ)) hσk
  rw [h1_086_modEnergy_congr hρ_eq hσ_eq hρA hσA hρU hσU]
  unfold modEnergy
  rw [h1_072_sum_overlap_iso_conj code.U_A code.hUA (kronMat ρ (maxMixed H_χ)) (kronMat σ (maxMixed H_χ))
    hρk hσk hρU hσU Real.log]
  rw [h1_073_sum_overlap_kronMat_maxMixed ρ σ hρ.1 hσ.1 hρk hσk Real.log]
  exact h1_074_sum_overlap_log_smul_inv_card ρ σ hρ.1 hσ.1
    (h1_083_densityMatrix_sum_eigenvalues ρ hρ) hσ_pos

private lemma h1_088_qRelEntropy_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : ∀ j : n, 0 < hσ.1.eigenvalues j) :
    0 ≤ qRelEntropy ρ σ hρ.1 hσ.1 := by
  rw [h1_084_qRelEntropy_eq_relEntropy_sum]
  exact h1_080_relEntropy_sum_nonneg ρ σ hρ.1 hσ.1
    (h1_082_densityMatrix_eigenvalues_nonneg ρ hρ) hσ_pos
    (h1_083_densityMatrix_sum_eigenvalues ρ hρ) (h1_083_densityMatrix_sum_eigenvalues σ hσ)

private lemma h1_089_qRelEntropy_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : ∀ j : n, 0 < hσ.1.eigenvalues j) :
    qRelEntropy ρ σ hρ.1 hσ.1 = 0 ↔ ρ = σ := by
  rw [h1_084_qRelEntropy_eq_relEntropy_sum]
  exact h1_081_relEntropy_sum_eq_zero_iff ρ σ hρ.1 hσ.1
    (h1_082_densityMatrix_eigenvalues_nonneg ρ hρ) hσ_pos
    (h1_083_densityMatrix_sum_eigenvalues ρ hρ) (h1_083_densityMatrix_sum_eigenvalues σ hσ)

private lemma h1_090_c1_t14_noncomm_jlms
    {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ]
    [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
    (ρ σ : Matrix H_bulk H_bulk ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : ∀ j : H_bulk, 0 < hσ.1.eigenvalues j)
    (hρA : (partialTraceB (harlowEncode code ρ)).IsHermitian)
    (hσA : (partialTraceB (harlowEncode code σ)).IsHermitian) :
    qRelEntropy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA =
      qRelEntropy ρ σ hρ.1 hσ.1 := by
  rw [h1_085_qRelEntropy_eq_modEnergy_sub_vnEntropy, h1_085_qRelEntropy_eq_modEnergy_sub_vnEntropy]
  rw [h1_087_modEnergy_harlow_splitting code ρ σ hρ hσ hσ_pos hρA hσA]
  have hqrt := (h1_056_c1_t13_harlow_qrt code ρ hρ hρA).2.2.2
  rw [hqrt]
  ring

private lemma h1_091_c1_t15_mod_splitting_klein
    {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [Fintype H_A] [Fintype H_Ac] [Fintype H_χ]
    [DecidableEq H_bulk] [DecidableEq H_A] [DecidableEq H_Ac] [DecidableEq H_χ]
    [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
    (ρ σ : Matrix H_bulk H_bulk ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσ_pos : ∀ j : H_bulk, 0 < hσ.1.eigenvalues j)
    (hρA : (partialTraceB (harlowEncode code ρ)).IsHermitian)
    (hσA : (partialTraceB (harlowEncode code σ)).IsHermitian) :
    modEnergy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA =
        Real.log (Fintype.card H_χ : ℝ) + modEnergy ρ σ hρ.1 hσ.1 ∧
      qRelEntropy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA =
        modEnergy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA -
          vnEntropy (partialTraceB (harlowEncode code ρ)) hρA ∧
      0 ≤ qRelEntropy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA ∧
      (qRelEntropy (partialTraceB (harlowEncode code ρ)) (partialTraceB (harlowEncode code σ)) hρA hσA = 0 ↔
        ρ = σ) := by
  have hjlms := h1_090_c1_t14_noncomm_jlms code ρ σ hρ hσ hσ_pos hρA hσA
  refine ⟨h1_087_modEnergy_harlow_splitting code ρ σ hρ hσ hσ_pos hρA hσA,
    h1_085_qRelEntropy_eq_modEnergy_sub_vnEntropy _ _ hρA hσA, ?_, ?_⟩
  · rw [hjlms]
    exact h1_088_qRelEntropy_nonneg ρ σ hρ hσ hσ_pos
  · rw [hjlms]
    exact h1_089_qRelEntropy_eq_zero_iff ρ σ hρ hσ hσ_pos

private noncomputable def h1_092_witness_rho : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

private noncomputable def h1_093_witness_sigma : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 3 : ℂ), 0; 0, (2 / 3 : ℂ)]

private lemma h1_094_witness_noncomm :
    h1_092_witness_rho * h1_093_witness_sigma ≠ h1_093_witness_sigma * h1_092_witness_rho := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [h1_092_witness_rho, h1_093_witness_sigma, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

private lemma h1_095_permMat_isIsometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    IsIsometry (Matrix.of (fun b a => if b = e a then (1 : ℂ) else 0)) := by
  unfold IsIsometry
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e a₁)]
  · simp only [↓reduceIte, star_one, one_mul, e.injective.eq_iff]
  · intro b _ hb
    simp only [hb, ↓reduceIte, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (e a₁)) h

private lemma h1_096_witness_rho_isDensityMatrix : IsDensityMatrix h1_092_witness_rho := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h1_092_witness_rho]
  · intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      h1_092_witness_rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : (star (v 0) * ((1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 1) +
        star (v 1) * ((1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 1)) =
        (1 / 2 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) := by
      rw [star_add]; ring
    rw [h]
    have hre := h1_025_re_star_mul_self (v 0 + v 1)
    have hmul : ((1 / 2 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1))).re =
        (1 / 2 : ℝ) * (star (v 0 + v 1) * (v 0 + v 1)).re := by
      simp [Complex.mul_re]
    rw [hmul, hre]
    nlinarith
  · rw [Matrix.trace_fin_two]
    simp [h1_092_witness_rho]
    norm_num

private lemma h1_097_witness_sigma_isDensityMatrix : IsDensityMatrix h1_093_witness_sigma := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h1_093_witness_sigma]
  · intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      h1_093_witness_sigma, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, zero_add]
    have h0 := h1_025_re_star_mul_self (v 0)
    have h1 := h1_025_re_star_mul_self (v 1)
    have hmul : (star (v 0) * ((1 / 3 : ℂ) * v 0) + star (v 1) * ((2 / 3 : ℂ) * v 1)).re =
        (1 / 3 : ℝ) * (star (v 0) * v 0).re + (2 / 3 : ℝ) * (star (v 1) * v 1).re := by
      have ha : star (v 0) * ((1 / 3 : ℂ) * v 0) = (1 / 3 : ℂ) * (star (v 0) * v 0) := by ring
      have hb : star (v 1) * ((2 / 3 : ℂ) * v 1) = (2 / 3 : ℂ) * (star (v 1) * v 1) := by ring
      rw [ha, hb, Complex.add_re]
      simp [Complex.mul_re]
    rw [hmul, h0, h1]
    nlinarith
  · rw [Matrix.trace_fin_two]
    simp [h1_093_witness_sigma]
    norm_num

private lemma h1_098_witness_sigma_eig_pos (j : Fin 2) :
    0 < h1_097_witness_sigma_isDensityMatrix.1.eigenvalues j := by
  let hσ : h1_093_witness_sigma.IsHermitian := h1_097_witness_sigma_isDensityMatrix.1
  let v : Fin 2 → ℂ := ⇑(hσ.eigenvectorBasis j)
  have hmul : h1_093_witness_sigma.mulVec v = (hσ.eigenvalues j : ℂ) • v :=
    hσ.mulVec_eigenvectorBasis j
  have hinner : @inner ℂ _ _ (hσ.eigenvectorBasis j) (hσ.eigenvectorBasis j) = 1 := by
    simp
  have hnorm : star v ⬝ᵥ v = 1 := by
    rw [← hinner]
    simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [v]
    ring
  have hray : star v ⬝ᵥ h1_093_witness_sigma.mulVec v = (hσ.eigenvalues j : ℂ) := by
    rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hray_re : hσ.eigenvalues j = (star v ⬝ᵥ h1_093_witness_sigma.mulVec v).re := by
    rw [hray, Complex.ofReal_re]
  have hnorm_re : (star (v 0) * v 0).re + (star (v 1) * v 1).re = 1 := by
    have h := congrArg Complex.re hnorm
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re,
      Complex.one_re] at h
    exact h
  have hval : (star v ⬝ᵥ h1_093_witness_sigma.mulVec v).re =
      (1 / 3 : ℝ) * (star (v 0) * v 0).re + (2 / 3 : ℝ) * (star (v 1) * v 1).re := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      h1_093_witness_sigma, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, zero_add]
    have ha : star (v 0) * ((1 / 3 : ℂ) * v 0) = (1 / 3 : ℂ) * (star (v 0) * v 0) := by ring
    have hb : star (v 1) * ((2 / 3 : ℂ) * v 1) = (2 / 3 : ℂ) * (star (v 1) * v 1) := by ring
    rw [ha, hb, Complex.add_re]
    simp [Complex.mul_re]
  have h0 := h1_025_re_star_mul_self (v 0)
  have h1 := h1_025_re_star_mul_self (v 1)
  nlinarith

private lemma h1_099_witness_qRelEntropy_pos :
    0 < qRelEntropy h1_092_witness_rho h1_093_witness_sigma
      h1_096_witness_rho_isDensityMatrix.1 h1_097_witness_sigma_isDensityMatrix.1 := by
  have hnn := h1_088_qRelEntropy_nonneg h1_092_witness_rho h1_093_witness_sigma
    h1_096_witness_rho_isDensityMatrix h1_097_witness_sigma_isDensityMatrix
    h1_098_witness_sigma_eig_pos
  have hne : h1_092_witness_rho ≠ h1_093_witness_sigma := by
    intro h
    exact h1_094_witness_noncomm (by rw [h])
  have hnz : qRelEntropy h1_092_witness_rho h1_093_witness_sigma
      h1_096_witness_rho_isDensityMatrix.1 h1_097_witness_sigma_isDensityMatrix.1 ≠ 0 := by
    intro h0
    exact hne ((h1_089_qRelEntropy_eq_zero_iff h1_092_witness_rho h1_093_witness_sigma
      h1_096_witness_rho_isDensityMatrix h1_097_witness_sigma_isDensityMatrix
      h1_098_witness_sigma_eig_pos).mp h0)
  exact lt_of_le_of_ne hnn (Ne.symm hnz)

private lemma h1_100_c1_t15_noncomm_witness :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
      (∀ j, 0 < hσ.1.eigenvalues j) ∧
      ρ * σ ≠ σ * ρ ∧
      0 < qRelEntropy ρ σ hρ.1 hσ.1 :=
  ⟨h1_092_witness_rho, h1_093_witness_sigma,
    h1_096_witness_rho_isDensityMatrix, h1_097_witness_sigma_isDensityMatrix,
    h1_098_witness_sigma_eig_pos, h1_094_witness_noncomm, h1_099_witness_qRelEntropy_pos⟩

private lemma h1_101_vnEntropy_maxMixed {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (h : (maxMixed α).IsHermitian) :
    vnEntropy (maxMixed α) h = Real.log (Fintype.card α) := by
  have heig : ∀ j : α, h.eigenvalues j = ((Fintype.card α : ℝ)⁻¹) := by
    intro j
    let v : α → ℂ := ⇑(h.eigenvectorBasis j)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 := h.eigenvectorBasis.orthonormal.1 j
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ i : α, ‖(h.eigenvectorBasis j).ofLp i‖ ^ 2 = 1 := by
        nlinarith [Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(h.eigenvectorBasis j).ofLp i‖))]
      have hre : (star v ⬝ᵥ v).re = 1 := by
        rw [dotProduct, Complex.re_sum]
        have hterm : ∀ i : α, (star v i * v i).re = ‖(h.eigenvectorBasis j).ofLp i‖ ^ 2 := by
          intro i
          change (star ((h.eigenvectorBasis j).ofLp i) * (h.eigenvectorBasis j).ofLp i).re = _
          rw [h1_025_re_star_mul_self, Complex.sq_norm, Complex.normSq_apply]
        simp_rw [hterm]
        exact h2
      have him : (star v ⬝ᵥ v).im = 0 := by
        rw [dotProduct, Complex.im_sum]
        apply Finset.sum_eq_zero
        intro i _
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      exact Complex.ext (by simpa using hre) (by simpa using him)
    have hmul : (maxMixed α).mulVec v = ((Fintype.card α : ℂ)⁻¹) • v := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      simp_rw [h1_021_maxMixed_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hev : (maxMixed α).mulVec v = (h.eigenvalues j : ℂ) • v := h.mulVec_eigenvectorBasis j
    have hq1 : star v ⬝ᵥ (maxMixed α).mulVec v = (Fintype.card α : ℂ)⁻¹ := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hq2 : star v ⬝ᵥ (maxMixed α).mulVec v = (h.eigenvalues j : ℂ) := by
      rw [hev, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hceq : (h.eigenvalues j : ℂ) = (Fintype.card α : ℂ)⁻¹ := hq2.symm.trans hq1
    have hre := congr_arg Complex.re hceq
    simpa [Complex.ofReal_re] using hre
  unfold vnEntropy
  simp_rw [heig]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.log_inv]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (h1_002_card_pos (χ := α))
  field_simp [hpos]

private lemma h1_102_maxMixed_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    IsDensityMatrix (maxMixed α) := by
  refine ⟨?_, ?_, h1_024_maxMixed_trace⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, h1_021_maxMixed_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  · intro v
    have hmul : (maxMixed α).mulVec v = ((Fintype.card α : ℂ)⁻¹) • v := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      simp_rw [h1_021_maxMixed_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hinv : ((Fintype.card α : ℂ)⁻¹) = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_nonneg
    · exact inv_nonneg.mpr (le_of_lt (h1_002_card_pos (χ := α)))
    · rw [dotProduct, Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (star (v i) * v i).re
      rw [h1_025_re_star_mul_self]
      nlinarith

private noncomputable def h1_103_ame43_tn : TensorNetwork (Fin 4) (Fin 3) (fun _ => 3) where
  src := fun _ => 0
  dst := fun e => e.succ
  bondDim := fun _ => 3
  bondDim_pos := fun _ => by decide
  bdry := id
  vertex := fun v α x =>
    match v with
    | ⟨0, _⟩ => if α 1 = x 0 + α 0 ∧ α 2 = x 0 + 2 * α 0 then (1 / 3 : ℂ) else 0
    | ⟨1, _⟩ => if x 1 = α 0 then (1 : ℂ) else 0
    | ⟨2, _⟩ => if x 2 = α 1 then (1 : ℂ) else 0
    | ⟨3, _⟩ => if x 3 = α 2 then (1 : ℂ) else 0
  vertex_local := by
    intro v α α' x x' hα hx
    fin_cases v
    · have h0 := hα 0 (Or.inl rfl)
      have h1 := hα 1 (Or.inl rfl)
      have h2 := hα 2 (Or.inl rfl)
      have hx0 := hx 0 rfl
      simp [h0, h1, h2, hx0]
    · have h0 := hα 0 (Or.inr rfl)
      have hx1 := hx 1 rfl
      simp [h0, hx1]
    · have h1 := hα 1 (Or.inr rfl)
      have hx2 := hx 2 rfl
      simp [h1, hx2]
    · have h2 := hα 2 (Or.inr rfl)
      have hx3 := hx 3 rfl
      simp [h2, hx3]

private lemma h1_104_ame43_contract (x : (s : Fin 4) → Fin 3) :
    tnContract h1_103_ame43_tn x =
      if x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1 then (1 / 3 : ℂ) else 0 := by
  unfold tnContract
  let α₀ : (e : Fin 3) → Fin (h1_103_ame43_tn.bondDim e) := fun e => x e.succ
  rw [Finset.sum_eq_single α₀]
  · rw [Fin.prod_univ_four]
    simp [h1_103_ame43_tn, α₀]
  · intro α _ hα
    have hex : ∃ e : Fin 3, α e ≠ α₀ e := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    rcases hex with ⟨e, he⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e.succ)
    fin_cases e
    · dsimp [α₀] at he
      simp only [h1_103_ame43_tn]
      exact ite_eq_right (Ne.symm he)
    · dsimp [α₀] at he
      simp only [h1_103_ame43_tn]
      exact ite_eq_right (Ne.symm he)
    · dsimp [α₀] at he
      simp only [h1_103_ame43_tn]
      exact ite_eq_right (Ne.symm he)
  · intro h; exact absurd (Finset.mem_univ α₀) h

private lemma h1_105_ame43_nonzero : tnContract h1_103_ame43_tn ≠ 0 := by
  intro h
  have h0 := congr_fun h (fun _ => 0)
  rw [h1_104_ame43_contract] at h0
  simp at h0

private lemma h1_106_ame43_normSq : tensorNormSq (tnContract h1_103_ame43_tn) = 1 := by
  unfold tensorNormSq
  simp_rw [h1_104_ame43_contract]
  have hterm : ∀ x : (s : Fin 4) → Fin 3,
      ‖(if x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1 then (1 / 3 : ℂ) else 0)‖ ^ 2 =
        if x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1 then (1 / 9 : ℝ) else 0 := by
    intro x
    split_ifs <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : (s : Fin 4) → Fin 3 =>
      x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1)).card = 9 := by
    have hbij : (Finset.univ.filter (fun x : (s : Fin 4) → Fin 3 =>
        x 2 = x 0 + x 1 ∧ x 3 = x 0 + 2 * x 1)).card =
        (Finset.univ : Finset (Fin 3 × Fin 3)).card := by
      refine Finset.card_bij (fun x _ => (x 0, x 1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have h0 : x 0 = y 0 := congr_arg Prod.fst hxy
        have h1 : x 1 = y 1 := congr_arg Prod.snd hxy
        funext s
        fin_cases s
        · exact h0
        · exact h1
        · dsimp; rw [hx.1, hy.1, h0, h1]
        · dsimp; rw [hx.2, hy.2, h0, h1]
      · intro p _
        refine ⟨fun s => match s with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2
          | ⟨2, _⟩ => p.1 + p.2
          | ⟨3, _⟩ => p.1 + 2 * p.2, ?_, rfl⟩
        simp
    rw [hbij]
    decide
  rw [hcard]
  norm_num

private lemma h1_107_fin3_ident (a b : Fin 3) :
    b = b - a + a ∧ b + a = b - a + 2 * a := by
  revert a b
  decide

private lemma h1_108_fin3_cancel (a₁ a₂ b₁ b₂ : Fin 3)
    (h1 : b₂ = b₁ - a₁ + a₂) (h2 : b₁ + a₁ = b₁ - a₁ + 2 * a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  revert a₁ a₂ b₁ b₂
  decide

private lemma h1_109_fin3_solve (a b c d : Fin 3)
    (h1 : b = c + a) (h2 : d = c + 2 * a) :
    c = b - a ∧ d = b + a := by
  revert a b c d
  decide

private lemma h1_110_ame43_rdm_eq_maxMixed :
    reducedDensityMatrix (tnContract h1_103_ame43_tn) ({1, 2} : Finset (Fin 4)) =
      maxMixed ((s : ↥({1, 2} : Finset (Fin 4))) → Fin 3) := by
  have hcard : Fintype.card ((s : ↥({1, 2} : Finset (Fin 4))) → Fin 3) = 9 := by
    decide
  ext a₁ a₂
  rw [h1_021_maxMixed_apply, hcard]
  unfold reducedDensityMatrix normalizeTensor
  rw [h1_106_ame43_normSq]
  simp only [Real.sqrt_one, Complex.ofReal_one, div_one]
  simp_rw [h1_104_ame43_contract]
  have h1L : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have h2L : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have h0L : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have h3L : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  let b₀ : {s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))} → Fin 3 := fun s =>
    if s.1 = 0 then a₁ ⟨2, h2L⟩ - a₁ ⟨1, h1L⟩ else a₁ ⟨2, h2L⟩ + a₁ ⟨1, h1L⟩
  have hcomb : ∀ (a : (s : ↥({1, 2} : Finset (Fin 4))) → Fin 3)
      (b : {s : Fin 4 // s ∉ ({1, 2} : Finset (Fin 4))} → Fin 3),
      combineIdx (dim := fun _ => 3) ({1, 2} : Finset (Fin 4)) a b 0 = b ⟨0, h0L⟩ ∧
      combineIdx (dim := fun _ => 3) ({1, 2} : Finset (Fin 4)) a b 1 = a ⟨1, h1L⟩ ∧
      combineIdx (dim := fun _ => 3) ({1, 2} : Finset (Fin 4)) a b 2 = a ⟨2, h2L⟩ ∧
      combineIdx (dim := fun _ => 3) ({1, 2} : Finset (Fin 4)) a b 3 = b ⟨3, h3L⟩ := by
    intro a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [combineIdx, h0L]
    · simp [combineIdx, h1L]
    · simp [combineIdx, h2L]
    · simp [combineIdx, h3L]
  rw [Finset.sum_eq_single b₀]
  · have hc1 := hcomb a₁ b₀
    have hc2 := hcomb a₂ b₀
    rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2]
    have hb0 : b₀ ⟨0, h0L⟩ = a₁ ⟨2, h2L⟩ - a₁ ⟨1, h1L⟩ := by simp [b₀]
    have hb3 : b₀ ⟨3, h3L⟩ = a₁ ⟨2, h2L⟩ + a₁ ⟨1, h1L⟩ := by simp [b₀]
    rw [hb0, hb3]
    have hsat1 := h1_107_fin3_ident (a₁ ⟨1, h1L⟩) (a₁ ⟨2, h2L⟩)
    rw [ite_eq_left hsat1]
    have hiff : (a₂ ⟨2, h2L⟩ = a₁ ⟨2, h2L⟩ - a₁ ⟨1, h1L⟩ + a₂ ⟨1, h1L⟩ ∧
        a₁ ⟨2, h2L⟩ + a₁ ⟨1, h1L⟩ = a₁ ⟨2, h2L⟩ - a₁ ⟨1, h1L⟩ + 2 * a₂ ⟨1, h1L⟩) ↔ a₁ = a₂ := by
      constructor
      · rintro ⟨heq1, heq2⟩
        have ⟨h1eq, h2eq⟩ := h1_108_fin3_cancel (a₁ ⟨1, h1L⟩) (a₂ ⟨1, h1L⟩) (a₁ ⟨2, h2L⟩) (a₂ ⟨2, h2L⟩) heq1 heq2
        funext s
        rcases s with ⟨s, hs⟩
        have hs' : s = 1 ∨ s = 2 := by simpa using hs
        rcases hs' with rfl | rfl
        · exact h1eq
        · exact h2eq
      · rintro rfl
        exact hsat1
    by_cases h : a₁ = a₂
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      norm_num
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, star_zero, mul_zero]
  · intro b _ hb
    have hc1 := hcomb a₁ b
    rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2]
    have hnot : ¬ (a₁ ⟨2, h2L⟩ = b ⟨0, h0L⟩ + a₁ ⟨1, h1L⟩ ∧
        b ⟨3, h3L⟩ = b ⟨0, h0L⟩ + 2 * a₁ ⟨1, h1L⟩) := by
      rintro ⟨he1, he2⟩
      have ⟨hs0, hs3⟩ := h1_109_fin3_solve (a₁ ⟨1, h1L⟩) (a₁ ⟨2, h2L⟩) (b ⟨0, h0L⟩) (b ⟨3, h3L⟩) he1 he2
      apply hb
      funext s
      rcases s with ⟨s, hs⟩
      fin_cases s
      · simp only [b₀]
        exact hs0
      · exact absurd h1L hs
      · exact absurd h2L hs
      · simp only [b₀]
        exact hs3
    rw [ite_eq_right hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ b₀) h

private lemma h1_111_ame43_rtMinCutArea :
    rtMinCutArea h1_103_ame43_tn ({1, 2} : Finset (Fin 4)) * Real.log 2 = Real.log 9 := by
  have hhom : homologousCuts h1_103_ame43_tn ({1, 2} : Finset (Fin 4)) = {{1, 2}} := by
    ext C
    simp only [homologousCuts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      ext a
      exact h a
    · rintro rfl a
      rfl
  have hcut : tnCutEdges h1_103_ame43_tn ({1, 2} : Finset (Fin 4)) = {0, 1} := by
    ext e
    fin_cases e <;> simp [tnCutEdges, h1_103_ame43_tn]
  have hbond : rtCutBond h1_103_ame43_tn ({1, 2} : Finset (Fin 4)) = 9 := by
    unfold rtCutBond
    rw [hcut, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    rfl
  unfold rtMinCutArea
  rw [hhom, Finset.coe_singleton, Set.image_singleton, csInf_singleton, hbond]
  push_cast
  exact div_mul_cancel₀ (Real.log 9) h1_001_log_two_ne_zero

private lemma h1_112_c1_t16_ame43_tn :
    Function.Injective h1_103_ame43_tn.bdry ∧
    tnContract h1_103_ame43_tn ≠ 0 ∧
    IsDensityMatrix (reducedDensityMatrix (tnContract h1_103_ame43_tn) ({1, 2} : Finset (Fin 4))) ∧
    vnEntropy (reducedDensityMatrix (tnContract h1_103_ame43_tn) ({1, 2} : Finset (Fin 4)))
      (h1_003_rdm_isHermitian _ _) = Real.log 9 ∧
    rtMinCutArea h1_103_ame43_tn ({1, 2} : Finset (Fin 4)) * Real.log 2 = Real.log 9 := by
  refine ⟨Function.injective_id, h1_105_ame43_nonzero, ?_, ?_, h1_111_ame43_rtMinCutArea⟩
  · rw [h1_110_ame43_rdm_eq_maxMixed]
    exact h1_102_maxMixed_isDensityMatrix
  · have hH : (maxMixed ((s : ↥({1, 2} : Finset (Fin 4))) → Fin 3)).IsHermitian :=
      h1_102_maxMixed_isDensityMatrix.1
    rw [h1_017_vnEntropy_congr h1_110_ame43_rdm_eq_maxMixed (h1_003_rdm_isHermitian _ _) hH,
        h1_101_vnEntropy_maxMixed hH]
    have hcard : Fintype.card ((s : ↥({1, 2} : Finset (Fin 4))) → Fin 3) = 9 := by decide
    rw [hcard]
    norm_num

private lemma h1_113_tensorNormSq_pos {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (hT : T ≠ 0) :
    0 < tensorNormSq T := by
  have hne : ∃ idx, T idx ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext h)
  rcases hne with ⟨idx, hidx⟩
  have hpos : 0 < ‖T idx‖ ^ 2 := by
    have : 0 < ‖T idx‖ := norm_pos_iff.mpr hidx
    positivity
  have hle : ‖T idx‖ ^ 2 ≤ tensorNormSq T := by
    unfold tensorNormSq
    exact Finset.single_le_sum (f := fun i => ‖T i‖ ^ 2)
      (fun i _ => sq_nonneg ‖T i‖) (Finset.mem_univ idx)
  linarith

private def h1_114_combineIdx_equiv {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n)) :
    (((s : ↥L) → Fin (dim s.1)) × ((s : {s : Fin n // s ∉ L}) → Fin (dim s.1))) ≃
      ((s : Fin n) → Fin (dim s)) where
  toFun p := combineIdx L p.1 p.2
  invFun x := (fun s => x s.1, fun s => x s.1)
  left_inv p := by
    ext s
    · simp only [combineIdx, s.2, dite_true]
    · simp only [combineIdx, s.2, dite_false]
  right_inv x := by
    funext s
    simp only [combineIdx]
    split_ifs <;> rfl

private lemma h1_115_rdm_isDensityMatrix {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) (hT : T ≠ 0) :
    IsDensityMatrix (reducedDensityMatrix T L) := by
  refine ⟨h1_003_rdm_isHermitian T L, ?_, ?_⟩
  · intro v
    have hquad :
        star v ⬝ᵥ (reducedDensityMatrix T L).mulVec v =
          ∑ b : (s : {s : Fin n // s ∉ L}) → Fin (dim s.1),
            (∑ a : (s : ↥L) → Fin (dim s.1), star (v a) * normalizeTensor T (combineIdx L a b)) *
            star (∑ a : (s : ↥L) → Fin (dim s.1), star (v a) * normalizeTensor T (combineIdx L a b)) := by
      simp only [dotProduct, Matrix.mulVec, reducedDensityMatrix, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      calc
        (∑ a₁, ∑ a₂, ∑ b,
            star (v a₁) * (normalizeTensor T (combineIdx L a₁ b) *
              star (normalizeTensor T (combineIdx L a₂ b)) * v a₂))
          = ∑ a₁, ∑ b, ∑ a₂,
              star (v a₁) * (normalizeTensor T (combineIdx L a₁ b) *
                star (normalizeTensor T (combineIdx L a₂ b)) * v a₂) := by
              refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_comm)
        _ = ∑ b, ∑ a₁, ∑ a₂,
              star (v a₁) * (normalizeTensor T (combineIdx L a₁ b) *
                star (normalizeTensor T (combineIdx L a₂ b)) * v a₂) := by
              exact Finset.sum_comm
        _ = ∑ b, ∑ a₂, ∑ a₁,
              star (v a₁) * (normalizeTensor T (combineIdx L a₁ b) *
                star (normalizeTensor T (combineIdx L a₂ b)) * v a₂) := by
              refine Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
        _ = ∑ b, ∑ a₂, ∑ a₁,
              star (v a₁) * normalizeTensor T (combineIdx L a₁ b) *
                (star (normalizeTensor T (combineIdx L a₂ b)) * v a₂) := by
              refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a₂ _ =>
                Finset.sum_congr rfl (fun a₁ _ => by ring)))
    rw [hquad, Complex.re_sum]
    refine Finset.sum_nonneg (fun b _ => ?_)
    set z : ℂ := ∑ a : (s : ↥L) → Fin (dim s.1), star (v a) * normalizeTensor T (combineIdx L a b)
    have hre : (z * star z).re = z.re * z.re + z.im * z.im := by
      rw [mul_comm]
      exact h1_025_re_star_mul_self z
    rw [hre]
    exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
  · have hpos : 0 < tensorNormSq T := h1_113_tensorNormSq_pos T hT
    have htr :
        (reducedDensityMatrix T L).trace =
          ∑ x : (s : Fin n) → Fin (dim s),
            normalizeTensor T x * star (normalizeTensor T x) := by
      simp only [Matrix.trace, Matrix.diag, reducedDensityMatrix]
      rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp (h1_114_combineIdx_equiv L)
        (fun x => normalizeTensor T x * star (normalizeTensor T x))
    rw [htr]
    have hterm : ∀ x : (s : Fin n) → Fin (dim s),
        normalizeTensor T x * star (normalizeTensor T x) =
          ((‖T x‖ ^ 2 : ℝ) : ℂ) / (tensorNormSq T : ℂ) := by
      intro x
      simp only [normalizeTensor, map_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm]
      have hnum : T x * (starRingEnd ℂ) (T x) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hden : (↑√(tensorNormSq T) : ℂ) * (↑√(tensorNormSq T) : ℂ) = (tensorNormSq T : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
      rw [hnum, hden]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ x : (s : Fin n) → Fin (dim s), ((‖T x‖ ^ 2 : ℝ) : ℂ)) = (tensorNormSq T : ℂ) := by
      unfold tensorNormSq
      push_cast
      rfl
    rw [hsum, div_self]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

private lemma h1_116_vnEntropy_eq_cutEntropy_mul_log_two {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    vnEntropy (reducedDensityMatrix T L) (reducedDensityMatrix_isHermitian T L) =
      cutEntropy T L * Real.log 2 := by
  unfold vnEntropy cutEntropy
  rw [← Finset.sum_div, neg_mul, div_mul_cancel₀ _ h1_001_log_two_ne_zero]

private lemma h1_117_posEig_card_le_of_factor {α Γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype Γ] [DecidableEq Γ]
    (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ)
    (L : Matrix α Γ ℂ) (K : Matrix Γ α ℂ) (hfac : ρ = L * K) :
    (Finset.univ.filter (fun i : α => 0 < hρ.1.eigenvalues i)).card ≤ Fintype.card Γ := by
  let S : Finset α := Finset.univ.filter (fun i : α => 0 < hρ.1.eigenvalues i)
  have hli : LinearIndependent ℂ (fun i : S => K.mulVec (hρ.1.eigenvectorBasis i.1).ofLp) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : α → ℂ := ∑ i : S, c i • (hρ.1.eigenvectorBasis i.1).ofLp
    have hKw : K.mulVec w = 0 := by
      change K.mulVecLin w = 0
      simp only [w, map_sum, map_smul]
      exact hc
    have hρw0 : ρ.mulVec w = 0 := by
      rw [hfac, ← Matrix.mulVec_mulVec, hKw, Matrix.mulVec_zero]
    have hρw1 : ρ.mulVec w =
        ∑ i : S, (c i * (hρ.1.eigenvalues i.1 : ℂ)) • (hρ.1.eigenvectorBasis i.1).ofLp := by
      change ρ.mulVecLin w = _
      simp only [w, map_sum, map_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change c i • ρ.mulVec (hρ.1.eigenvectorBasis i.1).ofLp = _
      have heig : ρ.mulVec (hρ.1.eigenvectorBasis i.1).ofLp =
          (hρ.1.eigenvalues i.1 : ℂ) • (hρ.1.eigenvectorBasis i.1).ofLp :=
        hρ.1.mulVec_eigenvectorBasis i.1
      rw [heig, smul_smul]
    have hsum0 :
        ∑ i : S, (c i * (hρ.1.eigenvalues i.1 : ℂ)) • hρ.1.eigenvectorBasis i.1 = 0 := by
      apply (WithLp.linearEquiv 2 ℂ (α → ℂ)).injective
      rw [map_sum, map_zero]
      simp only [map_smul]
      exact hρw1.symm.trans hρw0
    have hli_eig : LinearIndependent ℂ (fun i : S => hρ.1.eigenvectorBasis i.1) :=
      hρ.1.eigenvectorBasis.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    have hcoeff : ∀ i : S, c i * (hρ.1.eigenvalues i.1 : ℂ) = 0 :=
      (Fintype.linearIndependent_iff.mp hli_eig) _ hsum0
    intro i
    have hpos : 0 < hρ.1.eigenvalues i.1 := (Finset.mem_filter.mp i.2).2
    have hne : (hρ.1.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    exact (mul_eq_zero.mp (hcoeff i)).resolve_right hne
  have hle : Fintype.card S ≤ Module.finrank ℂ (Γ → ℂ) := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_pi] at hle
  exact hle

private lemma h1_118_vnEntropy_le_log_of_factor {α Γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype Γ] [DecidableEq Γ]
    (ρ : Matrix α α ℂ) (hρ : IsDensityMatrix ρ)
    (L : Matrix α Γ ℂ) (K : Matrix Γ α ℂ) (hfac : ρ = L * K) :
    vnEntropy ρ hρ.1 ≤ Real.log (Fintype.card Γ : ℝ) := by
  let S : Finset α := Finset.univ.filter (fun i : α => 0 < hρ.1.eigenvalues i)
  have hcard_le : S.card ≤ Fintype.card Γ := h1_117_posEig_card_le_of_factor ρ hρ L K hfac
  have hsum_all : ∑ i : α, hρ.1.eigenvalues i = 1 := h1_083_densityMatrix_sum_eigenvalues ρ hρ
  have hnonneg : ∀ i : α, 0 ≤ hρ.1.eigenvalues i := h1_082_densityMatrix_eigenvalues_nonneg ρ hρ
  have hzero_out : ∀ i : α, i ∉ S → hρ.1.eigenvalues i = 0 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hnonneg i)
  have hsum_S : ∑ i ∈ S, hρ.1.eigenvalues i = 1 := by
    rw [← hsum_all]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzero_out i hi)
  have hS_pos : 0 < S.card := by
    by_contra h
    have h0 : S.card = 0 := Nat.eq_zero_of_not_pos h
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hSr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hvn_S : vnEntropy ρ hρ.1 = -∑ i ∈ S, hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) := by
    unfold vnEntropy
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      rw [hzero_out i hi, zero_mul])).symm
  have hklein :
      0 ≤ ∑ i ∈ S, (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log ((S.card : ℝ)⁻¹)) -
        (hρ.1.eigenvalues i - (S.card : ℝ)⁻¹)) := by
    refine Finset.sum_nonneg (fun i _ =>
      h1_076_klein_term_nonneg (hρ.1.eigenvalues i) ((S.card : ℝ)⁻¹)
        (hnonneg i) (inv_pos.mpr hSr_pos))
  have hcalc :
      ∑ i ∈ S, (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log ((S.card : ℝ)⁻¹)) -
        (hρ.1.eigenvalues i - (S.card : ℝ)⁻¹)) =
      Real.log (S.card : ℝ) - vnEntropy ρ hρ.1 := by
    have hrew : ∀ i : α,
        hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i) - Real.log ((S.card : ℝ)⁻¹)) -
          (hρ.1.eigenvalues i - (S.card : ℝ)⁻¹) =
        (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) +
          hρ.1.eigenvalues i * Real.log (S.card : ℝ)) +
          (-hρ.1.eigenvalues i + (S.card : ℝ)⁻¹) := by
      intro i
      rw [Real.log_inv]
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [hsum_S, hvn_S, mul_inv_cancel₀ (ne_of_gt hSr_pos)]
    ring
  have hle_S : vnEntropy ρ hρ.1 ≤ Real.log (S.card : ℝ) := by linarith
  have hle_Γ : Real.log (S.card : ℝ) ≤ Real.log (Fintype.card Γ : ℝ) :=
    Real.log_le_log hSr_pos (Nat.cast_le.mpr hcard_le)
  exact le_trans hle_S hle_Γ

private lemma h1_119_tn_rdm_factor {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4))
    (C : Finset V) (hC : C ∈ homologousCuts N L) (hN : tnContract N ≠ 0) :
    ∃ (M_L : Matrix ((s : ↥L) → Fin (d s.1)) ((e : ↥(tnCutEdges N C)) → Fin (N.bondDim e.1)) ℂ)
      (K : Matrix ((e : ↥(tnCutEdges N C)) → Fin (N.bondDim e.1)) ((s : ↥L) → Fin (d s.1)) ℂ),
      reducedDensityMatrix (tnContract N) L = M_L * K := by
  have hne : ∃ x₀, tnContract N x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (funext h)
  rcases hne with ⟨x₀, _⟩
  let InE : Finset E := Finset.univ.filter (fun e : E => N.src e ∈ C ∧ N.dst e ∈ C)
  let OutE : Finset E := Finset.univ.filter (fun e : E => N.src e ∉ C ∧ N.dst e ∉ C)
  let CutCfg := (e : ↥(tnCutEdges N C)) → Fin (N.bondDim e.1)
  let InCfg := (e : ↥InE) → Fin (N.bondDim e.1)
  let OutCfg := (e : ↥OutE) → Fin (N.bondDim e.1)
  let patch : CutCfg → InCfg → OutCfg → ((e : E) → Fin (N.bondDim e)) :=
    fun γ α_in α_out e =>
      if h1 : e ∈ tnCutEdges N C then γ ⟨e, h1⟩
      else if h2 : N.src e ∈ C ∧ N.dst e ∈ C then
        α_in ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩⟩
      else
        α_out ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by
          simp only [tnCutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          tauto⟩⟩
  let eEquiv : (CutCfg × InCfg × OutCfg) ≃ ((e : E) → Fin (N.bondDim e)) :=
    { toFun := fun p => patch p.1 p.2.1 p.2.2
      invFun := fun α => (fun e => α e.1, fun e => α e.1, fun e => α e.1)
      left_inv := fun ⟨γ, α_in, α_out⟩ => by
        refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
        · dsimp only [patch]
          rw [dite_eq_left e.2]
        · have he : N.src e.1 ∈ C ∧ N.dst e.1 ∈ C := (Finset.mem_filter.mp e.2).2
          have hnot : e.1 ∉ tnCutEdges N C := by
            simp only [tnCutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          dsimp only [patch]
          rw [dite_eq_right hnot, dite_eq_left he]
        · have he : N.src e.1 ∉ C ∧ N.dst e.1 ∉ C := (Finset.mem_filter.mp e.2).2
          have hnot1 : e.1 ∉ tnCutEdges N C := by
            simp only [tnCutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          have hnot2 : ¬(N.src e.1 ∈ C ∧ N.dst e.1 ∈ C) := by tauto
          dsimp only [patch]
          rw [dite_eq_right hnot1, dite_eq_right hnot2]
      right_inv := fun α => by
        funext e
        dsimp only [patch]
        split_ifs <;> rfl }
  let α₀_in : InCfg := fun e => ⟨0, N.bondDim_pos e.1⟩
  let α₀_out : OutCfg := fun e => ⟨0, N.bondDim_pos e.1⟩
  let x₀_A : (s : ↥L) → Fin (d s.1) := fun s => x₀ s.1
  let x₀_Ac : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1) := fun s => x₀ s.1
  let M_L : Matrix ((s : ↥L) → Fin (d s.1)) CutCfg ℂ :=
    fun a γ => ∑ α_in : InCfg, ∏ v ∈ C, N.vertex v (patch γ α_in α₀_out) (combineIdx L a x₀_Ac)
  let M_R : Matrix CutCfg ((s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)) ℂ :=
    fun γ b => ∑ α_out : OutCfg, ∏ v ∈ Cᶜ, N.vertex v (patch γ α₀_in α_out) (combineIdx L x₀_A b)
  have hC_iff : ∀ s : Fin 4, N.bdry s ∈ C ↔ s ∈ L := (Finset.mem_filter.mp hC).2
  have hfac_T : ∀ (a : (s : ↥L) → Fin (d s.1)) (b : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1)),
      tnContract N (combineIdx L a b) = ∑ γ : CutCfg, M_L a γ * M_R γ b := by
    intro a b
    unfold tnContract
    rw [← Equiv.sum_comp eEquiv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [Fintype.sum_prod_type]
    dsimp only [M_L, M_R]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun α_in _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun α_out _ => ?_)
    rw [← Finset.prod_mul_prod_compl C]
    congr 1
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      apply N.vertex_local
      · intro e he
        dsimp only [eEquiv, Equiv.coe_fn_mk, patch]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exfalso
          simp only [tnCutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          rcases he with rfl | rfl <;> tauto
      · intro s hs
        have hsL : s ∈ L := (hC_iff s).mp (hs.symm ▸ hv)
        simp only [combineIdx, hsL, dite_true]
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      have hv_not : v ∉ C := Finset.mem_compl.mp hv
      apply N.vertex_local
      · intro e he
        dsimp only [eEquiv, Equiv.coe_fn_mk, patch]
        split_ifs with h1 h2
        · rfl
        · exfalso
          rcases he with rfl | rfl <;> tauto
        · rfl
      · intro s hs
        have hsL : s ∉ L := fun h => hv_not (hs ▸ (hC_iff s).mpr h)
        simp only [combineIdx, hsL, dite_false]
  let K : Matrix CutCfg ((s : ↥L) → Fin (d s.1)) ℂ :=
    fun γ a₂ => ((tensorNormSq (tnContract N) : ℂ)⁻¹) *
      ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1),
        M_R γ b * star (tnContract N (combineIdx L a₂ b))
  refine ⟨M_L, K, ?_⟩
  have hpos : 0 < tensorNormSq (tnContract N) := h1_113_tensorNormSq_pos (tnContract N) hN
  have hden : (↑√(tensorNormSq (tnContract N)) : ℂ) * (↑√(tensorNormSq (tnContract N)) : ℂ) =
      (tensorNormSq (tnContract N) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  ext a₁ a₂
  rw [Matrix.mul_apply]
  simp only [reducedDensityMatrix, K, normalizeTensor, map_div₀,
    Complex.star_def, Complex.conj_ofReal]
  have hrhs :
      ∑ γ : CutCfg, M_L a₁ γ *
        ((tensorNormSq (tnContract N) : ℂ)⁻¹ *
          ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1),
            M_R γ b * (starRingEnd ℂ) (tnContract N (combineIdx L a₂ b))) =
      (tensorNormSq (tnContract N) : ℂ)⁻¹ *
        ∑ b : (s : {s : Fin 4 // s ∉ L}) → Fin (d s.1),
          (∑ γ : CutCfg, M_L a₁ γ * M_R γ b) * (starRingEnd ℂ) (tnContract N (combineIdx L a₂ b)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun γ _ => by ring))
  rw [hrhs]
  simp_rw [← hfac_T a₁]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [div_mul_div_comm, hden, div_eq_inv_mul]

private lemma h1_120_c1_t13_tn_mincut {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d)
    (hinj : Function.Injective N.bdry) (hnz : tnContract N ≠ 0) (L : Finset (Fin 4)) :
    IsDensityMatrix (reducedDensityMatrix (tnContract N) L) ∧
    vnEntropy (reducedDensityMatrix (tnContract N) L) (reducedDensityMatrix_isHermitian (tnContract N) L) =
      cutEntropy (tnContract N) L * Real.log 2 ∧
    vnEntropy (reducedDensityMatrix (tnContract N) L) (reducedDensityMatrix_isHermitian (tnContract N) L) ≤
      rtMinCutArea N L * Real.log 2 := by
  have hρ : IsDensityMatrix (reducedDensityMatrix (tnContract N) L) :=
    h1_115_rdm_isDensityMatrix (tnContract N) L hnz
  refine ⟨hρ, h1_116_vnEntropy_eq_cutEntropy_mul_log_two (tnContract N) L, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : ((fun A => Real.log (rtCutBond N A : ℝ) / Real.log 2) ''
      ((homologousCuts N L : Finset (Finset V)) : Set (Finset V))).Nonempty := by
    refine ⟨Real.log (rtCutBond N (L.image N.bdry) : ℝ) / Real.log 2,
      ⟨L.image N.bdry, ?_, rfl⟩⟩
    simp only [Finset.mem_coe, homologousCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨b, hb, hba⟩
      rw [← hinj hba]
      exact hb
    · intro ha
      exact Finset.mem_image_of_mem N.bdry ha
  have hle_div :
      vnEntropy (reducedDensityMatrix (tnContract N) L) (reducedDensityMatrix_isHermitian (tnContract N) L) /
        Real.log 2 ≤ rtMinCutArea N L := by
    unfold rtMinCutArea
    refine le_csInf hne ?_
    rintro _ ⟨C, hC, rfl⟩
    have hC' : C ∈ homologousCuts N L := hC
    rcases h1_119_tn_rdm_factor N L C hC' hnz with ⟨M_L, K, hfac⟩
    have hle_log :
        vnEntropy (reducedDensityMatrix (tnContract N) L) hρ.1 ≤
          Real.log (Fintype.card ((e : ↥(tnCutEdges N C)) → Fin (N.bondDim e.1)) : ℝ) :=
      h1_118_vnEntropy_le_log_of_factor (reducedDensityMatrix (tnContract N) L) hρ M_L K hfac
    have hcard :
        Fintype.card ((e : ↥(tnCutEdges N C)) → Fin (N.bondDim e.1)) = rtCutBond N C := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_coe_sort (tnCutEdges N C) N.bondDim
    rw [hcard] at hle_log
    have hvn_eq :
        vnEntropy (reducedDensityMatrix (tnContract N) L) (reducedDensityMatrix_isHermitian (tnContract N) L) =
          vnEntropy (reducedDensityMatrix (tnContract N) L) hρ.1 :=
      h1_017_vnEntropy_congr rfl _ _
    rw [hvn_eq]
    exact div_le_div_of_nonneg_right hle_log (le_of_lt hlog2_pos)
  exact (div_le_iff₀ hlog2_pos).mp hle_div

private def h1_121_qutritEquiv : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (p.1 + p.2, p.1 + 2 * p.2)
  invFun q := (2 * q.1 - q.2, q.2 - q.1)
  left_inv := by intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv := by intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private def h1_122_qutritCode : HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3) where
  U_A := Matrix.of (fun b a => if b = h1_121_qutritEquiv a then (1 : ℂ) else 0)
  U_Ac := 1
  hUA := h1_095_permMat_isIsometry h1_121_qutritEquiv
  hUAc := by
    simp only [IsIsometry, Matrix.conjTranspose_one, Matrix.mul_one]

private lemma h1_123_qutritCode_isometry (a₁ a₂ a₃ b : Fin 3) :
    harlowIsometry h1_122_qutritCode ((a₁, a₂), a₃) b =
      if a₁ = b + a₃ ∧ a₂ = b + 2 * a₃ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0 := by
  simp only [harlowIsometry, h1_122_qutritCode, h1_121_qutritEquiv, Matrix.of_apply,
    Matrix.one_apply, Equiv.coe_fn_mk, Prod.mk.injEq, Fintype.card_fin, Nat.cast_ofNat]
  rw [Finset.sum_eq_single a₃]
  · simp only [↓reduceIte, mul_one]
    split_ifs <;> ring
  · intro χ _ hχ
    have : a₃ ≠ χ := hχ.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ a₃) h

private lemma h1_124_partialTraceB_isDensityMatrix
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix (A × B) (A × B) ℂ) (hM : IsDensityMatrix M) :
    IsDensityMatrix (partialTraceB M) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a₁ a₂
    simp only [Matrix.conjTranspose_apply, partialTraceB, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have h := congr_fun (congr_fun hM.1 (a₁, b)) (a₂, b)
    simpa only [Matrix.conjTranspose_apply] using h
  · intro v
    have h_term : ∀ b : B,
        (star (fun p : A × B => if p.2 = b then v p.1 else 0) ⬝ᵥ
          M.mulVec (fun p : A × B => if p.2 = b then v p.1 else 0)) =
        ∑ a₁ : A, ∑ a₂ : A, star (v a₁) * (M (a₁, b) (a₂, b) * v a₂) := by
      intro b
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a₁ _ => ?_)
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    have h_eq :
        star v ⬝ᵥ (partialTraceB M).mulVec v =
          ∑ b : B,
            (star (fun p : A × B => if p.2 = b then v p.1 else 0) ⬝ᵥ
              M.mulVec (fun p : A × B => if p.2 = b then v p.1 else 0)) := by
      simp_rw [h_term]
      simp only [dotProduct, Matrix.mulVec, partialTraceB, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      conv_lhs =>
        arg 2; ext a₁
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [h_eq, Complex.re_sum]
    exact Finset.sum_nonneg (fun b _ => hM.2.1 (fun p : A × B => if p.2 = b then v p.1 else 0))
  · have htr := hM.2.2
    simp only [Matrix.trace, Matrix.diag, partialTraceB, Matrix.of_apply] at htr ⊢
    rw [Fintype.sum_prod_type] at htr
    exact htr

theorem qteqec_thm_1_1 :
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
      ∀ {H_bulk H_A H_Ac H_χ : Type}
        [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
        [Fintype H_Ac] [DecidableEq H_Ac] [Fintype H_χ] [DecidableEq H_χ]
        [Nonempty H_χ] (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
        (ρ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ),
        IsIsometry (harlowIsometry code) ∧
          IsDensityMatrix (harlowEncode code ρ) ∧
            ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ))),
              partialTraceB (harlowEncode code ρ) =
                code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose ∧
                vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 =
                  vnEntropy ρ hρ.1 + Real.log (Fintype.card H_χ : ℝ) := by
  refine ⟨?_, ?_⟩
  · intro V E _ _ _ _ d N L hinj hnorm
    have hnz : tnContract N ≠ 0 := by
      intro h
      apply hnorm
      simp [tensorNormSq, h]
    exact h1_120_c1_t13_tn_mincut N hinj hnz L
  · intro H_bulk H_A H_Ac H_χ _ _ _ _ _ _ _ _ _ code ρ hρ
    have hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code ρ hρ)
    have h := h1_056_c1_t13_harlow_qrt code ρ hρ hρA.1
    exact ⟨h.1, h.2.1, hρA, h.2.2.1, h.2.2.2⟩

theorem qteqec_thm_1_2
    {H_bulk H_A H_Ac H_χ : Type}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_Ac] [DecidableEq H_Ac] [Fintype H_χ] [DecidableEq H_χ]
    [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) :
    (∀ (O : Matrix H_bulk H_bulk ℂ),
        let O_A : Matrix H_A H_A ℂ :=
          code.U_A * kronMat O (1 : Matrix H_χ H_χ ℂ) * code.U_A.conjTranspose
        kronMat O_A (1 : Matrix H_Ac H_Ac ℂ) * harlowIsometry code = harlowIsometry code * O) ∧
      (∀ (ρ : Matrix H_bulk H_bulk ℂ),
          partialTraceB (code.U_A.conjTranspose * partialTraceB (harlowEncode code ρ) * code.U_A) = ρ) ∧
        ∀ (ρ σ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
          (∀ (j : H_bulk), 0 < hσ.1.eigenvalues j) →
            ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
              (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
              qRelEntropy (partialTraceB (harlowEncode code ρ))
                (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
                qRelEntropy ρ σ hρ.1 hσ.1 := by
  rcases h1_042_c1_t14_recon_recovery code with ⟨hrecon, hrecov⟩
  refine ⟨hrecon, hrecov, ?_⟩
  intro ρ σ hρ hσ hσ_pos
  have hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)) :=
    h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code ρ hρ)
  have hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ)) :=
    h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code σ hσ)
  exact ⟨hρA, hσA, h1_090_c1_t14_noncomm_jlms code ρ σ hρ hσ hσ_pos hρA.1 hσA.1⟩

theorem qteqec_thm_1_3 :
    (∀ {H_bulk H_A H_Ac H_χ : Type}
        [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
        [Fintype H_Ac] [DecidableEq H_Ac] [Fintype H_χ] [DecidableEq H_χ]
        [Nonempty H_χ] (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
        (ρ σ : Matrix H_bulk H_bulk ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
        (∀ (j : H_bulk), 0 < hσ.1.eigenvalues j) →
          ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
            (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
            modEnergy (partialTraceB (harlowEncode code ρ))
                (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
                Real.log (Fintype.card H_χ : ℝ) + modEnergy ρ σ hρ.1 hσ.1 ∧
              modEnergy (partialTraceB (harlowEncode code ρ))
                  (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 -
                    modEnergy (partialTraceB (harlowEncode code σ))
                      (partialTraceB (harlowEncode code σ)) hσA.1 hσA.1 -
                    (vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 -
                      vnEntropy (partialTraceB (harlowEncode code σ)) hσA.1) =
                  qRelEntropy ρ σ hρ.1 hσ.1 ∧
                0 ≤ qRelEntropy (partialTraceB (harlowEncode code ρ))
                  (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 ∧
                  (qRelEntropy (partialTraceB (harlowEncode code ρ))
                    (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 = 0 ↔
                    ρ = σ)) ∧
      ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ),
        (∀ (j : Fin 2), 0 < hσ.1.eigenvalues j) ∧
          ρ * σ ≠ σ * ρ ∧
            0 < qRelEntropy ρ σ hρ.1 hσ.1 ∧
              ∀ {H_A H_Ac H_χ : Type}
                [Fintype H_A] [DecidableEq H_A] [Fintype H_Ac] [DecidableEq H_Ac]
                [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
                (code : HarlowHolographicCode (Fin 2) H_A H_Ac H_χ),
                ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)))
                  (hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ))),
                  qRelEntropy (partialTraceB (harlowEncode code ρ))
                      (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 =
                      qRelEntropy ρ σ hρ.1 hσ.1 ∧
                    0 < qRelEntropy (partialTraceB (harlowEncode code ρ))
                      (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1 := by
  refine ⟨?_, ?_⟩
  · intro H_bulk H_A H_Ac H_χ _ _ _ _ _ _ _ _ _ code ρ σ hρ hσ hσ_pos
    have hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code ρ hρ)
    have hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code σ hσ)
    have h1 := h1_091_c1_t15_mod_splitting_klein code ρ σ hρ hσ hσ_pos hρA.1 hσA.1
    have h2 := h1_091_c1_t15_mod_splitting_klein code σ σ hσ hσ hσ_pos hσA.1 hσA.1
    have hjlms := h1_090_c1_t14_noncomm_jlms code ρ σ hρ hσ hσ_pos hρA.1 hσA.1
    have hdiag : qRelEntropy (partialTraceB (harlowEncode code σ))
        (partialTraceB (harlowEncode code σ)) hσA.1 hσA.1 = 0 := h2.2.2.2.mpr rfl
    refine ⟨hρA, hσA, h1.1, ?_, h1.2.2.1, h1.2.2.2⟩
    linarith [h1.2.1, h2.2.1, hjlms, hdiag]
  · rcases h1_100_c1_t15_noncomm_witness with ⟨ρ, σ, hρ, hσ, hσ_pos, hnc, hpos⟩
    refine ⟨ρ, σ, hρ, hσ, hσ_pos, hnc, hpos, ?_⟩
    intro H_A H_Ac H_χ _ _ _ _ _ _ _ code
    have hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code ρ hρ)
    have hσA : IsDensityMatrix (partialTraceB (harlowEncode code σ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix code σ hσ)
    have hjlms := h1_090_c1_t14_noncomm_jlms code ρ σ hρ hσ hσ_pos hρA.1 hσA.1
    exact ⟨hρA, hσA, hjlms, by linarith⟩

theorem qteqec_thm_1_4 :
    (∃ N : TensorNetwork (Fin 4) (Fin 3) (fun _ => 3),
        Function.Injective N.bdry ∧
          tensorNormSq (tnContract N) ≠ 0 ∧
            rtMinCutArea N {1, 2} = Real.log 9 / Real.log 2 ∧
              vnEntropy (reducedDensityMatrix (tnContract N) {1, 2})
                (reducedDensityMatrix_isHermitian (tnContract N) {1, 2}) =
                rtMinCutArea N {1, 2} * Real.log 2) ∧
      ∃ code : HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3),
        (∀ (a₁ a₂ a₃ b : Fin 3),
            harlowIsometry code ((a₁, a₂), a₃) b =
              if a₁ = b + a₃ ∧ a₂ = b + 2 * a₃ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) ∧
          ∀ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensityMatrix ρ),
            ∃ (hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ))),
              vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 =
                  vnEntropy ρ hρ.1 + Real.log 3 ∧
                partialTraceB (code.U_A.conjTranspose *
                  partialTraceB (harlowEncode code ρ) * code.U_A) = ρ := by
  refine ⟨?_, ?_⟩
  · rcases h1_112_c1_t16_ame43_tn with ⟨hinj, _hnz, _hdm, hvn, hrt⟩
    refine ⟨h1_103_ame43_tn, hinj, ?_, ?_, ?_⟩
    · rw [h1_106_ame43_normSq]; norm_num
    · exact (eq_div_iff h1_001_log_two_ne_zero).2 hrt
    · rw [hrt, h1_017_vnEntropy_congr rfl _ (h1_003_rdm_isHermitian _ _), hvn]
  · refine ⟨h1_122_qutritCode, h1_123_qutritCode_isometry, ?_⟩
    intro ρ hρ
    have hρA : IsDensityMatrix (partialTraceB (harlowEncode h1_122_qutritCode ρ)) :=
      h1_124_partialTraceB_isDensityMatrix _ (h1_045_harlow_encode_isDensityMatrix h1_122_qutritCode ρ hρ)
    have hqrt := (h1_056_c1_t13_harlow_qrt h1_122_qutritCode ρ hρ hρA.1).2.2.2
    have hrecov := (h1_042_c1_t14_recon_recovery h1_122_qutritCode).2 ρ
    refine ⟨hρA, ?_, hrecov⟩
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hqrt



end QTEQEC
