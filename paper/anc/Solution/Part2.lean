module

public import Solution.Defs

@[expose] public section

namespace QTEQEC

open scoped BigOperators ComplexOrder Matrix

private noncomputable def maxMixedB (χ : Type*) [Fintype χ] [DecidableEq χ] : Matrix χ χ ℂ :=
  ((Fintype.card χ : ℝ)⁻¹ : ℂ) • (1 : Matrix χ χ ℂ)

private noncomputable def depolChannelB (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • maxMixedB (Fin 2)

private noncomputable def qRelEntropyB {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
    ∑ i : n, ∑ j : n,
      (Complex.normSq (∑ k : n, star (hρ.eigenvectorBasis i k) * hσ.eigenvectorBasis j k)) *
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j)

private noncomputable def modEnergyB {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hσ : σ.IsHermitian) : ℝ :=
  -∑ j : n, Real.log (hσ.eigenvalues j) *
    (∑ k : n, ∑ l : n,
      star (hσ.eigenvectorBasis j k) * ρ k l * hσ.eigenvectorBasis j l).re

private lemma h2_000_log_bound_p4 :
    4 * ((1 / 2 : ℝ) * Real.log (4 / 3 : ℝ)) < Real.log 2 := by
  have hlt : Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow] at hlt
  push_cast at hlt
  linarith

private lemma h2_001_log_bound_p3 :
    4 * ((1 / 2 : ℝ) * Real.log (21 / 16 : ℝ)) <
    -((5 / 8 : ℝ) * Real.log (5 / 8)) - (3 / 8 : ℝ) * Real.log (3 / 8) := by
  have hnat : (21 : ℝ) ^ 16 * (5 : ℝ) ^ 5 * (3 : ℝ) ^ 3 < (8 : ℝ) ^ 8 * (16 : ℝ) ^ 16 := by norm_num
  have hlog : Real.log ((21 : ℝ) ^ 16 * (5 : ℝ) ^ 5 * (3 : ℝ) ^ 3) <
      Real.log ((8 : ℝ) ^ 8 * (16 : ℝ) ^ 16) :=
    Real.log_lt_log (by positivity) hnat
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
  push_cast at hlog
  linarith

private lemma h2_002_cohState_diagRefState_noncomm {r q : ℝ} (hr : r ≠ 0) (hq : q ≠ 1 / 2) :
    cohState r * diagRefState q ≠ diagRefState q * cohState r := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, cohState, diagRefState,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, mul_zero, zero_mul, add_zero, zero_add] at h01
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul] at h01
  have hreal : (r / 2) * (1 - q) = q * (r / 2) := Complex.ofReal_injective h01
  have hmul : r * (1 - 2 * q) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hr0 | hq0
  · exact hr hr0
  · exact hq (by linarith)

private lemma h2_003_cohState_isHermitian (r : ℝ) : (cohState r).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cohState]

private lemma h2_004_diagRefState_isHermitian (q : ℝ) : (diagRefState q).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagRefState]

private lemma h2_005_depolChannel_trace (p : ℝ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (htr : ρ.trace = 1) :
    (depolChannelB p ρ).trace = 1 := by
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  simp only [depolChannelB, maxMixedB, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
    Fin.sum_univ_two, ↓reduceIte, mul_one]
  push_cast
  linear_combination (1 - (p : ℂ)) * htr'

private lemma h2_006_depolChannel_isHermitian (p : ℝ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    (depolChannelB p ρ).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hρ i) j
  simp only [Matrix.conjTranspose_apply] at hij
  simp only [Matrix.conjTranspose_apply, depolChannelB, maxMixedB, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal, map_inv₀]
  rw [show (starRingEnd ℂ) (ρ j i) = ρ i j from hij]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

private lemma h2_007_depolChannel_posSemidef {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ∀ x : Fin 2 → ℂ, 0 ≤ (dotProduct (star x) (ρ.mulVec x)).re) :
    ∀ x : Fin 2 → ℂ, 0 ≤ (dotProduct (star x) ((depolChannelB p ρ).mulVec x)).re := by
  intro x
  have h1 : 0 ≤ (dotProduct (star x) (ρ.mulVec x)).re := hρ x
  have h2 : 0 ≤ (star (x 0) * x 0 + star (x 1) * x 1).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  have heq : (dotProduct (star x) ((depolChannelB p ρ).mulVec x)).re =
      (1 - p) * (dotProduct (star x) (ρ.mulVec x)).re +
      (p / 2) * (star (x 0) * x 0 + star (x 1) * x 1).re := by
    have hval : dotProduct (star x) ((depolChannelB p ρ).mulVec x) =
        ((1 - p : ℝ) : ℂ) * dotProduct (star x) (ρ.mulVec x) +
        ((p / 2 : ℝ) : ℂ) * (star (x 0) * x 0 + star (x 1) * x 1) := by
      simp only [dotProduct, Matrix.mulVec, depolChannelB, maxMixedB,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Pi.star_apply,
        zero_ne_one, one_ne_zero, ↓reduceIte]
      push_cast
      ring
    rw [hval]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [heq]
  nlinarith

private lemma h2_008_depolChannel_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolChannelB p ρ) :=
  ⟨h2_006_depolChannel_isHermitian p hρ.1, h2_007_depolChannel_posSemidef hp0 hp1 hρ.2.1,
    h2_005_depolChannel_trace p hρ.2.2⟩

private lemma h2_009_cohState_trace (r : ℝ) : (cohState r).trace = 1 := by
  simp [cohState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  norm_num

private lemma h2_010_diagRefState_trace (q : ℝ) : (diagRefState q).trace = 1 := by
  simp [diagRefState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma h2_011_cohState_posSemidef {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    ∀ x : Fin 2 → ℂ, 0 ≤ (dotProduct (star x) ((cohState r).mulVec x)).re := by
  intro x
  have hval : (dotProduct (star x) ((cohState r).mulVec x)).re =
      ((1 + r) / 4) * (((x 0).re + (x 1).re) ^ 2 + ((x 0).im + (x 1).im) ^ 2) +
      ((1 - r) / 4) * (((x 0).re - (x 1).re) ^ 2 + ((x 0).im - (x 1).im) ^ 2) := by
    simp [dotProduct, Matrix.mulVec, cohState, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [hval]
  have hp1 : 0 ≤ (1 + r) / 4 := by linarith
  have hp2 : 0 ≤ (1 - r) / 4 := by linarith
  have hs1 : 0 ≤ ((x 0).re + (x 1).re) ^ 2 + ((x 0).im + (x 1).im) ^ 2 := by positivity
  have hs2 : 0 ≤ ((x 0).re - (x 1).re) ^ 2 + ((x 0).im - (x 1).im) ^ 2 := by positivity
  nlinarith [mul_nonneg hp1 hs1, mul_nonneg hp2 hs2]

private lemma h2_012_diagRefState_posSemidef {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ x : Fin 2 → ℂ, 0 ≤ (dotProduct (star x) ((diagRefState q).mulVec x)).re := by
  intro x
  have hval : (dotProduct (star x) ((diagRefState q).mulVec x)).re =
      q * ((x 0).re ^ 2 + (x 0).im ^ 2) + (1 - q) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
    simp [dotProduct, Matrix.mulVec, diagRefState, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [hval]
  have hs0 : 0 ≤ (x 0).re ^ 2 + (x 0).im ^ 2 := by positivity
  have hs1 : 0 ≤ (x 1).re ^ 2 + (x 1).im ^ 2 := by positivity
  have hq1' : 0 ≤ 1 - q := by linarith
  nlinarith [mul_nonneg hq0 hs0, mul_nonneg hq1' hs1]

private lemma h2_013_cohState_isDensityMatrix {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    IsDensityMatrix (cohState r) :=
  ⟨h2_003_cohState_isHermitian r, h2_011_cohState_posSemidef hr1 hr2, h2_009_cohState_trace r⟩

private lemma h2_014_diagRefState_isDensityMatrix {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsDensityMatrix (diagRefState q) :=
  ⟨h2_004_diagRefState_isHermitian q, h2_012_diagRefState_posSemidef hq0 hq1, h2_010_diagRefState_trace q⟩

private lemma h2_015_binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

private lemma h2_016_binaryEntropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  unfold binaryEntropy
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h, one_div, Real.log_inv]
  ring

private lemma h2_017_benchmark_p3 :
    4 * ((1 / 2 : ℝ) * Real.log (21 / 16 : ℝ)) < binaryEntropy (5 / 8) - binaryEntropy 1 := by
  rw [h2_015_binaryEntropy_one, sub_zero]
  unfold binaryEntropy
  have h : (1 : ℝ) - 5 / 8 = 3 / 8 := by norm_num
  rw [h]
  linarith [h2_001_log_bound_p3]

private lemma h2_018_benchmark_p4 :
    4 * ((1 / 2 : ℝ) * Real.log (4 / 3 : ℝ)) < binaryEntropy (1 / 2) - binaryEntropy 1 := by
  rw [h2_015_binaryEntropy_one, h2_016_binaryEntropy_half, sub_zero]
  exact h2_000_log_bound_p4

private lemma h2_019_sqrt_mul_self_c {x : ℝ} (hx : 0 ≤ x) :
    (↑(Real.sqrt x) : ℂ) * (↑(Real.sqrt x) : ℂ) = (↑x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma h2_020_pauliStinespring_isIsometry_00 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((pauliStinespring p).conjTranspose * pauliStinespring p) 0 0 = 1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    pauliStinespring, Matrix.of_apply]
  simp
  have ha : (↑(Real.sqrt (1 - 3 / 4 * p)) : ℂ) * ↑(Real.sqrt (1 - 3 / 4 * p)) =
      1 - 3 / 4 * (p : ℂ) := by
    rw [h2_019_sqrt_mul_self_c (by linarith)]
    push_cast
    ring
  have hp : (↑(Real.sqrt p) : ℂ) * ↑(Real.sqrt p) = (p : ℂ) := h2_019_sqrt_mul_self_c hp0
  have h4 : (↑(Real.sqrt 4) : ℂ) = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [h4]
  linear_combination ha + 3 / 4 * hp - (↑(Real.sqrt p) : ℂ) ^ 2 / 4 * Complex.I_mul_I

private lemma h2_021_pauliStinespring_isIsometry_01 (p : ℝ) :
    ((pauliStinespring p).conjTranspose * pauliStinespring p) 0 1 = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    pauliStinespring, Matrix.of_apply]
  simp

private lemma h2_022_pauliStinespring_isIsometry_10 (p : ℝ) :
    ((pauliStinespring p).conjTranspose * pauliStinespring p) 1 0 = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    pauliStinespring, Matrix.of_apply]
  simp

private lemma h2_023_pauliStinespring_isIsometry_11 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((pauliStinespring p).conjTranspose * pauliStinespring p) 1 1 = 1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    pauliStinespring, Matrix.of_apply]
  simp
  have ha : (↑(Real.sqrt (1 - 3 / 4 * p)) : ℂ) * ↑(Real.sqrt (1 - 3 / 4 * p)) =
      1 - 3 / 4 * (p : ℂ) := by
    rw [h2_019_sqrt_mul_self_c (by linarith)]
    push_cast
    ring
  have hp : (↑(Real.sqrt p) : ℂ) * ↑(Real.sqrt p) = (p : ℂ) := h2_019_sqrt_mul_self_c hp0
  have h4 : (↑(Real.sqrt 4) : ℂ) = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [h4]
  linear_combination ha + 3 / 4 * hp - (↑(Real.sqrt p) : ℂ) ^ 2 / 4 * Complex.I_mul_I

private lemma h2_024_pauliStinespring_isIsometry {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsIsometry (pauliStinespring p) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.one_apply] using h2_020_pauliStinespring_isIsometry_00 hp0 hp1
  · simpa [Matrix.one_apply] using h2_021_pauliStinespring_isIsometry_01 p
  · simpa [Matrix.one_apply] using h2_022_pauliStinespring_isIsometry_10 p
  · simpa [Matrix.one_apply] using h2_023_pauliStinespring_isIsometry_11 hp0 hp1

private lemma h2_025_krausBlock_0 (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) (i, 0) (j, 0) =
      (↑(Real.sqrt (1 - 3 / 4 * p)) : ℂ) * ↑(Real.sqrt (1 - 3 / 4 * p)) * ρ i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring] <;> ring

private lemma h2_026_krausBlock_1 (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) (i, 1) (j, 1) =
      (↑(Real.sqrt (p / 4)) : ℂ) * ↑(Real.sqrt (p / 4)) * ρ (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring] <;> ring

private lemma h2_027_krausBlock_2 (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) (i, 2) (j, 2) =
      (if i = j then (1 : ℂ) else -1) *
        ((↑(Real.sqrt (p / 4)) : ℂ) * ↑(Real.sqrt (p / 4)) * ρ (1 - i) (1 - j)) := by
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring]
    linear_combination -((↑(Real.sqrt p) : ℂ) * (↑(Real.sqrt 4) : ℂ)⁻¹) ^ 2 * ρ 1 1 * Complex.I_mul_I
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring]
    linear_combination ((↑(Real.sqrt p) : ℂ) * (↑(Real.sqrt 4) : ℂ)⁻¹) ^ 2 * ρ 1 0 * Complex.I_mul_I
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring]
    linear_combination ((↑(Real.sqrt p) : ℂ) * (↑(Real.sqrt 4) : ℂ)⁻¹) ^ 2 * ρ 0 1 * Complex.I_mul_I
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring]
    linear_combination -((↑(Real.sqrt p) : ℂ) * (↑(Real.sqrt 4) : ℂ)⁻¹) ^ 2 * ρ 0 0 * Complex.I_mul_I

private lemma h2_028_krausBlock_3 (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) (i, 3) (j, 3) =
      (if i = j then (1 : ℂ) else -1) *
        ((↑(Real.sqrt (p / 4)) : ℂ) * ↑(Real.sqrt (p / 4)) * ρ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      pauliStinespring] <;> ring

private lemma h2_029_partialTraceB_pauliStinespring {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    partialTraceB (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) =
      depolChannelB p ρ := by
  have ha : (↑(Real.sqrt (1 - 3 / 4 * p)) : ℂ) * ↑(Real.sqrt (1 - 3 / 4 * p)) =
      1 - 3 / 4 * (p : ℂ) := by
    rw [h2_019_sqrt_mul_self_c (by linarith)]
    push_cast
    ring
  have hb : (↑(Real.sqrt (p / 4)) : ℂ) * ↑(Real.sqrt (p / 4)) = (p : ℂ) / 4 := by
    rw [h2_019_sqrt_mul_self_c (by linarith)]
    push_cast
    ring
  have htr : ρ 0 0 + ρ 1 1 = 1 := by
    have h := hρ.2.2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    exact h
  ext i j
  simp only [partialTraceB, Matrix.of_apply, Fin.sum_univ_four,
    h2_025_krausBlock_0, h2_026_krausBlock_1, h2_027_krausBlock_2, h2_028_krausBlock_3, ha, hb,
    depolChannelB, maxMixedB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fintype.card_fin]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (p : ℂ) / 2 * htr
  · ring
  · ring
  · linear_combination (p : ℂ) / 2 * htr

private lemma h2_030_qp_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < (1 - p) * q + p / 2 := by
  nlinarith

private lemma h2_031_qp_lt_one {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * q + p / 2 < 1 := by
  nlinarith

private lemma h2_032_rp_bounds {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -1 ≤ (1 - p) * r ∧ (1 - p) * r ≤ 1 := by
  constructor <;> nlinarith

private lemma h2_033_modEnergy_defect_formula {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(1 / 2 : ℝ) * Real.log (q * (1 - q)) -
      (-(1 / 2 : ℝ) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)))) =
    (1 / 2 : ℝ) * Real.log ((((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) /
      (q * (1 - q))) := by
  have hq_prod : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hqp0 : 0 < (1 - p) * q + p / 2 := h2_030_qp_pos hq0 hq1 hp0 hp1
  have hqp1 : (1 - p) * q + p / 2 < 1 := h2_031_qp_lt_one hq0 hq1 hp0 hp1
  have hqp_prod : 0 < ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) :=
    mul_pos hqp0 (by linarith)
  rw [Real.log_div (ne_of_gt hqp_prod) (ne_of_gt hq_prod)]
  ring

private lemma h2_034_qRelEntropy_cohState_diagRefState_algebra {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (h : ℝ) :
    -(1 / 2 : ℝ) * Real.log (q * (1 - q)) - h =
    -(1 / 2 : ℝ) * Real.log (4 * q * (1 - q)) + (Real.log 2 - h) := by
  have hq_prod : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have h4 : (4 : ℝ) * q * (1 - q) = (2 : ℝ) ^ 2 * (q * (1 - q)) := by ring
  rw [h4, Real.log_mul (by norm_num) (ne_of_gt hq_prod), Real.log_pow]
  push_cast
  ring

private lemma h2_035_jlms_gap_algebra {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 hp_ent : ℝ) :
    ((-(1 / 2 : ℝ) * Real.log (q * (1 - q)) - h0) -
      (-(1 / 2 : ℝ) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) - hp_ent)) =
    (1 / 2 : ℝ) * Real.log ((((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) /
      (q * (1 - q))) + (hp_ent - h0) := by
  have hmod := h2_033_modEnergy_defect_formula hq0 hq1 hp0 hp1
  linarith

private lemma h2_036_binaryEntropy_strictAntiOn :
    StrictAntiOn binaryEntropy (Set.Icc (1 / 2 : ℝ) 1) := by
  have hcont : ContinuousOn binaryEntropy (Set.Icc (1 / 2 : ℝ) 1) := by
    have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (h1.add h2).neg.continuousOn
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1) hcont
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have h1x : 1 - x < x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
    have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne')
    convert h using 1
    rw [one_mul, mul_inv_cancel₀ hx0.ne']
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    convert h using 1
    rw [zero_sub]
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hx1.ne').comp x hd_sub
    have h := hd_sub.mul hlog
    convert h using 1
    have hmul : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hx1.ne'
    linear_combination hmul
  have hd : HasDerivAt binaryEntropy (Real.log (1 - x) - Real.log x) x := by
    have h : HasDerivAt (fun t : ℝ => -(t * Real.log t + (1 - t) * Real.log (1 - t)))
        (-((Real.log x + 1) + -(Real.log (1 - x) + 1))) x := (hd1.add hd2).neg
    have h' : HasDerivAt binaryEntropy (-((Real.log x + 1) + -(Real.log (1 - x) + 1))) x := h
    convert h' using 1
    ring
  rw [hd.deriv]
  linarith [Real.log_lt_log hx1 h1x]

private lemma h2_037_binaryEntropy_jump_pos {r p : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2) := by
  have ha : (1 + (1 - p) * r) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> nlinarith
  have hb : (1 + r) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> nlinarith
  have hlt : (1 + (1 - p) * r) / 2 < (1 + r) / 2 := by nlinarith
  linarith [h2_036_binaryEntropy_strictAntiOn ha hb hlt]

private lemma h2_038_trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace = ∑ i, (hA.eigenvalues i : ℂ) := by
  have hspec := hA.spectral_theorem
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hu, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

private lemma h2_039_vnEntropy_cohState {r : ℝ} (hρ : (cohState r).IsHermitian) :
    vnEntropy (cohState r) hρ = binaryEntropy ((1 + r) / 2) := by
  have htr_c : (cohState r).trace = (1 : ℂ) := by
    rw [Matrix.trace_fin_two]
    simp [cohState]
    norm_num
  have htr_ev := h2_038_trace_eq_sum_eigenvalues hρ
  rw [htr_c, Fin.sum_univ_two] at htr_ev
  have hsum : hρ.eigenvalues 0 + hρ.eigenvalues 1 = 1 := by
    have h := congr_arg Complex.re htr_ev.symm
    simpa using h
  have hdet_c : (cohState r).det = (((1 + r) / 2 * ((1 - r) / 2) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp [cohState]
    ring
  have hdet_ev := hρ.det_eq_prod_eigenvalues
  rw [hdet_c, Fin.prod_univ_two] at hdet_ev
  have hprod : hρ.eigenvalues 0 * hρ.eigenvalues 1 = (1 + r) / 2 * ((1 - r) / 2) := by
    have h := congr_arg Complex.re hdet_ev.symm
    simpa [RCLike.ofReal_eq_complex_ofReal] using h
  have hquad : (hρ.eigenvalues 0 - (1 + r) / 2) * (hρ.eigenvalues 0 - (1 - r) / 2) = 0 := by
    linear_combination hρ.eigenvalues 0 * hsum - hprod
  have h1sub : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
  unfold vnEntropy binaryEntropy
  rw [Fin.sum_univ_two, h1sub]
  rcases mul_eq_zero.mp hquad with h0 | h0
  · have he0 : hρ.eigenvalues 0 = (1 + r) / 2 := by linarith
    have he1 : hρ.eigenvalues 1 = (1 - r) / 2 := by linarith
    rw [he0, he1]
  · have he0 : hρ.eigenvalues 0 = (1 - r) / 2 := by linarith
    have he1 : hρ.eigenvalues 1 = (1 + r) / 2 := by linarith
    rw [he0, he1]
    ring

private lemma h2_040_part1_exact :
    ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      IsIsometry (pauliStinespring p) ∧
        ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ), IsDensityMatrix ρ →
          partialTraceB (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) =
            depolChannelB p ρ ∧
          IsDensityMatrix (depolChannelB p ρ) :=
  fun _ hp0 hp1 =>
    ⟨h2_024_pauliStinespring_isIsometry hp0 hp1,
     fun _ hρ => ⟨h2_029_partialTraceB_pauliStinespring hp0 hp1 hρ,
                  h2_008_depolChannel_isDensityMatrix hp0 hp1 hρ⟩⟩

private lemma h2_041_benchmark_p1_5x :
    5 * (1 / 2 *
      Real.log
        (((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2) * (1 - ((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
    binaryEntropy ((1 + (1 - 1 / 4) * 1) / 2) - binaryEntropy ((1 + 1) / 2) := by
  have h1 : (((1 - 1 / 4 : ℝ) * (3 / 4) + 1 / 4 / 2) *
      (1 - ((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2)) / (3 / 4 * (1 - 3 / 4))) = 55 / 48 := by norm_num
  have h2 : (1 + (1 - 1 / 4 : ℝ) * 1) / 2 = 7 / 8 := by norm_num
  have h3 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, h3, h2_015_binaryEntropy_one, sub_zero]
  unfold binaryEntropy
  have h4 : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
  rw [h4, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
  have hpow : (55 / 48 : ℝ) ^ (20 : ℕ) < (8 : ℝ) ^ (8 : ℕ) / (7 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma h2_042_benchmark_p2_5x :
    5 * (1 / 2 *
      Real.log
        (((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2) * (1 - ((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
    binaryEntropy ((1 + (1 - 1 / 2) * 1) / 2) - binaryEntropy ((1 + 1) / 2) := by
  have h1 : (((1 - 1 / 2 : ℝ) * (3 / 4) + 1 / 2 / 2) *
      (1 - ((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2)) / (3 / 4 * (1 - 3 / 4))) = 5 / 4 := by norm_num
  have h2 : (1 + (1 - 1 / 2 : ℝ) * 1) / 2 = 3 / 4 := by norm_num
  have h3 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, h3, h2_015_binaryEntropy_one, sub_zero]
  unfold binaryEntropy
  have h4 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [h4, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
  have hpow : (5 / 4 : ℝ) ^ (10 : ℕ) < (4 : ℝ) ^ (4 : ℕ) / (3 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma h2_043_part4_exact :
    5 * (1 / 2 *
      Real.log
        (((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2) * (1 - ((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 1 / 4) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    5 * (1 / 2 *
      Real.log
        (((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2) * (1 - ((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 1 / 2) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    4 * (1 / 2 *
      Real.log
        (((1 - 3 / 4) * (3 / 4) + 3 / 4 / 2) * (1 - ((1 - 3 / 4) * (3 / 4) + 3 / 4 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 3 / 4) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    binaryEntropy ((1 + (1 - 1) * 1) / 2) - binaryEntropy ((1 + 1) / 2) = Real.log 2 ∧
    4 * (1 / 2 * Real.log (4 / 3)) < Real.log 2 := by
  refine ⟨h2_041_benchmark_p1_5x, h2_042_benchmark_p2_5x, ?_, ?_, ?_⟩
  · have h1 : (((1 - 3 / 4 : ℝ) * (3 / 4) + 3 / 4 / 2) *
        (1 - ((1 - 3 / 4) * (3 / 4) + 3 / 4 / 2)) / (3 / 4 * (1 - 3 / 4))) = 21 / 16 := by norm_num
    have h2 : (1 + (1 - 3 / 4 : ℝ) * 1) / 2 = 5 / 8 := by norm_num
    have h3 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    rw [h1, h2, h3]
    exact h2_017_benchmark_p3
  · have h2 : (1 + (1 - 1 : ℝ) * 1) / 2 = 1 / 2 := by norm_num
    have h3 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    rw [h2, h3, h2_016_binaryEntropy_half, h2_015_binaryEntropy_one, sub_zero]
  · have h := h2_018_benchmark_p4
    rw [h2_016_binaryEntropy_half, h2_015_binaryEntropy_one, sub_zero] at h
    exact h


-- Spectral intertwining and continuous phase-diagram proofs
private lemma h2_044_spectral_intertwine {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {W : Matrix n J ℂ} (hW : W.conjTranspose * W = 1)
    {d : J → ℝ}
    (hMW : M = W * Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose)
    (f : ℝ → ℝ) :
    Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) *
        ((hM.eigenvectorUnitary : Matrix n n ℂ).conjTranspose * W) =
      ((hM.eigenvectorUnitary : Matrix n n ℂ).conjTranspose * W) *
        Matrix.diagonal (fun j => (f (d j) : ℂ)) := by
  let Q : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  have hQQ : Q.conjTranspose * Q = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hspec : M = Q * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * Q.conjTranspose := by
    have h := hM.spectral_theorem
    simpa [Q, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  have hinter : Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (Q.conjTranspose * W) =
      (Q.conjTranspose * W) * Matrix.diagonal (fun j => (d j : ℂ)) := by
    have h1 : Q.conjTranspose * M * W =
        Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (Q.conjTranspose * W) := by
      conv_lhs => rw [hspec]
      calc Q.conjTranspose * (Q * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * Q.conjTranspose) * W
          = (Q.conjTranspose * Q) * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (Q.conjTranspose * W) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (Q.conjTranspose * W) := by
            rw [hQQ, Matrix.one_mul]
    have h2 : Q.conjTranspose * M * W = (Q.conjTranspose * W) * Matrix.diagonal (fun j => (d j : ℂ)) := by
      conv_lhs => rw [hMW]
      calc Q.conjTranspose * (W * Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose) * W
          = (Q.conjTranspose * W) * Matrix.diagonal (fun j => (d j : ℂ)) * (W.conjTranspose * W) := by
            simp only [Matrix.mul_assoc]
        _ = (Q.conjTranspose * W) * Matrix.diagonal (fun j => (d j : ℂ)) := by
            rw [hW, Matrix.mul_one]
    exact h1.symm.trans h2
  ext a j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hT : (Q.conjTranspose * W) a j = 0
  · simp only [Q] at hT
    rw [hT, mul_zero, zero_mul]
  · have hij := congr_fun (congr_fun hinter a) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hval : (hM.eigenvalues a : ℂ) = (d j : ℂ) := by
      apply mul_right_cancel₀ hT
      simpa [mul_comm] using hij
    have hvalR : hM.eigenvalues a = d j := Complex.ofReal_injective hval
    rw [hvalR, mul_comm]

private lemma h2_045_spectral_trace_eq {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {W : Matrix n J ℂ} (hW : W.conjTranspose * W = 1)
    {d : J → ℝ}
    (hMW : M = W * Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ a, f (hM.eigenvalues a) = ∑ j, f (d j) := by
  let Q : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  let T : Matrix n J ℂ := Q.conjTranspose * W
  have hQQ : Q.conjTranspose * Q = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hQQ' : Q * Q.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hTT : T.conjTranspose * T = 1 := by
    calc T.conjTranspose * T
        = W.conjTranspose * (Q * Q.conjTranspose) * W := by
          simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = W.conjTranspose * W := by rw [hQQ', Matrix.mul_one]
      _ = 1 := hW
  have hspec : M = Q * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * Q.conjTranspose := by
    have h := hM.spectral_theorem
    simpa [Q, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  have hdiag : Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) =
      T * Matrix.diagonal (fun j => (d j : ℂ)) * T.conjTranspose := by
    have h1 : Q.conjTranspose * M * Q = Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) := by
      conv_lhs => rw [hspec]
      calc Q.conjTranspose * (Q * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * Q.conjTranspose) * Q
          = (Q.conjTranspose * Q) * Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (Q.conjTranspose * Q) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) := by
            rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    have h2 : Q.conjTranspose * M * Q = T * Matrix.diagonal (fun j => (d j : ℂ)) * T.conjTranspose := by
      conv_lhs => rw [hMW]
      simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    exact h1.symm.trans h2
  have hdiag_proj : Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) * (T * T.conjTranspose) =
      Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) := by
    conv_lhs => rw [hdiag]
    calc (T * Matrix.diagonal (fun j => (d j : ℂ)) * T.conjTranspose) * (T * T.conjTranspose)
        = T * Matrix.diagonal (fun j => (d j : ℂ)) * (T.conjTranspose * T) * T.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = T * Matrix.diagonal (fun j => (d j : ℂ)) * T.conjTranspose := by
          rw [hTT, Matrix.mul_one]
      _ = Matrix.diagonal (fun a => (hM.eigenvalues a : ℂ)) := hdiag.symm
  have hdiag_f : Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * (T * T.conjTranspose) =
      Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) := by
    ext a b
    simp only [Matrix.diagonal_mul]
    by_cases h0 : hM.eigenvalues a = 0
    · simp [Matrix.diagonal_apply, h0, hf0]
    · have hab := congr_fun (congr_fun hdiag_proj a) b
      simp only [Matrix.diagonal_mul] at hab
      have h0c : (hM.eigenvalues a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      have hTTab : (T * T.conjTranspose) a b = (if a = b then 1 else 0) := by
        apply mul_left_cancel₀ h0c
        simpa [Matrix.diagonal_apply] using hab
      simp [Matrix.diagonal_apply, hTTab]
  have hinter : Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * T =
      T * Matrix.diagonal (fun j => (f (d j) : ℂ)) :=
    h2_044_spectral_intertwine hM hW hMW f
  have htr : (Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ))).trace =
      (Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
    calc (Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ))).trace
        = (Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * (T * T.conjTranspose)).trace := by
          rw [hdiag_f]
      _ = ((Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * T) * T.conjTranspose).trace := by
          rw [← Matrix.mul_assoc]
      _ = ((T * Matrix.diagonal (fun j => (f (d j) : ℂ))) * T.conjTranspose).trace := by
          rw [hinter]
      _ = (T.conjTranspose * (T * Matrix.diagonal (fun j => (f (d j) : ℂ)))).trace := by
          rw [Matrix.trace_mul_comm]
      _ = ((T.conjTranspose * T) * Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
          rw [← Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
          rw [hTT, Matrix.one_mul]
  simp only [Matrix.trace_diagonal] at htr
  exact Complex.ofReal_injective (by simpa using htr)

private lemma h2_046_spectral_bilinear_trace {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {W : Matrix n J ℂ} (hW : W.conjTranspose * W = 1)
    {d : J → ℝ}
    (hMW : M = W * Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose)
    (f : ℝ → ℝ) (R : Matrix J J ℂ) :
    ((W * R * W.conjTranspose) *
      ((hM.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) *
        (hM.eigenvectorUnitary : Matrix n n ℂ).conjTranspose)).trace =
    (R * Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
  let Q : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  let T : Matrix n J ℂ := Q.conjTranspose * W
  have hQQ' : Q * Q.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hTT : T.conjTranspose * T = 1 := by
    calc T.conjTranspose * T
        = W.conjTranspose * (Q * Q.conjTranspose) * W := by
          simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = W.conjTranspose * W := by rw [hQQ', Matrix.mul_one]
      _ = 1 := hW
  have hinter : Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * T =
      T * Matrix.diagonal (fun j => (f (d j) : ℂ)) :=
    h2_044_spectral_intertwine hM hW hMW f
  calc ((W * R * W.conjTranspose) *
        (Q * Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * Q.conjTranspose)).trace
      = (Q.conjTranspose * ((W * R * W.conjTranspose) *
          (Q * Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ))))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (T * (R * T.conjTranspose * Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)))).trace := by
        congr 1
        simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((R * T.conjTranspose * Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ))) * T).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (R * T.conjTranspose * (Matrix.diagonal (fun a => (f (hM.eigenvalues a) : ℂ)) * T)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (R * (T.conjTranspose * T) * Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
        rw [hinter]
        simp only [Matrix.mul_assoc]
    _ = (R * Matrix.diagonal (fun j => (f (d j) : ℂ))).trace := by
        rw [hTT, Matrix.mul_one]

private lemma h2_047_kron_spectral {H_bulk H_A H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    (U : Matrix H_A (H_bulk × H_χ) ℂ) (hU : IsIsometry U)
    {ρ : Matrix H_bulk H_bulk ℂ} (hρ : ρ.IsHermitian) :
    let V : Matrix H_bulk H_bulk ℂ := (hρ.eigenvectorUnitary : Matrix H_bulk H_bulk ℂ)
    let W : Matrix H_A (H_bulk × H_χ) ℂ := U * kronMat V (1 : Matrix H_χ H_χ ℂ)
    W.conjTranspose * W = 1 ∧
    U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose =
      W * Matrix.diagonal (fun p : H_bulk × H_χ => ((hρ.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) *
        W.conjTranspose := by
  intro V W
  have hVV : V.conjTranspose * V = 1 := by
    have h := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hspec : ρ = V * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * V.conjTranspose := by
    have h := hρ.spectral_theorem
    simpa [V, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  have hk_mul : ∀ (A B : Matrix H_bulk H_bulk ℂ) (C D : Matrix H_χ H_χ ℂ),
      kronMat A C * kronMat B D = kronMat (A * B) (C * D) := by
    intro A B C D
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => by ring))
  have hk_ct : ∀ (A : Matrix H_bulk H_bulk ℂ) (C : Matrix H_χ H_χ ℂ),
      (kronMat A C).conjTranspose = kronMat A.conjTranspose C.conjTranspose := by
    intro A C
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, star_mul']
  have hk_one : kronMat (1 : Matrix H_bulk H_bulk ℂ) (1 : Matrix H_χ H_χ ℂ) = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [kronMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hW : W.conjTranspose * W = 1 := by
    calc W.conjTranspose * W
        = (kronMat V 1).conjTranspose * (U.conjTranspose * U) * kronMat V 1 := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = kronMat V.conjTranspose 1 * kronMat V 1 := by
          rw [hU, Matrix.mul_one, hk_ct, Matrix.conjTranspose_one]
      _ = kronMat (V.conjTranspose * V) (1 * 1) := hk_mul _ _ _ _
      _ = 1 := by rw [hVV, Matrix.one_mul, hk_one]
  refine ⟨hW, ?_⟩
  have hk_diag : kronMat (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))) (maxMixedB H_χ) =
      Matrix.diagonal (fun p : H_bulk × H_χ => ((hρ.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [kronMat, maxMixedB, Matrix.of_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁
    · subst h1
      by_cases h2 : i₂ = j₂
      · subst h2
        simp [div_eq_mul_inv]
      · simp [h2]
    · simp [h1]
  have hk_eq : kronMat ρ (maxMixedB H_χ) =
      kronMat V 1 *
        Matrix.diagonal (fun p : H_bulk × H_χ => ((hρ.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) *
        (kronMat V 1).conjTranspose := by
    rw [← hk_diag, hk_ct, Matrix.conjTranspose_one, hk_mul, hk_mul, Matrix.one_mul, Matrix.mul_one, ← hspec]
  calc U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose
      = U * (kronMat V 1 *
          Matrix.diagonal (fun p : H_bulk × H_χ => ((hρ.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) *
          (kronMat V 1).conjTranspose) * U.conjTranspose := by rw [hk_eq]
    _ = W * Matrix.diagonal (fun p : H_bulk × H_χ => ((hρ.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) *
          W.conjTranspose := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma h2_048_trace_diag_conj_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ Q : Matrix n n ℂ) (f : n → ℝ) :
    (ρ * (Q * Matrix.diagonal (fun a => (f a : ℂ)) * Q.conjTranspose)).trace =
      ∑ a, (Q.conjTranspose * ρ * Q) a a * (f a : ℂ) := by
  calc (ρ * (Q * Matrix.diagonal (fun a => (f a : ℂ)) * Q.conjTranspose)).trace
      = (Q.conjTranspose * (ρ * (Q * Matrix.diagonal (fun a => (f a : ℂ))))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((Q.conjTranspose * ρ * Q) * Matrix.diagonal (fun a => (f a : ℂ))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ∑ a, (Q.conjTranspose * ρ * Q) a a * (f a : ℂ) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

private lemma h2_049_isDensityMatrix_isometry_kron_maxMixed {H_bulk H_A H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    {U : Matrix H_A (H_bulk × H_χ) ℂ} (hU : IsIsometry U)
    {ρ : Matrix H_bulk H_bulk ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose) := by
  obtain ⟨hρ_herm, hρ_psd, hρ_tr⟩ := hρ
  have hspec := h2_047_kron_spectral U hU hρ_herm
  set V : Matrix H_bulk H_bulk ℂ := (hρ_herm.eigenvectorUnitary : Matrix H_bulk H_bulk ℂ)
  set W : Matrix H_A (H_bulk × H_χ) ℂ := U * kronMat V (1 : Matrix H_χ H_χ ℂ)
  have hD_herm : (Matrix.diagonal (fun p : H_bulk × H_χ =>
      ((hρ_herm.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ))).conjTranspose =
      Matrix.diagonal (fun p : H_bulk × H_χ =>
        ((hρ_herm.eigenvalues p.1 / (Fintype.card H_χ : ℝ) : ℝ) : ℂ)) := by
    ext p q
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  have hA_herm : (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).IsHermitian := by
    rw [Matrix.IsHermitian, hspec.2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm, Matrix.mul_assoc]
  have hA_psd : ∀ (x : H_A → ℂ),
      0 ≤ (star x ⬝ᵥ (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).mulVec x).re := by
    intro x
    let y : H_bulk × H_χ → ℂ := U.conjTranspose.mulVec x
    let v : H_bulk × H_χ → ℂ := (kronMat ρ (maxMixedB H_χ)).mulVec y
    have h1 : star x ⬝ᵥ (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).mulVec x =
        star y ⬝ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change star x ⬝ᵥ U.mulVec v = star y ⬝ᵥ v
      simp only [y, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ => by ring))
    have hquad : star x ⬝ᵥ (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).mulVec x =
        Complex.ofReal ((Fintype.card H_χ : ℝ)⁻¹) *
          ∑ k : H_χ, (star (fun i : H_bulk => y (i, k)) ⬝ᵥ ρ.mulVec (fun i : H_bulk => y (i, k))) := by
      rw [h1]
      simp only [v, dotProduct, Matrix.mulVec, kronMat, maxMixedB, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.star_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hinner : ∑ j : H_bulk, ∑ k' : H_χ,
          ρ i j * ((((Fintype.card H_χ : ℝ) : ℂ)⁻¹) * (if k = k' then 1 else 0)) * y (j, k') =
          Complex.ofReal ((Fintype.card H_χ : ℝ)⁻¹) * ∑ j : H_bulk, ρ i j * y (j, k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Complex.ofReal_inv]
        ring
      rw [hinner]
      ring
    rw [hquad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun k _ => hρ_psd (fun i => y (i, k))))
  have hA_tr : (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).trace = 1 := by
    have hN : (Fintype.card H_χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).trace
        = (U.conjTranspose * (U * kronMat ρ (maxMixedB H_χ))).trace := Matrix.trace_mul_comm _ _
      _ = ((U.conjTranspose * U) * kronMat ρ (maxMixedB H_χ)).trace := by rw [← Matrix.mul_assoc]
      _ = (kronMat ρ (maxMixedB H_χ)).trace := by rw [hU, Matrix.one_mul]
      _ = ∑ p : H_bulk × H_χ, ρ p.1 p.1 * (Fintype.card H_χ : ℂ)⁻¹ := by
          simp [Matrix.trace, Matrix.diag, kronMat, maxMixedB]
      _ = (∑ i : H_bulk, ρ i i) * ((Fintype.card H_χ : ℂ) * (Fintype.card H_χ : ℂ)⁻¹) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ρ.trace * 1 := by rw [mul_inv_cancel₀ hN]; rfl
      _ = 1 := by rw [hρ_tr, mul_one]
  exact ⟨hA_herm, hA_psd, hA_tr⟩

private lemma h2_050_quad_eq_conj_diag {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (a : n) :
    ((hσ.eigenvectorUnitary : Matrix n n ℂ).conjTranspose * ρ *
      (hσ.eigenvectorUnitary : Matrix n n ℂ)) a a =
    ∑ x₁, ∑ x₂, star ((hσ.eigenvectorBasis a).ofLp x₁) * ρ x₁ x₂ *
      (hσ.eigenvectorBasis a).ofLp x₂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma h2_051_modEnergy_eq_neg_re_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) :
    modEnergyB ρ σ hσ =
      -(∑ a, ((hσ.eigenvectorUnitary : Matrix n n ℂ).conjTranspose * ρ *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) a a * (Real.log (hσ.eigenvalues a) : ℂ)).re := by
  unfold modEnergyB
  rw [Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [h2_050_quad_eq_conj_diag ρ hσ a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm]

private lemma h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropyB ρ σ hρ hσ = modEnergyB ρ σ hσ - vnEntropy ρ hρ := by
  unfold qRelEntropyB modEnergyB vnEntropy
  have hmain :
      ∑ i, ∑ j,
        Complex.normSq (∑ k, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) *
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j) =
      ∑ j, Real.log (hσ.eigenvalues j) *
        (∑ x₁, ∑ x₂, star ((hσ.eigenvectorBasis j).ofLp x₁) * ρ x₁ x₂ *
          (hσ.eigenvectorBasis j).ofLp x₂).re := by
    let U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ)
    let Q : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ)
    have hspec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U.conjTranspose := by
      have h := hρ.spectral_theorem
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
    have hquad : ∀ j : n,
        (∑ x₁, ∑ x₂, star ((hσ.eigenvectorBasis j).ofLp x₁) * ρ x₁ x₂ *
          (hσ.eigenvectorBasis j).ofLp x₂).re =
        ∑ i, Complex.normSq (∑ k, star ((hρ.eigenvectorBasis i).ofLp k) *
          (hσ.eigenvectorBasis j).ofLp k) * hρ.eigenvalues i := by
      intro j
      have h1 : (∑ x₁, ∑ x₂, star ((hσ.eigenvectorBasis j).ofLp x₁) * ρ x₁ x₂ *
          (hσ.eigenvectorBasis j).ofLp x₂) = (Q.conjTranspose * ρ * Q) j j :=
        (h2_050_quad_eq_conj_diag ρ hσ j).symm
      rw [h1]
      have h2 : (Q.conjTranspose * ρ * Q) j j =
          ∑ i, (Complex.normSq ((U.conjTranspose * Q) i j) : ℂ) * (hρ.eigenvalues i : ℂ) := by
        conv_lhs => rw [hspec]
        let M : Matrix n n ℂ := U.conjTranspose * Q
        have hassoc : Q.conjTranspose * (U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
            U.conjTranspose) * Q =
            (M.conjTranspose * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))) * M := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hassoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        have hnsq : star (M i j) * M i j = (Complex.normSq (M i j) : ℂ) := by
          rw [Complex.star_def]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
              Complex.normSq_apply]
            ring
          · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
            ring
        calc star (M i j) * (hρ.eigenvalues i : ℂ) * M i j
            = (star (M i j) * M i j) * (hρ.eigenvalues i : ℂ) := by ring
          _ = (Complex.normSq (M i j) : ℂ) * (hρ.eigenvalues i : ℂ) := by rw [hnsq]
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hUQ : (U.conjTranspose * Q) i j =
          ∑ k, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k := by
        simp only [U, Q, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [hUQ]
      simp [Complex.mul_re]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hquad j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hmain]
  ring

private lemma h2_053_vnEntropy_isometry_kron_maxMixed {H_bulk H_A H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    {U : Matrix H_A (H_bulk × H_χ) ℂ} (hU : IsIsometry U)
    {ρ : Matrix H_bulk H_bulk ℂ} (hρ : ρ.IsHermitian) (hρ_tr : ρ.trace = 1)
    (hρA : (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).IsHermitian) :
    vnEntropy (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose) hρA =
      vnEntropy ρ hρ + Real.log (Fintype.card H_χ : ℝ) := by
  have hspec := h2_047_kron_spectral U hU hρ
  have htr_eig : ∑ i, hρ.eigenvalues i = 1 := by
    have h := h2_038_trace_eq_sum_eigenvalues hρ
    rw [hρ_tr] at h
    exact Complex.ofReal_injective (by simpa using h.symm)
  have hN_pos : (0 : ℝ) < (Fintype.card H_χ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card H_χ : ℝ) ≠ 0 := hN_pos.ne'
  have hsum : ∑ a, hρA.eigenvalues a * Real.log (hρA.eigenvalues a) =
      (∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) - Real.log (Fintype.card H_χ : ℝ) := by
    have hst := h2_045_spectral_trace_eq hρA hspec.1 hspec.2 (fun x => x * Real.log x) (by simp)
    rw [hst, Fintype.sum_prod_type]
    have hterm : ∀ i : H_bulk,
        ∑ _k : H_χ, (hρ.eigenvalues i / (Fintype.card H_χ : ℝ)) *
          Real.log (hρ.eigenvalues i / (Fintype.card H_χ : ℝ)) =
        hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i * Real.log (Fintype.card H_χ : ℝ) := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases hi : hρ.eigenvalues i = 0
      · simp [hi]
      · rw [Real.log_div hi hN_ne]
        field_simp [hN_ne]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, htr_eig, one_mul]
  unfold vnEntropy
  try simp only [Finset.sum_neg_distrib]
  try simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma h2_054_modEnergy_isometry_kron_maxMixed {H_bulk H_A H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    {U : Matrix H_A (H_bulk × H_χ) ℂ} (hU : IsIsometry U)
    {ρ σ : Matrix H_bulk H_bulk ℂ} (hρ_tr : ρ.trace = 1)
    (hσ : σ.IsHermitian) (hσ_ne : ∀ i, hσ.eigenvalues i ≠ 0)
    (hσA : (U * kronMat σ (maxMixedB H_χ) * U.conjTranspose).IsHermitian) :
    modEnergyB (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose)
      (U * kronMat σ (maxMixedB H_χ) * U.conjTranspose) hσA =
      modEnergyB ρ σ hσ + Real.log (Fintype.card H_χ : ℝ) := by
  let V : Matrix H_bulk H_bulk ℂ := (hσ.eigenvectorUnitary : Matrix H_bulk H_bulk ℂ)
  let W : Matrix H_A (H_bulk × H_χ) ℂ := U * kronMat V (1 : Matrix H_χ H_χ ℂ)
  let R : Matrix (H_bulk × H_χ) (H_bulk × H_χ) ℂ := kronMat (V.conjTranspose * ρ * V) (maxMixedB H_χ)
  have hspec := h2_047_kron_spectral U hU hσ
  have hVV' : V * V.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hσ.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using h
  have hk_mul : ∀ (A B : Matrix H_bulk H_bulk ℂ) (C D : Matrix H_χ H_χ ℂ),
      kronMat A C * kronMat B D = kronMat (A * B) (C * D) := by
    intro A B C D
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => by ring))
  have hk_ct : ∀ (A : Matrix H_bulk H_bulk ℂ) (C : Matrix H_χ H_χ ℂ),
      (kronMat A C).conjTranspose = kronMat A.conjTranspose C.conjTranspose := by
    intro A C
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, star_mul']
  have hρA_eq : U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose = W * R * W.conjTranspose := by
    have hmid : kronMat V 1 * R * (kronMat V 1).conjTranspose = kronMat ρ (maxMixedB H_χ) := by
      rw [hk_ct, Matrix.conjTranspose_one, hk_mul, hk_mul, Matrix.one_mul, Matrix.mul_one]
      congr 1
      calc V * (V.conjTranspose * ρ * V) * V.conjTranspose
          = (V * V.conjTranspose) * ρ * (V * V.conjTranspose) := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hVV', Matrix.one_mul, Matrix.mul_one]
    calc U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose
        = U * (kronMat V 1 * R * (kronMat V 1).conjTranspose) * U.conjTranspose := by rw [hmid]
      _ = W * R * W.conjTranspose := by simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hbilin := h2_046_spectral_bilinear_trace hσA hspec.1 hspec.2 Real.log R
  rw [← hρA_eq] at hbilin
  have hN_ne : (Fintype.card H_χ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNc_ne : (Fintype.card H_χ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs : (R * Matrix.diagonal (fun p : H_bulk × H_χ =>
      (Real.log (hσ.eigenvalues p.1 / (Fintype.card H_χ : ℝ)) : ℂ))).trace =
      (∑ i : H_bulk, (V.conjTranspose * ρ * V) i i * (Real.log (hσ.eigenvalues i) : ℂ)) -
        (Real.log (Fintype.card H_χ : ℝ) : ℂ) := by
    have htr_V : ∑ i : H_bulk, (V.conjTranspose * ρ * V) i i = 1 := by
      have h1 : (V.conjTranspose * ρ * V).trace = ρ.trace := by
        calc (V.conjTranspose * ρ * V).trace
            = (V * (V.conjTranspose * ρ)).trace := Matrix.trace_mul_comm _ _
          _ = ((V * V.conjTranspose) * ρ).trace := by rw [← Matrix.mul_assoc]
          _ = ρ.trace := by rw [hVV', Matrix.one_mul]
      rw [hρ_tr] at h1
      simpa [Matrix.trace, Matrix.diag] using h1
    calc (R * Matrix.diagonal (fun p : H_bulk × H_χ =>
            (Real.log (hσ.eigenvalues p.1 / (Fintype.card H_χ : ℝ)) : ℂ))).trace
        = ∑ p : H_bulk × H_χ, R p p * (Real.log (hσ.eigenvalues p.1 / (Fintype.card H_χ : ℝ)) : ℂ) := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      _ = ∑ i : H_bulk, ∑ _k : H_χ,
            ((V.conjTranspose * ρ * V) i i * (Fintype.card H_χ : ℂ)⁻¹) *
              (Real.log (hσ.eigenvalues i / (Fintype.card H_χ : ℝ)) : ℂ) := by
          rw [Fintype.sum_prod_type]
          simp [R, kronMat, maxMixedB]
      _ = ∑ i : H_bulk, (V.conjTranspose * ρ * V) i i *
            (Real.log (hσ.eigenvalues i / (Fintype.card H_χ : ℝ)) : ℂ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc (Fintype.card H_χ : ℂ) * (((V.conjTranspose * ρ * V) i i * (Fintype.card H_χ : ℂ)⁻¹) *
                (Real.log (hσ.eigenvalues i / (Fintype.card H_χ : ℝ)) : ℂ))
              = (V.conjTranspose * ρ * V) i i *
                ((Fintype.card H_χ : ℂ) * (Fintype.card H_χ : ℂ)⁻¹) *
                (Real.log (hσ.eigenvalues i / (Fintype.card H_χ : ℝ)) : ℂ) := by ring
            _ = (V.conjTranspose * ρ * V) i i *
                (Real.log (hσ.eigenvalues i / (Fintype.card H_χ : ℝ)) : ℂ) := by
                rw [mul_inv_cancel₀ hNc_ne, mul_one]
      _ = ∑ i : H_bulk, ((V.conjTranspose * ρ * V) i i * (Real.log (hσ.eigenvalues i) : ℂ) -
            (V.conjTranspose * ρ * V) i i * (Real.log (Fintype.card H_χ : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Real.log_div (hσ_ne i) hN_ne, Complex.ofReal_sub, mul_sub]
      _ = (∑ i : H_bulk, (V.conjTranspose * ρ * V) i i * (Real.log (hσ.eigenvalues i) : ℂ)) -
            (∑ i : H_bulk, (V.conjTranspose * ρ * V) i i) * (Real.log (Fintype.card H_χ : ℝ) : ℂ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i : H_bulk, (V.conjTranspose * ρ * V) i i * (Real.log (hσ.eigenvalues i) : ℂ)) -
            (Real.log (Fintype.card H_χ : ℝ) : ℂ) := by
          rw [htr_V, one_mul]
  have htr_eq :
      ∑ a, ((hσA.eigenvectorUnitary : Matrix H_A H_A ℂ).conjTranspose *
          (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose) *
          (hσA.eigenvectorUnitary : Matrix H_A H_A ℂ)) a a *
        (Real.log (hσA.eigenvalues a) : ℂ) =
      (∑ i : H_bulk, (V.conjTranspose * ρ * V) i i * (Real.log (hσ.eigenvalues i) : ℂ)) -
        (Real.log (Fintype.card H_χ : ℝ) : ℂ) := by
    rw [← h2_048_trace_diag_conj_eq_sum, hbilin, hrhs]
  have hre := congr_arg Complex.re htr_eq
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  rw [h2_051_modEnergy_eq_neg_re_sum _ hσA, h2_051_modEnergy_eq_neg_re_sum _ hσ]
  linarith

private lemma h2_055_qRelEntropy_isometry_kron_maxMixed {H_bulk H_A H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    {U : Matrix H_A (H_bulk × H_χ) ℂ} (hU : IsIsometry U)
    {ρ σ : Matrix H_bulk H_bulk ℂ} (hρ : ρ.IsHermitian) (hρ_tr : ρ.trace = 1)
    (hσ : σ.IsHermitian) (hσ_ne : ∀ i, hσ.eigenvalues i ≠ 0)
    (hρA : (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose).IsHermitian)
    (hσA : (U * kronMat σ (maxMixedB H_χ) * U.conjTranspose).IsHermitian) :
    qRelEntropyB (U * kronMat ρ (maxMixedB H_χ) * U.conjTranspose)
      (U * kronMat σ (maxMixedB H_χ) * U.conjTranspose) hρA hσA =
      qRelEntropyB ρ σ hρ hσ := by
  rw [h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy, h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy,
      h2_054_modEnergy_isometry_kron_maxMixed hU hρ_tr hσ hσ_ne hσA,
      h2_053_vnEntropy_isometry_kron_maxMixed hU hρ hρ_tr hρA]
  ring

private lemma h2_056_diagRefState_eq_diagonal (q : ℝ) :
    diagRefState q =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun j : Fin 2 => ((if j = 0 then q else 1 - q : ℝ) : ℂ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagRefState]

private lemma h2_057_diagRefState_eigenvalues_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hσ : (diagRefState q).IsHermitian) (a : Fin 2) :
    hσ.eigenvalues a ≠ 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (hσ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hQQ : Q.conjTranspose * Q = 1 := by
    have h := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hinter := h2_044_spectral_intertwine hσ (by simp) (h2_056_diagRefState_eq_diagonal q) id
  have hrow : ∃ j : Fin 2, Q.conjTranspose a j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congr_fun (congr_fun hQQ a) a
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ j : Fin 2, Q.conjTranspose a j * Q j a = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hall j, zero_mul])
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨j, hj⟩ := hrow
  have hij := congr_fun (congr_fun hinter a) j
  simp only [Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal, id_eq] at hij
  have hval : (hσ.eigenvalues a : ℂ) = ((if j = 0 then q else 1 - q : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hj
    simpa [Q, mul_comm] using hij
  have hvalR : hσ.eigenvalues a = if j = 0 then q else 1 - q := Complex.ofReal_injective hval
  rw [hvalR]
  split_ifs <;> linarith

private lemma h2_058_modEnergy_cohState_diagRefState {r q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hσ : (diagRefState q).IsHermitian) :
    modEnergyB (cohState r) (diagRefState q) hσ = -(1 / 2) * Real.log (q * (1 - q)) := by
  have hbilin := h2_046_spectral_bilinear_trace hσ (by simp) (h2_056_diagRefState_eq_diagonal q)
    Real.log (cohState r)
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hbilin
  have hrhs : (cohState r * Matrix.diagonal
      (fun j : Fin 2 => (Real.log (if j = 0 then q else 1 - q) : ℂ))).trace =
      (((1 / 2 : ℝ) * Real.log (q * (1 - q)) : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Fin.sum_univ_two, cohState]
    rw [Real.log_mul hq0.ne' (by linarith)]
    push_cast
    ring
  rw [hrhs] at hbilin
  have hsum : ∑ a, ((hσ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      cohState r * (hσ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) a a *
      (Real.log (hσ.eigenvalues a) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (q * (1 - q)) : ℝ) : ℂ) := by
    rw [← h2_048_trace_diag_conj_eq_sum, hbilin]
  have hre := congr_arg Complex.re hsum
  simp only [Complex.ofReal_re] at hre
  rw [h2_051_modEnergy_eq_neg_re_sum (cohState r) hσ]
  linarith

private lemma h2_059_depolChannel_cohState (p r : ℝ) :
    depolChannelB p (cohState r) = cohState ((1 - p) * r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [depolChannelB, cohState, maxMixedB] <;> ring

private lemma h2_060_depolChannel_diagRefState (p q : ℝ) :
    depolChannelB p (diagRefState q) = diagRefState ((1 - p) * q + p / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [depolChannelB, diagRefState, maxMixedB] <;> ring

private lemma h2_061_harlow_partialTraceB {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_Ac] [DecidableEq H_Ac] [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) (ρ : Matrix H_bulk H_bulk ℂ) :
    partialTraceB (harlowEncode code ρ) =
      code.U_A * kronMat ρ (maxMixedB H_χ) * code.U_A.conjTranspose := by
  rcases code with ⟨U_A, U_Ac, _hU_A, hU_Ac⟩
  have hAc : ∀ k k' : H_χ, ∑ b : H_Ac, star (U_Ac b k') * U_Ac b k = if k' = k then 1 else 0 := by
    intro k k'
    have h := congr_fun (congr_fun hU_Ac k') k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hsqrt : (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ) * (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ) =
      (Fintype.card H_χ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hstar_inv : star ((Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹) =
      (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ := by
    simp
  ext a a'
  simp only [partialTraceB, harlowEncode, harlowIsometry, kronMat, maxMixedB,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, one_div, Complex.ofReal_inv]
  simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', hstar_inv]
  calc ∑ b : H_Ac, ∑ j : H_bulk, ∑ k' : H_χ, ∑ i : H_bulk, ∑ k : H_χ,
        ((Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ * (U_A a (i, k) * U_Ac b k) * ρ i j) *
        ((Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ * (star (U_A a' (j, k')) * star (U_Ac b k')))
      = ∑ j : H_bulk, ∑ k' : H_χ, ∑ i : H_bulk, ∑ k : H_χ,
        ((Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ * (Real.sqrt (Fintype.card H_χ : ℝ) : ℂ)⁻¹ *
          U_A a (i, k) * ρ i j * star (U_A a' (j, k'))) *
        (∑ b : H_Ac, star (U_Ac b k') * U_Ac b k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k' _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
    _ = ∑ j : H_bulk, ∑ k' : H_χ, ∑ i : H_bulk, ∑ k : H_χ,
        U_A a (i, k) * (ρ i j * ((Fintype.card H_χ : ℂ)⁻¹ * (if k = k' then 1 else 0))) *
        star (U_A a' (j, k')) := by
          simp_rw [hAc]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k' _ =>
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))))
          by_cases hkk' : k' = k
          · subst hkk'
            simp only [↓reduceIte, mul_one]
            rw [← mul_inv, hsqrt]
            ring
          · have hkk : k ≠ k' := Ne.symm hkk'
            simp [hkk', hkk]

private theorem qteqec_thm_2_1_internal :
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      IsIsometry (pauliStinespring p) ∧
        ∀ (ρ : Matrix (Fin 2) (Fin 2) ℂ), IsDensityMatrix ρ →
          partialTraceB (pauliStinespring p * ρ * (pauliStinespring p).conjTranspose) =
            depolChannelB p ρ ∧
          IsDensityMatrix (depolChannelB p ρ)) ∧
    (∀ {H_A H_Ac H_χ : Type} [Fintype H_A] [DecidableEq H_A]
      [Fintype H_Ac] [DecidableEq H_Ac] [Fintype H_χ] [DecidableEq H_χ] [Nonempty H_χ]
      (code : HarlowHolographicCode (Fin 2) H_A H_Ac H_χ)
      (r q p : ℝ), 0 < r → r ≤ 1 → 0 < q → q < 1 → 0 ≤ p → p ≤ 1 →
      (q ≠ 1 / 2 → cohState r * diagRefState q ≠ diagRefState q * cohState r) ∧
      ∃ (hρ : IsDensityMatrix (cohState r))
        (hσ : IsDensityMatrix (diagRefState q))
        (hρA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannelB p (cohState r)))))
        (hσA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q))))),
        let q_p := (1 - p) * q + p / 2
        qRelEntropyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
            (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q))))
            hρA.1 hσA.1 =
          -(1 / 2) * Real.log (4 * q_p * (1 - q_p)) +
            (Real.log 2 - binaryEntropy ((1 + (1 - p) * r) / 2)) ∧
        modEnergyB (cohState r) (diagRefState q) hσ.1 -
          (modEnergyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
              (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) hσA.1 -
            Real.log (Fintype.card H_χ : ℝ)) =
          1 / 2 * Real.log (q_p * (1 - q_p) / (q * (1 - q))) ∧
        qRelEntropyB (cohState r) (diagRefState q) hρ.1 hσ.1 -
          qRelEntropyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
            (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) hρA.1 hσA.1 =
          1 / 2 * Real.log (q_p * (1 - q_p) / (q * (1 - q))) +
            (binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2))) ∧
    (∀ (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
      0 < binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2)) ∧
    (5 * (1 / 2 *
      Real.log
        (((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2) * (1 - ((1 - 1 / 4) * (3 / 4) + 1 / 4 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 1 / 4) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    5 * (1 / 2 *
      Real.log
        (((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2) * (1 - ((1 - 1 / 2) * (3 / 4) + 1 / 2 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 1 / 2) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    4 * (1 / 2 *
      Real.log
        (((1 - 3 / 4) * (3 / 4) + 3 / 4 / 2) * (1 - ((1 - 3 / 4) * (3 / 4) + 3 / 4 / 2)) /
          (3 / 4 * (1 - 3 / 4)))) <
      binaryEntropy ((1 + (1 - 3 / 4) * 1) / 2) - binaryEntropy ((1 + 1) / 2) ∧
    binaryEntropy ((1 + (1 - 1) * 1) / 2) - binaryEntropy ((1 + 1) / 2) = Real.log 2 ∧
    4 * (1 / 2 * Real.log (4 / 3)) < Real.log 2) := by
  refine ⟨h2_040_part1_exact, ?_, fun r p hr0 hr1 hp0 hp1 => h2_037_binaryEntropy_jump_pos hr0 hr1 hp0 hp1,
    h2_043_part4_exact⟩
  intro H_A H_Ac H_χ _ _ _ _ _ _ _ code r q p hr0 hr1 hq0 hq1 hp0 hp1
  refine ⟨fun hq_ne => h2_002_cohState_diagRefState_noncomm hr0.ne' hq_ne, ?_⟩
  have hρ_dm : IsDensityMatrix (cohState r) := h2_013_cohState_isDensityMatrix (by linarith) hr1
  have hσ_dm : IsDensityMatrix (diagRefState q) := h2_014_diagRefState_isDensityMatrix hq0.le hq1.le
  have hrp := h2_032_rp_bounds hr0 hr1 hp0 hp1
  have hqp0 := h2_030_qp_pos hq0 hq1 hp0 hp1
  have hqp1 := h2_031_qp_lt_one hq0 hq1 hp0 hp1
  have hρp_eq : depolChannelB p (cohState r) = cohState ((1 - p) * r) := h2_059_depolChannel_cohState p r
  have hσp_eq : depolChannelB p (diagRefState q) = diagRefState ((1 - p) * q + p / 2) :=
    h2_060_depolChannel_diagRefState p q
  have hρp_dm : IsDensityMatrix (depolChannelB p (cohState r)) := by
    rw [hρp_eq]
    exact h2_013_cohState_isDensityMatrix hrp.1 hrp.2
  have hσp_dm : IsDensityMatrix (depolChannelB p (diagRefState q)) := by
    rw [hσp_eq]
    exact h2_014_diagRefState_isDensityMatrix hqp0.le hqp1.le
  have hU_A : IsIsometry code.U_A := by
    rcases code with ⟨_, _, h, _⟩
    exact h
  have hρpA_eq : partialTraceB (harlowEncode code (depolChannelB p (cohState r))) =
      code.U_A * kronMat (depolChannelB p (cohState r)) (maxMixedB H_χ) * code.U_A.conjTranspose :=
    h2_061_harlow_partialTraceB code (depolChannelB p (cohState r))
  have hσpA_eq : partialTraceB (harlowEncode code (depolChannelB p (diagRefState q))) =
      code.U_A * kronMat (depolChannelB p (diagRefState q)) (maxMixedB H_χ) * code.U_A.conjTranspose :=
    h2_061_harlow_partialTraceB code (depolChannelB p (diagRefState q))
  have hρA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannelB p (cohState r)))) := by
    rw [hρpA_eq]
    exact h2_049_isDensityMatrix_isometry_kron_maxMixed hU_A hρp_dm
  have hσA : IsDensityMatrix (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) := by
    rw [hσpA_eq]
    exact h2_049_isDensityMatrix_isometry_kron_maxMixed hU_A hσp_dm
  refine ⟨hρ_dm, hσ_dm, hρA, hσA, ?_, ?_, ?_⟩
  · have hρp_h : (cohState ((1 - p) * r)).IsHermitian := by
      rw [← hρp_eq]
      exact hρp_dm.1
    have hσp_h : (diagRefState ((1 - p) * q + p / 2)).IsHermitian := by
      rw [← hσp_eq]
      exact hσp_dm.1
    have hρp_tr : (cohState ((1 - p) * r)).trace = 1 := by
      rw [← hρp_eq]
      exact hρp_dm.2.2
    have hqrel : qRelEntropyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
        (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q))))
        hρA.1 hσA.1 =
        qRelEntropyB (cohState ((1 - p) * r)) (diagRefState ((1 - p) * q + p / 2)) hρp_h hσp_h := by
      revert hρA hσA
      rw [hρpA_eq, hσpA_eq, hρp_eq, hσp_eq]
      intro hρA' hσA'
      exact h2_055_qRelEntropy_isometry_kron_maxMixed hU_A hρp_h hρp_tr hσp_h
        (h2_057_diagRefState_eigenvalues_ne_zero hqp0 hqp1 hσp_h) hρA'.1 hσA'.1
    rw [hqrel, h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy,
        h2_058_modEnergy_cohState_diagRefState hqp0 hqp1 hσp_h, h2_039_vnEntropy_cohState hρp_h]
    exact h2_034_qRelEntropy_cohState_diagRefState_algebra hqp0 hqp1
      (binaryEntropy ((1 + (1 - p) * r) / 2))
  · have hσp_h : (diagRefState ((1 - p) * q + p / 2)).IsHermitian := by
      rw [← hσp_eq]
      exact hσp_dm.1
    have hρp_tr : (cohState ((1 - p) * r)).trace = 1 := by
      rw [← hρp_eq]
      exact hρp_dm.2.2
    have hm1 : modEnergyB (cohState r) (diagRefState q) hσ_dm.1 =
        -(1 / 2) * Real.log (q * (1 - q)) :=
      h2_058_modEnergy_cohState_diagRefState hq0 hq1 hσ_dm.1
    have hm2 : modEnergyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
        (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) hσA.1 =
        -(1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) +
          Real.log (Fintype.card H_χ : ℝ) := by
      revert hσA
      rw [hρpA_eq, hσpA_eq, hρp_eq, hσp_eq]
      intro hσA'
      rw [h2_054_modEnergy_isometry_kron_maxMixed hU_A hρp_tr hσp_h
            (h2_057_diagRefState_eigenvalues_ne_zero hqp0 hqp1 hσp_h) hσA'.1,
          h2_058_modEnergy_cohState_diagRefState hqp0 hqp1 hσp_h]
    rw [hm1, hm2]
    have halg := h2_033_modEnergy_defect_formula hq0 hq1 hp0 hp1
    linarith
  · have hρp_h : (cohState ((1 - p) * r)).IsHermitian := by
      rw [← hρp_eq]
      exact hρp_dm.1
    have hσp_h : (diagRefState ((1 - p) * q + p / 2)).IsHermitian := by
      rw [← hσp_eq]
      exact hσp_dm.1
    have hρp_tr : (cohState ((1 - p) * r)).trace = 1 := by
      rw [← hρp_eq]
      exact hρp_dm.2.2
    have hqrel1 : qRelEntropyB (cohState r) (diagRefState q) hρ_dm.1 hσ_dm.1 =
        -(1 / 2) * Real.log (q * (1 - q)) - binaryEntropy ((1 + r) / 2) := by
      rw [h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy,
          h2_058_modEnergy_cohState_diagRefState hq0 hq1 hσ_dm.1, h2_039_vnEntropy_cohState hρ_dm.1]
    have hqrel2 : qRelEntropyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
        (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) hρA.1 hσA.1 =
        -(1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) -
          binaryEntropy ((1 + (1 - p) * r) / 2) := by
      have hinv : qRelEntropyB (partialTraceB (harlowEncode code (depolChannelB p (cohState r))))
          (partialTraceB (harlowEncode code (depolChannelB p (diagRefState q)))) hρA.1 hσA.1 =
          qRelEntropyB (cohState ((1 - p) * r)) (diagRefState ((1 - p) * q + p / 2)) hρp_h hσp_h := by
        revert hρA hσA
        rw [hρpA_eq, hσpA_eq, hρp_eq, hσp_eq]
        intro hρA' hσA'
        exact h2_055_qRelEntropy_isometry_kron_maxMixed hU_A hρp_h hρp_tr hσp_h
          (h2_057_diagRefState_eigenvalues_ne_zero hqp0 hqp1 hσp_h) hρA'.1 hσA'.1
      rw [hinv, h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy,
          h2_058_modEnergy_cohState_diagRefState hqp0 hqp1 hσp_h, h2_039_vnEntropy_cohState hρp_h]
    rw [hqrel1, hqrel2]
    exact h2_035_jlms_gap_algebra hq0 hq1 hp0 hp1 (binaryEntropy ((1 + r) / 2))
      (binaryEntropy ((1 + (1 - p) * r) / 2))




private lemma h2_maxMixed_eq_B (χ : Type*) [Fintype χ] [DecidableEq χ] :
    maxMixed χ = maxMixedB χ := by
  unfold maxMixed maxMixedB
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma h2_depolChannel_eq_B (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolChannel p ρ = depolChannelB p ρ := by
  unfold depolChannel depolChannelB
  rw [h2_maxMixed_eq_B]

private lemma h2_overlap_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : n) :
    ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 =
      Complex.normSq (∑ k : n, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_conj]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact mul_comm _ _

private lemma h2_sum_overlap_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i : n) :
    ∑ j : n, ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 = 1 := by
  have hparseval := hσ.eigenvectorBasis.sum_sq_norm_inner_right (hρ.eigenvectorBasis i)
  have hnorm1 : ‖hρ.eigenvectorBasis i‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 i
  rw [hnorm1, one_pow] at hparseval
  convert hparseval using 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rfl

private lemma h2_qRelEntropy_eq_B {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ = qRelEntropyB ρ σ hρ hσ := by
  unfold qRelEntropy qRelEntropyB
  have h1 :
      ∑ i : n, ∑ j : n,
        hρ.eigenvalues i *
          ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
          (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)) =
      ∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
        ∑ i : n, ∑ j : n,
          Complex.normSq (∑ k : n, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) *
            hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := by
    have hsplit : ∀ i : n,
        ∑ j : n,
          hρ.eigenvalues i *
            ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
            (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)) =
        hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          ∑ j : n,
            Complex.normSq (∑ k : n, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) *
              hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := by
      intro i
      have hterm : ∀ j : n,
          hρ.eigenvalues i *
            ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
            (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)) =
          (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) *
            ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 -
          Complex.normSq (∑ k : n, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) *
            hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := by
        intro j
        rw [← h2_overlap_sq_eq hρ hσ i j]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h2_sum_overlap_eq_one hρ hσ i, mul_one]
    simp_rw [hsplit, Finset.sum_sub_distrib]
  exact h1

private lemma h2_modEnergy_eq_B {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    modEnergy ρ σ hρ hσ = modEnergyB ρ σ hσ := by
  have h1 := h2_qRelEntropy_eq_B hρ hσ
  have h2 := h2_052_qRelEntropy_eq_modEnergy_sub_vnEntropy hρ hσ
  have h3 : qRelEntropyB ρ σ hρ hσ = modEnergy ρ σ hρ hσ - vnEntropy ρ hρ := by
    unfold qRelEntropyB modEnergy vnEntropy
    have hm :
        ∑ i : n, ∑ j : n,
          hρ.eigenvalues i *
            ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
            Real.log (hσ.eigenvalues j) =
        ∑ i : n, ∑ j : n,
          Complex.normSq (∑ k : n, star ((hρ.eigenvectorBasis i).ofLp k) * (hσ.eigenvectorBasis j).ofLp k) *
            hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [h2_overlap_sq_eq hρ hσ i j]; ring
    rw [hm]; ring
  linarith

private lemma h2_qp_pos {q p : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < (1 - p) * q + p / 2 := by
  have h1 : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) (le_of_lt hq0)
  linarith

private lemma h2_one_sub_qp_pos {q p : ℝ} (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < 1 - ((1 - p) * q + p / 2) := by
  have heq : 1 - ((1 - p) * q + p / 2) = (1 - p) * (1 - q) + p / 2 := by ring
  rw [heq]
  have h1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma h2_binEnt_half : binaryEntropy (1 / 2) = Real.log 2 := by
  have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold binaryEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h]
  ring

private lemma h2_binEnt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binaryEntropy x := by
  have h1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have h2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  have ht1 : x * Real.log x < 0 := mul_neg_of_pos_of_neg hx0 h1
  have ht2 : (1 - x) * Real.log (1 - x) < 0 := mul_neg_of_pos_of_neg (by linarith) h2
  unfold binaryEntropy
  linarith

private lemma h2_coh_one (p : ℝ) : jlmsCoherenceDefect 1 p = binaryEntropy (p / 2) := by
  have e1 : (1 + (1 - p) * 1) / 2 = 1 - p / 2 := by ring
  have e2 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  have hH1 : binaryEntropy 1 = 0 := by
    unfold binaryEntropy
    simp
  unfold jlmsCoherenceDefect
  rw [e1, e2, hH1, sub_zero]
  unfold binaryEntropy
  ring_nf

private lemma h2_binEnt_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x ≤ binaryEntropy x := by
  have h1x : 0 < 1 - x := by linarith
  have hw1 : (0 : ℝ) ≤ 1 - x := le_of_lt h1x
  have hw2 : (0 : ℝ) ≤ x := le_of_lt hx0
  have hwsum : (1 - x) + x = 1 := by ring
  have hp2 : (0 : ℝ) ≤ Real.exp 1 * x := by positivity
  have hAM := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hw1 hp2 hwsum
  have hle1 : (1 - x) * (1 - x) + x * (Real.exp 1 * x) ≤ 1 := by
    have hexp : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hxx : x * x ≤ (1 / 2) * x := by
      have h := mul_le_mul_of_nonneg_right hx1 (le_of_lt hx0)
      linarith
    nlinarith [hexp, hxx, hx0, h1x]
  have hpos1 : (0 : ℝ) < (1 - x) ^ (1 - x) := Real.rpow_pos_of_pos h1x _
  have hpos2 : (0 : ℝ) < (Real.exp 1 * x) ^ x := Real.rpow_pos_of_pos (by positivity) _
  have hAMpos : (0 : ℝ) < (1 - x) * (1 - x) + x * (Real.exp 1 * x) := by positivity
  have hlogRHS : Real.log ((1 - x) * (1 - x) + x * (Real.exp 1 * x)) ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos hAMpos
    linarith
  have hlogAM : Real.log ((1 - x) ^ (1 - x) * (Real.exp 1 * x) ^ x) ≤ 0 :=
    le_trans (Real.log_le_log (mul_pos hpos1 hpos2) hAM) hlogRHS
  rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_rpow h1x,
    Real.log_rpow (show (0 : ℝ) < Real.exp 1 * x by positivity),
    Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hx0), Real.log_exp] at hlogAM
  unfold binaryEntropy
  linarith [hlogAM]

private lemma h2_mod_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ jlmsModDefect q p := by
  have hs : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hdiff : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) - q * (1 - q) =
      (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by ring
  have hge : q * (1 - q) ≤ ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 := by
      have h2p : 0 ≤ 2 - p := by linarith
      positivity
    linarith
  have hone : (1 : ℝ) ≤
      (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) :=
    (one_le_div hs).mpr hge
  unfold jlmsModDefect
  dsimp only
  have hlog_nn := Real.log_nonneg hone
  linarith

private lemma h2_mod_le {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p ≤ p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
  have hq1' : 0 < 1 - q := by linarith
  have hqp : 0 < (1 - p) * q + p / 2 := h2_qp_pos hq0 hp0 hp1
  have h1qp : 0 < 1 - ((1 - p) * q + p / 2) := h2_one_sub_qp_pos hq1 hp0 hp1
  have hs : 0 < q * (1 - q) := mul_pos hq0 hq1'
  have hdiff_num : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) - q * (1 - q) =
      p * (2 - p) * (1 / 4 - q * (1 - q)) := by ring
  have hdiff : ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1 =
      p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    rw [div_sub_one hs.ne', hdiff_num]
  have hlog : Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) ≤
      ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hA : 0 ≤ (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    apply div_nonneg _ hs.le
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hbound : (1 / 2) * (p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q))) ≤
      p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := by
    have h2 : (1 / 2) * (p * (2 - p)) ≤ p := by
      have hnn : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 1 - p)
      nlinarith
    have heq1 : p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        (p * (2 - p)) * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    have heq2 : p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    rw [heq1, heq2]
    calc (1 / 2) * ((p * (2 - p)) * ((1 / 4 - q * (1 - q)) / (q * (1 - q)))) =
          ((1 / 2) * (p * (2 - p))) * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
      _ ≤ p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) :=
          mul_le_mul_of_nonneg_right h2 hA
  unfold jlmsModDefect
  dsimp only
  calc (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) ≤
        (1 / 2) * (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q)) - 1) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (1 / 2) * (p * (2 - p) * (1 / 4 - q * (1 - q)) / (q * (1 - q))) := by rw [hdiff]
    _ ≤ p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) := hbound

private lemma h2_global_dominance {q p : ℝ}
    (hq_lo : 1 / 4 ≤ q) (hq_hi : q ≤ 3 / 4) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
    2 * jlmsModDefect q p < jlmsTotalDefect 1 q p ∧
    (1 / 2 : ℝ) < jlmsCoherenceDefect 1 p / jlmsTotalDefect 1 q p := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hs : 3 / 16 ≤ q * (1 - q) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 / 4 by linarith) (show (0 : ℝ) ≤ 3 / 4 - q by linarith)]
  have hspos : 0 < q * (1 - q) := by linarith
  have hratio : (1 / 4 - q * (1 - q)) / (q * (1 - q)) ≤ 1 / 3 := by
    rw [div_le_iff₀ hspos]
    linarith
  have hmod_le : jlmsModDefect q p ≤ p / 3 := by
    have h := h2_mod_le hq0 hq1 hp0 hp1
    have heq : p * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
        p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) := by ring
    rw [heq] at h
    have h2 : p * ((1 / 4 - q * (1 - q)) / (q * (1 - q))) ≤ p * (1 / 3) :=
      mul_le_mul_of_nonneg_left hratio hp0.le
    linarith
  have hcoh_ge : p / 2 ≤ jlmsCoherenceDefect 1 p := by
    rw [h2_coh_one]
    exact h2_binEnt_ge (by linarith) (by linarith)
  have hlt : jlmsModDefect q p < jlmsCoherenceDefect 1 p := by linarith
  have hmod_nn : 0 ≤ jlmsModDefect q p := h2_mod_nonneg hq0 hq1 hp0 hp1
  have htot : jlmsTotalDefect 1 q p = jlmsModDefect q p + jlmsCoherenceDefect 1 p := rfl
  refine ⟨hlt, by rw [htot]; linarith, ?_⟩
  rw [htot, lt_div_iff₀ (by linarith : (0 : ℝ) < jlmsModDefect q p + jlmsCoherenceDefect 1 p)]
  linarith

private lemma h2_continuousOn_log_comp {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g s) (hne : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x => Real.log (g x)) s :=
  Real.continuousOn_log.comp hg (fun x hx => hne x hx)

private lemma h2_ivt_phase_boundary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hprod : q * (1 - q) < 1 / 16) :
    jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
    (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀) ∧
    (∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧
      jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
      jlmsCoherenceDefect 1 p_c / jlmsTotalDefect 1 q p_c = 1 / 2) := by
  have hq1' : 0 < 1 - q := by linarith
  have hs : 0 < q * (1 - q) := mul_pos hq0 hq1'
  set p₀ : ℝ := min (1 / 2) (2 * Real.exp (-1 / (2 * q * (1 - q)) - 1)) with hp₀_def
  have hp₀_pos : 0 < p₀ := by
    rw [hp₀_def]
    exact lt_min (by norm_num) (by positivity)
  have hp₀_half : p₀ ≤ 1 / 2 := by rw [hp₀_def]; exact min_le_left _ _
  have hp₀_exp : p₀ ≤ 2 * Real.exp (-1 / (2 * q * (1 - q)) - 1) := by
    rw [hp₀_def]; exact min_le_right _ _
  have hp₀_one : p₀ ≤ 1 := by linarith
  have hf₀ : jlmsModDefect q p₀ - jlmsCoherenceDefect 1 p₀ < 0 := by
    have hmod_le : jlmsModDefect q p₀ ≤ p₀ / (4 * (q * (1 - q))) := by
      have h := h2_mod_le hq0 hq1 hp₀_pos hp₀_one
      have heq : p₀ * (1 / 4 - q * (1 - q)) / (q * (1 - q)) =
          p₀ / (4 * (q * (1 - q))) - p₀ := by field_simp
      rw [heq] at h
      linarith
    have hcoh_gt : p₀ / (4 * (q * (1 - q))) < jlmsCoherenceDefect 1 p₀ := by
      have hbin_eq : binaryEntropy (p₀ / 2) =
          -((p₀ / 2) * Real.log (p₀ / 2) + (1 - p₀ / 2) * Real.log (1 - p₀ / 2)) := by
        unfold binaryEntropy
        ring
      have hle_exp : p₀ / 2 ≤ Real.exp (-1 / (2 * (q * (1 - q)))) := by
        have h1 : p₀ / 2 ≤ Real.exp (-1 / (2 * q * (1 - q)) - 1) := by linarith
        have hexp_eq : (-1 / (2 * q * (1 - q)) - 1 : ℝ) = (-1 / (2 * (q * (1 - q)))) - 1 := by ring_nf
        have h2 : Real.exp (-1 / (2 * q * (1 - q)) - 1) ≤
            Real.exp (-1 / (2 * (q * (1 - q)))) := by
          apply Real.exp_le_exp.mpr
          rw [hexp_eq]
          linarith
        linarith
      have hlog_le : Real.log (p₀ / 2) ≤ -1 / (2 * (q * (1 - q))) := by
        rw [Real.log_le_iff_le_exp (by linarith : (0 : ℝ) < p₀ / 2)]
        exact hle_exp
      have hterm1 : p₀ / (4 * (q * (1 - q))) ≤ -((p₀ / 2) * Real.log (p₀ / 2)) := by
        calc p₀ / (4 * (q * (1 - q))) = (-(p₀ / 2)) * (-1 / (2 * (q * (1 - q)))) := by
              field_simp
              ring
          _ ≤ (-(p₀ / 2)) * Real.log (p₀ / 2) :=
              mul_le_mul_of_nonpos_left hlog_le (by linarith)
          _ = -((p₀ / 2) * Real.log (p₀ / 2)) := by ring
      have hlogneg : Real.log (1 - p₀ / 2) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      have hterm2 : 0 < -((1 - p₀ / 2) * Real.log (1 - p₀ / 2)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hlogneg)
      rw [h2_coh_one, hbin_eq]
      linarith
    linarith
  have hf₁ : 0 < jlmsModDefect q 1 - jlmsCoherenceDefect 1 1 := by
    have hmod1 : jlmsModDefect q 1 = (1 / 2) * Real.log ((1 / 4) / (q * (1 - q))) := by
      unfold jlmsModDefect
      dsimp only
      norm_num
    have hcoh1 : jlmsCoherenceDefect 1 1 = Real.log 2 := by
      rw [h2_coh_one]
      norm_num [h2_binEnt_half]
    have h4 : (4 : ℝ) < (1 / 4) / (q * (1 - q)) := by
      rw [lt_div_iff₀ hs]
      nlinarith [hprod]
    have hloglt : Real.log 4 < Real.log ((1 / 4) / (q * (1 - q))) :=
      Real.log_lt_log (by norm_num) h4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hmod1, hcoh1]
    linarith
  have hg1 : ContinuousOn (fun x : ℝ => (1 - x) * q + x / 2) (Set.Icc p₀ 1) := by
    apply ContinuousOn.add
    · exact (continuousOn_const.sub continuousOn_id).mul continuousOn_const
    · exact continuousOn_id.div_const 2
  have hg_half : ContinuousOn (fun x : ℝ => x / 2) (Set.Icc p₀ 1) :=
    continuousOn_id.div_const 2
  have hg_one_half : ContinuousOn (fun x : ℝ => 1 - x / 2) (Set.Icc p₀ 1) :=
    continuousOn_const.sub hg_half
  have hcont_mod : ContinuousOn (fun p : ℝ => jlmsModDefect q p) (Set.Icc p₀ 1) := by
    have hfun : (fun p : ℝ => jlmsModDefect q p) =
        fun p : ℝ => (1 / 2) * Real.log (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) / (q * (1 - q))) := rfl
    rw [hfun]
    apply ContinuousOn.mul continuousOn_const
    apply h2_continuousOn_log_comp
    · exact (hg1.mul (continuousOn_const.sub hg1)).div continuousOn_const (fun _ _ => hs.ne')
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hp₀_pos hx.1
      have hx1 : x ≤ 1 := hx.2
      exact div_ne_zero (mul_ne_zero (h2_qp_pos hq0 hx0 hx1).ne'
        (h2_one_sub_qp_pos hq1 hx0 hx1).ne') hs.ne'
  have hcont_coh : ContinuousOn (fun p : ℝ => jlmsCoherenceDefect 1 p) (Set.Icc p₀ 1) := by
    have hfun : (fun p : ℝ => jlmsCoherenceDefect 1 p) =
        fun p : ℝ => -((p / 2) * Real.log (p / 2) + (1 - p / 2) * Real.log (1 - p / 2)) := by
      funext p
      rw [h2_coh_one]
      unfold binaryEntropy
      ring
    rw [hfun]
    apply ContinuousOn.neg
    apply ContinuousOn.add
    · apply ContinuousOn.mul hg_half
      exact h2_continuousOn_log_comp hg_half
        (fun x hx => ne_of_gt (by linarith [hx.1, hp₀_pos] : (0 : ℝ) < x / 2))
    · apply ContinuousOn.mul hg_one_half
      exact h2_continuousOn_log_comp hg_one_half
        (fun x hx => ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x / 2))
  have hcont_f : ContinuousOn (fun p : ℝ => jlmsModDefect q p - jlmsCoherenceDefect 1 p)
      (Set.Icc p₀ 1) := hcont_mod.sub hcont_coh
  have hmem : (0 : ℝ) ∈ Set.Icc (jlmsModDefect q p₀ - jlmsCoherenceDefect 1 p₀)
      (jlmsModDefect q 1 - jlmsCoherenceDefect 1 1) := ⟨le_of_lt hf₀, le_of_lt hf₁⟩
  obtain ⟨p_c, hp_c_mem, hp_c_eq⟩ := intermediate_value_Icc hp₀_one hcont_f hmem
  have hp_c_pos : 0 < p_c := lt_of_lt_of_le hp₀_pos hp_c_mem.1
  have hp_c_ne_one : p_c ≠ 1 := by
    intro h
    rw [h] at hp_c_eq
    linarith
  have hp_c_lt_one : p_c < 1 := lt_of_le_of_ne hp_c_mem.2 hp_c_ne_one
  have h_eq : jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c := by
    have h := sub_eq_zero.mp hp_c_eq
    linarith [h]
  have hcoh_pos : 0 < jlmsCoherenceDefect 1 p_c := by
    rw [h2_coh_one]
    exact h2_binEnt_pos (by linarith) (by linarith)
  have hfrac : jlmsCoherenceDefect 1 p_c / jlmsTotalDefect 1 q p_c = 1 / 2 := by
    have htot : jlmsTotalDefect 1 q p_c = jlmsModDefect q p_c + jlmsCoherenceDefect 1 p_c := rfl
    rw [htot, ← h_eq]
    rw [show jlmsCoherenceDefect 1 p_c + jlmsCoherenceDefect 1 p_c =
        2 * jlmsCoherenceDefect 1 p_c by ring]
    rw [div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hcoh_pos.ne')]
    ring
  refine ⟨by linarith, ⟨p₀, hp₀_pos, by linarith, by linarith⟩,
    ⟨p_c, hp_c_pos, hp_c_lt_one, h_eq, hfrac⟩⟩

private lemma h2_mod_quad_bound {q p : ℝ}
    (hq0 : 1 / 2 < q) (hq34 : q ≤ 3 / 4) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    jlmsModDefect q p ≤ (2 / 3 : ℝ) * (2 * q - 1) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := by linarith
  have hden_pos : 0 < q * (1 - q) := mul_pos hq_pos (by linarith)
  have hnum_pos : 0 < ((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2)) :=
    mul_pos (h2_qp_pos hq_pos hp0 hp1) (h2_one_sub_qp_pos hq_lt1 hp0 hp1)
  have hratio_pos :
      0 < (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) :=
    div_pos hnum_pos hden_pos
  have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
  have hden_ne : q * (1 - q) ≠ 0 := ne_of_gt hden_pos
  have hsub :
      (((1 - p) * q + p / 2) * (1 - ((1 - p) * q + p / 2))) / (q * (1 - q)) - 1 =
        ((1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) / (q * (1 - q)) := by
    rw [div_sub_one hden_ne]
    ring
  have hp_le : p * (2 - p) ≤ 1 := by nlinarith [sq_nonneg (1 - p)]
  have hden_ge : (3 / 16 : ℝ) ≤ q * (1 - q) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 / 4 by linarith) (show (0 : ℝ) ≤ 3 / 4 - q by linarith)]
  have hsq : 0 ≤ (2 * q - 1) ^ 2 := sq_nonneg _
  have hfrac_le :
      ((1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2) / (q * (1 - q)) ≤
        (4 / 3 : ℝ) * (2 * q - 1) ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 ≤ (1 / 4 : ℝ) * (2 * q - 1) ^ 2 := by
      have hm : 0 ≤ (2 * q - 1) ^ 2 * (1 - p * (2 - p)) :=
        mul_nonneg hsq (sub_nonneg.mpr hp_le)
      have hring : (1 / 4 : ℝ) * (2 * q - 1) ^ 2 - (1 / 4 : ℝ) * p * (2 - p) * (2 * q - 1) ^ 2 =
          (1 / 4 : ℝ) * ((2 * q - 1) ^ 2 * (1 - p * (2 - p))) := by ring
      linarith
    have h2 : (1 / 4 : ℝ) * (2 * q - 1) ^ 2 ≤ (4 / 3 : ℝ) * (2 * q - 1) ^ 2 * (q * (1 - q)) := by
      have hm : 0 ≤ (2 * q - 1) ^ 2 * (q * (1 - q) - 3 / 16) :=
        mul_nonneg hsq (sub_nonneg.mpr hden_ge)
      have hring : (4 / 3 : ℝ) * (2 * q - 1) ^ 2 * (q * (1 - q)) - (1 / 4 : ℝ) * (2 * q - 1) ^ 2 =
          (4 / 3 : ℝ) * ((2 * q - 1) ^ 2 * (q * (1 - q) - 3 / 16)) := by ring
      linarith
    linarith
  unfold jlmsModDefect
  dsimp only
  linarith

private lemma h2_unbounded_mult_separation (p M : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) :
    ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
      M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
      M * jlmsModDefect q p < jlmsTotalDefect 1 q p := by
  have hnc : 0 < jlmsCoherenceDefect 1 p := by
    rw [h2_coh_one]
    exact h2_binEnt_pos (by linarith) (by linarith)
  let C : ℝ := 2 / 3
  let D : ℝ := 2 * M * (C + 1) + 2 * jlmsCoherenceDefect 1 p
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min (1 / 4 : ℝ) (jlmsCoherenceDefect 1 p / D)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hnc hD_pos)
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_rat : δ ≤ jlmsCoherenceDefect 1 p / D := min_le_right _ _
  let q : ℝ := 1 / 2 + δ / 2
  have hq1 : 1 / 2 < q := by dsimp only [q]; linarith
  have hq34 : q ≤ 3 / 4 := by dsimp only [q]; linarith
  have hq2 : q < 1 := by linarith
  have h2q : 2 * q - 1 = δ := by dsimp only [q]; ring
  have hfq : jlmsModDefect q p ≤ C * δ ^ 2 := by
    have h := h2_mod_quad_bound hq1 hq34 hp0 hp1
    rwa [h2q] at h
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hCδ : C * δ ^ 2 ≤ (C + 1) * δ := by dsimp only [C]; nlinarith
  have hMC : M * (C * δ ^ 2) ≤ M * (C + 1) * δ := by
    have h := mul_le_mul_of_nonneg_left hCδ (le_of_lt hM)
    linarith [show M * ((C + 1) * δ) = M * (C + 1) * δ by ring]
  have hMD : M * (C + 1) * δ ≤ M * (C + 1) * (jlmsCoherenceDefect 1 p / D) :=
    mul_le_mul_of_nonneg_left hδ_le_rat (by positivity)
  have hMC_pos : 0 < M * (C + 1) := by positivity
  have hlt_aux : M * (C + 1) * (jlmsCoherenceDefect 1 p / D) < jlmsCoherenceDefect 1 p := by
    have hrew : M * (C + 1) * (jlmsCoherenceDefect 1 p / D) =
        (M * (C + 1) * jlmsCoherenceDefect 1 p) / D := by ring
    rw [hrew, div_lt_iff₀ hD_pos]
    dsimp only [D]
    nlinarith [hMC_pos, hnc]
  have hMf : M * jlmsModDefect q p ≤ M * (C * δ ^ 2) :=
    mul_le_mul_of_nonneg_left hfq (le_of_lt hM)
  have hlt : M * jlmsModDefect q p < jlmsCoherenceDefect 1 p :=
    lt_of_le_of_lt (hMf.trans (hMC.trans hMD)) hlt_aux
  have hmod_nn : 0 ≤ jlmsModDefect q p := h2_mod_nonneg (by linarith) hq2 hp0 hp1
  have htot : jlmsTotalDefect 1 q p = jlmsModDefect q p + jlmsCoherenceDefect 1 p := rfl
  exact ⟨q, hq1, hq2, hlt, by rw [htot]; linarith⟩

theorem qteqec_thm_2_1 :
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
              jlmsModDefect q p ∧
            qRelEntropy (cohState r) (diagRefState q) hρ.1 hσ.1 -
              qRelEntropy
                (partialTraceB (harlowEncode code (depolChannel p (cohState r))))
                (partialTraceB (harlowEncode code (depolChannel p (diagRefState q))))
                hρA.1 hσA.1 =
              jlmsTotalDefect r q p) ∧
    (∀ (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
        0 < jlmsCoherenceDefect r p) ∧
    (∀ (q p : ℝ), 1 / 4 ≤ q → q ≤ 3 / 4 → 0 < p → p ≤ 1 →
        jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
        2 * jlmsModDefect q p < jlmsTotalDefect 1 q p ∧
        (1 / 2 : ℝ) < jlmsCoherenceDefect 1 p / jlmsTotalDefect 1 q p) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → q * (1 - q) < 1 / 16 →
        jlmsCoherenceDefect 1 1 < jlmsModDefect q 1 ∧
        (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀) ∧
        (∃ p_c : ℝ, 0 < p_c ∧ p_c < 1 ∧
          jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c ∧
          jlmsCoherenceDefect 1 p_c / jlmsTotalDefect 1 q p_c = 1 / 2)) ∧
    (∀ (p M : ℝ), 0 < p → p ≤ 1 → 0 < M →
        ∃ q : ℝ, 1 / 2 < q ∧ q < 1 ∧
          M * jlmsModDefect q p < jlmsCoherenceDefect 1 p ∧
          M * jlmsModDefect q p < jlmsTotalDefect 1 q p) ∧
    (5 * jlmsModDefect (3 / 4) (1 / 4) < jlmsCoherenceDefect 1 (1 / 4) ∧
     5 * jlmsModDefect (3 / 4) (1 / 2) < jlmsCoherenceDefect 1 (1 / 2) ∧
     4 * jlmsModDefect (3 / 4) (3 / 4) < jlmsCoherenceDefect 1 (3 / 4) ∧
     jlmsCoherenceDefect 1 1 = Real.log 2 ∧
     4 * jlmsModDefect (3 / 4) 1 < Real.log 2) := by
  rcases qteqec_thm_2_1_internal with ⟨hp1, hp2, hp3, hp4⟩
  refine ⟨?_, ?_, hp3, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1'
    rcases hp1 p hp0 hp1' with ⟨hiso, hrest⟩
    refine ⟨hiso, fun ρ hρ => ?_⟩
    simpa only [h2_depolChannel_eq_B] using hrest ρ hρ
  · intro H_A H_Ac H_χ _ _ _ _ _ _ _ code r q p hr0 hr1 hq0 hq1 hp0 hp1'
    rcases hp2 code r q p hr0 hr1 hq0 hq1 hp0 hp1' with ⟨hnc, hρ, hσ, hρA, hσA, hqrel, hmod, hgap⟩
    refine ⟨hnc, hρ, hσ, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [h2_depolChannel_eq_B] using hρA
    · simpa only [h2_depolChannel_eq_B] using hσA
    · simp only [h2_depolChannel_eq_B, h2_qRelEntropy_eq_B]; exact hqrel
    · simp only [h2_depolChannel_eq_B, h2_modEnergy_eq_B]; exact hmod
    · simp only [h2_depolChannel_eq_B, h2_qRelEntropy_eq_B]; exact hgap
  · intro q p hq_lo hq_hi hp0 hp1'
    exact h2_global_dominance hq_lo hq_hi hp0 hp1'
  · intro q hq0 hq1 hprod
    exact h2_ivt_phase_boundary hq0 hq1 hprod
  · intro p M hp0 hp1' hM
    exact h2_unbounded_mult_separation p M hp0 hp1' hM
  · rcases hp4 with ⟨hb1, hb2, hb3, hb4, hb5⟩
    refine ⟨hb1, hb2, hb3, hb4, ?_⟩
    have hmod1 : jlmsModDefect (3 / 4) 1 = (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) := by
      unfold jlmsModDefect
      dsimp only
      norm_num
    rw [hmod1]
    exact hb5

end QTEQEC
