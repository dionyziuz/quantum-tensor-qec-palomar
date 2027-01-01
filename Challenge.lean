module

public import Mathlib

/-!
# Quantum Tensor Error Correction (`QTEQEC`): Contracted Holographic Tensor Networks,
# Exact Harlow QEC, Non-Commuting JLMS, and the Pre-Encoding Depolarizing JLMS Phase Diagram

Standalone Lean 4 + Mathlib formalization of 5 theorems under `namespace QTEQEC`:

- **Theorem 3.1 (`QTEQEC.tn_mincut_and_harlow_qrt`):**
  (1) For any finite `TensorNetwork V E d` with injective `bdry`, nonzero contraction `tnContract N`
      (`tensorNormSq (tnContract N) ≠ 0`), and any boundary subset `L : Finset (Fin 4)`:
      `IsDensityMatrix (reducedDensityMatrix (tnContract N) L)`,
      `vnEntropy = cutEntropy * Real.log 2`, and `vnEntropy ≤ rtMinCutArea N L * Real.log 2`.
  (2) For any finite-dimensional `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`,
      formalizing the forward direction from the already-factored trivial-center / Type I factor,
      maximally entangled flat-spectrum `maxMixed H_χ` ansatz) and bulk density matrix `ρ`:
      `IsIsometry (harlowIsometry code)`, `IsDensityMatrix (harlowEncode code ρ)`,
      `IsDensityMatrix (partialTraceB (harlowEncode code ρ))`, exact boundary reduction
      `ρ_A = code.U_A * kronMat ρ (maxMixed H_χ) * code.U_A.conjTranspose`, and exact Quantum
      Ryu-Takayanagi `vnEntropy ρ_A _ = vnEntropy ρ _ + Real.log (Fintype.card H_χ : ℝ)`.
- **Theorem 3.2 (`QTEQEC.harlow_recon_recovery_and_noncomm_jlms`):**
  For any `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`): exact subregion operator
  reconstruction (`O_A := code.U_A * kronMat O 1 * code.U_A.conjTranspose`), exact erasure recovery,
  and exact non-commuting JLMS relative-entropy equality `qRelEntropy ρ_A σ_A _ _ = qRelEntropy ρ σ _ _`
  for all bulk density matrices `ρ, σ` with `∀ j, 0 < hσ.1.eigenvalues j`.
- **Theorem 3.3 (`QTEQEC.noncomm_mod_splitting_klein_and_witness`):**
  (1) For any `HarlowHolographicCode H_bulk H_A H_Ac H_χ` (`[Nonempty H_χ]`) and all bulk density
      matrices `ρ, σ` with `∀ j, 0 < hσ.1.eigenvalues j`: non-commuting modular Hamiltonian splitting
      `modEnergy ρ_A σ_A _ _ = Real.log |H_χ| + modEnergy ρ σ _ _`, exact modular-entropy decomposition
      (with RHS bulk `qRelEntropy ρ σ _ _`, equal to boundary `qRelEntropy ρ_A σ_A _ _` by Theorem 3.2(3)),
      Klein nonnegativity, and Klein rigidity (`qRelEntropy = 0 ↔ ρ = σ`).
  (2) Existential non-commuting 2×2 bulk witness (`∃ ρ σ, ... ∧ ρ * σ ≠ σ * ρ ∧ 0 < qRelEntropy ρ σ`,
      realized internally in `Solution/Part1.lean` by `ρ = |+⟩⟨+|`, `σ = diag(1/3, 2/3)`, with strict
      positivity proved via Klein rigidity; informal analytical value `(1/2) log(9/2)` outside Lean)
      with `∀ j, 0 < hσ.1.eigenvalues j` and `0 < qRelEntropy ρ σ _ _` preserved identically by every
      `HarlowHolographicCode (Fin 2) H_A H_Ac H_χ` (`[Nonempty H_χ]`).
- **Theorem 3.4 (`QTEQEC.ame43_and_qutrit_harlow_code`):**
  (1) Concrete non-zero-tensor Stage I `TensorNetwork (Fin 4) (Fin 3) (fun _ => 3)` (genuine `AME(4,3)`
      witness) certifying that **every** 2-element boundary bipartition `L : Finset (Fin 4)` with
      `L.card = 2` (all six 2-vs-2 cuts) has `rtMinCutArea N L = Real.log 9 / Real.log 2` and saturates
      `vnEntropy = rtMinCutArea N L * Real.log 2 = Real.log 9`.
  (2) Concrete `[[3,1,2]]_3` qutrit `HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3)`
      with explicit ternary isometry entries realizing exact Quantum RT (`+ Real.log 3`) and exact
      erasure recovery of the single complementary qutrit `H_Ac` (`a₃`).
- **Theorem 4.1 (`QTEQEC.pre_encoding_depol_jlms_phase_diagram`):**
  (1) Textbook 4-Kraus Pauli Stinespring isometry `pauliStinespring p` (`0 ≤ p ≤ 1`) realizing
      `depolChannel p` on every 2x2 density matrix via `partialTraceB` and preserving `IsDensityMatrix`.
  (2) For every `HarlowHolographicCode (Fin 2) H_A H_Ac H_χ` (`[Nonempty H_χ]`), `r ∈ (0, 1]`,
      `q ∈ (0, 1)`, and `p ∈ [0, 1]` (with `q ≠ 1 / 2 → cohState r * diagRefState q ≠ diagRefState q * cohState r`):
      composing pre-encoding bulk depolarizing noise `depolChannel p` with an exact Harlow code cancels
      the holographic encoding via Theorem 3.2(3) and yields the exact Baumgratz-Cramer-Plenio coherence
      splitting `jlmsTotalDefect r q p = jlmsModDefect q p + jlmsCoherenceDefect r p`, where `jlmsModDefect q p`
      equals the `r → 0+` commuting limit (independent of `r`) and
      `jlmsCoherenceDefect r p = h₂((1+(1-p)r)/2) - h₂((1+r)/2)`.
  (3) Strict positivity of the coherence defect `0 < jlmsCoherenceDefect r p` for all `r ∈ (0, 1]`,
      `p ∈ (0, 1]`.
  (4) Global continuous parameter-range dominance **at `r = 1`** (`cohState 1 = |+⟩⟨+|`): for ALL
      `q ∈ [1/4, 3/4]` and ALL `p ∈ (0, 1]`, `jlmsModDefect q p < jlmsCoherenceDefect 1 p`,
      `2 * jlmsModDefect q p < jlmsTotalDefect 1 q p`, and
      `1/2 < jlmsCoherenceDefect 1 p / jlmsTotalDefect 1 q p`.
  (5) IVT critical crossover on the `p = 1` endpoint band `q * (1 - q) < 1 / 16` **at `r = 1`**: for ALL
      `q ∈ (0, 1)` with `q * (1 - q) < 1 / 16` (equivalently `|2q - 1| > √3 / 2`), modular loss strictly
      exceeds coherence loss at maximal noise `p = 1` (`jlmsCoherenceDefect 1 1 < jlmsModDefect q 1`),
      coherence loss strictly exceeds modular loss at sufficiently small noise `∃ p₀ ∈ (0, 1)`
      (`jlmsModDefect q p₀ < jlmsCoherenceDefect 1 p₀`), and there exists a critical noise threshold
      `p_c ∈ (0, 1)` where `jlmsCoherenceDefect 1 p_c = jlmsModDefect q p_c` and
      `jlmsCoherenceDefect 1 p_c / jlmsTotalDefect 1 q p_c = 1 / 2`.
  (6) Unbounded multiplicative separation **at `r = 1`**: for ALL `p ∈ (0, 1]` and ALL `M > 0`, there
      exists `q ∈ (1/2, 1)` (full-rank and strictly non-commuting since `q ≠ 1/2`) such that
      `M * jlmsModDefect q p < jlmsCoherenceDefect 1 p` and
      `M * jlmsModDefect q p < jlmsTotalDefect 1 q p`.
  (7) Five certified rational benchmarks **at `r = 1, q = 3/4`** (four strict dominance inequalities
      `5 * Δ_mod < Δ_coh` at `p = 1/4, 1/2` and `4 * Δ_mod < Δ_coh` at `p = 3/4, 1`, plus the exact
      identity `Δ_coh(1, 1) = Real.log 2`).

## Provenance, Classical-vs-New Partition, and Scope

- **Formalized foundational baselines (Theorems 3.1–3.4 & Theorem 4.1(1)):**
  Finite-dimensional tensor-network min-cut bounds, exact Harlow holographic QEC (forward direction
  from the already-factored, trivial-center / Type I factor, maximally entangled flat-spectrum
  `maxMixed H_χ` ansatz, rather than Harlow's general non-flat `S(χ_A)` or converse derivation),
  Quantum Ryu–Takayanagi, subregion operator reconstruction, erasure recovery, non-commuting JLMS,
  modular Hamiltonian splitting, Klein's inequality, `AME(4,3)` / `[[3,1,2]]_3` qutrit codes, and
  the textbook 4-Kraus Pauli Stinespring depolarizing dilation formalize foundational results of
  Klein (1931, doi:10.1007/BF01341997), Stinespring (1955, doi:10.1090/S0002-9939-1955-0069403-4),
  Umegaki (1962, doi:10.2996/kmj/1138844604), Nielsen–Chuang (2000, doi:10.1017/CBO9780511976667),
  Ryu–Takayanagi (2006, hep-th/0603001), Helwig et al. (2012, arXiv:1204.2289), Blanco–Casini–
  Hung–Myers (2013, arXiv:1305.3182), Almheiri–Dong–Harlow (2015, arXiv:1411.7041), Pastawski–
  Yoshida–Harlow–Preskill (2015, arXiv:1503.06237), Jafferis–Lewkowycz–Maldacena–Suh (2016,
  arXiv:1512.06431), Dong–Harlow–Wall (2016, arXiv:1601.05416), Hayden et al. (2016,
  arXiv:1601.01694), Harlow (2017, arXiv:1607.03901), Pastawski–Preskill (2017, arXiv:1612.00017),
  Junge et al. (2018, arXiv:1509.07127), and Kang–Kolchmeyer (2023, arXiv:1811.05482). Note that
  `TensorNetwork` and `HarlowHolographicCode` are formalized side by side without a formal Lean
  functor converting one structure into the other.
- **Stage I reuse:** 13 `TensorNetwork` / `cutEntropy` declarations are carried forward verbatim
  from Stage I `quantum-tensor-entropy-palomar` (`PALOMAR-2026-12-22-000047`, commit
  `de163f2593325ae6d62fc316086f943b9d69679f`, MIT License).
- **Pre-encoding depolarizing JLMS phase diagram (Theorem 4.1(2)–(7)):**
  Parts (2)–(3) compose pre-encoding bulk depolarizing noise with an exact Harlow code (distinct
  from approximate boundary encoding in Cotler et al. 2019, arXiv:1704.05839), so exact JLMS
  cancels the holographic encoding identically and reduces the splitting to single-qubit
  depolarizing data-processing plus Baumgratz–Cramer–Plenio (2014, arXiv:1311.0275) coherence
  (cf. Lostaglio–Jennings–Rudolph 2015, arXiv:1405.2188; Lostaglio et al. 2015, arXiv:1410.4572;
  Santos et al. 2019, arXiv:1707.08946; Landi–Paternostro 2021, arXiv:2009.07668);
  Parts (4)–(7) establish the explicit continuous parameter-range phase diagram and certified
  rational benchmarks specifically **at `r = 1`** (Parts (4)–(5) fail for mixed `r < 1`).
- **Out of scope:** Infinite-dimensional Type II_1 / III_1 von Neumann algebras, Tomita–Takesaki
  modular theory, continuum spacetime metrics, and hardware QEC decoders.

Note: `Challenge.lean` contains 5 deliberate theorem-body `sorry` placeholders (`0` in definitions,
`0` dead definitions); `Solution.lean` proves all 5 theorems with `0 sorry`, `0` disabled linters,
and standard axioms `[propext, Classical.choice, Quot.sound]` only.
Wider literature priority beyond the references cited above is unknown and not claimed.
-/

@[expose] public section

namespace QTEQEC

open scoped BigOperators ComplexOrder Matrix

abbrev Tensor (n : ℕ) (dim : Fin n → ℕ) := (∀ s, Fin (dim s)) → ℂ

noncomputable def tensorNormSq {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) : ℝ :=
  ∑ idx, ‖T idx‖ ^ 2

noncomputable def normalizeTensor {n : ℕ} {dim : Fin n → ℕ} (T : Tensor n dim) : Tensor n dim :=
  fun idx => T idx / (Real.sqrt (tensorNormSq T) : ℂ)

def combineIdx {n : ℕ} {dim : Fin n → ℕ} (L : Finset (Fin n))
    (a : ∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1))
    (b : ∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1)) :
    ∀ s : Fin n, Fin (dim s) :=
  fun s => if h : s ∈ L then a ⟨s, h⟩ else b ⟨s, h⟩

noncomputable def reducedDensityMatrix {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    Matrix (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1))
      (∀ s : {s : Fin n // s ∈ L}, Fin (dim s.1)) ℂ :=
  fun a₁ a₂ =>
    ∑ b : (∀ s : {s : Fin n // s ∉ L}, Fin (dim s.1)),
      normalizeTensor T (combineIdx L a₁ b) * star (normalizeTensor T (combineIdx L a₂ b))

lemma reducedDensityMatrix_isHermitian {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) :
    (reducedDensityMatrix T L).IsHermitian := by
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, reducedDensityMatrix, star_sum, star_mul', star_star,
    mul_comm]

noncomputable def cutEntropy {n : ℕ} {dim : Fin n → ℕ}
    (T : Tensor n dim) (L : Finset (Fin n)) : ℝ :=
  -∑ i, (reducedDensityMatrix_isHermitian T L).eigenvalues i *
    Real.log ((reducedDensityMatrix_isHermitian T L).eigenvalues i) / Real.log 2

/-- Graph-theoretic finite 4-boundary holographic tensor network (from Stage I `QTE`). -/
structure TensorNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : Fin 4 → ℕ) where
  src : E → V
  dst : E → V
  bondDim : E → ℕ
  bondDim_pos : ∀ e, 0 < bondDim e
  bdry : Fin 4 → V
  vertex : (v : V) → ((e : E) → Fin (bondDim e)) → ((s : Fin 4) → Fin (d s)) → ℂ
  vertex_local : ∀ (v : V) (α α' : (e : E) → Fin (bondDim e)) (x x' : (s : Fin 4) → Fin (d s)),
    (∀ e, src e = v ∨ dst e = v → α e = α' e) →
    (∀ s, bdry s = v → x s = x' s) →
    vertex v α x = vertex v α' x'

/-- Full contraction of a finite 4-boundary tensor network (from Stage I `QTE`). -/
def tnContract {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) : Tensor 4 d :=
  fun x => ∑ α : (e : E) → Fin (N.bondDim e), ∏ v : V, N.vertex v α x

/-- Edges crossing a vertex cut `C ⊆ V`. -/
def tnCutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : Finset E :=
  Finset.univ.filter fun e => (N.src e ∈ C ∧ N.dst e ∉ C) ∨ (N.src e ∉ C ∧ N.dst e ∈ C)

/-- Product of bond dimensions across cut `C`. -/
def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : ℕ :=
  ∏ e ∈ tnCutEdges N C, N.bondDim e

/-- Cuts homologous to boundary region `A ⊆ Fin 4`. -/
def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset (Fin 4)) : Finset (Finset V) :=
  Finset.univ.filter fun C => ∀ a : Fin 4, N.bdry a ∈ C ↔ a ∈ A

/-- Ryu–Takayanagi min-cut edge capacity (in base-2 bits) over homologous cuts. -/
noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : ℝ :=
  sInf ((homologousCuts N L : Set (Finset V)).image
    (fun A => Real.log (rtCutBond N A : ℝ) / Real.log 2))


/-- Finite-dimensional density matrix: Hermitian, positive semidefinite, unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ (∀ v : n → ℂ, 0 ≤ (dotProduct (star v) (ρ.mulVec v)).re) ∧ ρ.trace = 1

/-- Exact finite-dimensional von Neumann entropy (in nats) via Hermitian eigenvalues. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

/-- Quantum relative entropy `D(ρ ‖ σ) = Tr(ρ (log ρ - log σ))` (in nats) via spectral overlaps
    (uses Mathlib's totalized `Real.log 0 = 0`; agrees verbatim with Umegaki relative entropy
    whenever `supp(ρ) ⊆ supp(σ)`, guaranteed in all theorems below by full-rank bulk `σ`). -/
noncomputable def qRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ i, ∑ j, hρ.eigenvalues i *
    (‖∑ k, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k‖ ^ 2) *
    (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j))

/-- Modular Hamiltonian expectation `⟨K_σ⟩_ρ = -Tr(ρ log σ)` (in nats) via spectral overlaps
    (uses Mathlib's totalized `Real.log 0 = 0`; agrees verbatim with `-Tr(ρ log σ)`
    whenever `supp(ρ) ⊆ supp(σ)`, guaranteed in all theorems below by full-rank bulk `σ`). -/
noncomputable def modEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  -∑ i, ∑ j, hρ.eigenvalues i *
    (‖∑ k, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k‖ ^ 2) *
    Real.log (hσ.eigenvalues j)

/-- Partial trace over subsystem `B` (`n`), returning the reduced density matrix on `A` (`m`). -/
def partialTraceB {m n : Type*} [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i i' => ∑ j : n, ρ (i, j) (i', j)


/-- Complex matrix isometry `Vᴴ * V = 1`. -/
def IsIsometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) : Prop :=
  V.conjTranspose * V = 1

/-- Kronecker product of two finite-dimensional complex matrices. -/
def kronMat {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) : Matrix (m₁ × m₂) (n₁ × n₂) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Maximally mixed density matrix `(1 / |χ|) • I_χ` on a finite Hilbert space `χ`. -/
noncomputable def maxMixed (χ : Type*) [Fintype χ] [DecidableEq χ] : Matrix χ χ ℂ :=
  ((1 / (Fintype.card χ : ℝ) : ℝ) : ℂ) • (1 : Matrix χ χ ℂ)

/-- Harlow algebraic holographic quantum error-correcting code for boundary bipartition `A ∪ Aᶜ`,
    with bulk Hilbert space `H_bulk`, boundary Hilbert spaces `H_A, H_Ac`, and RT-cut bond
    space `H_χ`. The isometric encoding `V : H_bulk → H_A ⊗ H_Ac` factors as
    `V |b⟩ = (1 / √|H_χ|) ∑_c (U_A |b, c⟩) ⊗ (U_Ac |c⟩)` via boundary isometries `U_A, U_Ac`. -/
structure HarlowHolographicCode
    (H_bulk H_A H_Ac H_χ : Type*)
    [Fintype H_bulk] [DecidableEq H_bulk]
    [Fintype H_A] [DecidableEq H_A]
    [Fintype H_Ac] [DecidableEq H_Ac]
    [Fintype H_χ] [DecidableEq H_χ] where
  U_A : Matrix H_A (H_bulk × H_χ) ℂ
  U_Ac : Matrix H_Ac H_χ ℂ
  hUA : IsIsometry U_A
  hUAc : IsIsometry U_Ac

/-- Contracted bulk-to-boundary encoding isometry `V : Matrix (H_A × H_Ac) H_bulk ℂ`
    associated to a `HarlowHolographicCode`. -/
noncomputable def harlowIsometry
    {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk]
    [Fintype H_A] [DecidableEq H_A]
    [Fintype H_Ac] [DecidableEq H_Ac]
    [Fintype H_χ] [DecidableEq H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ) :
    Matrix (H_A × H_Ac) H_bulk ℂ :=
  Matrix.of fun a b =>
    ((1 / Real.sqrt (Fintype.card H_χ : ℝ) : ℝ) : ℂ) *
      ∑ c : H_χ, code.U_A a.1 (b, c) * code.U_Ac a.2 c

/-- Encoded boundary state `V * ρ * Vᴴ` on `H_A × H_Ac` for a bulk state `ρ`. -/
noncomputable def harlowEncode
    {H_bulk H_A H_Ac H_χ : Type*}
    [Fintype H_bulk] [DecidableEq H_bulk]
    [Fintype H_A] [DecidableEq H_A]
    [Fintype H_Ac] [DecidableEq H_Ac]
    [Fintype H_χ] [DecidableEq H_χ]
    (code : HarlowHolographicCode H_bulk H_A H_Ac H_χ)
    (ρ : Matrix H_bulk H_bulk ℂ) : Matrix (H_A × H_Ac) (H_A × H_Ac) ℂ :=
  harlowIsometry code * ρ * (harlowIsometry code).conjTranspose

-- ============================================================================
-- Pre-Encoding Depolarizing Channel & Non-Commuting JLMS Defect Definitions
-- ============================================================================

/-- Binary Shannon entropy `h₂(x) = -(x log x + (1 - x) log (1 - x))` in nats. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Single-qubit depolarizing channel `D_p(ρ) = (1 - p) ρ + p (I / 2)`. -/
noncomputable def depolChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • maxMixed (Fin 2)

/-- Explicit 4-Kraus Pauli Stinespring isometry `W_p : ℂ² → ℂ² ⊗ ℂ⁴` realizing `depolChannel p`. -/
noncomputable def pauliStinespring (p : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ :=
  Matrix.of fun (i, k) j =>
    match k with
    | ⟨0, _⟩ => ((Real.sqrt (1 - (3 / 4 : ℝ) * p) : ℝ) : ℂ) * (if i = j then 1 else 0)
    | ⟨1, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) * (if i ≠ j then 1 else 0)
    | ⟨2, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) *
                  (if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0)
    | ⟨3, _⟩ => ((Real.sqrt (p / 4) : ℝ) : ℂ) *
                  (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)

/-- Coherent 2×2 bulk state `ρ(r) = (1/2) [[1, r], [r, 1]]` with diagonal `I/2`. -/
noncomputable def cohState (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / 2 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ);
     ((r / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

/-- Full-rank diagonal 2×2 reference state `σ(q) = diag(q, 1 - q)`. -/
noncomputable def diagRefState (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q : ℂ), 0;
     0, ((1 - q : ℝ) : ℂ)]

/-- Modular-energy defect `Δ_mod(q, p) = (1/2) log((q_p (1 - q_p)) / (q (1 - q)))`
    for `q_p = (1 - p) q + p / 2` (independent of coherence `r`). -/
noncomputable def jlmsModDefect (q p : ℝ) : ℝ :=
  let q_p : ℝ := (1 - p) * q + p / 2
  (1 / 2 : ℝ) * Real.log ((q_p * (1 - q_p)) / (q * (1 - q)))

/-- Non-commuting coherence defect `Δ_coh(r, p) = h₂((1 + (1 - p) r) / 2) - h₂((1 + r) / 2)`. -/
noncomputable def jlmsCoherenceDefect (r p : ℝ) : ℝ :=
  binaryEntropy ((1 + (1 - p) * r) / 2) - binaryEntropy ((1 + r) / 2)

/-- Total pre-encoding depolarizing JLMS relative-entropy defect
    `Δ_total(r, q, p) = Δ_mod(q, p) + Δ_coh(r, p)`. -/
noncomputable def jlmsTotalDefect (r q p : ℝ) : ℝ :=
  jlmsModDefect q p + jlmsCoherenceDefect r p

-- ============================================================================
-- Five Compared Public Theorems (`namespace QTEQEC`)
-- ============================================================================

/-- **Theorem 3.1 (Contracted Tensor-Network Min-Cut Bound & Exact Harlow Quantum Ryu-Takayanagi)** -/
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
            vnEntropy ρ hρ.1 + Real.log (Fintype.card H_χ : ℝ)) := by
  sorry

/-- **Theorem 3.2 (Harlow Exact Subregion Reconstruction, Erasure Recovery & Non-Commuting JLMS)** -/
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
            qRelEntropy ρ σ hρ.1 hσ.1) := by
  sorry

/-- **Theorem 3.3 (Non-Commuting Modular Hamiltonian Splitting, Klein Rigidity & Explicit Witness)** -/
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
              (partialTraceB (harlowEncode code σ)) hρA.1 hσA.1) := by
  sorry

/-- **Theorem 3.4 (Concrete All-2-Cut `AME(4,3)` Tensor Network & `[[3,1,2]]_3` Qutrit Holographic Code)** -/
theorem ame43_and_qutrit_harlow_code :
    (∃ N : TensorNetwork (Fin 4) (Fin 3) (fun _ => 3),
      Function.Injective N.bdry ∧
      tensorNormSq (tnContract N) ≠ 0 ∧
      ∀ L : Finset (Fin 4), L.card = 2 →
        rtMinCutArea N L = Real.log 9 / Real.log 2 ∧
        vnEntropy (reducedDensityMatrix (tnContract N) L)
          (reducedDensityMatrix_isHermitian (tnContract N) L) =
          rtMinCutArea N L * Real.log 2) ∧
    (∃ code : HarlowHolographicCode (Fin 3) (Fin 3 × Fin 3) (Fin 3) (Fin 3),
      (∀ (a₁ a₂ a₃ b : Fin 3),
        harlowIsometry code ((a₁, a₂), a₃) b =
          if a₁ = b + a₃ ∧ a₂ = b + 2 * a₃ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) ∧
      (∀ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensityMatrix ρ),
        ∃ hρA : IsDensityMatrix (partialTraceB (harlowEncode code ρ)),
          vnEntropy (partialTraceB (harlowEncode code ρ)) hρA.1 =
            vnEntropy ρ hρ.1 + Real.log 3 ∧
          partialTraceB (code.U_A.conjTranspose *
            partialTraceB (harlowEncode code ρ) * code.U_A) = ρ)) := by
  sorry

/-- **Theorem 4.1 (Pre-Encoding Depolarizing JLMS Phase Diagram: Global Dominance, IVT Critical Crossover & Unbounded Separation at `r = 1`)** -/
theorem pre_encoding_depol_jlms_phase_diagram :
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
  sorry

end QTEQEC
