module

public import Mathlib

@[expose] public section

namespace QTEQEC

open scoped BigOperators ComplexOrder Matrix

/-!
The 13 tensor-network declarations below (`Tensor`, `tensorNormSq`, `normalizeTensor`,
`combineIdx`, `reducedDensityMatrix`, `reducedDensityMatrix_isHermitian`, `cutEntropy`,
`TensorNetwork`, `tnContract`, `tnCutEdges`, `rtCutBond`, `homologousCuts`, `rtMinCutArea`)
are carried forward verbatim from Stage I `quantum-tensor-entropy-palomar`
(`PALOMAR-2026-12-22-000047`, commit `de163f2593325ae6d62fc316086f943b9d69679f`, MIT License).
-/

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

end QTEQEC
