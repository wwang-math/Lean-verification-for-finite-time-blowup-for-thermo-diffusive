/-
# Basis traces: the frozen definitions

Definitions for the trace calculus that replaces the regularized determinant `det₂` in the
eigenvalue counts of the paper (Lemma `centralv4:pole-count`, Theorems `centralv4:two` and
`pocketv4:two`). Everything is relative to a fixed Hilbert basis `b` of a complex Hilbert space
`H`:

* `IsHS b A`: `∑ᵢ ‖A bᵢ‖²` is summable (Hilbert–Schmidt), with norm `hsNorm b A`;
* `btr b T = ∑ᵢ ⟪bᵢ, T bᵢ⟫` (the diagonal trace; meaningful when the series converges);
* `IsTC b T`: `T` is a finite sum of products of two Hilbert–Schmidt operators;
* `HSContinuousOn b A s`, `TCContinuousOn b T s`: continuity in these classes on a set;
* `btr₂ b T`: the block trace of an operator on `H × H`.

These definitions are fixed; the theory is developed in `BasisTrace.lean`.
-/
import ThermoBlowup.RieszProj

open Complex Metric Set Filter Topology
open scoped InnerProductSpace

namespace ThermoBlowup.BasisTrace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hilbert–Schmidt** with respect to the Hilbert basis `b`: `∑ᵢ ‖A bᵢ‖² < ∞`. -/
def IsHS (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : Prop :=
  Summable fun i => ‖A (b i)‖ ^ 2

/-- The Hilbert–Schmidt norm with respect to `b`. -/
noncomputable def hsNorm (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℝ :=
  Real.sqrt (∑' i, ‖A (b i)‖ ^ 2)

/-- **The diagonal trace** with respect to `b`. -/
noncomputable def btr (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' i, ⟪b i, T (b i)⟫_ℂ

/-- **Trace class, factorized form**: a finite sum of products of two Hilbert–Schmidt
operators. -/
def IsTC (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : Prop :=
  ∃ (n : ℕ) (A B : Fin n → H →L[ℂ] H), (∀ k, IsHS b (A k)) ∧ (∀ k, IsHS b (B k)) ∧
    T = ∑ k, A k * B k

/-- **Continuity in the Hilbert–Schmidt norm** on a set. -/
def HSContinuousOn (b : HilbertBasis ι ℂ H) (A : ℂ → H →L[ℂ] H) (s : Set ℂ) : Prop :=
  (∀ z ∈ s, IsHS b (A z)) ∧
    ∀ z ∈ s, Tendsto (fun w => hsNorm b (A w - A z)) (𝓝[s] z) (𝓝 0)

/-- **Trace-class continuity, factorized form**: a finite sum of products of two families
that are continuous in the Hilbert–Schmidt norm. -/
def TCContinuousOn (b : HilbertBasis ι ℂ H) (T : ℂ → H →L[ℂ] H) (s : Set ℂ) : Prop :=
  ∃ (n : ℕ) (A B : Fin n → ℂ → H →L[ℂ] H), (∀ k, HSContinuousOn b (A k) s) ∧
    (∀ k, HSContinuousOn b (B k) s) ∧ ∀ z ∈ s, T z = ∑ k, A k z * B k z

/-- The `(1,1)` block `fst ∘ T ∘ inl` of an operator on `H × H`. -/
noncomputable def blk₁₁ (T : H × H →L[ℂ] H × H) : H →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H H).comp (T.comp (ContinuousLinearMap.inl ℂ H H))

/-- The `(2,2)` block `snd ∘ T ∘ inr` of an operator on `H × H`. -/
noncomputable def blk₂₂ (T : H × H →L[ℂ] H × H) : H →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H).comp (T.comp (ContinuousLinearMap.inr ℂ H H))

/-- **The block trace** of an operator on `H × H`: the sum of the traces of its diagonal
blocks. -/
noncomputable def btr₂ (b : HilbertBasis ι ℂ H) (T : H × H →L[ℂ] H × H) : ℂ :=
  btr b (blk₁₁ T) + btr b (blk₂₂ T)

end ThermoBlowup.BasisTrace
