/-
# The realized augmented operator on its whole resolvent set

Task J (`SemigroupReal.lean`, `SemigroupReal2.lean`) proves that the realized coupled operator
`𝓛 = coupledLin`, the artificial operator `𝒜 = 𝓛(I - Π) - aΠ` and the frozen augmented operator
`B(w, κ) = (𝒜(w + κF) - (Pℓw)F, Pℓw)` (`fimiv7:Bs`) are sectorial, each with an explicit
resolvent on a Neumann-series region of the plane.

Here the compactness of the coupled resolvent is carried through the two bounded perturbations,
so that `B` has a compact resolvent; the resolvent then extends to every non-eigenvalue
(`resFam_spec`), and the sectorial structure of `B` holds on the whole set `nonEig B`
(`augmented_isSectorial_nonEig`). Consequently the spectral-subspace theorems of Task J apply to
`B` with the natural hypothesis "the eigenvalues of `B` outside the Riesz disc lie in
`Re z ≤ -c`":

* `augmented_representation`: Proposition `fimiv7:representation` for the realized `B_s`;
* `augmented_trick`: Lemma `uc8:trick` on the Riesz stable range, for every real `λ > -c`;
* `augmented_stable_laplace`: the growth bound and the Laplace formula of Lemma `uc8:laplace`
  on the Riesz stable range of `B`.
-/
import ThermoBlowup.SemigroupReal2

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.SemigroupReal

open ThermoBlowup.Sectorial

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M : ℝ}

/-- A compact operator composed with a bounded one is compact. -/
lemma isCompactOperator_mul_of_left {A B : E →L[ℂ] E} (hA : IsCompactOperator A) :
    IsCompactOperator (A * B) := by
  show IsCompactOperator (⇑A ∘ ⇑B)
  exact hA.comp_clm B

/-- **A sectorial operator with one compact resolvent is sectorial on its whole resolvent set**:
the resolvent extends (by `resFam_spec`) to a holomorphic, compact-valued two-sided inverse of
`z - T` at every non-eigenvalue, with the same sector data. -/
theorem isSectorial_nonEig_of_compact (hS : IsSectorial T U R ω θ M) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hc : IsCompactOperator (R z₀)) :
    ∃ R' : ℂ → E →L[ℂ] E, IsSectorial T (nonEig T) R' ω θ M ∧
      (∀ z, IsCompactOperator (R' z)) ∧ DifferentiableOn ℂ R' (nonEig T) ∧
      IsOpen (nonEig T) := by
  obtain ⟨H, hd, hU, hcpt⟩ := resFam_spec T (R z₀) hc z₀ (fun g => hS.resolvent.mem z₀ hz₀ g)
    (fun g => hS.resolvent.right z₀ hz₀ g)
  exact ⟨resFam (R z₀) z₀, isSectorial_on_nonEig hS hU H, hcpt, hd, hU⟩

/-- The vertex-plus-one point lies in the sector. -/
lemma add_one_mem_sector (hS : IsSectorial T U R ω θ M) : ((ω + 1 : ℝ) : ℂ) ∈ sector ω θ := by
  rw [mem_sector_iff hS.theta_gt hS.theta_lt]
  refine ⟨?_, ?_⟩
  · intro h
    have h' := congrArg Complex.re h
    simp at h'
  · have hα := sectorSlope_pos hS.theta_gt hS.theta_lt
    simp

/-- An eigenvalue-location hypothesis gives membership in `nonEig`. -/
lemma mem_nonEig_of_location {c₀ : ℂ} {r₀ c : ℝ}
    (heig : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → r₀ < dist μ c₀ → μ.re ≤ -c) :
    ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ nonEig T := by
  intro z hz hdist u hu
  by_contra hu0
  have hle := heig u z hu0 hu hdist
  linarith

end General

section Augmented

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The domain of the realized augmented operator. -/
noncomputable abbrev augDom (ha : 0 < a) : Submodule ℂ ((𝓗 × 𝓗) × ℂ) :=
  ((ouDomain ha).prod (ouDomain ha)).prod (⊤ : Submodule ℂ ℂ)

/-- **The realized frozen augmented operator** `B_s(W, k) = (𝒜(W + kF) - (Pℓ W)F, Pℓ W)` of
`fimiv7:Bs`, with `𝒜 = 𝓛(I - Π) - a_art Π`, `𝓛 = coupledLin`, `Π` the Riesz projection of the
disc `B(c₀, r₀)`. -/
noncomputable def augOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ)
    (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ) (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    augDom ha →ₗ[ℂ] (𝓗 × 𝓗) × ℂ :=
  frozenBComplex (artificialLin (coupledLin ha hν1 hν2 Vm β γ ρ) R c₀ r₀ a_art) ℓ F P

/-- **The realized augmented operator is sectorial on its whole resolvent set, with compact
resolvent** (`fimiv7:representation`, `uc8:laplace`): for the global compact resolvent `R` of the
realized coupled operator (`coupled_resolvent`), the frozen augmented operator `B` has a
holomorphic, compact-valued resolvent `R_B` on the non-eigenvalues of `B` and is sectorial there. -/
theorem augmented_isSectorial_nonEig (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (hcR : ∀ z, IsCompactOperator (R z))
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    ∃ (RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ) (ωB θB MB : ℝ),
      IsSectorial (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)
        (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)) RB ωB θB MB ∧
      (∀ z, IsCompactOperator (RB z)) ∧
      DifferentiableOn ℂ RB (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)) ∧
      IsOpen (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)) := by
  have hL := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  have hA := artificialLin_isSectorial hL c₀ r₀ a_art
  have hB := frozenBComplex_isSectorial hA ℓ F P
  -- compactness of the artificial resolvent at every point
  have hcA : ∀ z, IsCompactOperator (R z * Ring.inverse
      (1 - artificialPerturb R c₀ r₀ a_art * R z)) := fun z =>
    isCompactOperator_mul_of_left (hcR z)
  -- compactness of the augmented resolvent at every point
  have hcB : ∀ z, IsCompactOperator
      (((R z * Ring.inverse (1 - artificialPerturb R c₀ r₀ a_art * R z)).prodMap
          (z⁻¹ • (1 : ℂ →L[ℂ] ℂ))) *
        Ring.inverse (1 - frozenBPerturb (artificialLin (coupledLin ha hν1 hν2 Vm β γ ρ) R c₀ r₀
          a_art) ℓ F P *
          (R z * Ring.inverse (1 - artificialPerturb R c₀ r₀ a_art * R z)).prodMap
            (z⁻¹ • (1 : ℂ →L[ℂ] ℂ)))) := by
    intro z
    refine isCompactOperator_mul_of_left ?_
    exact ThermoBlowup.isCompactOperator_prodMap (hcA z)
      (isCompactOperator_of_locallyCompactSpace_dom _)
  obtain ⟨RB, hS', hc', hd', hU'⟩ :=
    isSectorial_nonEig_of_compact hB (hB.sector_sub (add_one_mem_sector hB)) (hcB _)
  exact ⟨RB, _, _, _, hS', hc', hd', hU'⟩

/-- **Proposition `fimiv7:representation` for the realized frozen augmented operator**: the
operator `B_s` generates an analytic semigroup `S(t)` on `(X × X) × ℂ` (Lemma `uc8:laplace`), and
for every classical solution `x' = B_s x + 𝔉` on `[s₀, S]` (differentiable at every point of the
interval) and every family of eigenpairs `B_sΦⱼ = λⱼΦⱼ` with left rows `Ψⱼ(B_s x) = λⱼΨⱼ(x)` along
the trajectory,
`x(s) = S(s-s₀)P⁻x(s₀) + ∫_{s₀}^s S(s-t)P⁻𝔉(t)dt + Σⱼ[e^{-λⱼ(S-s)}Ψⱼ(x(S)) - ∫_s^S e^{λⱼ(s-t)}Ψⱼ(𝔉(t))dt]Φⱼ`,
with `P⁻x = x - ΣⱼΨⱼ(x)Φⱼ`. -/
theorem augmented_representation (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (hcR : ∀ z, IsCompactOperator (R z))
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    ∃ (RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ) (ωB θB MB : ℝ),
      IsSectorial (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)
        (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)) RB ωB θB MB ∧
      ∀ {ι : Type} [Fintype ι] (Φ : ι → augDom ha) (Ψ : ι → ((𝓗 × 𝓗) × ℂ) →L[ℝ] ℝ)
        (lam : ι → ℝ) (x G : ℝ → (𝓗 × 𝓗) × ℂ) (s₀ s S : ℝ), s₀ ≤ s → s ≤ S →
        (∀ j, augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P (Φ j) =
          (lam j : ℂ) • (Φ j : (𝓗 × 𝓗) × ℂ)) →
        ∀ (hxD : ∀ t ∈ Icc s₀ S, x t ∈ augDom ha),
        (∀ t (ht : t ∈ Icc s₀ S), HasDerivAt x
          (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P ⟨x t, hxD t ht⟩ + G t) t) →
        (∀ j, ∀ t (ht : t ∈ Icc s₀ S),
          Ψ j (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P ⟨x t, hxD t ht⟩) =
            lam j * Ψ j (x t)) →
        ContinuousOn G (Icc s₀ S) →
        x s = (semigroup RB ωB θB (s - s₀) (x s₀ - ∑ j, Ψ j (x s₀) • (Φ j : (𝓗 × 𝓗) × ℂ)) +
            ∫ t in s₀..s, semigroup RB ωB θB (s - t)
              (G t - ∑ j, Ψ j (G t) • (Φ j : (𝓗 × 𝓗) × ℂ))) +
          ∑ j, (Real.exp (-(lam j * (S - s))) * Ψ j (x S) -
            ∫ t in s..S, Real.exp (lam j * (s - t)) * Ψ j (G t)) • (Φ j : (𝓗 × 𝓗) × ℂ) := by
  obtain ⟨RB, ωB, θB, MB, hS, -, -, -⟩ :=
    augmented_isSectorial_nonEig ha hν1 hν2 Vm β γ ρ hU HR hcR c₀ r₀ a_art ℓ F P
  have hD : Dense ((augDom ha : Submodule ℂ ((𝓗 × 𝓗) × ℂ)) : Set ((𝓗 × 𝓗) × ℂ)) :=
    dense_prod_submodule (coupledDomain_dense ha) dense_univ
  refine ⟨RB, ωB, θB, MB, hS, ?_⟩
  intro ι _ Φ Ψ lam x G s₀ s S hs₀ hsS hΦ hxD hx hΨ hG
  exact representation_full_of_sectorial hS hD hs₀ hsS hΦ hxD hx hΨ hG

/-- **Lemma `uc8:trick` and the stable part of Lemma `uc8:laplace` for the realized frozen
augmented operator**: with `RB` the resolvent of `B` on its non-eigenvalues and `S` its analytic
semigroup, for every eigenvalue-free circle `C(c₁, r₁)` such that the eigenvalues of `B` outside
`B(c₁, r₁)` have `Re μ ≤ -c`, and `Π` its Riesz projection:
`‖S(t)(1 - Π)‖ ≤ C_δe^{-(c-δ)t}` for every `δ > 0`; the Laplace formula
`∫_0^∞ e^{-zt}S(t)(1 - Π)x dt = R_B(z)(1 - Π)x` for every non-eigenvalue `z` with `Re z > -c`; and
for every real `λ > -c` (also a positive eigenvalue inside the disc) and every `r` in the domain,
`S(t)(1 - Π)r = ∫_0^∞ e^{-λσ}S(t + σ)(1 - Π)(λr - Br)dσ`. -/
theorem augmented_stable_laplace (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (hcR : ∀ z, IsCompactOperator (R z))
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P : ℂ) :
    ∃ (RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ) (ωB θB MB : ℝ),
      IsSectorial (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)
        (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P)) RB ωB θB MB ∧
      ∀ (c₁ : ℂ) (r₁ c : ℝ), 0 < r₁ →
        sphere c₁ r₁ ⊆ nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P) →
        (∀ (u : augDom ha) (μ : ℂ), (u : (𝓗 × 𝓗) × ℂ) ≠ 0 →
          augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P u = μ • (u : (𝓗 × 𝓗) × ℂ) →
          r₁ < dist μ c₁ → μ.re ≤ -c) →
        (∀ t : ℝ, 0 ≤ t →
          semigroup RB ωB θB t * rieszP RB c₁ r₁ = rieszP RB c₁ r₁ * semigroup RB ωB θB t) ∧
        (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          ‖semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁)‖ ≤ C * Real.exp (-(c - δ) * t)) ∧
        (∀ z : ℂ, -c < z.re → z ∈ nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P) →
          ∀ x, (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
            semigroup RB ωB θB t ((1 - rieszP RB c₁ r₁) x)) = RB z ((1 - rieszP RB c₁ r₁) x)) ∧
        (∀ (lam t : ℝ), -c < lam → 0 ≤ t → ∀ r : augDom ha,
          semigroup RB ωB θB t ((1 - rieszP RB c₁ r₁) (r : (𝓗 × 𝓗) × ℂ)) =
            ∫ σ in Ioi (0 : ℝ), Real.exp (-(lam * σ)) • semigroup RB ωB θB (t + σ)
              ((1 - rieszP RB c₁ r₁) ((lam : ℂ) • (r : (𝓗 × 𝓗) × ℂ) -
                augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P r))) := by
  obtain ⟨RB, ωB, θB, MB, hS, -, -, -⟩ :=
    augmented_isSectorial_nonEig ha hν1 hν2 Vm β γ ρ hU HR hcR c₀ r₀ a_art ℓ F P
  refine ⟨RB, ωB, θB, MB, hS, fun c₁ r₁ c hr₁ hcirc heig => ?_⟩
  have hspec := mem_nonEig_of_location heig
  exact ⟨fun t ht => semigroup_comm_rieszP hS hr₁ hcirc ht,
    fun δ hδ => norm_semigroup_comp_one_sub_rieszP_le hS hr₁ hcirc hspec hδ,
    fun z hz hzU x => laplace_subspace_complex_on_U hS hr₁ hcirc hspec hz hzU x,
    fun lam t hlam ht r => trick_semigroup_of_riesz hS hr₁ hcirc hspec hlam ht r⟩

end Augmented

end ThermoBlowup.SemigroupReal
