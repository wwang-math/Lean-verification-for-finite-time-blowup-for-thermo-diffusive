/-
# The coupled operator `𝓛` on `X ⊕ X` (Corollary `lowv4:coupled-spectrum`, Lemma
`centralv4:pole-count`)

On `𝓗 = L²((0, ∞), e^{-ax²/2})` the coupled linearization is
`𝓛 = [[T, B], [C, A + r]]` with `T = 𝒜_ν + μ - E` (the common-weight fuel realization),
`A = 𝒜₁` (the Neumann Ornstein–Uhlenbeck operator), and the bounded multipliers `B = -Ef`,
`C = ν⁻¹E`, `r = ν⁻¹Ef`, on the product of the Hermite domains. This file proves:
* `𝓛` has a compact right inverse of `s - 𝓛` for large `s` (diagonal right inverses of norm
  `O(1/s)` and a Neumann series for the bounded coupling), hence compact resolvent, and by the
  Fredholm alternative `z - 𝓛` is bijective exactly when `z` is not an eigenvalue;
* the exact correspondence with the Schur operator `S_z = √r Γ_z(I - EΦ_z)√r` when the scalar
  resolvents `Φ_z = (z - T)⁻¹` and `Γ_z = (z - A)⁻¹` exist: the eigenvectors of `𝓛` correspond to
  the fixed points of `S_z`, and `z - 𝓛` is bijective if and only if `I - S_z` is.
-/
import ThermoBlowup.FuelHolo

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### Block operators with a bounded coupling -/

section AbstractCoupled

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {D₁ : Submodule ℂ E₁} {D₂ : Submodule ℂ E₂}

/-- The block operator `𝓛(u, v) = (T₁u, T₂v) + B(u, v)` on `D₁ × D₂`. -/
def blockOp (T₁ : D₁ → E₁) (T₂ : D₂ → E₂) (B : E₁ × E₂ →L[ℂ] E₁ × E₂) (w : D₁.prod D₂) :
    E₁ × E₂ :=
  (T₁ ⟨(w : E₁ × E₂).1, (Submodule.mem_prod.mp w.2).1⟩,
    T₂ ⟨(w : E₁ × E₂).2, (Submodule.mem_prod.mp w.2).2⟩) + B (w : E₁ × E₂)

lemma isCompactOperator_prodMap {R₁ : E₁ →L[ℂ] E₁} {R₂ : E₂ →L[ℂ] E₂}
    (h₁ : IsCompactOperator R₁) (h₂ : IsCompactOperator R₂) :
    IsCompactOperator (R₁.prodMap R₂) := by
  have e : ((R₁.prodMap R₂ : E₁ × E₂ →L[ℂ] E₁ × E₂) : E₁ × E₂ → E₁ × E₂) =
      (fun w => (ContinuousLinearMap.inl ℂ E₁ E₂) (R₁ ((ContinuousLinearMap.fst ℂ E₁ E₂) w))) +
      (fun w => (ContinuousLinearMap.inr ℂ E₁ E₂) (R₂ ((ContinuousLinearMap.snd ℂ E₁ E₂) w))) := by
    funext ⟨x, y⟩
    simp
  rw [e]
  exact ((h₁.comp_clm _).clm_comp _).add ((h₂.comp_clm _).clm_comp _)

/-- **A compact right inverse of `s - 𝓛`** from compact right inverses of the diagonal entries and
a small coupling (`‖B‖max(‖R₁‖, ‖R₂‖) < 1`, Neumann series). -/
theorem blockOp_compact_rightInv [CompleteSpace E₁] [CompleteSpace E₂] (T₁ : D₁ → E₁)
    (T₂ : D₂ → E₂) (B : E₁ × E₂ →L[ℂ] E₁ × E₂) (s : ℂ)
    (R₁ : E₁ →L[ℂ] E₁) (R₂ : E₂ →L[ℂ] E₂) (hc₁ : IsCompactOperator R₁)
    (hc₂ : IsCompactOperator R₂) (hm₁ : ∀ g, R₁ g ∈ D₁) (hm₂ : ∀ g, R₂ g ∈ D₂)
    (hi₁ : ∀ g, s • R₁ g - T₁ ⟨R₁ g, hm₁ g⟩ = g) (hi₂ : ∀ g, s • R₂ g - T₂ ⟨R₂ g, hm₂ g⟩ = g)
    (hsmall : ‖B‖ * max ‖R₁‖ ‖R₂‖ < 1) :
    ∃ R : E₁ × E₂ →L[ℂ] E₁ × E₂, ∃ hm : ∀ g, R g ∈ D₁.prod D₂, IsCompactOperator R ∧
      ∀ g, s • R g - blockOp T₁ T₂ B ⟨R g, hm g⟩ = g := by
  set R₀ : E₁ × E₂ →L[ℂ] E₁ × E₂ := R₁.prodMap R₂ with hR₀
  have hR₀n : ‖R₀‖ ≤ max ‖R₁‖ ‖R₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun w => ?_
    rw [hR₀, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · exact (R₁.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
        (le_max_of_le_left (norm_nonneg _)))
    · exact (R₂.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (le_max_of_le_left (norm_nonneg _)))
  have hBR : ‖B.comp R₀‖ < 1 :=
    lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hR₀n (norm_nonneg _))) hsmall
  set W := Units.oneSub (B.comp R₀) hBR with hW
  set Wi : E₁ × E₂ →L[ℂ] E₁ × E₂ := ((W⁻¹ : (E₁ × E₂ →L[ℂ] E₁ × E₂)ˣ) :
    E₁ × E₂ →L[ℂ] E₁ × E₂) with hWi
  have hm : ∀ g, (R₀.comp Wi) g ∈ D₁.prod D₂ := fun g =>
    Submodule.mem_prod.mpr ⟨hm₁ _, hm₂ _⟩
  refine ⟨R₀.comp Wi, hm, (isCompactOperator_prodMap hc₁ hc₂).comp_clm Wi, fun g => ?_⟩
  have hWk : Wi g - B (R₀ (Wi g)) = g := by
    have h := congrArg (fun A : E₁ × E₂ →L[ℂ] E₁ × E₂ => A g) (Units.mul_inv W)
    simp only [hW, Units.val_oneSub, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply] at h
    exact h
  have hdiag : s • R₀ (Wi g) - (T₁ ⟨R₁ (Wi g).1, hm₁ _⟩, T₂ ⟨R₂ (Wi g).2, hm₂ _⟩) = Wi g := by
    refine Prod.ext ?_ ?_
    · simp only [hR₀, ContinuousLinearMap.coe_prodMap', Prod.fst_sub, Prod.smul_fst]
      exact hi₁ _
    · simp only [hR₀, ContinuousLinearMap.coe_prodMap', Prod.snd_sub, Prod.smul_snd]
      exact hi₂ _
  show s • R₀ (Wi g) - blockOp T₁ T₂ B ⟨R₀ (Wi g), hm g⟩ = g
  have e : blockOp T₁ T₂ B ⟨R₀ (Wi g), hm g⟩ =
      (T₁ ⟨R₁ (Wi g).1, hm₁ _⟩, T₂ ⟨R₂ (Wi g).2, hm₂ _⟩) + B (R₀ (Wi g)) := rfl
  rw [e]
  linear_combination (norm := module) hdiag + hWk

/-- **The Fredholm alternative for the block operator**: `z - 𝓛` maps `D₁ × D₂` onto `E₁ × E₂` when
`z` is not an eigenvalue. -/
theorem blockOp_surj [CompleteSpace E₁] [CompleteSpace E₂] (T₁ : D₁ → E₁) (T₂ : D₂ → E₂)
    (B : E₁ × E₂ →L[ℂ] E₁ × E₂) (s : ℂ) (R : E₁ × E₂ →L[ℂ] E₁ × E₂)
    (hm : ∀ g, R g ∈ D₁.prod D₂) (hc : IsCompactOperator R)
    (hi : ∀ g, s • R g - blockOp T₁ T₂ B ⟨R g, hm g⟩ = g) (z : ℂ)
    (hnot : ∀ w : D₁.prod D₂, blockOp T₁ T₂ B w = z • (w : E₁ × E₂) → (w : E₁ × E₂) = 0)
    (g : E₁ × E₂) : ∃ w : D₁.prod D₂, z • (w : E₁ × E₂) - blockOp T₁ T₂ B w = g := by
  by_cases hz : z = s
  · exact ⟨⟨R g, hm g⟩, by rw [hz]; exact hi g⟩
  · exact surj_of_compact_resolvent (blockOp T₁ T₂ B) R hc s hm hi z hz hnot g

end AbstractCoupled

/-! ### Bounded multipliers -/

/-- A bounded measurable real multiplier. -/
structure Mult where
  /-- the function -/
  f : ℝ → ℝ
  meas : Measurable f
  /-- the bound -/
  K : ℝ
  K0 : 0 ≤ K
  bound : ∀ x, |f x| ≤ K

/-- The multiplication operator of a bounded multiplier. -/
noncomputable def Mult.op (M : Mult) {μ : Measure ℝ} : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulOp M.f M.meas M.K0 M.bound

lemma Mult.norm_op_le (M : Mult) {μ : Measure ℝ} : ‖(M.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ M.K :=
  norm_mulOp_le M.f M.meas M.K0 M.bound

lemma Mult.op_ae (M : Mult) {μ : Measure ℝ} (u : Lp ℂ 2 μ) :
    ((M.op u : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun x => (M.f x : ℂ) * u x :=
  mulOp_ae M.f M.meas M.K0 M.bound u

/-- `M_V M_W = M_{VW}`. -/
lemma Mult.op_comp {M N P : Mult} (h : ∀ x, P.f x = M.f x * N.f x) {μ : Measure ℝ}
    (u : Lp ℂ 2 μ) : M.op (N.op u) = P.op u := by
  apply Lp.ext
  filter_upwards [M.op_ae (N.op u), N.op_ae u, P.op_ae u] with x h1 h2 h3
  rw [h1, h2, h3, h x]; push_cast; ring

/-- `M_V = cM_W` when `V = cW`. -/
lemma Mult.op_smul {M N : Mult} {c : ℝ} (h : ∀ x, M.f x = c * N.f x) {μ : Measure ℝ}
    (u : Lp ℂ 2 μ) : M.op u = (c : ℂ) • N.op u := by
  apply Lp.ext
  filter_upwards [M.op_ae u, N.op_ae u, Lp.coeFn_smul (c : ℂ) (N.op u)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, h x, smul_eq_mul]; push_cast; ring

/-! ### The concrete coupled operator -/

section Concrete

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The coupling `(u, v) ↦ (M_βv, M_γu + M_ρv)` (for `𝓛`: `β = -Ef`, `γ = ν⁻¹E`, `ρ = ν⁻¹Ef`). -/
noncomputable def couplingOp (β γ ρ : Mult) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  ((β.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗)).prod
    ((γ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
      (ρ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗))

lemma couplingOp_apply (β γ ρ : Mult) (w : 𝓗 × 𝓗) :
    couplingOp (a := a) β γ ρ w = (β.op w.2, γ.op w.1 + ρ.op w.2) := rfl

lemma norm_couplingOp_le (β γ ρ : Mult) :
    ‖couplingOp (a := a) β γ ρ‖ ≤ β.K + γ.K + ρ.K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [β.K0, γ.K0, ρ.K0]) fun w => ?_
  rw [couplingOp_apply, Prod.norm_def, Prod.norm_def]
  have h1 := (β.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2
  have h2 := (γ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.1
  have h3 := (ρ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2
  have n1 := β.norm_op_le (μ := ouMeasure a)
  have n2 := γ.norm_op_le (μ := ouMeasure a)
  have n3 := ρ.norm_op_le (μ := ouMeasure a)
  have m1 : ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_left _ _
  have m2 : ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_right _ _
  have hM : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_max_of_le_left (norm_nonneg _)
  refine max_le ?_ ?_
  · calc ‖β.op w.2‖ ≤ ‖(β.op : 𝓗 →L[ℂ] 𝓗)‖ * ‖w.2‖ := h1
      _ ≤ β.K * max ‖w.1‖ ‖w.2‖ := mul_le_mul n1 m2 (norm_nonneg _) β.K0
      _ ≤ (β.K + γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ :=
          mul_le_mul_of_nonneg_right (by linarith [γ.K0, ρ.K0]) hM
  · calc ‖γ.op w.1 + ρ.op w.2‖ ≤ ‖γ.op w.1‖ + ‖ρ.op w.2‖ := norm_add_le _ _
      _ ≤ γ.K * max ‖w.1‖ ‖w.2‖ + ρ.K * max ‖w.1‖ ‖w.2‖ :=
          add_le_add (h2.trans (mul_le_mul n2 m1 (norm_nonneg _) γ.K0))
            (h3.trans (mul_le_mul n3 m2 (norm_nonneg _) ρ.K0))
      _ ≤ (β.K + γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ := by nlinarith [β.K0]

/-- **The coupled operator** `𝓛(u, v) = (Tu + M_βv, 𝒜₁v + M_γu + M_ρv)` on the product of the
Hermite domains, with `T = Λ𝒜₁ + M_V` the common-weight fuel realization. -/
noncomputable def coupledOp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (w : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗 :=
  blockOp (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound) (ouGen ha) (couplingOp β γ ρ) w

/-- **The free thermal resolvent at a positive `s` is compact**, with norm `≤ 2/s`. -/
lemma freeResolvent_compact (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    ∃ R : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, R g ∈ ouDomain ha, IsCompactOperator R ∧ ‖R‖ ≤ 2 / s ∧
      ∀ g, (s : ℂ) • R g - ouGen ha ⟨R g, hm g⟩ = g := by
  have hre : -(a / 8) ≤ ((s : ℂ)).re := by simp; linarith [ha]
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨freeResolvent ha hre hs0, freeResolvent_mem_ouDomain ha hre hs0, ?_, ?_,
    resolvent_right_inverse ha hre hs0⟩
  · refine isCompactOperator_of_domain ha (freeResolvent ha hre hs0)
      ((s : ℂ) • freeResolvent ha hre hs0 - ContinuousLinearMap.id ℂ _)
      (freeResolvent_mem_ouDomain ha hre hs0) (fun g => ?_)
    have h := resolvent_right_inverse ha hre hs0 g
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply]
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := norm_freeResolvent_le ha hre hs0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h
    rw [le_div_iff₀ hs]; linarith

/-- **`𝓛` has a compact resolvent**: a compact right inverse of `s - 𝓛` for a large real `s`. -/
theorem coupledOp_compact_rightInv (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    ∃ s : ℝ, 0 < s ∧ ∃ R : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗,
      ∃ hm : ∀ g, R g ∈ (ouDomain ha).prod (ouDomain ha), IsCompactOperator R ∧
        ∀ g, (s : ℂ) • R g - coupledOp ha hν1 hν2 Vm β γ ρ ⟨R g, hm g⟩ = g := by
  set c := β.K + γ.K + ρ.K with hc
  have hc0 : 0 ≤ c := by linarith [β.K0, γ.K0, ρ.K0]
  set s : ℝ := 8 * Vm.K + 16 * c + 1 with hs
  have hs0 : 0 < s := by linarith [Vm.K0]
  obtain ⟨R₁, hm₁, hc₁, hn₁, hi₁⟩ := commonOp_compact_rightInv ha hν1 hν2 Vm.meas Vm.K0 Vm.bound
    (s := s) hs0 (by linarith)
  obtain ⟨R₂, hm₂, hc₂, hn₂, hi₂⟩ := freeResolvent_compact ha hs0
  have hmax : max ‖R₁‖ ‖R₂‖ ≤ 8 / s :=
    max_le hn₁ (hn₂.trans (div_le_div_of_nonneg_right (by norm_num) hs0.le))
  have hsmall : ‖couplingOp (a := a) β γ ρ‖ * max ‖R₁‖ ‖R₂‖ < 1 := by
    calc ‖couplingOp (a := a) β γ ρ‖ * max ‖R₁‖ ‖R₂‖ ≤ c * (8 / s) :=
          mul_le_mul (norm_couplingOp_le β γ ρ) hmax (le_max_of_le_left (norm_nonneg _)) hc0
      _ < 1 := by rw [mul_div_assoc', div_lt_one hs0]; linarith [Vm.K0]
  obtain ⟨R, hm, hcR, hR⟩ := blockOp_compact_rightInv
    (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound) (ouGen ha) (couplingOp β γ ρ) (s : ℂ)
    R₁ R₂ hc₁ hc₂ hm₁ hm₂ hi₁ hi₂ hsmall
  exact ⟨s, hs0, R, hm, hcR, hR⟩

lemma coupledOp_add (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (w w' : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 Vm β γ ρ (w + w') =
      coupledOp ha hν1 hν2 Vm β γ ρ w + coupledOp ha hν1 hν2 Vm β γ ρ w' := by
  simp only [coupledOp, blockOp, Submodule.coe_add, map_add]
  have h1 := commonOp_add ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
    ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ ⟨(w' : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w'.2).1⟩
  have h2 := ouGen_add ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩
    ⟨(w' : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w'.2).2⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]
    rw [show (⟨(w : 𝓗 × 𝓗).1 + (w' : 𝓗 × 𝓗).1, _⟩ : ouDomain ha) =
      ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ +
        ⟨(w' : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w'.2).1⟩ from rfl, h1]
    abel
  · simp only [Prod.snd_add]
    rw [show (⟨(w : 𝓗 × 𝓗).2 + (w' : 𝓗 × 𝓗).2, _⟩ : ouDomain ha) =
      ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ +
        ⟨(w' : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w'.2).2⟩ from rfl, h2]
    abel

lemma coupledOp_smul (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult) (c : ℂ)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 Vm β γ ρ (c • w) = c • coupledOp ha hν1 hν2 Vm β γ ρ w := by
  simp only [coupledOp, blockOp, Submodule.coe_smul, map_smul]
  have h1 := commonOp_smul ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound c
    ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩
  have h2 := ouGen_smul ha c ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    rw [show (⟨c • (w : 𝓗 × 𝓗).1, _⟩ : ouDomain ha) =
      c • ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ from rfl, h1, smul_add]
  · simp only [Prod.snd_add, Prod.smul_snd]
    rw [show (⟨c • (w : 𝓗 × 𝓗).2, _⟩ : ouDomain ha) =
      c • ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ from rfl, h2, smul_add]

/-- **The Fredholm alternative for `𝓛`**: `z - 𝓛` is a bijection of the product domain onto
`𝓗 × 𝓗` exactly when `z` is not an eigenvalue of `𝓛`. -/
theorem coupledOp_bijective_iff (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (z : ℂ) :
    Function.Bijective (fun w : (ouDomain ha).prod (ouDomain ha) =>
        z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w) ↔
      ∀ w : (ouDomain ha).prod (ouDomain ha),
        coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗) → (w : 𝓗 × 𝓗) = 0 := by
  constructor
  · intro hbij w hw
    have h0 : coupledOp ha hν1 hν2 Vm β γ ρ 0 = 0 := by
      have := coupledOp_smul ha hν1 hν2 Vm β γ ρ 0 0
      rwa [zero_smul, zero_smul] at this
    have h1 : z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w =
        z • ((0 : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) -
          coupledOp ha hν1 hν2 Vm β γ ρ 0 := by
      rw [hw, sub_self, h0, Submodule.coe_zero, smul_zero, sub_zero]
    rw [hbij.1 h1, Submodule.coe_zero]
  · intro hnot
    refine ⟨fun w w' hww => ?_, fun g => ?_⟩
    · have hs := coupledOp_add ha hν1 hν2 Vm β γ ρ (w - w') w'
      rw [sub_add_cancel] at hs
      have h1 : coupledOp ha hν1 hν2 Vm β γ ρ (w - w') = z • ((w - w' :
          (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) := by
        have e : coupledOp ha hν1 hν2 Vm β γ ρ (w - w') =
            coupledOp ha hν1 hν2 Vm β γ ρ w - coupledOp ha hν1 hν2 Vm β γ ρ w' := by
          rw [hs]; abel
        rw [e, Submodule.coe_sub]
        simp only at hww
        linear_combination (norm := module) (-1 : ℂ) • hww
      have := hnot _ h1
      rw [Submodule.coe_sub, sub_eq_zero] at this
      exact Subtype.ext this
    · obtain ⟨s, -, R, hm, hc, hR⟩ := coupledOp_compact_rightInv ha hν1 hν2 Vm β γ ρ
      exact blockOp_surj _ _ _ (s : ℂ) R hm hc hR z hnot g

end Concrete

/-! ### The Schur operator `S_z` and the exact spectral correspondence -/

section Schur

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The Schur operator** `S_z = √r Γ_z(I - EΦ_z)√r` (Corollary `lowv4:coupled-spectrum`,
Lemma `centralv4:pole-count`). -/
noncomputable def schurOp (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  (sr.op : 𝓗 →L[ℂ] 𝓗).comp (Γ.comp ((ContinuousLinearMap.id ℂ 𝓗 -
    (ME.op : 𝓗 →L[ℂ] 𝓗).comp Φ).comp sr.op))

lemma schurOp_apply (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) (h : 𝓗) :
    schurOp sr ME Γ Φ h = sr.op (Γ (sr.op h - ME.op (Φ (sr.op h)))) := rfl

variable (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ sr ME : Mult)
  (hβ : ∀ u : Lp ℂ 2 (ouMeasure a), β.op u = (-(ν : ℂ)) • sr.op (sr.op u))
  (hγ : ∀ u : Lp ℂ 2 (ouMeasure a), γ.op u = (ν : ℂ)⁻¹ • ME.op u)
  (hρ : ∀ u : Lp ℂ 2 (ouMeasure a), ρ.op u = sr.op (sr.op u))
  (z : ℂ) (Γ Φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hΓm : ∀ g, Γ g ∈ ouDomain ha)
  (hΓi : ∀ g, z • Γ g - ouGen ha ⟨Γ g, hΓm g⟩ = g)
  (hΓl : ∀ v : ouDomain ha, Γ (z • (v : Lp ℂ 2 (ouMeasure a)) - ouGen ha v) = v)
  (hΦm : ∀ g, Φ g ∈ ouDomain ha)
  (hΦi : ∀ g, z • Φ g - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ g, hΦm g⟩ = g)
  (hT : ∀ u : ouDomain ha, commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : Lp ℂ 2 (ouMeasure a)) →
    (u : Lp ℂ 2 (ouMeasure a)) = 0)

include hΦi hT in
/-- `Φ_z` is also a left inverse of `z - T` (no eigenvector at `z`). -/
lemma fuel_left_inverse (u : ouDomain ha) :
    Φ (z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u) = u := by
  set g := z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u with hg
  set x : ouDomain ha := ⟨Φ g, hΦm g⟩ with hx
  have h1 := hΦi g
  have hs := commonOp_add ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound (u - x) x
  rw [sub_add_cancel] at hs
  have h2 : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound (u - x) = z • ((u - x : ouDomain ha) :
      𝓗) := by
    have e : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound (u - x) =
        commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u -
          commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound x := by rw [hs]; abel
    rw [e, Submodule.coe_sub]
    have h1' : z • (x : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound x = g := h1
    rw [hg] at h1'
    linear_combination (norm := module) h1'
  have := hT _ h2
  rw [Submodule.coe_sub, sub_eq_zero] at this
  exact this.symm

include hβ hγ hρ hΓl hΦi hT in
/-- **An eigenvector of `𝓛` gives a fixed point of `S_z`**: for `𝓛(u, v) = z(u, v)`, `h = √rv`
satisfies `S_zh = h`, with `u = -νΦ_z√rh`, `v = Γ_z(I - EΦ_z)√rh`; in particular `h = 0` forces
`(u, v) = 0`. -/
theorem schur_of_eigen (w : (ouDomain ha).prod (ouDomain ha))
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗)) :
    schurOp sr ME Γ Φ (sr.op (w : 𝓗 × 𝓗).2) = sr.op (w : 𝓗 × 𝓗).2 ∧
      (sr.op (w : 𝓗 × 𝓗).2 = 0 → (w : 𝓗 × 𝓗) = 0) := by
  set u : ouDomain ha := ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ with hu
  set v : ouDomain ha := ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ with hv
  set h := sr.op (w : 𝓗 × 𝓗).2 with hh
  have hw1 := congrArg Prod.fst hw
  have hw2 := congrArg Prod.snd hw
  simp only [coupledOp, blockOp, Prod.fst_add, Prod.snd_add, couplingOp_apply, Prod.smul_fst,
    Prod.smul_snd] at hw1 hw2
  -- the fuel row: `u = -νΦ_z√rh`
  have hu1 : z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
      (-(ν : ℂ)) • sr.op h := by
    rw [hβ] at hw1
    show z • (w : 𝓗 × 𝓗).1 - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = _
    rw [← hw1]; abel
  have huΦ : (u : 𝓗) = (-(ν : ℂ)) • Φ (sr.op h) := by
    rw [← fuel_left_inverse ha hν1 hν2 Vm z Φ hΦm hΦi hT u, hu1, map_smul]
  -- the thermal row: `v = Γ_z(√rh - EΦ_z√rh)`
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hv1 : z • (v : 𝓗) - ouGen ha v = sr.op h - ME.op (Φ (sr.op h)) := by
    rw [hγ, hρ] at hw2
    have e : (ν : ℂ)⁻¹ • ME.op (u : 𝓗) = -ME.op (Φ (sr.op h)) := by
      rw [huΦ, map_smul, smul_smul, inv_mul_eq_div, neg_div, div_self hν0, neg_one_smul]
    show z • (w : 𝓗 × 𝓗).2 - ouGen ha v = _
    rw [← hw2, show (u : 𝓗) = (w : 𝓗 × 𝓗).1 from rfl] at *
    rw [e] at hw2 ⊢
    linear_combination (norm := module) hw2
  have hvΓ : (v : 𝓗) = Γ (sr.op h - ME.op (Φ (sr.op h))) := by
    rw [← hΓl v, hv1]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [schurOp_apply]
    show sr.op (Γ (sr.op h - ME.op (Φ (sr.op h)))) = sr.op (v : 𝓗)
    rw [hvΓ]
  · have hu0 : (u : 𝓗) = 0 := by rw [huΦ, h0, map_zero, map_zero, smul_zero]
    have hv0 : (v : 𝓗) = 0 := by rw [hvΓ, h0]; simp only [map_zero, sub_zero]
    exact Prod.ext hu0 hv0

include hβ hγ hρ hΓi hΦi in
/-- **A fixed point of `S_z` gives an eigenvector of `𝓛`**: `(u, v) = (-νΦ_z√rh, K_z√rh)` with
`K_z = Γ_z(I - EΦ_z)` lies in the product domain, solves `𝓛(u, v) = z(u, v)`, and `√rv = h`. -/
theorem eigen_of_schur (h : 𝓗) (hS : schurOp sr ME Γ Φ h = h) :
    ∃ w : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗) ∧ sr.op (w : 𝓗 × 𝓗).2 = h := by
  set u : ouDomain ha := (-(ν : ℂ)) • ⟨Φ (sr.op h), hΦm _⟩ with hu
  set v : ouDomain ha := ⟨Γ (sr.op h - ME.op (Φ (sr.op h))), hΓm _⟩ with hv
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsv : sr.op (v : 𝓗) = h := hS
  refine ⟨⟨((u : 𝓗), (v : 𝓗)), Submodule.mem_prod.mpr ⟨u.2, v.2⟩⟩, ?_, hsv⟩
  refine Prod.ext ?_ ?_
  · show commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u + β.op (v : 𝓗) = z • (u : 𝓗)
    have hTu : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
        (-(ν : ℂ)) • commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ (sr.op h), hΦm _⟩ := by
      rw [hu, commonOp_smul]
    rw [hTu, hβ, hsv]
    have h1 := hΦi (sr.op h)
    show (-(ν : ℂ)) • commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ (sr.op h), hΦm _⟩ +
      (-(ν : ℂ)) • sr.op h = z • ((-(ν : ℂ)) • Φ (sr.op h))
    linear_combination (norm := module) (ν : ℂ) • h1
  · show ouGen ha v + (γ.op (u : 𝓗) + ρ.op (v : 𝓗)) = z • (v : 𝓗)
    rw [hγ, hρ, hsv]
    have h1 := hΓi (sr.op h - ME.op (Φ (sr.op h)))
    have e : (ν : ℂ)⁻¹ • ME.op (u : 𝓗) = -ME.op (Φ (sr.op h)) := by
      rw [hu, Submodule.coe_smul, map_smul, smul_smul, inv_mul_eq_div, neg_div, div_self hν0,
        neg_one_smul]
    rw [e]
    show ouGen ha ⟨Γ (sr.op h - ME.op (Φ (sr.op h))), _⟩ + (-ME.op (Φ (sr.op h)) + sr.op h) =
      z • Γ (sr.op h - ME.op (Φ (sr.op h)))
    linear_combination (norm := module) (-1 : ℂ) • h1

include hβ hγ hρ hΓi hΓl hΦi hT in
/-- **The exact spectral correspondence** (Corollary `lowv4:coupled-spectrum`): `z` is an
eigenvalue of `𝓛` if and only if `S_z` has a nonzero fixed point. -/
theorem coupled_eigen_iff_schur :
    (∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
        coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗)) ↔
      ∃ h : 𝓗, h ≠ 0 ∧ schurOp sr ME Γ Φ h = h := by
  constructor
  · rintro ⟨w, hw0, hw⟩
    obtain ⟨hS, hz⟩ := schur_of_eigen ha hν1 hν2 Vm β γ ρ sr ME hβ hγ hρ z Γ Φ hΓl hΦm hΦi hT w hw
    exact ⟨_, fun h0 => hw0 (hz h0), hS⟩
  · rintro ⟨h, h0, hS⟩
    obtain ⟨w, hw, hsv⟩ := eigen_of_schur ha hν1 hν2 Vm β γ ρ sr ME hβ hγ hρ z Γ Φ hΓm hΓi hΦm hΦi h hS
    refine ⟨w, fun hw0 => h0 ?_, hw⟩
    rw [← hsv, hw0, Prod.snd_zero, map_zero]

include hβ hγ hρ hΓi hΓl hΦi hT in
/-- **`z - 𝓛` is invertible exactly when `I - S_z` is** (for compact `Γ_z`). -/
theorem coupled_bijective_iff_schur (hΓc : IsCompactOperator Γ) :
    Function.Bijective (fun w : (ouDomain ha).prod (ouDomain ha) =>
        z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w) ↔
      Function.Bijective (ContinuousLinearMap.id ℂ 𝓗 - schurOp sr ME Γ Φ) := by
  have hSc : IsCompactOperator (schurOp sr ME Γ Φ) := by
    have h1 : IsCompactOperator (Γ.comp ((ContinuousLinearMap.id ℂ 𝓗 -
        (ME.op : 𝓗 →L[ℂ] 𝓗).comp Φ).comp sr.op)) := hΓc.comp_clm _
    exact h1.clm_comp (sr.op : 𝓗 →L[ℂ] 𝓗)
  rw [coupledOp_bijective_iff]
  constructor
  · intro hnot
    have hnoteig : ¬ Module.End.HasEigenvalue ((schurOp sr ME Γ Φ : 𝓗 →L[ℂ] 𝓗) :
        Module.End ℂ 𝓗) 1 := by
      intro hev
      obtain ⟨g, hg⟩ := hev.exists_hasEigenvector
      have hSg : schurOp sr ME Γ Φ g = g := by
        have := hg.apply_eq_smul; rwa [one_smul] at this
      obtain ⟨w, hw, hsv⟩ := eigen_of_schur ha hν1 hν2 Vm β γ ρ sr ME hβ hγ hρ z Γ Φ hΓm hΓi
        hΦm hΦi g hSg
      have := hnot w hw
      apply hg.2
      rw [← hsv, this, Prod.snd_zero, map_zero]
    have hres := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet hSc one_ne_zero).resolve_left
      hnoteig
    rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
    convert hres using 2
    ext g
    simp [Algebra.algebraMap_eq_smul_one]
  · intro hbij w hw
    obtain ⟨hS, hz⟩ := schur_of_eigen ha hν1 hν2 Vm β γ ρ sr ME hβ hγ hρ z Γ Φ hΓl hΦm hΦi hT w hw
    refine hz (hbij.1 ?_)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hS, sub_self, map_zero]

end Schur

/-! ### The paper's coupled operator -/

section Paper

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The fuel resolvent as a bounded operator**: off the eigenvalues of `T_m`, `z - T_m` has a
bounded right inverse `Φ_z` into the domain (`Φ_z = R(1 + (z - s)R)⁻¹` for the compact right inverse
`R` of `s - T_m`). -/
theorem commonOp_resolvent_clm (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) (z : ℂ)
    (hnot : ∀ u : ouDomain ha, commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
      z • (u : 𝓗) → (u : 𝓗) = 0) :
    ∃ Φ : 𝓗 →L[ℂ] 𝓗, ∃ hm : ∀ g, Φ g ∈ ouDomain ha,
      ∀ g, z • Φ g - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ g, hm g⟩ = g := by
  obtain ⟨R, hRm, hRc, -, hRi⟩ := commonOp_compact_rightInv ha hν1 hν2 Vm.meas Vm.K0 Vm.bound
    (s := 8 * Vm.K + 1) (by linarith [Vm.K0]) (by linarith [Vm.K0])
  have hU := isUnit_of_not_eigen (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound) R hRc _ hRm hRi
    z hnot
  exact ⟨R * Ring.inverse (1 + (z - ((8 * Vm.K + 1 : ℝ) : ℂ)) • R), fun g => hRm _,
    solve_of_unit (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound) R _ hRm hRi z hU⟩

/-- **The thermal resolvent is compact** for `Re z ≥ -a/8`, `z ≠ 0`. -/
lemma isCompactOperator_freeResolvent (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) :
    IsCompactOperator (freeResolvent ha hz hz0) := by
  refine isCompactOperator_of_domain ha (freeResolvent ha hz hz0)
    (z • freeResolvent ha hz hz0 - ContinuousLinearMap.id ℂ _)
    (freeResolvent_mem_ouDomain ha hz hz0) (fun g => ?_)
  have h := resolvent_right_inverse ha hz hz0 g
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  linear_combination (norm := module) (-1 : ℂ) • h

/-- The reaction data of the coupled linearization: `E ≥ 0` and `F = Ef ≥ 0` bounded measurable,
and the fuel constant `μ`. -/
structure CoupledProfile where
  /-- the reaction `E = e^w` -/
  E : ℝ → ℝ
  /-- the product `Ef` -/
  F : ℝ → ℝ
  /-- the fuel constant -/
  μ : ℝ
  hE : Measurable E
  hF : Measurable F
  KE : ℝ
  KF : ℝ
  hE0 : ∀ x, 0 ≤ E x
  hEb : ∀ x, E x ≤ KE
  hF0 : ∀ x, 0 ≤ F x
  hFb : ∀ x, F x ≤ KF

namespace CoupledProfile

variable (P : CoupledProfile)

lemma KE0 : 0 ≤ P.KE := (P.hE0 0).trans (P.hEb 0)
lemma KF0 : 0 ≤ P.KF := (P.hF0 0).trans (P.hFb 0)

/-- `V = μ - E`. -/
noncomputable def Vm : Mult :=
  ⟨fun x => P.μ - P.E x, measurable_const.sub P.hE, |P.μ| + P.KE, by
    have := P.KE0; positivity, fun x => by
    rw [abs_le]; constructor <;> linarith [abs_nonneg P.μ, le_abs_self P.μ, neg_abs_le P.μ,
      P.hE0 x, P.hEb x]⟩

/-- `E`. -/
noncomputable def ME : Mult :=
  ⟨P.E, P.hE, P.KE, P.KE0, fun x => by rw [abs_of_nonneg (P.hE0 x)]; exact P.hEb x⟩

/-- `B = -Ef`. -/
noncomputable def Bm : Mult :=
  ⟨fun x => -P.F x, P.hF.neg, P.KF, P.KF0, fun x => by
    rw [abs_neg, abs_of_nonneg (P.hF0 x)]; exact P.hFb x⟩

/-- `C = ν⁻¹E`. -/
noncomputable def Cm (hν : 0 < ν) : Mult :=
  ⟨fun x => ν⁻¹ * P.E x, measurable_const.mul P.hE, ν⁻¹ * P.KE,
    mul_nonneg (inv_nonneg.mpr hν.le) P.KE0, fun x => by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) (P.hE0 x))]
    exact mul_le_mul_of_nonneg_left (P.hEb x) (inv_nonneg.mpr hν.le)⟩

/-- `r = ν⁻¹Ef`. -/
noncomputable def Rm (hν : 0 < ν) : Mult :=
  ⟨fun x => ν⁻¹ * P.F x, measurable_const.mul P.hF, ν⁻¹ * P.KF,
    mul_nonneg (inv_nonneg.mpr hν.le) P.KF0, fun x => by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) (P.hF0 x))]
    exact mul_le_mul_of_nonneg_left (P.hFb x) (inv_nonneg.mpr hν.le)⟩

/-- `√r`. -/
noncomputable def Sr (hν : 0 < ν) : Mult :=
  ⟨fun x => √(ν⁻¹ * P.F x), (measurable_const.mul P.hF).sqrt, √(ν⁻¹ * P.KF), Real.sqrt_nonneg _,
    fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (P.hFb x) (inv_nonneg.mpr hν.le))⟩

lemma sr_sr (hν : 0 < ν) (u : 𝓗) : (P.Sr hν).op ((P.Sr hν).op u) = (P.Rm hν).op u :=
  Mult.op_comp (fun x => by
    show ν⁻¹ * P.F x = √(ν⁻¹ * P.F x) * √(ν⁻¹ * P.F x)
    rw [Real.mul_self_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (P.hF0 x))]) u

lemma hβ (hν : 0 < ν) (u : 𝓗) :
    P.Bm.op u = (-(ν : ℂ)) • (P.Sr hν).op ((P.Sr hν).op u) := by
  rw [P.sr_sr hν, Mult.op_smul (N := P.Rm hν) (c := -ν) (fun x => by
    show -P.F x = -ν * (ν⁻¹ * P.F x)
    field_simp) u]
  push_cast; rfl

lemma hγ (hν : 0 < ν) (u : 𝓗) : (P.Cm hν).op u = (ν : ℂ)⁻¹ • P.ME.op u := by
  rw [Mult.op_smul (N := P.ME) (c := ν⁻¹) (fun x => rfl) u]
  push_cast; rfl

lemma hρ (hν : 0 < ν) (u : 𝓗) : (P.Rm hν).op u = (P.Sr hν).op ((P.Sr hν).op u) :=
  (P.sr_sr hν u).symm

/-- **The coupled linearization** `𝓛 = [[T, B], [C, A + r]]` (Corollary `lowv4:coupled-spectrum`,
Section `centralv4`). -/
noncomputable def L (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (ouDomain ha).prod (ouDomain ha) → 𝓗 × 𝓗 :=
  coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))

end CoupledProfile

/-- **Corollary `lowv4:coupled-spectrum` and Lemma `centralv4:pole-count`, the operator part**:
for the coupled linearization `𝓛` on `𝓗 × 𝓗` (product of the Hermite domains):
`𝓛` has compact resolvent and `z - 𝓛` is invertible exactly off its eigenvalues; and at every `z`
with `Re z ≥ -a/8`, `z ≠ 0` that is not an eigenvalue of the fuel realization `T`, with
`Φ_z = (z - T)⁻¹`, `Γ_z = (z - A)⁻¹` and `S_z = √rΓ_z(I - EΦ_z)√r`, `z` is an eigenvalue of `𝓛`
iff `S_z` has a nonzero fixed point, and `z - 𝓛` is invertible iff `I - S_z` is. -/
theorem lowv4_coupled_spectrum (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    (∃ s : ℝ, 0 < s ∧ ∃ R : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗,
      ∃ hm : ∀ g, R g ∈ (ouDomain ha).prod (ouDomain ha), IsCompactOperator R ∧
        ∀ g, (s : ℂ) • R g - P.L ha hν1 hν2 ⟨R g, hm g⟩ = g) ∧
    (∀ z : ℂ, Function.Bijective (fun w : (ouDomain ha).prod (ouDomain ha) =>
        z • (w : 𝓗 × 𝓗) - P.L ha hν1 hν2 w) ↔
      ∀ w : (ouDomain ha).prod (ouDomain ha),
        P.L ha hν1 hν2 w = z • (w : 𝓗 × 𝓗) → (w : 𝓗 × 𝓗) = 0) ∧
    ∀ (z : ℂ) (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0),
      (∀ u : ouDomain ha, commonOp ha hν1 hν2 P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound u =
        z • (u : 𝓗) → (u : 𝓗) = 0) →
      ∃ Φ : 𝓗 →L[ℂ] 𝓗, (∀ g, Φ g ∈ ouDomain ha) ∧
        ((∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
            P.L ha hν1 hν2 w = z • (w : 𝓗 × 𝓗)) ↔
          ∃ h : 𝓗, h ≠ 0 ∧ schurOp (P.Sr (ν := ν) (by linarith)) P.ME (freeResolvent ha hz hz0) Φ h = h) ∧
        (Function.Bijective (fun w : (ouDomain ha).prod (ouDomain ha) =>
            z • (w : 𝓗 × 𝓗) - P.L ha hν1 hν2 w) ↔
          Function.Bijective (ContinuousLinearMap.id ℂ 𝓗 -
            schurOp (P.Sr (ν := ν) (by linarith)) P.ME (freeResolvent ha hz hz0) Φ)) := by
  have hν : 0 < ν := by linarith
  refine ⟨coupledOp_compact_rightInv ha hν1 hν2 _ _ _ _, fun z => coupledOp_bijective_iff ha hν1 hν2
    _ _ _ _ z, fun z hz hz0 hT => ?_⟩
  obtain ⟨Φ, hΦm, hΦi⟩ := commonOp_resolvent_clm ha hν1 hν2 P.Vm z hT
  refine ⟨Φ, hΦm, ?_, ?_⟩
  · exact coupled_eigen_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν) P.ME
      (P.hβ hν) (P.hγ hν) (P.hρ hν) z (freeResolvent ha hz hz0) Φ
      (freeResolvent_mem_ouDomain ha hz hz0) (resolvent_right_inverse ha hz hz0)
      (resolvent_left_inverse ha hz hz0) hΦm hΦi hT
  · exact coupled_bijective_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν) P.ME
      (P.hβ hν) (P.hγ hν) (P.hρ hν) z (freeResolvent ha hz hz0) Φ
      (freeResolvent_mem_ouDomain ha hz hz0) (resolvent_right_inverse ha hz hz0)
      (resolvent_left_inverse ha hz hz0) hΦm hΦi hT (isCompactOperator_freeResolvent ha hz hz0)

end Paper

end ThermoBlowup
