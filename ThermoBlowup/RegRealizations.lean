/-
Copyright (c) 2026. All rights reserved.

# The realizations of `𝓛_β` on two Gaussian spaces

The operator `𝓛_β` is realized on its own space `X_β²` (`coupledLin` with the weight `e^{−a(β)x²/2}`) and,
for `β` near `β₀`, on the fixed space `𝓗₀ = X_{β₀}²` (`driftFamily`). The inclusion of the smaller space
into the larger one intertwines the two realizations, in both directions (`a(β) ≥ a(β₀)` and
`a(β) ≤ a(β₀)`).
-/
import ThermoBlowup.RegInclusion
import ThermoBlowup.Wave2_W8

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup

open ThermoBlowup.SemigroupReal

section Incl2

variable {a b ν : ℝ}

/-- The inclusion `X_a² ⊂ X_b²`, `a ≤ b`. -/
noncomputable def incl2 (hab : a ≤ b) :
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)) :=
  ((inclCLM hab).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    ((inclCLM hab).comp (ContinuousLinearMap.snd ℂ _ _))

lemma incl2_apply (hab : a ≤ b) (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :
    incl2 hab w = (inclCLM hab w.1, inclCLM hab w.2) := rfl

/-- The inclusion commutes with multiplications. -/
lemma inclCLM_mult (hab : a ≤ b) (M : Mult) (u : Lp ℂ 2 (ouMeasure a)) :
    inclCLM hab (M.op u) = M.op (inclCLM hab u) := by
  apply Lp.ext
  filter_upwards [incl_ae hab (M.op u), (ac_of_le hab).ae_le (M.op_ae u), M.op_ae (inclCLM hab u),
    incl_ae hab u] with x h1 h2 h3 h4
  have h1' : ((inclCLM hab (M.op u) : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x =
      ((M.op u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x := h1
  have h4' : ((inclCLM hab u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = (u : ℝ → ℂ) x := h4
  rw [h1', h2, h3, h4']

lemma inclCLM_multOfBcf (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) (u : Lp ℂ 2 (ouMeasure a)) :
    inclCLM hab (Wave2.multOfBcfL ha g u) = Wave2.multOfBcfL hb g (inclCLM hab u) := by
  apply Lp.ext
  filter_upwards [incl_ae hab (Wave2.multOfBcf ha g u),
    (ac_of_le hab).ae_le (Wave2.multOfBcf_ae ha g u), Wave2.multOfBcf_ae hb g (inclCLM hab u),
    incl_ae hab u] with x h1 h2 h3 h4
  have h1' : ((inclCLM hab (Wave2.multOfBcfL ha g u) : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x =
      ((Wave2.multOfBcf ha g u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x := h1
  have h3' : ((Wave2.multOfBcfL hb g (inclCLM hab u) : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x =
      (g ⟨max x 0, le_max_right x 0⟩ : ℂ) * ((inclCLM hab u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x := h3
  have h4' : ((inclCLM hab u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = (u : ℝ → ℂ) x := h4
  rw [h1', h2, h3', h4']

/-- The inclusion maps `D(𝒜_a)²` into `D(𝒜_b)²`. -/
lemma incl2_mem (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (w : (ouDomain ha).prod (ouDomain ha)) :
    incl2 hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∈
      (ouDomain hb).prod (ouDomain hb) :=
  Submodule.mem_prod.mpr
    ⟨(incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).1⟩).choose,
      (incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).2⟩).choose⟩

lemma dilProd_incl2 (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    dilProd hb ⟨incl2 hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
      incl2_mem ha hb hab w⟩ = incl2 hab (dilProd ha w) := by
  obtain ⟨h1, h2, h3⟩ := incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).1⟩
  obtain ⟨k1, k2, k3⟩ := incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).2⟩
  exact Prod.ext h3 k3

/-- **The coupled operator with the same multipliers in two weights**:
`𝓛^{(b)}(Jw) = J(𝓛^{(a)}w − (b − a)x∂w)`. -/
lemma coupledLin_incl2 (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm βm γm ρm : Mult) (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledLin hb hν1 hν2 Vm βm γm ρm
        ⟨incl2 hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)), incl2_mem ha hb hab w⟩ =
      incl2 hab (coupledLin ha hν1 hν2 Vm βm γm ρm w - ((b - a : ℝ) : ℂ) • dilProd ha w) := by
  obtain ⟨h1, h2, h3⟩ := incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).1⟩
  obtain ⟨k1, k2, k3⟩ := incl_ouDomain ha hb hab ⟨_, (Submodule.mem_prod.mp w.2).2⟩
  have h2' : ouGen hb ⟨inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, h1⟩ =
      inclCLM hab (ouGen ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩) -
        ((b - a : ℝ) : ℂ) • inclCLM hab (dilOp ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩) := h2
  have h3' : dilOp hb ⟨inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, h1⟩ =
      inclCLM hab (dilOp ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩) := h3
  have k2' : ouGen hb ⟨inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, k1⟩ =
      inclCLM hab (ouGen ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩) -
        ((b - a : ℝ) : ℂ) • inclCLM hab (dilOp ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩) := k2
  refine Prod.ext ?_ ?_
  · show freeOpLin hb hν1 hν2 ⟨inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, h1⟩ +
        Vm.op (inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) +
        βm.op (inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2) =
      inclCLM hab (freeOpLin ha hν1 hν2 ⟨_, (Submodule.mem_prod.mp w.2).1⟩ +
        Vm.op (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 +
        βm.op (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 -
        ((b - a : ℝ) : ℂ) • dilOp ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩)
    rw [freeOpLin_eq_ouGen_dilOp, freeOpLin_eq_ouGen_dilOp, h2', h3']
    simp only [map_add, map_sub, map_smul, inclCLM_mult]
    have e : ((((1 - ν) * b : ℝ) : ℂ)) = (((1 - ν) * a : ℝ) : ℂ) + ((b - a : ℝ) : ℂ) -
        (ν : ℂ) * ((b - a : ℝ) : ℂ) := by push_cast; ring
    rw [e, sub_smul, add_smul, smul_sub, smul_smul]
    abel
  · show ouGen hb ⟨inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, k1⟩ +
        (γm.op (inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) +
        ρm.op (inclCLM hab (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2)) =
      inclCLM hab (ouGen ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩ +
        (γm.op (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 +
        ρm.op (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2) -
        ((b - a : ℝ) : ℂ) • dilOp ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩)
    rw [k2']
    simp only [map_add, map_sub, map_smul, inclCLM_mult]
    abel

lemma physMultPert_incl2 (K K' : ℝ → ℝ → ℝ) (β₀ β : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :
    incl2 hab (Wave2.physMultPert K K' ν β₀ ha β w) =
      Wave2.physMultPert K K' ν β₀ hb β (incl2 hab w) := by
  have hs : ∀ (c : ℝ) (g : Lp ℂ 2 (ouMeasure a)), inclCLM hab (c • g) = c • inclCLM hab g :=
    fun c g => (inclCLM hab).map_smul_of_tower c g
  unfold Wave2.physMultPert
  generalize ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀ = gE
  generalize ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀ = gR
  generalize ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀ = dμ
  simp only [Wave2.block2x2L_apply, incl2_apply, map_add, sub_apply, smul_apply, one_apply_eq_self,
    hs, inclCLM_multOfBcf ha hb hab]
  refine Prod.ext ?_ rfl
  show inclCLM hab (dμ • w.1 - Wave2.multOfBcfL ha gE w.1) + _ = _
  rw [map_sub, hs, inclCLM_multOfBcf ha hb hab]

end Incl2

/-! ### Change of the multipliers -/

section Realizations

variable {K K' : ℝ → ℝ → ℝ} {a₀ a ν β₀ β : ℝ} {Pr₀ Pr : CoupledProfile}

/-- The multipliers of the profile at `β` are those of the profile at `β₀` plus the perturbation. -/
lemma coupledLin_change {b : ℝ} (hb : 0 < b) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hE0 : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hF0 : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hμ0 : Pr₀.μ = ProfileC1.refMu K K' ν β₀)
    (hE : ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩)
    (hF : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩)
    (hμ : Pr.μ = ProfileC1.refMu K K' ν β) (w : (ouDomain hb).prod (ouDomain hb)) :
    coupledLin hb hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
      coupledLin hb hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w +
      Wave2.physMultPert K K' ν β₀ hb β (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨u, hu⟩ : ∃ u, u = (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).2 := ⟨_, rfl⟩
  obtain ⟨gE, hgE⟩ : ∃ g, g = ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀ := ⟨_, rfl⟩
  obtain ⟨gR, hgR⟩ : ∃ g, g = ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀ := ⟨_, rfl⟩
  have eE : ∀ x (hx : 0 < x), Pr.E x - Pr₀.E x = gE ⟨max x 0, le_max_right x 0⟩ := by
    intro x hx
    have e : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx.le⟩ :=
      Subtype.ext (max_eq_left hx.le)
    rw [e, hgE, hE x hx, hE0 x hx]; rfl
  have eR : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x - ν⁻¹ * Pr₀.F x = gR ⟨max x 0, le_max_right x 0⟩ := by
    intro x hx
    have e : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hx.le⟩ :=
      Subtype.ext (max_eq_left hx.le)
    rw [e, hgR, hF x hx, hF0 x hx]; rfl
  have hM : Wave2.physMultPert K K' ν β₀ hb β (u, v) =
      ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u - Wave2.multOfBcf hb gE u +
          (-ν) • Wave2.multOfBcf hb gR v,
        ν⁻¹ • Wave2.multOfBcf hb gE u + Wave2.multOfBcf hb gR v) := by
    unfold Wave2.physMultPert
    simp only [Wave2.block2x2L_apply, ← hgE, ← hgR]
    rfl
  have k1 : Pr.Vm.op u + Pr.Bm.op v = Pr₀.Vm.op u + Pr₀.Bm.op v +
      ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u - Wave2.multOfBcf hb gE u +
          (-ν) • Wave2.multOfBcf hb gR v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Pr.Vm.op u) (Pr.Bm.op v), Pr.Vm.op_ae u, Pr.Bm.op_ae v,
      Lp.coeFn_add (Pr₀.Vm.op u + Pr₀.Bm.op v)
        ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u - Wave2.multOfBcf hb gE u +
          (-ν) • Wave2.multOfBcf hb gR v),
      Lp.coeFn_add (Pr₀.Vm.op u) (Pr₀.Bm.op v), Pr₀.Vm.op_ae u, Pr₀.Bm.op_ae v,
      Lp.coeFn_add ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u -
        Wave2.multOfBcf hb gE u) ((-ν) • Wave2.multOfBcf hb gR v),
      Lp.coeFn_sub ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u)
        (Wave2.multOfBcf hb gE u),
      Lp.coeFn_smul (ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) u,
      Lp.coeFn_smul (-ν) (Wave2.multOfBcf hb gR v), Wave2.multOfBcf_ae hb gE u,
      Wave2.multOfBcf_ae hb gR v, ae_ouMeasure_of_pos (b := b) (fun x hx => hx)]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hx
    rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8, Pi.add_apply, h9,
      Pi.sub_apply, h10, h11, Pi.smul_apply, Pi.smul_apply, h12, h13, ← eE x hx, ← eR x hx]
    show (((Pr.μ - Pr.E x : ℝ)) : ℂ) * u x + ((-Pr.F x : ℝ) : ℂ) * v x =
      ((Pr₀.μ - Pr₀.E x : ℝ) : ℂ) * u x + ((-Pr₀.F x : ℝ) : ℂ) * v x +
        ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀) • u x -
          ((Pr.E x - Pr₀.E x : ℝ) : ℂ) * u x +
          (-ν) • (((ν⁻¹ * Pr.F x - ν⁻¹ * Pr₀.F x : ℝ) : ℂ) * v x))
    rw [Complex.real_smul, Complex.real_smul, hμ, hμ0]
    have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
    push_cast
    field_simp
    ring
  have k2 : (Pr.Cm hν0).op u + (Pr.Rm hν0).op v = (Pr₀.Cm hν0).op u + (Pr₀.Rm hν0).op v +
      (ν⁻¹ • Wave2.multOfBcf hb gE u + Wave2.multOfBcf hb gR v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((Pr.Cm hν0).op u) ((Pr.Rm hν0).op v), (Pr.Cm hν0).op_ae u,
      (Pr.Rm hν0).op_ae v,
      Lp.coeFn_add ((Pr₀.Cm hν0).op u + (Pr₀.Rm hν0).op v)
        (ν⁻¹ • Wave2.multOfBcf hb gE u + Wave2.multOfBcf hb gR v),
      Lp.coeFn_add ((Pr₀.Cm hν0).op u) ((Pr₀.Rm hν0).op v), (Pr₀.Cm hν0).op_ae u,
      (Pr₀.Rm hν0).op_ae v,
      Lp.coeFn_add (ν⁻¹ • Wave2.multOfBcf hb gE u) (Wave2.multOfBcf hb gR v),
      Lp.coeFn_smul ν⁻¹ (Wave2.multOfBcf hb gE u), Wave2.multOfBcf_ae hb gE u,
      Wave2.multOfBcf_ae hb gR v, ae_ouMeasure_of_pos (b := b) (fun x hx => hx)]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hx
    rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8, Pi.add_apply, h9,
      Pi.smul_apply, h10, h11, ← eE x hx, ← eR x hx]
    show ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * u x + ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * v x =
      ((ν⁻¹ * Pr₀.E x : ℝ) : ℂ) * u x + ((ν⁻¹ * Pr₀.F x : ℝ) : ℂ) * v x +
        (ν⁻¹ • (((Pr.E x - Pr₀.E x : ℝ) : ℂ) * u x) +
          ((ν⁻¹ * Pr.F x - ν⁻¹ * Pr₀.F x : ℝ) : ℂ) * v x)
    rw [Complex.real_smul]
    push_cast
    ring
  have hw : (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)) = (u, v) := by rw [hu, hv]
  rw [show Wave2.physMultPert K K' ν β₀ hb β (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)) =
    Wave2.physMultPert K K' ν β₀ hb β (u, v) from congrArg _ hw, hM]
  obtain ⟨A, hA⟩ : ∃ A, A = freeOpLin hb hν1 hν2 ⟨_, (Submodule.mem_prod.mp w.2).1⟩ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ouGen hb ⟨_, (Submodule.mem_prod.mp w.2).2⟩ := ⟨_, rfl⟩
  refine Prod.ext ?_ ?_
  · show freeOpLin hb hν1 hν2 ⟨_, (Submodule.mem_prod.mp w.2).1⟩ +
        Pr.Vm.op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).1 +
        Pr.Bm.op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).2 =
      freeOpLin hb hν1 hν2 ⟨_, (Submodule.mem_prod.mp w.2).1⟩ +
        Pr₀.Vm.op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).1 +
        Pr₀.Bm.op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).2 + _
    rw [← hA, ← hu, ← hv, add_assoc A, k1, add_assoc A, add_assoc A]
  · show ouGen hb ⟨_, (Submodule.mem_prod.mp w.2).2⟩ +
        ((Pr.Cm hν0).op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).1 +
        (Pr.Rm hν0).op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).2) =
      ouGen hb ⟨_, (Submodule.mem_prod.mp w.2).2⟩ +
        ((Pr₀.Cm hν0).op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).1 +
        (Pr₀.Rm hν0).op (w : Lp ℂ 2 (ouMeasure b) × Lp ℂ 2 (ouMeasure b)).2) + _
    rw [← hB, ← hu, ← hv, k2, add_assoc B]

/-- **`a(β₀) ≤ a(β)`**: the inclusion `𝓗₀ ⊂ X_β²` intertwines the realization of `𝓛_β` on `𝓗₀` with the
one on `X_β²`. -/
theorem realization_up (ha₀ : 0 < a₀) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (h0a : a₀ ≤ a)
    (hE0 : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hF0 : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hμ0 : Pr₀.μ = ProfileC1.refMu K K' ν β₀)
    (hE : ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩)
    (hF : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩)
    (hμ : Pr.μ = ProfileC1.refMu K K' ν β) (haβ : ProfileC1.refA K K' ν β = a)
    (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    ∃ h : incl2 h0a (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ∈
        (ouDomain ha).prod (ouDomain ha),
      coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) ⟨_, h⟩ =
        incl2 h0a (driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (ProfileC1.refA K K' ν)
          (Wave2.physMultPert K K' ν β₀ ha₀) β w) := by
  refine ⟨incl2_mem ha₀ ha h0a w, ?_⟩
  rw [coupledLin_change ha hν1 hν2 hE0 hF0 hμ0 hE hF hμ, coupledLin_incl2 ha₀ ha h0a]
  show _ + Wave2.physMultPert K K' ν β₀ ha β (incl2 h0a (w : Lp ℂ 2 (ouMeasure a₀) ×
    Lp ℂ 2 (ouMeasure a₀))) = _
  rw [← physMultPert_incl2 K K' β₀ β ha₀ ha h0a, ← map_add]
  congr 1
  rw [driftFamily, haβ]
  rfl

/-- **`a(β) ≤ a(β₀)`**: the inclusion `X_β² ⊂ 𝓗₀` intertwines the realization of `𝓛_β` on `X_β²` with the
one on `𝓗₀`. -/
theorem realization_down (ha₀ : 0 < a₀) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha0 : a ≤ a₀)
    (hE0 : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hF0 : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hμ0 : Pr₀.μ = ProfileC1.refMu K K' ν β₀)
    (hE : ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩)
    (hF : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩)
    (hμ : Pr.μ = ProfileC1.refMu K K' ν β) (haβ : ProfileC1.refA K K' ν β = a)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    ∃ h : incl2 ha0 (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∈
        (ouDomain ha₀).prod (ouDomain ha₀),
      driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (ProfileC1.refA K K' ν)
          (Wave2.physMultPert K K' ν β₀ ha₀) β ⟨_, h⟩ =
        incl2 ha0 (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w) := by
  refine ⟨incl2_mem ha ha₀ ha0 w, ?_⟩
  rw [coupledLin_change ha hν1 hν2 hE0 hF0 hμ0 hE hF hμ, map_add,
    physMultPert_incl2 K K' β₀ β ha ha₀ ha0]
  show coupledLin ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm _ _ ⟨_, incl2_mem ha ha₀ ha0 w⟩ -
      ((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨_, incl2_mem ha ha₀ ha0 w⟩ +
      Wave2.physMultPert K K' ν β₀ ha₀ β (incl2 ha0 (w : Lp ℂ 2 (ouMeasure a) ×
        Lp ℂ 2 (ouMeasure a))) = _
  rw [coupledLin_incl2 ha ha₀ ha0, dilProd_incl2 ha ha₀ ha0, haβ, map_sub, map_smul]
  have e : ((a₀ - a : ℝ) : ℂ) = -((a - a₀ : ℝ) : ℂ) := by push_cast; ring
  rw [e, neg_smul]
  abel

end Realizations

end ThermoBlowup
