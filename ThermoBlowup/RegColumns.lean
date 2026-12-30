/-
Copyright (c) 2026. All rights reserved.

# The columns of a named profile family on the fixed space

* `prof_values`: the multipliers of a realization of `𝓛_β` are the global `C¹` families `E`, `r`, `μ`;
* `fixedOp_up`, `fixedOp_down`: the inclusion between `𝓗₀ = X²_{β₀}` and `X²_β` intertwines the realization of
  `𝓛_β` on `𝓗₀` with the one on `X²_β`;
* `IsNamed.columns_fixed`: the columns of `𝓛_β`, read in `𝓗₀`, are eigenvectors of the realization of `𝓛_β`
  on `𝓗₀` with the eigenvalues `λ_i(β)`;
* `riesz_five`: the Riesz projection of any circle that encloses exactly the eigenvalue `λ_i` is
  `ψ_i(·)φ_i`.
-/
import ThermoBlowup.RegBranches

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- The multipliers of a realization of `𝓛_β` as the values of the global families. -/
theorem prof_values {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β ≥ β₁,
    ∀ D : ProfileCoupledData ν β (refA ν β),
      (∀ x (hx : 0 < x), D.prof.E x = ProfileC1.refEBcf canonK canonK' ν β ⟨x, hx.le⟩) ∧
      (∀ x (hx : 0 < x), ν⁻¹ * D.prof.F x = ProfileC1.refRBcf canonK canonK' ν β ⟨x, hx.le⟩) ∧
      D.prof.μ = ProfileC1.refMu canonK canonK' ν β := by
  obtain ⟨β₁, h⟩ := ProfileC1.assemblev3_step8_Linfty_C1 canonColdFamily
  obtain ⟨-, -, hER⟩ := h ν hν
  refine ⟨β₁, fun β hβ D => ⟨fun x hx => ?_, fun x hx => ?_, D.hμ_eq⟩⟩
  · rw [(hER β hβ ⟨x, hx.le⟩).1, D.hE_eq]
    unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hx.le]
  · rw [(hER β hβ ⟨x, hx.le⟩).2, D.hF_eq]
    unfold profE ProfileC1.refR ProfileC1.refW ProfileC1.refF
    dsimp only
    rw [max_eq_left hx.le, one_div]; ring

/-- **`a(β₀) ≤ a(β)`**: `𝓗₀ ⊂ X²_β` intertwines the realizations of `𝓛_β`. -/
theorem fixedOp_up {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ β ≥ β₁,
    ∀ (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (D : ProfileCoupledData ν β (refA ν β))
      (h : refA ν β₀ ≤ refA ν β) (w : (ouDomain D₀.ha).prod (ouDomain D₀.ha)),
      ∃ h' : incl2 h (w : H2Space (refA ν β₀)) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp ⟨_, h'⟩ = incl2 h (fixedOp D₀ β w) := by
  obtain ⟨β₁, h1⟩ := prof_values hν
  refine ⟨β₁, fun β₀ hβ₀ β hβ D₀ D h w => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h1 β₀ hβ₀ D₀
  obtain ⟨k1, k2, k3⟩ := h1 β hβ D
  exact realization_up D₀.ha D.ha D₀.hν1 D₀.hν2 h e1 e2 e3 k1 k2 k3 rfl w

/-- **`a(β) ≤ a(β₀)`**: `X²_β ⊂ 𝓗₀` intertwines the realizations of `𝓛_β`. -/
theorem fixedOp_down {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ β ≥ β₁,
    ∀ (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (D : ProfileCoupledData ν β (refA ν β))
      (h : refA ν β ≤ refA ν β₀) (w : (ouDomain D.ha).prod (ouDomain D.ha)),
      ∃ h' : incl2 h (w : H2Space (refA ν β)) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha),
        fixedOp D₀ β ⟨_, h'⟩ = incl2 h (D.linOp w) := by
  obtain ⟨β₁, h1⟩ := prof_values hν
  refine ⟨β₁, fun β₀ hβ₀ β hβ D₀ D h w => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h1 β₀ hβ₀ D₀
  obtain ⟨k1, k2, k3⟩ := h1 β hβ D
  exact realization_down D₀.ha D.ha D₀.hν1 D₀.hν2 h e1 e2 e3 k1 k2 k3 rfl w

/-- The class of a pair of real functions with values from representatives on `[0, ∞)`. -/
lemma eq_toX2_of_rep {a : ℝ} (ha : 0 < a) (W : (ouDomain ha).prod (ouDomain ha)) {u v : ℝ → ℝ}
    (h1 : ∀ x, 0 ≤ x → ouRep ha (W : H2Space a).1 x = (u x : ℂ))
    (h2 : ∀ x, 0 ≤ x → ouRep ha (W : H2Space a).2 x = (v x : ℂ)) :
    (W : H2Space a) = toX2 a u v := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp W.2
  have e1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p1⟩)).2.1
  have e2 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p2⟩)).2.1
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x := ae_pos_ouMeasure a
  have key : ∀ (w : Lp ℂ 2 (ouMeasure a)) (g : ℝ → ℝ),
      (w : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (g x : ℂ)) → w = R10.toLpOU a (fun x => (g x : ℂ)) := by
    intro w g h
    have hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := (memLp_congr_ae h).mp (Lp.memLp w)
    rw [R10.toLpOU_eq_of_memLp hm]
    exact Lp.ext (h.trans hm.coeFn_toLp.symm)
  refine Prod.ext (key _ _ ?_) (key _ _ ?_)
  · filter_upwards [e1, hpos] with x g1 g2
    exact g1.trans (h1 x g2.le)
  · filter_upwards [e2, hpos] with x g1 g2
    exact g1.trans (h2 x g2.le)

/-- A pair with real representatives is fixed by the conjugation. -/
lemma star_of_real {a : ℝ} (ha : 0 < a) (W : (ouDomain ha).prod (ouDomain ha)) {u v : ℝ → ℝ}
    (h1 : ∀ x, 0 ≤ x → ouRep ha (W : H2Space a).1 x = (u x : ℂ))
    (h2 : ∀ x, 0 ≤ x → ouRep ha (W : H2Space a).2 x = (v x : ℂ)) :
    star (W : H2Space a) = W := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp W.2
  have e1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p1⟩)).2.1
  have e2 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, p2⟩)).2.1
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x := ae_pos_ouMeasure a
  refine Prod.ext ?_ ?_
  · show star (W : H2Space a).1 = (W : H2Space a).1
    apply Lp.ext
    filter_upwards [e1, hpos, Lp.coeFn_star (W : H2Space a).1] with x g1 g2 g3
    rw [g3, Pi.star_apply]
    have : ((W : H2Space a).1 : ℝ → ℂ) x = (u x : ℂ) := g1.trans (h1 x g2.le)
    rw [this]; exact Complex.conj_ofReal _
  · show star (W : H2Space a).2 = (W : H2Space a).2
    apply Lp.ext
    filter_upwards [e2, hpos, Lp.coeFn_star (W : H2Space a).2] with x g1 g2 g3
    rw [g3, Pi.star_apply]
    have : ((W : H2Space a).2 : ℝ → ℂ) x = (v x : ℂ) := g1.trans (h2 x g2.le)
    rw [this]; exact Complex.conj_ofReal _

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The representatives of the columns and of their derivatives. -/
lemma rep_columns {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (i : ModeIdx)
    {u₂ v₂ : ℝ → ℝ} (h1 : ClassicalNeumann (S.phiU i) (phiU1 S i) u₂)
    (h2 : ClassicalNeumann (S.phiV i) (phiV1 S i) v₂) :
    ∀ x, 0 ≤ x → ouRepD D.ha (S.phi i : H2Space a).1 x = (phiU1 S i x : ℂ) ∧
      ouRepD D.ha (S.phi i : H2Space a).2 x = (phiV1 S i x : ℂ) := by
  have e := phi_eq_toX2 S i
  have e1 : (S.phi i : H2Space a).1 = h1.toH D.ha := by
    rw [e]; exact toLpOU_eq_toH D.ha h1 fun x hx => rfl
  have e2 : (S.phi i : H2Space a).2 = h2.toH D.ha := by
    rw [e]; exact toLpOU_eq_toH D.ha h2 fun x hx => rfl
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  intro x hx
  rcases hx.eq_or_lt with h0 | h0
  · have z1 : ouRepD D.ha (S.phi i : H2Space a).1 0 = 0 := (ouRep_domain D.ha ⟨_, p1⟩).2.1
    have z2 : ouRepD D.ha (S.phi i : H2Space a).2 0 = 0 := (ouRep_domain D.ha ⟨_, p2⟩).2.1
    rw [← h0, z1, z2, h1.neumann, h2.neumann, Complex.ofReal_zero]
    exact ⟨rfl, rfl⟩
  · rw [e1, e2]
    exact ⟨(classicalNeumann_ouRep_eq D.ha h1).2 x h0, (classicalNeumann_ouRep_eq D.ha h2).2 x h0⟩

/-- **The columns of `𝓛_β` on the fixed space**: for `β₀, β` large the column `φ_i^{(β)}`, read in
`𝓗₀ = X²_{β₀}`, is an eigenvector of the realization of `𝓛_β` on `𝓗₀` with the eigenvalue `λ_i(β)`. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.columns_fixed (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (i : ModeIdx),
        ∃ W : (ouDomain D₀.ha).prod (ouDomain D₀.ha),
          (W : H2Space (refA ν β₀)) =
            toX2 (refA ν β₀) ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i) ∧
          (W : H2Space (refA ν β₀)) ≠ 0 ∧
          fixedOp D₀ β W = (lam i β : ℂ) • (W : H2Space (refA ν β₀)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := prof_values hνI
  obtain ⟨β₂, h2⟩ := h.columns_classical
  obtain ⟨β₃, h3⟩ := fuelHyp_family
  refine ⟨max β₁ (max β₂ β₃), fun β₀ hβ₀ β hβ hb D₀ i => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀ hb
  obtain ⟨e1, e2, e3⟩ := h1 β₀ hβ₀.1 D₀
  obtain ⟨k1, k2, k3⟩ := h1 β hb.1 (PF.coupled β hβ)
  obtain ⟨c1, c2⟩ := h2 β hβ hb.2.1 i
  obtain ⟨hEc, hFc, -⟩ := h3 β hb.2.2 ν hνI (PF.coupled β hβ)
  have r0 : ∀ x : ℝ, 0 ≤ x → _ := fun x hx => ouRep_phi (PF.five β hβ) i (x := x) hx
  have r1 := rep_columns (PF.five β hβ) i c1 c2
  have hstar := star_of_real (PF.coupled β hβ).ha ((PF.five β hβ).phi i) (fun x hx => (r0 x hx).1)
    (fun x hx => (r0 x hx).2)
  obtain ⟨C₁, n₁, g1⟩ := c1.growth
  obtain ⟨C₂, n₂, g2⟩ := c2.growth
  have hC₁ : 0 ≤ C₁ := by
    have := (abs_nonneg _).trans (g1 1 one_pos).1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hC₂ : 0 ≤ C₂ := by
    have := (abs_nonneg _).trans (g2 1 one_pos).1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  -- the bounds at positive points and at the centre
  have hpoly : ∀ x ≥ 0,
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
        (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) ∧
      ‖ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x‖ ≤
        (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) ∧
      ‖ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
        (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) ∧
      ‖ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x‖ ≤
        (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) := by
    intro x hx
    have a1 := abs_nonneg ((PF.five β hβ).phiU i 0)
    have a2 := abs_nonneg ((PF.five β hβ).phiV i 0)
    rw [(r0 x hx).1, (r0 x hx).2, (r1 x hx).1, (r1 x hx).2]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, c1.neumann, c2.neumann, abs_zero, add_zero, one_pow, mul_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have p1 : (1 + x) ^ n₁ ≤ (1 + x) ^ (n₁ + n₂) := pow_le_pow_right₀ (by linarith) (by omega)
      have p2 : (1 + x) ^ n₂ ≤ (1 + x) ^ (n₁ + n₂) := pow_le_pow_right₀ (by linarith) (by omega)
      have p0 : (0 : ℝ) ≤ (1 + x) ^ (n₁ + n₂) := by positivity
      have q1 : C₁ * (1 + x) ^ n₁ ≤
          (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) :=
        (mul_le_mul_of_nonneg_left p1 hC₁).trans (mul_le_mul_of_nonneg_right (by linarith) p0)
      have q2 : C₂ * (1 + x) ^ n₂ ≤
          (C₁ + C₂ + |(PF.five β hβ).phiU i 0| + |(PF.five β hβ).phiV i 0|) * (1 + x) ^ (n₁ + n₂) :=
        (mul_le_mul_of_nonneg_left p2 hC₂).trans (mul_le_mul_of_nonneg_right (by linarith) p0)
      exact ⟨(g1 x h0).1.trans q1, (g1 x h0).2.1.trans q1, (g2 x h0).1.trans q2,
        (g2 x h0).2.1.trans q2⟩
  obtain ⟨W, hW0, hWe, w1, w2⟩ := classical_eigen_mem_fixedDomain (K := canonK) (K' := canonK')
    D₀.ha (PF.coupled β hβ).ha D₀.hν1 D₀.hν2 e1 e2 e3 k1 k2 k3 rfl hEc hFc ((PF.five β hβ).phi i)
    (phi_ne_zero _ i) hstar (by
      have := (PF.five β hβ).hphi_eig i
      rw [h.eig_eq] at this
      exact this) hpoly
  refine ⟨W, ?_, hW0, hWe⟩
  exact eq_toX2_of_rep D₀.ha W (fun x hx => (w1 x hx).trans (r0 x hx).1)
    fun x hx => (w2 x hx).trans (r0 x hx).2

end Family

/-- **The Riesz projection of a circle around one eigenvalue** is `ψ_i(·)φ_i`. -/
theorem riesz_five {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (i : ModeIdx) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ nonEig D.linOp)
    (hi : dist (S.eig i : ℂ) c < r)
    (honly : ∀ z : ℂ, dist z c < r → z ∉ nonEig D.linOp → z = (S.eig i : ℂ)) (U : H2Space a) :
    rieszP D.res c r U = S.psi i U • (S.phi i : H2Space a) := by
  refine rieszP_eq_of_simple D.hres D.hres_open D.hres_diff D.hres_cpt hr hS hi
    (fun u μ hu he hd => honly μ hd fun hμ => hu ?_) (S.hphi_eig i) (fun u hu => ?_)
    (fun u => psi_linOp S i u) (by rw [S.hbiorth, ite_eq_left rfl]) U
  · exact not_eigen_of_mem_res D.hres hμ u he
  · have h1 := (riesz_package D.hres D.hres_open D.hres_diff D.hres_cpt (S.hrad_pos i)
      (S.hcirc i)).2.2.2.2.2.1 u (S.eig i : ℂ) hu (by rw [dist_self]; exact S.hrad_pos i)
    rw [S.hpsi_riesz] at h1
    exact ⟨_, h1.symm⟩

end ThermoBlowup.Reg
