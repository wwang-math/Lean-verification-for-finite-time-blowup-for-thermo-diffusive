/-
Copyright (c) 2026. All rights reserved.

# Track W, File 11: Quantitative Central Projection & Physical Row Derivatives (`centralgraphv4:left/projections/rows`)

Full unconditional formalization for the constructed family (`ColdFamily K K'`) of the quantitative
central projection and physical row derivative bounds feeding `weakgaugev4:theorem`, `pinmodesv4:theorem`,
`pinmodesv4:b`, and `pinmodesv4:sigma`:

1. Real conjugation isometry `dom0StarL` on `𝒟₀ = dom0Submodule ha₀`, commuting with `physOpDom`.
2. Quantitative physical left derivative action (`central_left_action_at`, `centralgraphv4:left`):
   `‖ψ_i (β • physOpDomDeriv K K' ν ha β w)‖ ≤ N(a) * ‖dom0Incl ha w‖` for BOTH actual central
   rows `i ∈ {s, amp}`, combining `CentralAdj.weak_adjoint_family` / `amp_adjoint_family`,
   `DirectHyp.Ef2_le`, `ProfileC1_11.assemblev3_theorem`, `amp_Cr_adj_pairing_le`, and the
   burning-row bounds.
3. Abstract physical row derivative identity (`phys_row_deriv_identity_and_bound`,
   `centralgraphv4:rowformula`), reused in `Wave2_W12.lean` for `weakgaugev4:theorem`.
4. Quantitative physical central projection & row derivatives (`central_proj_deriv_family`,
   `centralgraphv4:projections` & `centralgraphv4:rows`): constructs `C¹` spectral Riesz
   projections `Pi_s_dom, Pi_amp_dom : ℝ → (𝓗₀ →L[ℂ] 𝒟₀)` obeying BOTH left and right spectral
   equations on `ball β₀ δ`, proves
   `‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤ N(a₀)`,
   `‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤ N(a₀)`,
   and for the core-normalized amplitude row `ℓ_amp(t) = (dom0EvalU0 ha₀).comp (Pi_amp_dom t)`,
   `‖β₀ • deriv ℓ_amp β₀‖ ≤ N(a₀)`.
-/
import ThermoBlowup.Wave2_W10
import ThermoBlowup.CentralAdj
import ThermoBlowup.HighInverse
import ThermoBlowup.WeakGauge
import ThermoBlowup.CentralRows
import ThermoBlowup.UC8Scale

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

/-! ### Section 1: Conjugation on `𝒟₀`, Left Derivative Action, and Quantitative Central Projections -/

section CentralProjDeriv

variable {K K' : ℝ → ℝ → ℝ}

/-- `dilOp ha` commutes with conjugation `star` (real Hermite coefficients). -/
lemma dilOp_star {a : ℝ} (ha : 0 < a) (u : ouDomain ha) :
    dilOp ha (starDom ha u) = star (dilOp ha u) := by
  refine (hermiteBasis ha).repr.injective (lp.ext (funext fun n => ?_))
  rw [repr_dilOp, repr_star, repr_dilOp, coe_starDom]
  unfold dilCoeff
  simp only [repr_star, map_add, map_mul, Complex.conj_ofReal, map_natCast, map_ofNat]

/-- Real bounded-continuous multiplier commutes with conjugation `star`. -/
lemma multOfBcfL_star {a : ℝ} (ha : 0 < a) (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ)
    (u : Lp ℂ 2 (ouMeasure a)) :
    multOfBcfL ha g (star u) = star (multOfBcfL ha g u) := by
  apply Lp.ext
  filter_upwards [multOfBcf_ae ha g (star u), Lp_star_ae (multOfBcf ha g u),
    Lp_star_ae u, multOfBcf_ae ha g u] with x h1 h2 h3 h4
  change ((multOfBcf ha g (star u) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
    ((star (multOfBcf ha g u) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x
  rw [h1, h2, h3, h4, map_mul, Complex.conj_ofReal]

/-- Underlying conjugation map on `dom0Submodule ha₀`. -/
noncomputable def dom0StarFun {a₀ : ℝ} (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0Submodule ha₀ :=
  ⟨(star (dom0Incl ha₀ w), star (dom0Gen ha₀ w)), by
    have hw1 : (dom0Incl ha₀ w).1 ∈ ouDomain ha₀ := (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1
    have hw2 : (dom0Incl ha₀ w).2 ∈ ouDomain ha₀ := (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2
    refine ⟨Submodule.mem_prod.mpr ⟨star_mem_ouDomain ha₀ hw1, star_mem_ouDomain ha₀ hw2⟩, ?_⟩
    have hg := dom0Gen_eq_ouGenProd ha₀ w
    refine Prod.ext ?_ ?_
    · change star (dom0Gen ha₀ w).1 = ouGen ha₀ (starDom ha₀ ⟨(dom0Incl ha₀ w).1, hw1⟩)
      rw [ouGen_star, hg]; rfl
    · change star (dom0Gen ha₀ w).2 = ouGen ha₀ (starDom ha₀ ⟨(dom0Incl ha₀ w).2, hw2⟩)
      rw [ouGen_star, hg]; rfl⟩

lemma Prod_Lp_norm_star {a : ℝ} (p : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :
    ‖star p‖ = ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  change max ‖star p.1‖ ‖star p.2‖ = max ‖p.1‖ ‖p.2‖
  rw [Lp_norm_star, Lp_norm_star]

lemma norm_dom0StarFun {a₀ : ℝ} (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    ‖dom0StarFun ha₀ w‖ = ‖w‖ := by
  change ‖((star (dom0Incl ha₀ w), star (dom0Gen ha₀ w)) :
    (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ×
    (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))‖ = ‖w.1‖
  rw [Prod.norm_def]
  change max ‖star (dom0Incl ha₀ w)‖ ‖star (dom0Gen ha₀ w)‖ = ‖w.1‖
  rw [Prod_Lp_norm_star, Prod_Lp_norm_star]
  exact (Prod.norm_def w.1).symm

/-- Continuous `ℝ`-linear conjugation isometry on `dom0Submodule ha₀`. -/
noncomputable def dom0StarL {a₀ : ℝ} (ha₀ : 0 < a₀) :
    dom0Submodule ha₀ →L[ℝ] dom0Submodule ha₀ :=
  ({ toFun := dom0StarFun ha₀
     map_add' := fun w₁ w₂ => by
       apply Subtype.ext
       exact Prod.ext (Prod_Lp_star_add _ _) (Prod_Lp_star_add _ _)
     map_smul' := fun r w => by
       apply Subtype.ext
       have hsm : ∀ (z : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)),
           r • z = (r : ℂ) • z := fun z =>
         Prod.ext (Complex.coe_smul r z.1).symm (Complex.coe_smul r z.2).symm
       refine Prod.ext ?_ ?_
       · change star (r • dom0Incl ha₀ w) = r • star (dom0Incl ha₀ w)
         rw [hsm, hsm, Prod_Lp_star_smul, Complex.conj_ofReal]
       · change star (r • dom0Gen ha₀ w) = r • star (dom0Gen ha₀ w)
         rw [hsm, hsm, Prod_Lp_star_smul, Complex.conj_ofReal] } :
    dom0Submodule ha₀ →ₗ[ℝ] dom0Submodule ha₀).mkContinuous 1 fun w => by
    rw [one_mul]; exact (norm_dom0StarFun ha₀ w).le

lemma dom0Incl_dom0StarL {a₀ : ℝ} (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0Incl ha₀ (dom0StarL ha₀ w) = star (dom0Incl ha₀ w) := rfl

lemma dom0StarL_dom0StarL {a₀ : ℝ} (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0StarL ha₀ (dom0StarL ha₀ w) = w := by
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0StarL, dom0Incl_dom0StarL, star_star]

lemma dom0StarL_dom0OfDom {a₀ : ℝ} (ha₀ : 0 < a₀) (u : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0StarL ha₀ (dom0OfDom ha₀ u) = dom0OfDom ha₀ (starProdDom ha₀ u) := by
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom, coe_starProdDom]

/-- `physOpDom` commutes with conjugation `dom0StarL` / `star`. -/
lemma physOpDom_dom0StarL {a₀ ν β₀ β : ℝ} (ha₀ : 0 < a₀) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) (w : dom0Submodule ha₀) :
    physOpDom K K' β₀ ha₀ hν1 hν2 Vm Bm Cm Rm β (dom0StarL ha₀ w) =
      star (physOpDom K K' β₀ ha₀ hν1 hν2 Vm Bm Cm Rm β w) := by
  have hLpsub : ∀ u v : Lp ℂ 2 (ouMeasure a₀), star (u - v) = star u - star v := fun u v => by
    have hneg : star (-v) = -star v := by
      have h := Lp_star_smul (-1 : ℂ) v
      simpa using h
    rw [sub_eq_add_neg, Lp_star_add, hneg, sub_eq_add_neg]
  have hbase : baseCoupledDom ha₀ hν1 hν2 Vm Bm Cm Rm (dom0StarL ha₀ w) =
      star (baseCoupledDom ha₀ hν1 hν2 Vm Bm Cm Rm w) := by
    rw [baseCoupledDom_apply, baseCoupledDom_apply]
    have hto : dom0ToDom ha₀ (dom0StarL ha₀ w) = starProdDom ha₀ (dom0ToDom ha₀ w) :=
      Subtype.ext rfl
    rw [hto]
    exact coupledOp_star ha₀ hν1 hν2 Vm Bm Cm Rm (dom0ToDom ha₀ w)
  have hdil : dom0Dil ha₀ (dom0StarL ha₀ w) = star (dom0Dil ha₀ w) := by
    have hw1 : (dom0Incl ha₀ w).1 ∈ ouDomain ha₀ := (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1
    have hw2 : (dom0Incl ha₀ w).2 ∈ ouDomain ha₀ := (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2
    refine Prod.ext ?_ ?_
    · exact dilOp_star ha₀ ⟨(dom0Incl ha₀ w).1, hw1⟩
    · exact dilOp_star ha₀ ⟨(dom0Incl ha₀ w).2, hw2⟩
  have hmult : physMultPert K K' ν β₀ ha₀ β (dom0Incl ha₀ (dom0StarL ha₀ w)) =
      star (physMultPert K K' ν β₀ ha₀ β (dom0Incl ha₀ w)) := by
    rw [dom0Incl_dom0StarL]
    simp only [physMultPert, block2x2L_apply, sub_apply, smul_apply, one_apply_eq_self]
    have hsm : ∀ (r : ℝ) (u : Lp ℂ 2 (ouMeasure a₀)), star (r • u) = r • star u := fun r u => by
      have h1 : r • u = (r : ℂ) • u := (Complex.coe_smul r u).symm
      have h2 : r • star u = (r : ℂ) • star u := (Complex.coe_smul r (star u)).symm
      rw [h1, h2, Lp_star_smul, Complex.conj_ofReal]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_star, Prod.snd_star, Lp_star_add, hLpsub, hsm, multOfBcfL_star]
    · simp only [Prod.fst_star, Prod.snd_star, Lp_star_add, hsm, multOfBcfL_star]
  simp only [physOpDom, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have hsm : ∀ (r : ℝ) (z : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)),
      star (r • z) = r • star z := fun r z => by
    have hs : ∀ p : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀), r • p = (r : ℂ) • p :=
      fun p => Prod.ext (Complex.coe_smul r p.1).symm (Complex.coe_smul r p.2).symm
    rw [hs, hs, Prod_Lp_star_smul, Complex.conj_ofReal]
  have hsub : ∀ p q : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
      star (p - q) = star p - star q := fun p q =>
    Prod.ext (by simp only [Prod.fst_star, Prod.fst_sub, hLpsub])
      (by simp only [Prod.snd_star, Prod.snd_sub, hLpsub])
  rw [hbase, hdil, hmult, Prod_Lp_star_add, hsub, hsm]

set_option maxHeartbeats 1200000 in
/-- **Lemma `centralgraphv4:left` at a base point**: for any real central eigenrow `ψ = (wu, wv)`
with adjoint dilation graph bound `‖D* wu‖ + ‖D* wv‖ ≤ K_g (a + 1)^k_g`, norm bound
`‖ψ‖ ≤ K_n (a + 1)^k_n`, and burning bound `∫ m E (-wu + ν⁻¹ wv)² ≤ K_b (a + 1)^k_b * B_scale²`
where `B_scale * Ps ≤ B_prod * (a + 1)^k_prod`, the left derivative action obeys
`‖ψ (β • physOpDomDeriv K K' ν ha β w)‖ ≤ C_left * (a + 1)^k_left * ‖dom0Incl ha w‖`
for every `w : dom0Submodule ha`. -/
lemma central_left_action_at {a ν β₁ β Ps Cq K_g K_n K_b B_scale B_prod : ℝ}
    {k_g k_n k_b k_prod : ℕ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hβ_lt : β₁ < β)
    (hCq0 : 0 < Cq) (hCq_Ps : Cq ≤ Ps) (hPs_exp : 102000 * Ps * exp (-(Ps / 50)) ≤ 1)
    (hKg0 : 0 ≤ K_g) (hKn0 : 0 ≤ K_n) (hBs0 : 0 ≤ B_scale) (hBp0 : 0 ≤ B_prod)
    (hB_prod : B_scale * Ps ≤ B_prod * (a + 1) ^ k_prod)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * ProfileC1.refMu K K' ν β)
    (hW_deriv : ∀ ξ ≥ 0, |β * deriv (fun t => ProfileC1.refW K K' ν t ξ) β| ≤
      1000 * (1 + max 0 (-(innerC0 + Ps * (ξ - 1)))))
    (hR_deriv : ∀ ξ ≥ 0, |β * deriv (fun t => ProfileC1.refR K K' ν t ξ) β| ≤
      51000 * (1 + |innerC0 + Ps * (ξ - 1)|) * ProfileC1.refR K K' ν β ξ)
    (hF_hot : ∀ ξ, 20 ≤ innerC0 + Ps * (ξ - 1) → ξ ≤ 2 →
      ProfileC1.refF K K' ν β ξ ≤ 23 * exp (-((innerC0 + Ps * (ξ - 1) - 20) / 50)))
    (hEF_far : ∀ ξ ≥ 2, ProfileC1.refE K K' ν β ξ * ProfileC1.refF K K' ν β ξ ≤
      exp (-(Ps / 50)) / (1 + ξ))
    (Pr : CoupledProfile) (hPrEc : Continuous Pr.E)
    (hPE_ref : ∀ x ≥ 0, Pr.E x = ProfileC1.refE K K' ν β x)
    (hE_xc : ∀ s ∈ Icc 0 (stripX Ps (-(100 * log Ps))), Pr.E s ≤ Cq * Ps ^ 2 * (Ps ^ 100)⁻¹)
    (hPμ_ref : Pr.μ = ProfileC1.refMu K K' ν β)
    (_hPrμ0 : 0 ≤ Pr.μ) (hPrμ1 : Pr.μ ≤ 1)
    {f' : ℝ → ℝ}
    (hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F (ProfileC1.refF K K' ν β) f')
    {ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {wu wv : ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)}
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (hrep : ∀ g, ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hψn : ‖ψ‖ ≤ K_n * (a + 1) ^ k_n)
    (hDstar : ‖DstarOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) wu‖ +
      ‖DstarOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) wv‖ ≤ K_g * (a + 1) ^ k_g)
    (hDpair : ∀ U₁ U₂ : ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800),
      ψ (-dilOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) U₁,
        -dilOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) U₂) =
        inner ℂ (DstarOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) wu)
          (U₁ : Lp ℂ 2 (ouMeasure a)) +
        inner ℂ (DstarOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) wv)
          (U₂ : Lp ℂ 2 (ouMeasure a)))
    (hburn_int : IntegrableOn (fun x => gw a x * Pr.E x *
      (-(ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (hburn_le : ∫ x in Ioi (0 : ℝ), gw a x * Pr.E x *
      (-(ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤ K_b * (a + 1) ^ k_b * B_scale ^ 2)
    (w : dom0Submodule (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)) :
    ‖ψ (β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β w)‖ ≤
      ((21 / 10) * K_g + 11 * K_n +
        3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * B_prod) *
      (a + 1) ^ (max (max k_g k_n) ((k_b + 1) / 2 + k_prod + 8)) *
      ‖dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) w‖ := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hPs_big : 100 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs_big]
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hlogP_nn : 0 ≤ log Ps := Real.log_nonneg hPs1
  have hlogP_le : log Ps ≤ a := by
    have h := Real.log_le_log hPs0 hDir.hPa.2
    rwa [Real.log_exp] at h
  have hlogP_ge1 : 1 ≤ log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]
    exact Real.exp_one_lt_d9.le.trans (by linarith only [hPs_big])
  have hc0_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  -- Pointwise identification of `deriv refEBcf` and `deriv refRBcf`
  have hnhds : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ_lt) Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf K K' ν) (deriv (ProfileC1.refEBcf K K' ν) β) β :=
    ((hE_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf K K' ν) (deriv (ProfileC1.refRBcf K K' ν) β) β :=
    ((hR_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hE_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refEBcf K K' ν) β x =
        ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refEBcf K K' ν t x)
        (deriv (ProfileC1.refEBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hEd
    have heq : (fun t => ProfileC1.refEBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refE K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hE_val t ht x
    have h2 : HasDerivAt (fun t => ProfileC1.refE K K' ν t x)
        (ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β) β := by
      unfold ProfileC1.refE; exact (hW_pt x x.2).hasDerivAt.exp
    exact (h1.congr_of_eventuallyEq heq.symm).unique h2
  have hR_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refRBcf K K' ν) β x = deriv (fun t => ProfileC1.refR K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refRBcf K K' ν t x)
        (deriv (ProfileC1.refRBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hRd
    have heq : (fun t => ProfileC1.refRBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refR K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hR_val t ht x
    exact (h1.congr_of_eventuallyEq heq.symm).deriv.symm
  -- Continuous clamping map `m0 : ℝ → Ici 0` and clean measurable multipliers `b₁, b₂, e_far`
  let m0 : ℝ → Ici (0 : ℝ) := fun x => ⟨max x 0, le_max_right x 0⟩
  have hm0_cont : Continuous m0 := (continuous_id.max continuous_const).subtype_mk _
  let dEb := deriv (ProfileC1.refEBcf K K' ν) β
  let dRb := deriv (ProfileC1.refRBcf K K' ν) β
  let Eb := ProfileC1.refEBcf K K' ν β
  let b₁ : ℝ → ℝ := fun x => β * dEb (m0 x) / Real.sqrt (Eb (m0 x))
  let b₂ : ℝ → ℝ := fun x => if x ≤ 2 then ν * (β * dRb (m0 x)) / Real.sqrt (Eb (m0 x)) else 0
  let e_far : ℝ → ℝ := fun x => if x ≤ 2 then 0 else ν * (β * dRb (m0 x))
  have hb₁_meas : Measurable b₁ :=
    ((continuous_const.mul (dEb.continuous.comp hm0_cont)).div
      (Real.continuous_sqrt.comp (Eb.continuous.comp hm0_cont)) fun x => by
      dsimp only [Function.comp_apply]
      have : Eb (m0 x) = ProfileC1.refE K K' ν β (max x 0) := hE_val β hβ_lt.le (m0 x)
      rw [this]; exact (Real.sqrt_pos.mpr (Real.exp_pos _)).ne').measurable
  have hb₂_meas : Measurable b₂ :=
    Measurable.ite measurableSet_Iic
      ((continuous_const.mul (continuous_const.mul (dRb.continuous.comp hm0_cont))).div
        (Real.continuous_sqrt.comp (Eb.continuous.comp hm0_cont)) fun x => by
        dsimp only [Function.comp_apply]
        have : Eb (m0 x) = ProfileC1.refE K K' ν β (max x 0) := hE_val β hβ_lt.le (m0 x)
        rw [this]; exact (Real.sqrt_pos.mpr (Real.exp_pos _)).ne').measurable
      measurable_const
  have hefar_meas : Measurable e_far :=
    Measurable.ite measurableSet_Iic measurable_const
      (continuous_const.mul (continuous_const.mul (dRb.continuous.comp hm0_cont))).measurable
  -- Uniform bound `|b₁ x| ≤ 10^9 * (1 + Cq) * (a + 1)^8 * Ps`
  have hb₁_bd : ∀ x : ℝ, |b₁ x| ≤ 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := fun x => by
    let y : ℝ := max x 0
    have hy0 : 0 ≤ y := le_max_right x 0
    have hEy : Eb (m0 x) = ProfileC1.refE K K' ν β y := hE_val β hβ_lt.le (m0 x)
    have hEpos : 0 < ProfileC1.refE K K' ν β y := Real.exp_pos _
    have hsqpos : 0 < Real.sqrt (ProfileC1.refE K K' ν β y) := Real.sqrt_pos.mpr hEpos
    have hb1_eq : b₁ x = Real.sqrt (ProfileC1.refE K K' ν β y) *
        (β * deriv (fun t => ProfileC1.refW K K' ν t y) β) := by
      simp only [b₁, dEb, hEy, hE_pt (m0 x)]
      have hsq : Real.sqrt (ProfileC1.refE K K' ν β y) * Real.sqrt (ProfileC1.refE K K' ν β y) =
          ProfileC1.refE K K' ν β y := Real.mul_self_sqrt hEpos.le
      rw [div_eq_iff hsqpos.ne']; calc β * (ProfileC1.refE K K' ν β y *
            deriv (fun t => ProfileC1.refW K K' ν t y) β)
          = (Real.sqrt (ProfileC1.refE K K' ν β y) * Real.sqrt (ProfileC1.refE K K' ν β y)) *
              (β * deriv (fun t => ProfileC1.refW K K' ν t y) β) := by rw [hsq]; ring
        _ = _ := by ring
    rw [hb1_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hEP : Real.sqrt (ProfileC1.refE K K' ν β y) ≤ Ps := by
      have h1 : ProfileC1.refE K K' ν β y ≤ Ps ^ 2 := by
        rw [← hPE_ref y hy0]; have := (hDir.hE y hy0).2; nlinarith only [this, hν2, sq_nonneg Ps]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hPs0.le)
    let η : ℝ := innerC0 + Ps * (y - 1)
    have ha7 : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1
    have ha8 : (1 : ℝ) ≤ (a + 1) ^ 8 := one_le_pow₀ ha1
    have hCq1 : 1 ≤ 1 + Cq := by linarith only [hCq0]
    rcases le_or_gt (-(100 * log Ps)) η with hη | hη
    · have hmax : max 0 (-(innerC0 + Ps * (y - 1))) ≤ 100 * a :=
        max_le (by positivity) (by simp only [η] at hη; linarith only [hη, hlogP_le])
      have hw : |β * deriv (fun t => ProfileC1.refW K K' ν t y) β| ≤ 1000 * (1 + 100 * a) :=
        (hW_deriv y hy0).trans (mul_le_mul_of_nonneg_left (by linarith only [hmax]) (by norm_num))
      calc Real.sqrt (ProfileC1.refE K K' ν β y) * |β * deriv (fun t => ProfileC1.refW K K' ν t y) β|
          ≤ Ps * (1000 * (1 + 100 * a)) := mul_le_mul hEP hw (abs_nonneg _) hPs0.le
        _ ≤ 10 ^ 9 * (a + 1) * Ps := by nlinarith only [ha800, hPs0]
        _ ≤ 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
            have h1 : a + 1 ≤ (1 + Cq) * (a + 1) ^ 8 := by
              calc a + 1 = 1 * (a + 1) * 1 := by ring
                _ ≤ (1 + Cq) * (a + 1) * (a + 1) ^ 7 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hCq1 (by positivity)) ha7 zero_le_one (by positivity)
                _ = (1 + Cq) * (a + 1) ^ 8 := by ring
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) hPs0.le
            linarith only [h2]
    · have hxc : y ≤ stripX Ps (-(100 * log Ps)) := by
        unfold stripX
        have h1 : Ps * (y - 1) ≤ -(100 * log Ps) - innerC0 := by simp only [η] at hη; linarith only [hη]
        have h2 : y - 1 ≤ (-(100 * log Ps) - innerC0) / Ps := (le_div_iff₀ hPs0).mpr (by linarith only [h1])
        linarith only [h2]
      have hE_cold : ProfileC1.refE K K' ν β y ≤ Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ := by
        rw [← hPE_ref y hy0]; exact hE_xc y ⟨hy0, hxc⟩
      have hsqE : Real.sqrt (ProfileC1.refE K K' ν β y) ≤ 1 / Ps ^ 4 := by
        have hP8 : Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ ≤ (1 / Ps ^ 4) ^ 2 := by
          have h1 : Cq * Ps ^ 2 * Ps ^ 8 ≤ Ps ^ 100 := by
            have h11 : Cq * Ps ^ 2 * Ps ^ 8 ≤ Ps ^ 11 := by
              calc Cq * Ps ^ 2 * Ps ^ 8 ≤ Ps * Ps ^ 2 * Ps ^ 8 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq_Ps (by positivity)) (by positivity)
                _ = Ps ^ 11 := by ring
            exact h11.trans (pow_le_pow_right₀ hPs1 (by norm_num))
          rw [div_pow, one_pow, ← pow_mul, show 4 * 2 = 8 by norm_num, le_div_iff₀ (pow_pos hPs0 8)]
          calc Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ * Ps ^ 8
              = (Cq * Ps ^ 2 * Ps ^ 8) * (Ps ^ 100)⁻¹ := by ring
            _ ≤ Ps ^ 100 * (Ps ^ 100)⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hPs0.le 100))
            _ = 1 := mul_inv_cancel₀ (pow_ne_zero 100 hPs0.ne')
        exact (Real.sqrt_le_sqrt (hE_cold.trans hP8)).trans_eq (Real.sqrt_sq (by positivity))
      have hmax : max 0 (-(innerC0 + Ps * (y - 1))) ≤ 2 + Ps := max_le (by positivity) (by
        have h1my : 1 - y ≤ 1 := by linarith only [hy0]
        nlinarith only [abs_le.mp hc0_abs, h1my, hPs0])
      have hw : |β * deriv (fun t => ProfileC1.refW K K' ν t y) β| ≤ 1000 * (3 + Ps) :=
        (hW_deriv y hy0).trans (mul_le_mul_of_nonneg_left (by linarith only [hmax]) (by norm_num))
      have hP4 : (1 / Ps ^ 4) * (1000 * (3 + Ps)) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ (pow_pos hPs0 4), mul_one]
        have hP2 : 100 * Ps ≤ Ps ^ 2 := by nlinarith only [hPs_big]
        have hP3 : 10000 * Ps ≤ Ps ^ 3 := by nlinarith only [hPs_big, hP2]
        nlinarith only [hPs_big, hP2, hP3]
      have hprod1 : 1 ≤ 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
        have := mul_le_mul (mul_le_mul hCq1 ha8 zero_le_one (by positivity)) hPs1 zero_le_one (by positivity)
        nlinarith only [this]
      exact (mul_le_mul hsqE hw (abs_nonneg _) (by positivity)).trans (hP4.trans hprod1)
  -- Uniform bound `|b₂ x| ≤ 2 * 10^9 * (1 + Cq) * (a + 1)^8 * Ps`
  have hb₂_bd : ∀ x : ℝ, |b₂ x| ≤ 2 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := fun x => by
    simp only [b₂]; split_ifs with hx2
    · let y : ℝ := max x 0
      have hy0 : 0 ≤ y := le_max_right x 0
      have hy2 : y ≤ 2 := max_le hx2 (by norm_num)
      have hEy : Eb (m0 x) = ProfileC1.refE K K' ν β y := hE_val β hβ_lt.le (m0 x)
      have hEpos : 0 < ProfileC1.refE K K' ν β y := Real.exp_pos _
      have hsqpos : 0 < Real.sqrt (ProfileC1.refE K K' ν β y) := Real.sqrt_pos.mpr hEpos
      have hf0 : 0 ≤ ProfileC1.refF K K' ν β y := (hDir.henv y hy0).1.le
      have hR_eq : ν * ProfileC1.refR K K' ν β y = ProfileC1.refE K K' ν β y * ProfileC1.refF K K' ν β y := by
        unfold ProfileC1.refR ProfileC1.refE; field_simp [hν0.ne']
      have hbase : |ν * (β * dRb (m0 x)) / Real.sqrt (Eb (m0 x))| ≤
          51000 * (1 + |innerC0 + Ps * (y - 1)|) *
            (Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y) := by
        rw [hEy, hR_pt (m0 x), abs_div, abs_mul, abs_of_pos hν0, abs_of_pos hsqpos, div_le_iff₀ hsqpos]
        have hr := mul_le_mul_of_nonneg_left (hR_deriv y hy0) hν0.le
        have hsq : Real.sqrt (ProfileC1.refE K K' ν β y) * Real.sqrt (ProfileC1.refE K K' ν β y) =
            ProfileC1.refE K K' ν β y := Real.mul_self_sqrt hEpos.le
        calc ν * |β * deriv (fun t => ProfileC1.refR K K' ν t y) β|
            ≤ ν * (51000 * (1 + |innerC0 + Ps * (y - 1)|) * ProfileC1.refR K K' ν β y) := hr
          _ = 51000 * (1 + |innerC0 + Ps * (y - 1)|) * (ν * ProfileC1.refR K K' ν β y) := by ring
          _ = 51000 * (1 + |innerC0 + Ps * (y - 1)|) *
                (Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y) *
                Real.sqrt (ProfileC1.refE K K' ν β y) := by
                have hEF : ProfileC1.refE K K' ν β y * ProfileC1.refF K K' ν β y =
                    Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y *
                      Real.sqrt (ProfileC1.refE K K' ν β y) := by
                  calc ProfileC1.refE K K' ν β y * ProfileC1.refF K K' ν β y
                      = Real.sqrt (ProfileC1.refE K K' ν β y) * Real.sqrt (ProfileC1.refE K K' ν β y) *
                          ProfileC1.refF K K' ν β y := by rw [hsq]
                    _ = Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y *
                          Real.sqrt (ProfileC1.refE K K' ν β y) := by ring
                rw [hR_eq, hEF]; ring
      let η : ℝ := innerC0 + Ps * (y - 1)
      have hη_crud : |η| ≤ 2 + Ps := by
        have h1 : |y - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hy0], by linarith only [hy2]⟩
        calc |η| ≤ |innerC0| + |Ps * (y - 1)| := abs_add_le _ _
          _ = |innerC0| + Ps * |y - 1| := by rw [abs_mul, abs_of_pos hPs0]
          _ ≤ 2 + Ps * 1 := add_le_add hc0_abs (mul_le_mul_of_nonneg_left h1 hPs0.le)
          _ = 2 + Ps := by ring
      have ha8 : (1 : ℝ) ≤ (a + 1) ^ 8 := one_le_pow₀ ha1
      have hCq1 : 1 ≤ 1 + Cq := by linarith only [hCq0]
      rcases le_or_gt |η| (200 * log Ps) with hstrip | hout
      · have hEf2 : Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y ≤
            100 * (1 + Cq) * (a + 1) ^ 7 * Ps := by
          have h1 := hDir.Ef2_le hCq0.le hy0
          rw [hPE_ref y hy0] at h1
          have hsq := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul hEpos.le, Real.sqrt_sq hf0] at hsq
          refine hsq.trans_eq ?_
          have h2 : 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * Ps ^ 2 =
              (100 * (1 + Cq) * (a + 1) ^ 7 * Ps) ^ 2 := by ring
          rw [h2, Real.sqrt_sq (by positivity)]
        have h1η : 1 + |η| ≤ 201 * (a + 1) := by linarith only [hstrip, hlogP_le, ha800]
        refine hbase.trans ?_
        calc 51000 * (1 + |η|) * (Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y)
            ≤ 51000 * (201 * (a + 1)) * (100 * (1 + Cq) * (a + 1) ^ 7 * Ps) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1η (by norm_num)) hEf2 (by positivity) (by positivity)
          _ = 1025100000 * (1 + Cq) * (a + 1) ^ 8 * Ps := by ring
          _ ≤ 2 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
              have hnn : 0 ≤ (1 + Cq) * (a + 1) ^ 8 * Ps := by positivity
              nlinarith only [hnn]
      · rcases lt_or_ge η 0 with hneg | hpos
        · have hη_lt : η < -(100 * log Ps) := by
            rw [abs_of_neg hneg] at hout; linarith only [hout, hlogP_nn]
          have hxc : y ≤ stripX Ps (-(100 * log Ps)) := by
            unfold stripX
            have h1 : Ps * (y - 1) ≤ -(100 * log Ps) - innerC0 := by simp only [η] at hη_lt; linarith only [hη_lt]
            have h2 : y - 1 ≤ (-(100 * log Ps) - innerC0) / Ps := (le_div_iff₀ hPs0).mpr (by linarith only [h1])
            linarith only [h2]
          have hE_cold : ProfileC1.refE K K' ν β y ≤ Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ := by
            rw [← hPE_ref y hy0]; exact hE_xc y ⟨hy0, hxc⟩
          have hsqE : Real.sqrt (ProfileC1.refE K K' ν β y) ≤ 1 / Ps ^ 5 := by
            have hP10 : Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ ≤ (1 / Ps ^ 5) ^ 2 := by
              have h1 : Cq * Ps ^ 2 * Ps ^ 10 ≤ Ps ^ 100 := by
                have h13 : Cq * Ps ^ 2 * Ps ^ 10 ≤ Ps ^ 13 := by
                  calc Cq * Ps ^ 2 * Ps ^ 10 ≤ Ps * Ps ^ 2 * Ps ^ 10 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq_Ps (by positivity)) (by positivity)
                    _ = Ps ^ 13 := by ring
                exact h13.trans (pow_le_pow_right₀ hPs1 (by norm_num))
              rw [div_pow, one_pow, ← pow_mul, show 5 * 2 = 10 by norm_num, le_div_iff₀ (pow_pos hPs0 10)]
              calc Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ * Ps ^ 10
                  = (Cq * Ps ^ 2 * Ps ^ 10) * (Ps ^ 100)⁻¹ := by ring
                _ ≤ Ps ^ 100 * (Ps ^ 100)⁻¹ :=
                    mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hPs0.le 100))
                _ = 1 := mul_inv_cancel₀ (pow_ne_zero 100 hPs0.ne')
            exact (Real.sqrt_le_sqrt (hE_cold.trans hP10)).trans_eq (Real.sqrt_sq (by positivity))
          have hf_cold : ProfileC1.refF K K' ν β y ≤ Ps := (hDir.hfcold y ⟨hy0, hxc⟩).trans hDir.hf0
          refine hbase.trans ?_
          have h1 : 51000 * (1 + |η|) * (Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y) ≤
              51000 * (3 + Ps) * ((1 / Ps ^ 5) * Ps) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hη_crud]) (by norm_num))
              (mul_le_mul hsqE hf_cold hf0 (by positivity)) (by positivity) (by positivity)
          have h2 : 51000 * (3 + Ps) * ((1 / Ps ^ 5) * Ps) ≤ 10 ^ 6 := by
            have h3 : (1 / Ps ^ 5) * Ps = 1 / Ps ^ 4 := by field_simp [hPs0.ne']
            rw [h3, mul_one_div, div_le_iff₀ (pow_pos hPs0 4)]
            have hP2 : 100 * Ps ≤ Ps ^ 2 := by nlinarith only [hPs_big]
            have hP3 : 10000 * Ps ≤ Ps ^ 3 := by nlinarith only [hPs_big, hP2]
            nlinarith only [hPs_big, hP2, hP3]
          have hprod1 : 10 ^ 6 ≤ 2 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
            have := mul_le_mul (mul_le_mul hCq1 ha8 zero_le_one (by positivity)) hPs1 zero_le_one (by positivity)
            nlinarith only [this]
          exact h1.trans (h2.trans hprod1)
        · rw [abs_of_nonneg hpos] at hout
          have h20 : 20 ≤ η := by linarith only [hout, hlogP_ge1]
          have hEP : Real.sqrt (ProfileC1.refE K K' ν β y) ≤ Ps := by
            have h1 : ProfileC1.refE K K' ν β y ≤ Ps ^ 2 := by
              rw [← hPE_ref y hy0]; have := (hDir.hE y hy0).2; nlinarith only [this, hν2, sq_nonneg Ps]
            exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hPs0.le)
          have hf_hot : ProfileC1.refF K K' ν β y ≤ 38 / Ps ^ 4 := by
            have h1 := hF_hot y h20 hy2
            have h2 : -((η - 20) / 50) ≤ 2 / 5 - 4 * log Ps := by linarith only [hout]
            have h3 : exp (-((η - 20) / 50)) ≤ exp (2 / 5) * (Ps ^ 4)⁻¹ := by
              calc exp (-((η - 20) / 50)) ≤ exp (2 / 5 - 4 * log Ps) := exp_le_exp.mpr h2
                _ = exp (2 / 5) * exp (-(4 * log Ps)) := by rw [sub_eq_add_neg, exp_add]
                _ = exp (2 / 5) * (exp (4 * log Ps))⁻¹ := by rw [exp_neg]
                _ = exp (2 / 5) * (Ps ^ 4)⁻¹ := by
                    rw [show (4 : ℝ) * log Ps = ((4 : ℕ) : ℝ) * log Ps by norm_num,
                      exp_nat_mul, exp_log hPs0]
            have he25 : 23 * exp (2 / 5) ≤ 38 := by
              have h4 : exp (2 / 5) ≤ exp (1 / 2) := exp_le_exp.mpr (by norm_num)
              have h5 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
              have h6 : exp (1 / 2) ≤ 38 / 23 := by
                have := Real.exp_one_lt_d9
                nlinarith [sq_nonneg (exp (1 / 2) - 38 / 23), exp_pos (1 / 2), h5]
              linarith only [h4, h6]
            rw [div_eq_mul_inv]
            exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans
              (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he25 (by positivity)))
          refine hbase.trans ?_
          have h1 : 51000 * (1 + |η|) * (Real.sqrt (ProfileC1.refE K K' ν β y) * ProfileC1.refF K K' ν β y) ≤
              51000 * (3 + Ps) * (Ps * (38 / Ps ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hη_crud]) (by norm_num))
              (mul_le_mul hEP hf_hot hf0 (by positivity)) (by positivity) (by positivity)
          have h2 : 51000 * (3 + Ps) * (Ps * (38 / Ps ^ 4)) ≤ 10 ^ 7 := by
            have h3 : Ps * (38 / Ps ^ 4) = 38 / Ps ^ 3 := by field_simp [hPs0.ne']
            rw [h3, mul_div_assoc', div_le_iff₀ (pow_pos hPs0 3)]
            have hP2 : 100 * Ps ≤ Ps ^ 2 := by nlinarith only [hPs_big]
            have hP3 : 10000 * Ps ≤ Ps ^ 3 := by nlinarith only [hPs_big, hP2]
            nlinarith only [hPs_big, hP2, hP3]
          have hprod1 : 10 ^ 7 ≤ 2 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps := by
            have := mul_le_mul (mul_le_mul hCq1 ha8 zero_le_one (by positivity)) hPs1 zero_le_one (by positivity)
            nlinarith only [this]
          exact h1.trans (h2.trans hprod1)
    · rw [abs_zero]; positivity
  -- Uniform bound `|e_far x| ≤ 1`
  have hefar_bd : ∀ x : ℝ, |e_far x| ≤ 1 := fun x => by
    simp only [e_far]; split_ifs with hx2
    · rw [abs_zero]; exact zero_le_one
    · push Not at hx2
      have hx0 : 0 ≤ x := by linarith only [hx2]
      have hm0x : m0 x = ⟨x, hx0⟩ := Subtype.ext (max_eq_left hx0)
      rw [hm0x, hR_pt ⟨x, hx0⟩, abs_mul, abs_of_pos hν0]
      have hR_eq : ν * ProfileC1.refR K K' ν β x = ProfileC1.refE K K' ν β x * ProfileC1.refF K K' ν β x := by
        unfold ProfileC1.refR ProfileC1.refE; field_simp [hν0.ne']
      have h1η : 1 + |innerC0 + Ps * (x - 1)| ≤ 2 * Ps * (1 + x) := by
        have habs : |innerC0 + Ps * (x - 1)| ≤ 2 + Ps * (x - 1) := by
          calc |innerC0 + Ps * (x - 1)| ≤ |innerC0| + |Ps * (x - 1)| := abs_add_le _ _
            _ = |innerC0| + Ps * (x - 1) := by
                rw [abs_mul, abs_of_pos hPs0, abs_of_pos (show 0 < x - 1 by linarith only [hx2])]
            _ ≤ 2 + Ps * (x - 1) := by linarith only [hc0_abs]
        nlinarith only [habs, hx2, hPs_big]
      have h1 := mul_le_mul_of_nonneg_left (hR_deriv x hx0) hν0.le
      calc ν * |β * deriv (fun t => ProfileC1.refR K K' ν t x) β|
          ≤ 51000 * (1 + |innerC0 + Ps * (x - 1)|) * (ν * ProfileC1.refR K K' ν β x) := by linarith only [h1]
        _ = 51000 * (1 + |innerC0 + Ps * (x - 1)|) *
              (ProfileC1.refE K K' ν β x * ProfileC1.refF K K' ν β x) := by rw [hR_eq]
        _ ≤ 51000 * (2 * Ps * (1 + x)) * (exp (-(Ps / 50)) / (1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1η (by norm_num)) (hEF_far x hx2.le)
              (mul_nonneg (Real.exp_pos _).le (hDir.henv x hx0).1.le) (by positivity)
        _ = 102000 * Ps * exp (-(Ps / 50)) := by field_simp [show (1 + x : ℝ) ≠ 0 by linarith only [hx2]]; ring
        _ ≤ 1 := hPs_exp
  -- Step 2: Build `h_loc, h_far : Lp ℂ 2 (ouMeasure a)` via `mulOp` and decompose `β • physOpDomDeriv β w`
  let B1 : ℝ := 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps
  let B2 : ℝ := 2 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps
  let u := (dom0Incl ha w).1
  let v := (dom0Incl ha w).2
  let h_loc : Lp ℂ 2 (ouMeasure a) :=
    mulOp b₁ hb₁_meas (by positivity) hb₁_bd u + mulOp b₂ hb₂_meas (by positivity) hb₂_bd v
  let h_far : Lp ℂ 2 (ouMeasure a) := mulOp e_far hefar_meas zero_le_one hefar_bd v
  have hhloc_norm : ‖h_loc‖ ≤ 3 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps * ‖dom0Incl ha w‖ := by
    have h1 : ‖mulOp b₁ hb₁_meas (by positivity) hb₁_bd u‖ ≤ B1 * ‖u‖ :=
      norm_mulOp_apply_le hb₁_meas (by positivity) hb₁_bd u
    have h2 : ‖mulOp b₂ hb₂_meas (by positivity) hb₂_bd v‖ ≤ B2 * ‖v‖ :=
      norm_mulOp_apply_le hb₂_meas (by positivity) hb₂_bd v
    have hu : ‖u‖ ≤ ‖dom0Incl ha w‖ := norm_fst_le _
    have hv : ‖v‖ ≤ ‖dom0Incl ha w‖ := norm_snd_le _
    calc ‖h_loc‖ ≤ ‖mulOp b₁ hb₁_meas (by positivity) hb₁_bd u‖ +
          ‖mulOp b₂ hb₂_meas (by positivity) hb₂_bd v‖ := norm_add_le _ _
      _ ≤ B1 * ‖dom0Incl ha w‖ + B2 * ‖dom0Incl ha w‖ :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
            (h2.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
      _ = 3 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps * ‖dom0Incl ha w‖ := by simp only [B1, B2]; ring
  have hhfar_norm : ‖h_far‖ ≤ ‖dom0Incl ha w‖ := by
    have h1 : ‖h_far‖ ≤ 1 * ‖v‖ := norm_mulOp_apply_le hefar_meas zero_le_one hefar_bd v
    rw [one_mul] at h1
    exact h1.trans (norm_snd_le _)
  -- Exact decomposition of `β • physOpDomDeriv K K' ν ha β w`
  have hpos_ae : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  have hsum_ae : ((Pr.SE.op h_loc + h_far : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((β * dEb (m0 x) : ℝ) : ℂ) * (u : ℝ → ℂ) x +
        ((ν * (β * dRb (m0 x)) : ℝ) : ℂ) * (v : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_add (Pr.SE.op h_loc) h_far, Pr.SE.op_ae h_loc,
      Lp.coeFn_add (mulOp b₁ hb₁_meas (by positivity) hb₁_bd u) (mulOp b₂ hb₂_meas (by positivity) hb₂_bd v),
      mulOp_ae b₁ hb₁_meas (by positivity) hb₁_bd u, mulOp_ae b₂ hb₂_meas (by positivity) hb₂_bd v,
      mulOp_ae e_far hefar_meas zero_le_one hefar_bd v, hpos_ae] with x hadd hSE hloc hb1 hb2 hef hx
    rw [hadd, Pi.add_apply, hSE, hloc, Pi.add_apply, hb1, hb2, hef]
    have hEx : Pr.E x = Eb (m0 x) := by
      rw [hPE_ref x hx.le, hE_val β hβ_lt.le (m0 x)]
      congr 1; exact (max_eq_left hx.le).symm
    have hsq_pos : Real.sqrt (Eb (m0 x)) ≠ 0 := by
      rw [hE_val β hβ_lt.le (m0 x)]; exact (Real.sqrt_pos.mpr (Real.exp_pos _)).ne'
    have hSEf : Pr.SE.f x = Real.sqrt (Eb (m0 x)) := by
      change Real.sqrt (Pr.E x) = Real.sqrt (Eb (m0 x)); rw [hEx]
    rw [hSEf]
    simp only [b₁, b₂, e_far]
    split_ifs with hx2
    · push_cast; field_simp [hsq_pos]; ring
    · push_cast; field_simp [hsq_pos]; ring
  have hdecomp : β • physOpDomDeriv K K' ν ha β w =
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha w) +
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (u, 0) +
      R10.burnSource ν Pr h_loc + (-h_far, ((ν : ℂ)⁻¹) • h_far) := by
    have hsm : ∀ (r : ℝ) (z : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        r • z = (r : ℂ) • z := fun r z =>
      Prod.ext (Complex.coe_smul r z.1).symm (Complex.coe_smul r z.2).symm
    have hE_ae : ((multOfBcfL ha dEb u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => (dEb ⟨max x 0, le_max_right x 0⟩ : ℂ) * (u : ℝ → ℂ) x := multOfBcf_ae ha dEb u
    have hR_ae : ((multOfBcfL ha dRb v : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => (dRb ⟨max x 0, le_max_right x 0⟩ : ℂ) * (v : ℝ → ℂ) x := multOfBcf_ae ha dRb v
    have hfst : (β • physOpDomDeriv K K' ν ha β w).1 =
        (((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha w) +
          ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (u, 0) +
          R10.burnSource ν Pr h_loc + (-h_far, ((ν : ℂ)⁻¹) • h_far)).1 := by
      rw [hsm]; apply Lp.ext
      have h1 : (physOpDomDeriv K K' ν ha β w).1 =
          (-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).1 +
          ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u - multOfBcfL ha dEb u +
            (-ν : ℝ) • multOfBcfL ha dRb v) := by
        simp only [physOpDomDeriv, physMultPertDeriv, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, block2x2L_apply, sub_apply, one_apply_eq_self]
        rfl
      have h1' : ((β : ℂ) • physOpDomDeriv K K' ν ha β w).1 =
          (β : ℂ) • ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).1 +
          ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u - multOfBcfL ha dEb u +
            (-ν : ℝ) • multOfBcfL ha dRb v)) := by rw [Prod.smul_fst, h1]
      rw [h1']
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg]
      filter_upwards [
        Lp.coeFn_smul (β : ℂ) ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).1 +
          ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u - multOfBcfL ha dEb u + (-ν : ℝ) • multOfBcfL ha dRb v)),
        Lp.coeFn_add ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).1)
          ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u - multOfBcfL ha dEb u + (-ν : ℝ) • multOfBcfL ha dRb v),
        Lp.coeFn_smul (-(deriv (ProfileC1.refA K K' ν) β)) (dom0Dil ha w).1,
        Lp.coeFn_add ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u - multOfBcfL ha dEb u)
          ((-ν : ℝ) • multOfBcfL ha dRb v),
        Lp.coeFn_sub ((deriv (ProfileC1.refMu K K' ν) β : ℝ) • u) (multOfBcfL ha dEb u),
        Lp.coeFn_smul (deriv (ProfileC1.refMu K K' ν) β) u,
        Lp.coeFn_smul (-ν) (multOfBcfL ha dRb v), hE_ae, hR_ae,
        Lp.coeFn_add _ (-h_far), Lp.coeFn_add _ (R10.burnSource ν Pr h_loc).1,
        Lp.coeFn_add _ (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • u),
        Lp.coeFn_smul ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) (-(dom0Dil ha w).1),
        Lp.coeFn_neg (dom0Dil ha w).1,
        Lp.coeFn_smul ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) u,
        Lp.coeFn_neg (Pr.SE.op h_loc), Lp.coeFn_neg h_far,
        Lp.coeFn_add (Pr.SE.op h_loc) h_far, hsum_ae, hpos_ae] with
        x s1 a1 s2 a2 sub1 s3 s4 eae rae r1 r2 r3 r4 n1 r5 n2 n3 hadd_lf hsum hx
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at *
      rw [s1, a1, s2, a2, sub1, s3, s4, eae, rae, r1, r2, r3, r4, n1, r5]
      have hneg_lf : ((R10.burnSource ν Pr h_loc).1 : ℝ → ℂ) x + ((-h_far : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
          -(((Pr.SE.op h_loc + h_far : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x) := by
        change ((-Pr.SE.op h_loc : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x + _ = _
        rw [n2, n3, hadd_lf]; ring
      rw [add_assoc _ (((R10.burnSource ν Pr h_loc).1 : ℝ → ℂ) x), hneg_lf, hsum]
      have hm0 : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = m0 x := rfl
      rw [hm0]; simp only [Complex.real_smul]; push_cast; ring
    have hsnd : (β • physOpDomDeriv K K' ν ha β w).2 =
        (((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha w) +
          ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (u, 0) +
          R10.burnSource ν Pr h_loc + (-h_far, ((ν : ℂ)⁻¹) • h_far)).2 := by
      rw [hsm]; apply Lp.ext
      have h1 : (physOpDomDeriv K K' ν ha β w).2 =
          (-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).2 +
          (ν⁻¹ • multOfBcfL ha dEb u + multOfBcfL ha dRb v) := by
        simp only [physOpDomDeriv, physMultPertDeriv, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, block2x2L_apply]
        rfl
      have h1' : ((β : ℂ) • physOpDomDeriv K K' ν ha β w).2 =
          (β : ℂ) • ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).2 +
          (ν⁻¹ • multOfBcfL ha dEb u + multOfBcfL ha dRb v)) := by rw [Prod.smul_snd, h1]
      rw [h1']
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg]
      filter_upwards [
        Lp.coeFn_smul (β : ℂ) ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).2 +
          (ν⁻¹ • multOfBcfL ha dEb u + multOfBcfL ha dRb v)),
        Lp.coeFn_add ((-(deriv (ProfileC1.refA K K' ν) β) : ℝ) • (dom0Dil ha w).2)
          (ν⁻¹ • multOfBcfL ha dEb u + multOfBcfL ha dRb v),
        Lp.coeFn_smul (-(deriv (ProfileC1.refA K K' ν) β)) (dom0Dil ha w).2,
        Lp.coeFn_add (ν⁻¹ • multOfBcfL ha dEb u) (multOfBcfL ha dRb v),
        Lp.coeFn_smul ν⁻¹ (multOfBcfL ha dEb u), hE_ae, hR_ae,
        Lp.coeFn_add _ (((ν : ℂ)⁻¹) • h_far), Lp.coeFn_add _ (R10.burnSource ν Pr h_loc).2,
        Lp.coeFn_add _ (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (0 : Lp ℂ 2 (ouMeasure a))),
        Lp.coeFn_smul ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) (-(dom0Dil ha w).2),
        Lp.coeFn_neg (dom0Dil ha w).2,
        Lp.coeFn_smul ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) (0 : Lp ℂ 2 (ouMeasure a)),
        Lp.coeFn_zero ℂ 2 (ouMeasure a),
        Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op h_loc), Lp.coeFn_smul ((ν : ℂ)⁻¹) h_far,
        Lp.coeFn_add (Pr.SE.op h_loc) h_far, hsum_ae, hpos_ae] with
        x s1 a1 s2 a2 s3 eae rae r1 r2 r3 r4 n1 r5 hz0 n2 n3 hadd_lf hsum hx
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at *
      rw [s1, a1, s2, a2, s3, eae, rae, r1, r2, r3, r4, n1, r5, hz0, mul_zero, add_zero]
      have hpos_lf : ((R10.burnSource ν Pr h_loc).2 : ℝ → ℂ) x +
            ((((ν : ℂ)⁻¹) • h_far : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
          (ν : ℂ)⁻¹ * (((Pr.SE.op h_loc + h_far : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x) := by
        change ((((ν : ℂ)⁻¹) • Pr.SE.op h_loc : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x + _ = _
        rw [n2, n3, hadd_lf]; ring
      rw [add_assoc _ (((R10.burnSource ν Pr h_loc).2 : ℝ → ℂ) x), hpos_lf, hsum]
      have hm0 : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = m0 x := rfl
      rw [hm0]; simp only [Complex.real_smul]
      have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      push_cast; field_simp [hνC]
    exact Prod.ext hfst hsnd
  -- Step 3: Apply `ψ` and sum the four bounds!
  rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul]
  have hT1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • ψ (-dom0Dil ha w)‖ ≤
      (21 / 10) * K_g * (a + 1) ^ k_g * ‖dom0Incl ha w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hD_le : ‖ψ (-dom0Dil ha w)‖ ≤ K_g * (a + 1) ^ k_g * ‖dom0Incl ha w‖ := by
      let U₁ : ouDomain ha := ⟨u, (Submodule.mem_prod.mp (dom0ToDom ha w).2).1⟩
      let U₂ : ouDomain ha := ⟨v, (Submodule.mem_prod.mp (dom0ToDom ha w).2).2⟩
      have heq : -dom0Dil ha w = (-dilOp ha U₁, -dilOp ha U₂) := rfl
      rw [heq, hDpair U₁ U₂]
      calc ‖inner ℂ (DstarOp ha wu) u + inner ℂ (DstarOp ha wv) v‖
          ≤ ‖inner ℂ (DstarOp ha wu) u‖ + ‖inner ℂ (DstarOp ha wv) v‖ := norm_add_le _ _
        _ ≤ ‖DstarOp ha wu‖ * ‖u‖ + ‖DstarOp ha wv‖ * ‖v‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ‖DstarOp ha wu‖ * ‖dom0Incl ha w‖ + ‖DstarOp ha wv‖ * ‖dom0Incl ha w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))
        _ = (‖DstarOp ha wu‖ + ‖DstarOp ha wv‖) * ‖dom0Incl ha w‖ := by ring
        _ ≤ K_g * (a + 1) ^ k_g * ‖dom0Incl ha w‖ :=
            mul_le_mul_of_nonneg_right hDstar (norm_nonneg _)
    calc |β * deriv (ProfileC1.refA K K' ν) β| * ‖ψ (-dom0Dil ha w)‖
        ≤ (21 / 10) * (K_g * (a + 1) ^ k_g * ‖dom0Incl ha w‖) :=
          mul_le_mul ha_vel hD_le (norm_nonneg _) (by norm_num)
      _ = (21 / 10) * K_g * (a + 1) ^ k_g * ‖dom0Incl ha w‖ := by ring
  have hT2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ψ (u, 0)‖ ≤
      9 * K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hμ9 : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 := by
      rw [← hPμ_ref] at hμ_vel; linarith only [hμ_vel, hPrμ1]
    have hu0 : ‖(u, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ ‖dom0Incl ha w‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le (dom0Incl ha w)
    have hψu : ‖ψ (u, 0)‖ ≤ K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖ :=
      (ψ.le_opNorm _).trans (mul_le_mul hψn hu0 (norm_nonneg _) (by positivity))
    calc |β * deriv (ProfileC1.refMu K K' ν) β| * ‖ψ (u, 0)‖
        ≤ 9 * (K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖) :=
          mul_le_mul hμ9 hψu (norm_nonneg _) (by norm_num)
      _ = 9 * K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖ := by ring
  have hT3 : ‖ψ (R10.burnSource ν Pr h_loc)‖ ≤
      3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * B_prod *
        (a + 1) ^ ((k_b + 1) / 2 + k_prod + 8) * ‖dom0Incl ha w‖ := by
    have hCr1 : ((R10.burnSource ν Pr h_loc).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => -((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (h_loc : ℝ → ℂ) x := by
      filter_upwards [Lp.coeFn_neg (Pr.SE.op h_loc), Pr.SE.op_ae h_loc] with x h1 h2
      change ((-Pr.SE.op h_loc : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
      rw [h1, Pi.neg_apply, h2]; change -(((Real.sqrt (Pr.E x) : ℝ) : ℂ) * _) = _; ring
    have hCr2 : ((R10.burnSource ν Pr h_loc).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((ν⁻¹ * Real.sqrt (Pr.E x) : ℝ) : ℂ) * (h_loc : ℝ → ℂ) x := by
      filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op h_loc), Pr.SE.op_ae h_loc] with x h1 h2
      change ((((ν : ℂ)⁻¹) • Pr.SE.op h_loc : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      change (ν : ℂ)⁻¹ * (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * _) = _; push_cast; ring
    have hpair := amp_Cr_adj_pairing_le ha hν0 hBs0 Pr.hE0 hwu hwv hrep hburn_int hburn_le
      hPrEc.measurable (Cr_h := R10.burnSource ν Pr h_loc) hCr1 hCr2
    calc ‖ψ (R10.burnSource ν Pr h_loc)‖
        ≤ Real.sqrt (max K_b 0) * (a + 1) ^ ((k_b + 1) / 2) * B_scale * ‖h_loc‖ := hpair
      _ ≤ Real.sqrt (max K_b 0) * (a + 1) ^ ((k_b + 1) / 2) * B_scale *
            (3 * 10 ^ 9 * (1 + Cq) * (a + 1) ^ 8 * Ps * ‖dom0Incl ha w‖) :=
          mul_le_mul_of_nonneg_left hhloc_norm (by positivity)
      _ = 3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * (B_scale * Ps) *
            ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ 8) * ‖dom0Incl ha w‖ := by ring
      _ ≤ 3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * (B_prod * (a + 1) ^ k_prod) *
            ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ 8) * ‖dom0Incl ha w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_prod (by positivity)) (by positivity)) (norm_nonneg _)
      _ = 3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * B_prod *
            ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ k_prod * (a + 1) ^ 8) * ‖dom0Incl ha w‖ := by ring
      _ = 3 * 10 ^ 9 * (1 + Cq) * Real.sqrt (max K_b 0) * B_prod *
            (a + 1) ^ ((k_b + 1) / 2 + k_prod + 8) * ‖dom0Incl ha w‖ := by rw [← pow_add, ← pow_add]
  have hT4 : ‖ψ (-h_far, ((ν : ℂ)⁻¹) • h_far)‖ ≤ 2 * K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖ := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
    have hfn : ‖(-h_far, ((ν : ℂ)⁻¹) • h_far)‖ ≤ 2 * ‖dom0Incl ha w‖ := by
      rw [Prod.norm_def, norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      exact max_le (hhfar_norm.trans (by linarith only [norm_nonneg (dom0Incl ha w)]))
        (mul_le_mul hνi hhfar_norm (norm_nonneg _) (by norm_num))
    calc ‖ψ (-h_far, ((ν : ℂ)⁻¹) • h_far)‖
        ≤ ‖ψ‖ * ‖(-h_far, ((ν : ℂ)⁻¹) • h_far)‖ := ψ.le_opNorm _
      _ ≤ (K_n * (a + 1) ^ k_n) * (2 * ‖dom0Incl ha w‖) :=
          mul_le_mul hψn hfn (norm_nonneg _) (by positivity)
      _ = 2 * K_n * (a + 1) ^ k_n * ‖dom0Incl ha w‖ := by ring
  -- Combine `hT1 + hT2 + hT3 + hT4`
  let k_tot := max (max k_g k_n) ((k_b + 1) / 2 + k_prod + 8)
  have hpg : (a + 1) ^ k_g ≤ (a + 1) ^ k_tot :=
    pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_left _ _))
  have hpn : (a + 1) ^ k_n ≤ (a + 1) ^ k_tot :=
    pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_left _ _))
  have hpb : (a + 1) ^ ((k_b + 1) / 2 + k_prod + 8) ≤ (a + 1) ^ k_tot :=
    pow_le_pow_right₀ ha1 (le_max_right _ _)
  have htri : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • ψ (-dom0Dil ha w) +
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ψ (u, 0) +
      ψ (R10.burnSource ν Pr h_loc) + ψ (-h_far, ((ν : ℂ)⁻¹) • h_far)‖ ≤
      ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • ψ (-dom0Dil ha w)‖ +
      ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ψ (u, 0)‖ +
      ‖ψ (R10.burnSource ν Pr h_loc)‖ + ‖ψ (-h_far, ((ν : ℂ)⁻¹) • h_far)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine htri.trans ?_
  have h1 := hT1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpg (by positivity)) (norm_nonneg _))
  have h2 := hT2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn (by positivity)) (norm_nonneg _))
  have h3 := hT3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb (by positivity)) (norm_nonneg _))
  have h4 := hT4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn (by positivity)) (norm_nonneg _))
  linarith only [h1, h2, h3, h4]

/-- Opaque-operator helper: extends `ampparamv4_proj_props` with idempotency and the left
spectral equation `P_dom (L_dom w) = μ • P_dom (dom0Incl w)`. -/
lemma central_proj_full_props {a₀ r : ℝ} {c z₀ μ : ℂ} (ha₀ : 0 < a₀)
    {L₀ T_β : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {L_dom : dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hLdom : ∀ w, L_dom w = T_β (dom0ToDom ha₀ w))
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig L₀)
    (hr : 0 < r)
    {K_op : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hK_eq : ∀ g, K_op g = T_β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hsub : sphere c r ⊆ {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfr : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) c r :
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 1)
    (hμ_dist : dist μ c < r)
    (hμ_only : ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 →
      T_β w = z • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →
      dist z c < r → z = μ)
    {Pi_dom : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    (hP_incl : (dom0Incl ha₀).comp Pi_dom = rieszP (pertRes R₀ K_op z₀) c r) :
    (∀ g, Pi_dom (dom0Incl ha₀ (Pi_dom g)) = Pi_dom g) ∧
    (∀ g, L_dom (Pi_dom g) = μ • dom0Incl ha₀ (Pi_dom g)) ∧
    (∀ w : dom0Submodule ha₀, Pi_dom (L_dom w) = μ • Pi_dom (dom0Incl ha₀ w)) ∧
    (∀ w : dom0Submodule ha₀, L_dom w = μ • dom0Incl ha₀ w → Pi_dom (dom0Incl ha₀ w) = w) := by
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  obtain ⟨hright, hfix⟩ := ampparamv4_proj_props ha₀ hLdom HR₀ hU₀ hR₀d hcpt₀ hz₀ hr hK_eq
    hsub hfr hμ_dist hμ_only hP_incl
  have hresβ := pert_isResolventOn HR₀ hz₀ hK_eq
  obtain ⟨hVoβ, hVdβ, hVcβ⟩ := pert_open_diff hU₀ hR₀d hcpt₀ z₀ K_op
  obtain ⟨hidem, -, -, -, hcomm, -, -⟩ := riesz_package hresβ hVoβ hVdβ hVcβ hr hsub
  refine ⟨fun g => hfix (Pi_dom g) (hright g), hright, fun w => ?_, hfix⟩
  apply dom0Incl_injective ha₀
  have hP_app : ∀ x : H₀, dom0Incl ha₀ (Pi_dom x) = rieszP (pertRes R₀ K_op z₀) c r x :=
    fun x => congrArg (fun T : H₀ →L[ℂ] H₀ => T x) hP_incl
  rw [map_smul, hP_app, hP_app, hLdom w]
  obtain ⟨hmem, hTeq⟩ := hcomm (dom0ToDom ha₀ w)
  have hto : dom0ToDom ha₀ (Pi_dom (dom0Incl ha₀ w)) = ⟨rieszP (pertRes R₀ K_op z₀) c r (dom0ToDom ha₀ w : H₀), hmem⟩ :=
    Subtype.ext (hP_app (dom0Incl ha₀ w))
  rw [← hTeq, ← hto, ← hLdom, hright (dom0Incl ha₀ w), hP_app]

set_option maxHeartbeats 1200000 in
/-- **Four-block derivative bound for a `C¹` central Riesz projection (`centralgraphv4:projections`)**:
given `P_i` (`C¹` into `𝒟₀`) obeying `P_i(t)² = P_i(t)`, `L(t) P_i(t) = λ_i(t) P_i(t)`, and
`P_i(t) L(t) = λ_i(t) P_i(t)` on `ball β δ`, with complementary central projection `P_j` and
joint reduced resolvent `S_Q = cauchyRes R 0 r₀ λ_i` at `β`, the 4-block decomposition
`Π̇_i = Q_c Π̇_i P_i + P_j Π̇_i P_i + P_i Π̇_i Q_c + P_i Π̇_i P_j` yields an explicit operator-norm
bound on `β • deriv (fun t => (dom0Incl ha).comp (Pi_i t)) β`. -/
lemma central_proj_deriv_block_at {a β δ r₀ lam_i lam_j : ℝ}
    {M_left M_right M_SQ M_off_ji M_off_ij M_ψi M_ψj M_φi M_φj : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hL_lin : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Ld_dom : dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Pi_i : ℝ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] dom0Submodule ha}
    {lam_i_fn : ℝ → ℝ}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ_i φ_j : (ouDomain ha).prod (ouDomain ha)}
    {ψ_i ψ_j : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hL_hd : HasDerivAt L_dom Ld_dom β)
    (hL_at_β : ∀ w : dom0Submodule ha, L_dom β w = hL_lin (dom0ToDom ha w))
    (hPi_cd : ContDiffOn ℝ 1 Pi_i (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_i_fn (ball β δ))
    (hlam_at : lam_i_fn β = lam_i)
    (hPi_idem : ∀ t ∈ ball β δ, ∀ g, Pi_i t (dom0Incl ha (Pi_i t g)) = Pi_i t g)
    (hPi_right : ∀ t ∈ ball β δ, ∀ g, L_dom t (Pi_i t g) = (lam_i_fn t : ℂ) • dom0Incl ha (Pi_i t g))
    (hPi_left : ∀ t ∈ ball β δ, ∀ w : dom0Submodule ha,
      Pi_i t (L_dom t w) = (lam_i_fn t : ℂ) • Pi_i t (dom0Incl ha w))
    (HR : IsResolventOn hL_lin (nonEig hL_lin) R)
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig hL_lin)
    (hRc0 : ContinuousOn R (sphere (0 : ℂ) r₀))
    (hlam_in : |lam_i| < r₀)
    (hlam_ne : lam_i ≠ lam_j)
    (hPi_at_β : ∀ g, dom0Incl ha (Pi_i β g) = ψ_i g •
      (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hP0_split : ∀ g, rieszP R 0 r₀ g =
      ψ_i g • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
      ψ_j g • (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (_hφi_eig : hL_lin φ_i = (lam_i : ℂ) • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφj_eig : hL_lin φ_j = (lam_j : ℂ) • (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψi_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ_i (hL_lin U) = (lam_i : ℂ) * ψ_i (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψj_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ_j (hL_lin U) = (lam_j : ℂ) * ψ_j (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψi_φi : ψ_i (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψi_φj : ψ_i (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψj_φi : ψ_j (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (_hψj_φj : ψ_j (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hSQ_kill_i : cauchyRes R 0 r₀ (lam_i : ℂ) (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hleft_bd : ∀ w : dom0Submodule ha, ‖ψ_i (β • Ld_dom w)‖ ≤ M_left * ‖dom0Incl ha w‖)
    (hright_bd : ‖cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i))‖ ≤ M_right)
    (hSQ_bd : ‖cauchyRes R 0 r₀ (lam_i : ℂ)‖ ≤ M_SQ)
    (hoff_ji : ‖ψ_j (β • Ld_dom (dom0OfDom ha φ_i))‖ / |lam_i - lam_j| ≤ M_off_ji)
    (hoff_ij : ‖ψ_i (β • Ld_dom (dom0OfDom ha φ_j))‖ / |lam_i - lam_j| ≤ M_off_ij)
    (hψi_n : ‖ψ_i‖ ≤ M_ψi) (hψj_n : ‖ψ_j‖ ≤ M_ψj)
    (hφi_n : ‖(φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φi)
    (hφj_n : ‖(φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φj) :
    ‖β • deriv (fun t => (dom0Incl ha).comp (Pi_i t)) β‖ ≤
      M_ψi * M_right + M_ψi * M_off_ji * M_φj + M_left * M_SQ * M_φi + M_ψj * M_off_ij * M_φi := by
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  have hβ_mem : β ∈ ball β δ := Metric.mem_ball_self hδ
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
  have hd_Pi : HasDerivAt Pi_i (deriv Pi_i β) β :=
    ((hPi_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lam : HasDerivAt lam_i_fn (deriv lam_i_fn β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lamC : HasDerivAt (fun t => (lam_i_fn t : ℂ)) ((deriv lam_i_fn β : ℝ) : ℂ) β :=
    hd_lam.ofReal_comp
  let P_fn : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha).comp (Pi_i t)
  have hd_P : HasDerivAt P_fn ((dom0Incl ha).comp (deriv Pi_i β)) β :=
    hasDerivAt_comp_left_clm (dom0Incl ha) hd_Pi
  have hderiv_P : deriv P_fn β = (dom0Incl ha).comp (deriv Pi_i β) := hd_P.deriv
  let Pid : H₀ →L[ℂ] dom0Submodule ha := β • deriv Pi_i β
  let Pd : H₀ →L[ℂ] H₀ := β • deriv P_fn β
  have hPd_eq : ∀ g, Pd g = dom0Incl ha (Pid g) := fun g => by
    change β • deriv P_fn β g = dom0Incl ha (β • deriv Pi_i β g)
    rw [hderiv_P, ContinuousLinearMap.comp_apply, (dom0Incl ha).map_smul_of_tower]
  have hPi_at_β_dom : ∀ g, Pi_i β g = ψ_i g • dom0OfDom ha φ_i := fun g => by
    apply dom0Incl_injective ha
    rw [hPi_at_β g, map_smul, dom0Incl_dom0OfDom]
  have hP_at_β : ∀ g, P_fn β g = ψ_i g • (φ_i : H₀) := fun g => hPi_at_β g
  let P_j : H₀ →L[ℂ] H₀ := ψ_j.smulRight (φ_j : H₀)
  let Q_c : H₀ →L[ℂ] H₀ := 1 - rieszP R 0 r₀
  have hsplit_id : ∀ x : H₀, x = Q_c x + P_fn β x + P_j x := fun x => by
    change x = (x - rieszP R 0 r₀ x) + P_fn β x + ψ_j x • (φ_j : H₀)
    rw [hP0_split x, hP_at_β x]; abel
  -- Step 1: Differentiating `P_fn t (P_fn t g) = P_fn t g` gives `Pd (P_fn β g) + P_fn β (Pd g) = Pd g`,
  -- hence `P_fn β (Pd (P_fn β g)) = 0` and `Pd g = Q_c (Pd (P_fn β g)) + P_j (Pd (P_fn β g)) + P_fn β (Pd (Q_c g)) + P_fn β (Pd (P_j g))`
  have hidem_diff : ∀ g : H₀, Pd (P_fn β g) + P_fn β (Pd g) = Pd g := fun g => by
    have hd_Pg : HasDerivAt (fun t => P_fn t g) (deriv P_fn β g) β :=
      (hasDerivAt_clm_apply_clm hd_P (hasDerivAt_const β g)).congr_deriv (by rw [hderiv_P]; simp)
    have hd_sq := hasDerivAt_clm_apply_clm hd_P hd_Pg
    have hev : (fun t => P_fn t (P_fn t g)) =ᶠ[𝓝 β] (fun t => P_fn t g) := by
      filter_upwards [hnhds] with t ht
      change dom0Incl ha (Pi_i t (dom0Incl ha (Pi_i t g))) = dom0Incl ha (Pi_i t g)
      rw [hPi_idem t ht g]
    have hraw := (hd_sq.congr_of_eventuallyEq hev.symm).unique hd_Pg
    rw [← hderiv_P] at hraw
    have h1 := congrArg (β • ·) hraw
    rw [smul_add, ← (P_fn β).map_smul_of_tower] at h1
    exact h1
  have hcorner : ∀ g : H₀, P_fn β (Pd (P_fn β g)) = 0 := fun g => by
    have h1 := congrArg (P_fn β) (hidem_diff g)
    have hPP : ∀ x, P_fn β (P_fn β x) = P_fn β x := fun x => by
      rw [hP_at_β, hP_at_β, map_smul, smul_eq_mul, hψi_φi, mul_one]
    rw [map_add, hPP] at h1
    have h2 : P_fn β (Pd (P_fn β g)) + P_fn β (Pd g) = 0 + P_fn β (Pd g) := by
      rw [zero_add]; exact h1
    exact add_right_cancel h2
  have h4blocks : ∀ g : H₀,
      Pd g = Q_c (Pd (P_fn β g)) + P_j (Pd (P_fn β g)) +
        P_fn β (Pd (Q_c g)) + P_fn β (Pd (P_j g)) := fun g => by
    have h1 : Pd (P_fn β g) = Q_c (Pd (P_fn β g)) + P_j (Pd (P_fn β g)) := by
      have h := hsplit_id (Pd (P_fn β g)); rw [hcorner g, add_zero] at h; exact h
    have h2 : P_fn β (Pd g) = P_fn β (Pd (Q_c g)) + P_fn β (Pd (P_j g)) := by
      have h : P_fn β (Pd g) = P_fn β (Pd (Q_c g)) + P_fn β (Pd (P_fn β g)) + P_fn β (Pd (P_j g)) := by
        conv_lhs => rw [hsplit_id g]
        rw [map_add, map_add, map_add, map_add]
      rw [hcorner g, add_zero] at h; exact h
    have h12 := congrArg₂ (· + ·) h1 h2
    rw [hidem_diff g] at h12
    rw [h12]; abel
  -- Step 2: Differentiate `L_dom t (Pi_i t g) = (lam_i_fn t : ℂ) • dom0Incl (Pi_i t g)` at `β`
  have hright_diff : ∀ g : H₀,
      (lam_i : ℂ) • Pd g - hL_lin (dom0ToDom ha (Pid g)) =
        β • Ld_dom (Pi_i β g) - ((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β g := fun g => by
    have hd_Pig : HasDerivAt (fun t => Pi_i t g) (deriv Pi_i β g) β :=
      hasDerivAt_clm_apply_clm hd_Pi (hasDerivAt_const β g) |>.congr_deriv (by simp)
    have hd_Pg : HasDerivAt (fun t => dom0Incl ha (Pi_i t g)) (deriv P_fn β g) β := by
      rw [hderiv_P]; exact hasDerivAt_clm_map (dom0Incl ha) hd_Pig
    have hd_lhs := hasDerivAt_clm_apply_clm hL_hd hd_Pig
    have hd_rhs := hd_lamC.smul hd_Pg
    have hev : (fun t => L_dom t (Pi_i t g)) =ᶠ[𝓝 β] (fun t => (lam_i_fn t : ℂ) • dom0Incl ha (Pi_i t g)) := by
      filter_upwards [hnhds] with t ht; exact hPi_right t ht g
    have hraw := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    rw [hL_at_β, hlam_at] at hraw
    have h1 := congrArg (β • ·) hraw
    have hsm : ∀ (r : ℝ) (z : H₀), r • z = (r : ℂ) • z := fun r z =>
      Prod.ext (Complex.coe_smul r z.1).symm (Complex.coe_smul r z.2).symm
    have hLsm : β • hL_lin (dom0ToDom ha (deriv Pi_i β g)) = hL_lin (dom0ToDom ha (Pid g)) := by
      have hto : dom0ToDom ha (Pid g) = (β : ℂ) • dom0ToDom ha (deriv Pi_i β g) :=
        Subtype.ext (by
          change dom0Incl ha (β • deriv Pi_i β g) = (β : ℂ) • dom0Incl ha (deriv Pi_i β g)
          rw [(dom0Incl ha).map_smul_of_tower, hsm])
      rw [hto, LinearMap.map_smul, ← hsm]
    have hlam1 : β • (((deriv lam_i_fn β : ℝ) : ℂ) • dom0Incl ha (Pi_i β g)) =
        ((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β g := by
      rw [hsm, smul_smul]; push_cast; rfl
    have hlam2 : β • ((lam_i : ℂ) • deriv P_fn β g) = (lam_i : ℂ) • Pd g := by
      change β • ((lam_i : ℂ) • deriv P_fn β g) = (lam_i : ℂ) • (β • deriv P_fn β g)
      rw [hsm, hsm, smul_smul, mul_comm, ← smul_smul]
    rw [smul_add, smul_add, hLsm, hlam1, hlam2] at h1
    linear_combination (norm := module) -h1
  -- Step 3: Differentiate `P_fn t (L_dom t w) = (lam_i_fn t : ℂ) • P_fn t (dom0Incl w)` at `β`
  have hleft_diff : ∀ w : dom0Submodule ha,
      Pd ((lam_i : ℂ) • dom0Incl ha w - hL_lin (dom0ToDom ha w)) =
        P_fn β (β • Ld_dom w) - ((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (dom0Incl ha w) := fun w => by
    have hd_Lw : HasDerivAt (fun t => L_dom t w) (Ld_dom w) β :=
      hasDerivAt_clm_apply_clm hL_hd (hasDerivAt_const β w) |>.congr_deriv (by simp)
    have hd_lhs := hasDerivAt_clm_apply_clm hd_P hd_Lw
    have hd_Pw : HasDerivAt (fun t => P_fn t (dom0Incl ha w)) (deriv P_fn β (dom0Incl ha w)) β :=
      (hasDerivAt_clm_apply_clm hd_P (hasDerivAt_const β (dom0Incl ha w))).congr_deriv (by rw [hderiv_P]; simp)
    have hd_rhs := hd_lamC.smul hd_Pw
    have hev : (fun t => P_fn t (L_dom t w)) =ᶠ[𝓝 β] (fun t => (lam_i_fn t : ℂ) • P_fn t (dom0Incl ha w)) := by
      filter_upwards [hnhds] with t ht
      change dom0Incl ha (Pi_i t (L_dom t w)) = (lam_i_fn t : ℂ) • dom0Incl ha (Pi_i t (dom0Incl ha w))
      rw [hPi_left t ht w, map_smul]
    have hraw := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    rw [hL_at_β, hlam_at, ← hderiv_P] at hraw
    have h1 := congrArg (β • ·) hraw
    have hsm : ∀ (r : ℝ) (z : H₀), r • z = (r : ℂ) • z := fun r z =>
      Prod.ext (Complex.coe_smul r z.1).symm (Complex.coe_smul r z.2).symm
    have hlam1 : β • (((deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (dom0Incl ha w)) =
        ((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (dom0Incl ha w) := by
      rw [hsm, smul_smul]; push_cast; rfl
    have hlam2 : β • ((lam_i : ℂ) • deriv P_fn β (dom0Incl ha w)) = (lam_i : ℂ) • Pd (dom0Incl ha w) := by
      change β • ((lam_i : ℂ) • deriv P_fn β (dom0Incl ha w)) = (lam_i : ℂ) • (β • deriv P_fn β (dom0Incl ha w))
      rw [hsm, hsm, smul_smul, mul_comm, ← smul_smul]
    rw [smul_add, smul_add, ← (P_fn β).map_smul_of_tower, hlam1, hlam2] at h1
    change Pd (hL_lin (dom0ToDom ha w)) + P_fn β (β • Ld_dom w) =
      (lam_i : ℂ) • Pd (dom0Incl ha w) + ((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (dom0Incl ha w) at h1
    rw [map_sub, map_smul]
    linear_combination (norm := module) -h1
  -- Step 4: Bound each of the 4 blocks on arbitrary `g : H₀`
  have hlam_dist : dist (lam_i : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam_in
  have hsmC : ∀ z : H₀, β • z = (β : ℂ) • z := fun z =>
    Prod.ext (Complex.coe_smul β z.1).symm (Complex.coe_smul β z.2).symm
  have hB1 : ∀ g : H₀, ‖Q_c (Pd (P_fn β g))‖ ≤ M_ψi * M_right * ‖g‖ := fun g => by
    have hreq := hright_diff (P_fn β g)
    have hSQ_app := congrArg (cauchyRes R 0 r₀ (lam_i : ℂ)) hreq
    have hct := cauchyRes_T_left HR hr₀ hS0 hRc0 hlam_dist (dom0ToDom ha (Pid (P_fn β g)))
    have hct' : cauchyRes R 0 r₀ (lam_i : ℂ)
        ((lam_i : ℂ) • Pd (P_fn β g) - hL_lin (dom0ToDom ha (Pid (P_fn β g)))) =
        Q_c (Pd (P_fn β g)) := by
      rw [show (dom0ToDom ha (Pid (P_fn β g)) : H₀) = Pd (P_fn β g) from (hPd_eq _).symm] at hct
      rw [map_sub, map_smul, hct]; simp only [Q_c, sub_apply, one_apply_eq_self]; abel
    have hkill2 : cauchyRes R 0 r₀ (lam_i : ℂ) (((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (P_fn β g)) = 0 := by
      rw [hP_at_β (P_fn β g), map_smul, map_smul, hSQ_kill_i, smul_zero, smul_zero]
    have hψi_P : ψ_i (P_fn β g) = ψ_i g := by
      rw [hP_at_β g, map_smul, smul_eq_mul, hψi_φi, mul_one]
    rw [hct', map_sub, hkill2, sub_zero, hPi_at_β_dom (P_fn β g), hψi_P] at hSQ_app
    have hLd_sm : β • Ld_dom (ψ_i g • dom0OfDom ha φ_i) = ψ_i g • (β • Ld_dom (dom0OfDom ha φ_i)) := by
      rw [map_smul, hsmC, hsmC, smul_comm]
    rw [hLd_sm, map_smul] at hSQ_app
    rw [hSQ_app, norm_smul]
    calc ‖ψ_i g‖ * ‖cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i))‖
        ≤ (M_ψi * ‖g‖) * M_right :=
          mul_le_mul ((ψ_i.le_opNorm g).trans (mul_le_mul_of_nonneg_right hψi_n (norm_nonneg g)))
            hright_bd (norm_nonneg _) (mul_nonneg ((norm_nonneg ψ_i).trans hψi_n) (norm_nonneg g))
      _ = M_ψi * M_right * ‖g‖ := by ring
  have hB2 : ∀ g : H₀, ‖P_j (Pd (P_fn β g))‖ ≤ M_ψi * M_off_ji * M_φj * ‖g‖ := fun g => by
    have hreq := hright_diff (P_fn β g)
    have hψj_app := congrArg ψ_j hreq
    have hkill2 : ψ_j (((β * deriv lam_i_fn β : ℝ) : ℂ) • P_fn β (P_fn β g)) = 0 := by
      rw [hP_at_β (P_fn β g), map_smul, map_smul, hψj_φi, smul_zero, smul_zero]
    have hψi_P : ψ_i (P_fn β g) = ψ_i g := by
      rw [hP_at_β g, map_smul, smul_eq_mul, hψi_φi, mul_one]
    rw [map_sub, map_smul, hψj_eig (dom0ToDom ha (Pid (P_fn β g))),
      show (dom0ToDom ha (Pid (P_fn β g)) : H₀) = Pd (P_fn β g) from (hPd_eq _).symm,
      map_sub, hkill2, sub_zero, hPi_at_β_dom (P_fn β g), hψi_P] at hψj_app
    have hLd_sm : β • Ld_dom (ψ_i g • dom0OfDom ha φ_i) = ψ_i g • (β • Ld_dom (dom0OfDom ha φ_i)) := by
      rw [map_smul, hsmC, hsmC, smul_comm]
    rw [hLd_sm, map_smul, smul_eq_mul, smul_eq_mul, ← sub_mul] at hψj_app
    have hdiff_ne : ((lam_i : ℂ) - (lam_j : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam_ne)
    have hψj_val : ψ_j (Pd (P_fn β g)) =
        ψ_i g * (ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) / ((lam_i : ℂ) - (lam_j : ℂ))) := by
      rw [← mul_div_assoc, eq_div_iff hdiff_ne]; linear_combination hψj_app
    change ‖ψ_j (Pd (P_fn β g)) • (φ_j : H₀)‖ ≤ _
    rw [hψj_val, norm_smul, norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hψi_g : ‖ψ_i g‖ ≤ M_ψi * ‖g‖ :=
      (ψ_i.le_opNorm g).trans (mul_le_mul_of_nonneg_right hψi_n (norm_nonneg g))
    calc ‖ψ_i g‖ * (‖ψ_j (β • Ld_dom (dom0OfDom ha φ_i))‖ / |lam_i - lam_j|) * ‖(φ_j : H₀)‖
        ≤ (M_ψi * ‖g‖) * M_off_ji * M_φj :=
          mul_le_mul (mul_le_mul hψi_g hoff_ji (by positivity)
            (mul_nonneg ((norm_nonneg ψ_i).trans hψi_n) (norm_nonneg g))) hφj_n (norm_nonneg _)
            (mul_nonneg (mul_nonneg ((norm_nonneg ψ_i).trans hψi_n) (norm_nonneg g))
              ((div_nonneg (norm_nonneg _) (abs_nonneg _)).trans hoff_ji))
      _ = M_ψi * M_off_ji * M_φj * ‖g‖ := by ring
  have hB3 : ∀ g : H₀, ‖P_fn β (Pd (Q_c g))‖ ≤ M_left * M_SQ * M_φi * ‖g‖ := fun g => by
    obtain ⟨hmem_SQ, hTSQ⟩ := cauchyRes_T HR hr₀ hS0 hRc0 hlam_dist g
    let u_SQ : (ouDomain ha).prod (ouDomain ha) := ⟨cauchyRes R 0 r₀ (lam_i : ℂ) g, hmem_SQ⟩
    let w_SQ : dom0Submodule ha := dom0OfDom ha u_SQ
    have hQc_eq : (lam_i : ℂ) • dom0Incl ha w_SQ - hL_lin (dom0ToDom ha w_SQ) = Q_c g := by
      simpa only [w_SQ, u_SQ, dom0Incl_dom0OfDom, dom0ToDom_dom0OfDom, Q_c,
        sub_apply, one_apply_eq_self] using hTSQ
    have hPi_SQ : P_fn β (dom0Incl ha w_SQ) = 0 := by
      rw [hP_at_β, dom0Incl_dom0OfDom]
      have hψi_SQ : ψ_i (u_SQ : H₀) = 0 := by
        have hne : ∀ ζ ∈ sphere (0 : ℂ) r₀, ζ - (lam_i : ℂ) ≠ 0 := by
          intro ζ hζ h0; rw [sub_eq_zero] at h0; subst h0
          rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] at hζ
          linarith only [hζ, hlam_in]
        have hpt : EqOn (fun ζ => (ζ - (lam_i : ℂ))⁻¹ • ψ_i (R ζ g))
            (fun ζ => ((ζ - (lam_i : ℂ)) ^ 2)⁻¹ • ψ_i g) (sphere 0 r₀) := by
          intro ζ hζ
          have hR := congrArg ψ_i (HR.right ζ (hS0 hζ) g)
          rw [map_sub, map_smul, smul_eq_mul, hψi_eig ⟨R ζ g, HR.mem ζ (hS0 hζ) g⟩] at hR
          have h2 : (ζ - (lam_i : ℂ)) * ψ_i (R ζ g) = ψ_i g := by linear_combination hR
          have h3 := congrArg ((ζ - (lam_i : ℂ))⁻¹ * ·) h2
          simp only [← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] at h3
          change (ζ - (lam_i : ℂ))⁻¹ • ψ_i (R ζ g) = ((ζ - (lam_i : ℂ)) ^ 2)⁻¹ • ψ_i g
          rw [h3, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq, mul_inv]
        have hφc : ContinuousOn (fun ζ => (ζ - (lam_i : ℂ))⁻¹) (sphere 0 r₀) :=
          (continuousOn_id.sub continuousOn_const).inv₀ hne
        have hInt : CircleIntegrable (fun ζ => (ζ - (lam_i : ℂ))⁻¹ • R ζ g) 0 r₀ :=
          (hφc.smul (hRc0.clm_apply continuousOn_const)).circleIntegrable hr₀.le
        have hev : (∮ ζ in C(0, r₀), (ζ - (lam_i : ℂ))⁻¹ • R ζ) g =
            ∮ ζ in C(0, r₀), (ζ - (lam_i : ℂ))⁻¹ • R ζ g :=
          (clm_circleIntegral (ContinuousLinearMap.apply ℂ _ g)
            ((hφc.smul hRc0).circleIntegrable hr₀.le)).symm
        change ψ_i (cauchyRes R 0 r₀ (lam_i : ℂ) g) = 0
        rw [cauchyRes_eq]
        unfold cInt
        simp only [smul_apply]
        rw [map_smul, hev, ← clm_circleIntegral ψ_i hInt]
        have hcongr : (∮ ζ in C(0, r₀), ψ_i ((ζ - (lam_i : ℂ))⁻¹ • R ζ g)) =
            ∮ ζ in C(0, r₀), ((ζ - (lam_i : ℂ)) ^ 2)⁻¹ • ψ_i g :=
          circleIntegral.integral_congr hr₀.le fun ζ hζ => by rw [map_smul]; exact hpt hζ
        rw [hcongr, circleIntegral.integral_smul_const]
        -- `∮ (ζ - lam_i)⁻² = 0` via antiderivative `-(ζ - lam_i)⁻¹` on `C(0, r₀)`
        have hanti : (∮ ζ in C(0, r₀), ((ζ - (lam_i : ℂ)) ^ 2)⁻¹) = 0 := by
          have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
              HasDerivAt (fun t : ℝ => -((circleMap 0 r₀ t - (lam_i : ℂ))⁻¹))
                (deriv (circleMap 0 r₀) θ • ((circleMap 0 r₀ θ - (lam_i : ℂ)) ^ 2)⁻¹) θ := by
            intro θ _
            have hcm : circleMap 0 r₀ θ ∈ sphere (0 : ℂ) r₀ := circleMap_mem_sphere 0 hr₀.le θ
            have hsub_ne : circleMap 0 r₀ θ - (lam_i : ℂ) ≠ 0 := hne _ hcm
            have h1 := ((hasDerivAt_circleMap 0 r₀ θ).sub_const (lam_i : ℂ)).inv hsub_ne |>.neg
            refine h1.congr_deriv ?_
            rw [smul_eq_mul, (hasDerivAt_circleMap 0 r₀ θ).deriv]; field_simp [hsub_ne]
          have hcont2 : ContinuousOn (fun ζ : ℂ => ((ζ - (lam_i : ℂ)) ^ 2)⁻¹) (sphere 0 r₀) :=
            ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
              fun ζ hζ => pow_ne_zero 2 (hne ζ hζ)
          have hci : IntervalIntegrable (fun θ : ℝ =>
              deriv (circleMap 0 r₀) θ • ((circleMap 0 r₀ θ - (lam_i : ℂ)) ^ 2)⁻¹) volume 0 (2 * π) := by
            have hd_cont : Continuous (fun θ : ℝ => deriv (circleMap 0 r₀) θ) := by
              have heq : (fun θ : ℝ => deriv (circleMap 0 r₀) θ) = fun θ => circleMap 0 r₀ θ * Complex.I :=
                funext fun θ => (hasDerivAt_circleMap 0 r₀ θ).deriv
              rw [heq]; exact (continuous_circleMap 0 r₀).mul continuous_const
            exact (hd_cont.smul (hcont2.comp_continuous (continuous_circleMap 0 r₀)
              fun θ => circleMap_mem_sphere 0 hr₀.le θ)).intervalIntegrable 0 (2 * π)
          unfold circleIntegral
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
          simp [circleMap, Complex.exp_two_pi_mul_I]
        rw [hanti, zero_smul, smul_zero]
      rw [hψi_SQ, zero_smul]
    have hld := congrArg (P_fn β) (hleft_diff w_SQ)
    rw [hQc_eq, hPi_SQ, smul_zero, sub_zero] at hld
    have hPP : P_fn β (P_fn β (β • Ld_dom w_SQ)) = P_fn β (β • Ld_dom w_SQ) := by
      rw [hP_at_β, hP_at_β, map_smul, smul_eq_mul, hψi_φi, mul_one]
    rw [hPP] at hld
    rw [hld, hP_at_β, norm_smul]
    have hdom_SQ : ‖dom0Incl ha w_SQ‖ ≤ M_SQ * ‖g‖ := by
      rw [dom0Incl_dom0OfDom]
      exact ((cauchyRes R 0 r₀ (lam_i : ℂ)).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hSQ_bd (norm_nonneg g))
    have hφi_pos : 0 < ‖(φ_i : H₀)‖ := by
      rw [norm_pos_iff]; intro h0; rw [h0, map_zero] at hψi_φi; exact zero_ne_one hψi_φi
    have hMl_nn : 0 ≤ M_left := by
      have hb := hleft_bd (dom0OfDom ha φ_i); rw [dom0Incl_dom0OfDom] at hb
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) hφi_pos
    calc ‖ψ_i (β • Ld_dom w_SQ)‖ * ‖(φ_i : H₀)‖
        ≤ (M_left * (M_SQ * ‖g‖)) * M_φi :=
          mul_le_mul ((hleft_bd w_SQ).trans (mul_le_mul_of_nonneg_left hdom_SQ hMl_nn))
            hφi_n (norm_nonneg _) (mul_nonneg hMl_nn (mul_nonneg ((norm_nonneg _).trans hSQ_bd) (norm_nonneg g)))
      _ = M_left * M_SQ * M_φi * ‖g‖ := by ring
  have hB4 : ∀ g : H₀, ‖P_fn β (Pd (P_j g))‖ ≤ M_ψj * M_off_ij * M_φi * ‖g‖ := fun g => by
    have hld := congrArg (P_fn β) (hleft_diff (dom0OfDom ha φ_j))
    rw [dom0Incl_dom0OfDom, dom0ToDom_dom0OfDom, hφj_eig, ← sub_smul,
      hP_at_β (φ_j : H₀), hψi_φj, zero_smul, smul_zero, sub_zero] at hld
    have hPP : P_fn β (P_fn β (β • Ld_dom (dom0OfDom ha φ_j))) = P_fn β (β • Ld_dom (dom0OfDom ha φ_j)) := by
      rw [hP_at_β, hP_at_β, map_smul, smul_eq_mul, hψi_φi, mul_one]
    rw [hPP, map_smul, map_smul] at hld
    have hdiff_ne : ((lam_i : ℂ) - (lam_j : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam_ne)
    have hval : P_fn β (Pd (φ_j : H₀)) =
        (ψ_i (β • Ld_dom (dom0OfDom ha φ_j)) / ((lam_i : ℂ) - (lam_j : ℂ))) • (φ_i : H₀) := by
      have h1 := congrArg (((lam_i : ℂ) - (lam_j : ℂ))⁻¹ • ·) hld
      rw [smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul] at h1
      rw [h1, hP_at_β, smul_smul, inv_mul_eq_div]
    change ‖P_fn β (Pd (ψ_j g • (φ_j : H₀)))‖ ≤ _
    rw [map_smul, map_smul, hval, norm_smul, norm_smul, norm_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hψj_g : ‖ψ_j g‖ ≤ M_ψj * ‖g‖ :=
      (ψ_j.le_opNorm g).trans (mul_le_mul_of_nonneg_right hψj_n (norm_nonneg g))
    calc ‖ψ_j g‖ * (‖ψ_i (β • Ld_dom (dom0OfDom ha φ_j))‖ / |lam_i - lam_j| * ‖(φ_i : H₀)‖)
        ≤ (M_ψj * ‖g‖) * (M_off_ij * M_φi) :=
          mul_le_mul hψj_g (mul_le_mul hoff_ij hφi_n (norm_nonneg _)
            ((div_nonneg (norm_nonneg _) (abs_nonneg _)).trans hoff_ij))
            (by positivity) (mul_nonneg ((norm_nonneg ψ_j).trans hψj_n) (norm_nonneg g))
      _ = M_ψj * M_off_ij * M_φi * ‖g‖ := by ring
  -- Combine all 4 blocks via `opNorm_le_bound`
  have hMφi_nn : 0 ≤ M_φi := (norm_nonneg _).trans hφi_n
  have hMφj_nn : 0 ≤ M_φj := (norm_nonneg _).trans hφj_n
  have hMψi_nn : 0 ≤ M_ψi := (norm_nonneg _).trans hψi_n
  have hMψj_nn : 0 ≤ M_ψj := (norm_nonneg _).trans hψj_n
  have hMr_nn : 0 ≤ M_right := (norm_nonneg _).trans hright_bd
  have hMSQ_nn : 0 ≤ M_SQ := (norm_nonneg _).trans hSQ_bd
  have hMo1_nn : 0 ≤ M_off_ji := (div_nonneg (norm_nonneg _) (abs_nonneg _)).trans hoff_ji
  have hMo2_nn : 0 ≤ M_off_ij := (div_nonneg (norm_nonneg _) (abs_nonneg _)).trans hoff_ij
  have hφi_pos : 0 < ‖(φ_i : H₀)‖ := by
    rw [norm_pos_iff]; intro h0; rw [h0, map_zero] at hψi_φi; exact zero_ne_one hψi_φi
  have hMl_nn : 0 ≤ M_left := by
    have hb := hleft_bd (dom0OfDom ha φ_i); rw [dom0Incl_dom0OfDom] at hb
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) hφi_pos
  have htot_nn : 0 ≤ M_ψi * M_right + M_ψi * M_off_ji * M_φj + M_left * M_SQ * M_φi +
      M_ψj * M_off_ij * M_φi :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hMψi_nn hMr_nn)
      (mul_nonneg (mul_nonneg hMψi_nn hMo1_nn) hMφj_nn))
      (mul_nonneg (mul_nonneg hMl_nn hMSQ_nn) hMφi_nn))
      (mul_nonneg (mul_nonneg hMψj_nn hMo2_nn) hMφi_nn)
  refine ContinuousLinearMap.opNorm_le_bound _ htot_nn fun g => ?_
  rw [h4blocks g]
  have htri : ‖Q_c (Pd (P_fn β g)) + P_j (Pd (P_fn β g)) + P_fn β (Pd (Q_c g)) + P_fn β (Pd (P_j g))‖ ≤
      ‖Q_c (Pd (P_fn β g))‖ + ‖P_j (Pd (P_fn β g))‖ + ‖P_fn β (Pd (Q_c g))‖ + ‖P_fn β (Pd (P_j g))‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  exact htri.trans (by linarith only [hB1 g, hB2 g, hB3 g, hB4 g])

/-- Opaque-operator Cauchy-resolvent norm bound on `|lam| ≤ 1` from `prelow_local_amplitude_family`. -/
lemma SQ_norm_of_prelow_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : D →ₗ[ℂ] E} {R R_pl : ℂ → E →L[ℂ] E}
    {a lam C_ord D_ord : ℝ} (ha800 : 800 ≤ a) (hCord0 : 0 ≤ C_ord) (hlam1 : |lam| ≤ 1)
    (HR : IsResolventOn L (nonEig L) R) (HR_pl : IsResolventOn L (nonEig L) R_pl)
    (hS : sphere (0 : ℂ) (1 / 32 * a) ⊆ nonEig L)
    (hpl : ∀ b ∈ lowAnnulus (1 / 64) (3 / 2), (1 / 4 : ℝ) / 2 ≤ ‖b - 1 / 2‖ →
      (1 / 4 : ℝ) / 2 ≤ ‖b - 1‖ → ‖R_pl (2 * (a : ℂ) * b)‖ ≤ C_ord * a ^ D_ord) :
    ‖cauchyRes R 0 (1 / 32 * a) (lam : ℂ)‖ ≤ 2 * C_ord * a ^ D_ord := by
  have ha : 0 < a := by linarith only [ha800]
  have hM0 : 0 ≤ C_ord * a ^ D_ord := mul_nonneg hCord0 (Real.rpow_nonneg ha.le _)
  have h1 := norm_cauchyRes_le (R := R) (c := 0) (z := (lam : ℂ)) (r := 1 / 32 * a)
    (M := C_ord * a ^ D_ord) (by positivity) hM0 (fun ζ hζ => ?_)
    (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlam1, ha800])
  · exact h1.trans_eq (by ring)
  · let b : ℂ := ζ / (2 * (a : ℂ))
    have hζn : ‖ζ‖ = 1 / 32 * a := mem_sphere_zero_iff_norm.mp hζ
    have hbn : ‖b‖ = 1 / 64 := by
      simp only [b, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha, hζn]
      field_simp [ha.ne']; norm_num
    have hb_ann : b ∈ lowAnnulus (1 / 64) (3 / 2) := by
      refine ⟨?_, by rw [hbn]; norm_num, by rw [hbn]; norm_num⟩
      have h2 : -|b.re| ≤ b.re := neg_abs_le b.re
      have h3 : |b.re| ≤ ‖b‖ := Complex.abs_re_le_norm b
      rw [hbn] at h3; linarith only [h2, h3]
    have hb_half : (1 / 4 : ℝ) / 2 ≤ ‖b - 1 / 2‖ := by
      have htri : ‖(1 / 2 : ℂ)‖ ≤ ‖b - 1 / 2‖ + ‖b‖ := by
        have := norm_add_le (1 / 2 - b) b; rw [sub_add_cancel, norm_sub_rev] at this; exact this
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12, hbn] at htri; linarith only [htri]
    have hb_one : (1 / 4 : ℝ) / 2 ≤ ‖b - 1‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖b - 1‖ + ‖b‖ := by
        have := norm_add_le (1 - b) b; rw [sub_add_cancel, norm_sub_rev] at this; exact this
      rw [norm_one, hbn] at htri; linarith only [htri]
    have hzb : 2 * (a : ℂ) * b = ζ := by
      simp only [b]
      exact mul_div_cancel₀ ζ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
    rw [HR.eq_of_isResolventOn HR_pl (hS hζ), ← hzb]
    exact hpl b hb_ann hb_half hb_one

/-- Reality of a simple eigenvalue inside a real-centered disc when the operator commutes with
`dom0StarL`, together with automatic eigenspace membership of the real-part projection. -/
lemma eigen_real_of_star_comm {a₀ r : ℝ} {c μ : ℂ} (ha₀ : 0 < a₀)
    {L_dom : dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {Pi_dom : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    (hc_re : c.im = 0) (hμ_in : dist μ c < r)
    (hL_star : ∀ w, L_dom (dom0StarL ha₀ w) = star (L_dom w))
    (hPi_right : ∀ g, L_dom (Pi_dom g) = μ • dom0Incl ha₀ (Pi_dom g))
    (hPi_in : ∀ w (z : ℂ), L_dom w = z • dom0Incl ha₀ w → dist z c < r →
      Pi_dom (dom0Incl ha₀ w) = w)
    (hex : ∃ w : dom0Submodule ha₀, w ≠ 0 ∧ Pi_dom (dom0Incl ha₀ w) = w) :
    ((μ.re : ℝ) : ℂ) = μ := by
  obtain ⟨w, hw_ne, hw_fix⟩ := hex
  have hLw : L_dom w = μ • dom0Incl ha₀ w := by rw [← hw_fix]; exact hPi_right _
  let ws : dom0Submodule ha₀ := dom0StarL ha₀ w
  have hws_incl : dom0Incl ha₀ ws = star (dom0Incl ha₀ w) := dom0Incl_dom0StarL ha₀ w
  have hws_ne : dom0Incl ha₀ ws ≠ 0 := by
    intro h0
    have h1 : dom0Incl ha₀ w = 0 := by
      have := congrArg star h0
      rw [hws_incl, star_star, show star (0 : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) = 0 from
        Prod.ext Lp_star_zero Lp_star_zero] at this
      exact this
    exact hw_ne (dom0Incl_injective ha₀ (by rw [h1, map_zero]))
  have hLws : L_dom ws = conj μ • dom0Incl ha₀ ws := by
    rw [hL_star w, hLw, Prod_Lp_star_smul, hws_incl]
  have hdist_conj : dist (conj μ) c < r := by
    have hc_conj : conj c = c := Complex.conj_eq_iff_im.mpr hc_re
    rw [Complex.dist_eq] at hμ_in ⊢
    rw [← hc_conj, ← map_sub, Complex.norm_conj]
    exact hμ_in
  have hws_fix : Pi_dom (dom0Incl ha₀ ws) = ws := hPi_in ws (conj μ) hLws hdist_conj
  have hLws2 : L_dom ws = μ • dom0Incl ha₀ ws := by rw [← hws_fix]; exact hPi_right _
  have hsub0 : (μ - conj μ) • dom0Incl ha₀ ws = 0 := by
    rw [sub_smul, ← hLws2, ← hLws, sub_self]
  have hμeq : μ = conj μ := sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hws_ne)
  exact (Complex.conj_eq_iff_re.mp hμeq.symm)

/-- Bound on `‖cauchyRes R 0 (1/32*a) lam (β • physOpDomDeriv ... φ)‖` via `physOpDom_Ldot_eq`,
`SQ_norm_of_prelow_at`, `centralspacev4_dilationnorm_family`, `ampparamv4_reaction_family`, and
`burnlowv4_theorem_family`. -/
lemma central_proj_right_bd_at {a ν β₁ β C_SQ C_dil C_R C_amb K_φ : ℝ} {k_SQ k_φ : ℕ}
    (ha800 : 800 ≤ a) (hν0 : 0 < ν) (hβ_lt : β₁ < β)
    (hCSQ0 : 0 ≤ C_SQ) (hCdil0 : 0 ≤ C_dil) (hCR0 : 0 ≤ C_R) (hCamb0 : 0 ≤ C_amb) (hKφ0 : 0 ≤ K_φ)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * ProfileC1.refMu K K' ν β)
    (Pr : CoupledProfile) (hPE : ∀ x, 0 < x → Pr.E x = ProfileC1.refE K K' ν β x)
    (hPμ : Pr.μ = ProfileC1.refMu K K' ν β) (hPμ1 : Pr.μ ≤ 1)
    {SQ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ : (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)).prod
      (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800))}
    {Bφ : Lp ℂ 2 (ouMeasure a)}
    (hBφ_ae : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hSQ_op : ‖SQ‖ ≤ C_SQ * (a + 1) ^ k_SQ)
    (hSQ_burn : ‖SQ (R10.burnSource ν Pr Bφ)‖ ≤ 2 * C_amb * ‖Bφ‖)
    (hdil_n : ‖dom0Dil (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φ)‖ ≤ C_dil * (a + 1) ^ 22)
    (hφ_n : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ K_φ * (a + 1) ^ k_φ)
    (hB_n : ‖Bφ‖ ≤ C_R * (a + 1) ^ 26) :
    ‖SQ (β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φ))‖ ≤
      ((21 / 10) * C_SQ * C_dil + 9 * C_SQ * K_φ + 2 * C_amb * C_R) *
        (a + 1) ^ max (max (k_SQ + 22) (k_SQ + k_φ)) 26 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hCr1 : ((R10.burnSource ν Pr Bφ).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (Pr.SE.op Bφ), Pr.SE.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
    change ((-Pr.SE.op Bφ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
    rw [hn, Pi.neg_apply, hop]; simp only [CoupledProfile.SE, hPE x hpos, neg_mul]
  have hCr2 : ((R10.burnSource ν Pr Bφ).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op Bφ), Pr.SE.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
    change ((((ν : ℂ)⁻¹) • Pr.SE.op Bφ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]; simp only [CoupledProfile.SE, hPE x hpos]
    push_cast; rw [mul_assoc]
  have hLdot := physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos hW_pt
    (dom0OfDom ha φ) hBφ_ae hCr1 hCr2
  rw [hLdot, map_add, map_add, map_smul, map_smul, map_neg]
  let k_m : ℕ := max (max (k_SQ + 22) (k_SQ + k_φ)) 26
  have hT1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) •
      (-SQ (dom0Dil ha (dom0OfDom ha φ)))‖ ≤ (21 / 10) * C_SQ * C_dil * (a + 1) ^ k_m := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    have h1 : ‖SQ (dom0Dil ha (dom0OfDom ha φ))‖ ≤ C_SQ * C_dil * (a + 1) ^ (k_SQ + 22) := by
      calc ‖SQ (dom0Dil ha (dom0OfDom ha φ))‖
          ≤ ‖SQ‖ * ‖dom0Dil ha (dom0OfDom ha φ)‖ := SQ.le_opNorm _
        _ ≤ (C_SQ * (a + 1) ^ k_SQ) * (C_dil * (a + 1) ^ 22) :=
            mul_le_mul hSQ_op hdil_n (norm_nonneg _) (by positivity)
        _ = C_SQ * C_dil * ((a + 1) ^ k_SQ * (a + 1) ^ 22) := by ring
        _ = C_SQ * C_dil * (a + 1) ^ (k_SQ + 22) := by rw [← pow_add]
    have hp : (a + 1) ^ (k_SQ + 22) ≤ (a + 1) ^ k_m :=
      pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_left _ _))
    calc |β * deriv (ProfileC1.refA K K' ν) β| * ‖SQ (dom0Dil ha (dom0OfDom ha φ))‖
        ≤ (21 / 10) * (C_SQ * C_dil * (a + 1) ^ (k_SQ + 22)) :=
          mul_le_mul ha_vel h1 (norm_nonneg _) (by norm_num)
      _ = ((21 / 10) * C_SQ * C_dil) * (a + 1) ^ (k_SQ + 22) := by ring
      _ ≤ (21 / 10) * C_SQ * C_dil * (a + 1) ^ k_m :=
          mul_le_mul_of_nonneg_left hp (by positivity)
  have hT2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
      SQ ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤
      9 * C_SQ * K_φ * (a + 1) ^ k_m := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, dom0Incl_dom0OfDom]
    have hμv : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 := by
      rw [← hPμ] at hμ_vel; linarith only [hμ_vel, hPμ1]
    have hφ1 : ‖((φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤
        ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact norm_fst_le (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    have h1 : ‖SQ ((φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤
        C_SQ * K_φ * (a + 1) ^ (k_SQ + k_φ) := by
      calc ‖SQ _‖ ≤ ‖SQ‖ * ‖((φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ :=
            SQ.le_opNorm _
        _ ≤ (C_SQ * (a + 1) ^ k_SQ) * (K_φ * (a + 1) ^ k_φ) :=
            mul_le_mul hSQ_op (hφ1.trans hφ_n) (norm_nonneg _) (by positivity)
        _ = C_SQ * K_φ * ((a + 1) ^ k_SQ * (a + 1) ^ k_φ) := by ring
        _ = C_SQ * K_φ * (a + 1) ^ (k_SQ + k_φ) := by rw [← pow_add]
    have hp : (a + 1) ^ (k_SQ + k_φ) ≤ (a + 1) ^ k_m :=
      pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_left _ _))
    calc |β * deriv (ProfileC1.refMu K K' ν) β| * ‖SQ _‖
        ≤ 9 * (C_SQ * K_φ * (a + 1) ^ (k_SQ + k_φ)) :=
          mul_le_mul hμv h1 (norm_nonneg _) (by norm_num)
      _ = (9 * C_SQ * K_φ) * (a + 1) ^ (k_SQ + k_φ) := by ring
      _ ≤ 9 * C_SQ * K_φ * (a + 1) ^ k_m :=
          mul_le_mul_of_nonneg_left hp (by positivity)
  have hT3 : ‖SQ (R10.burnSource ν Pr Bφ)‖ ≤ 2 * C_amb * C_R * (a + 1) ^ k_m := by
    have hp : (a + 1) ^ 26 ≤ (a + 1) ^ k_m := pow_le_pow_right₀ ha1 (le_max_right _ _)
    calc ‖SQ (R10.burnSource ν Pr Bφ)‖ ≤ 2 * C_amb * ‖Bφ‖ := hSQ_burn
      _ ≤ 2 * C_amb * (C_R * (a + 1) ^ 26) := mul_le_mul_of_nonneg_left hB_n (by positivity)
      _ = 2 * C_amb * C_R * (a + 1) ^ 26 := by ring
      _ ≤ 2 * C_amb * C_R * (a + 1) ^ k_m := mul_le_mul_of_nonneg_left hp (by positivity)
  have htri : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-SQ (dom0Dil ha (dom0OfDom ha φ))) +
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
        SQ ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a))) +
      SQ (R10.burnSource ν Pr Bφ)‖ ≤
      ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-SQ (dom0Dil ha (dom0OfDom ha φ)))‖ +
      ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
        SQ ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ +
      ‖SQ (R10.burnSource ν Pr Bφ)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ?_
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  exact hsum.trans_eq (by generalize (a + 1) ^ k_m = A; ring)

/-- Helper: if `ψ` is a left eigenfunctional of `L` with eigenvalue `μ ∈ ball c r` and `R` is a
resolvent on `nonEig L ⊇ sphere c r`, then `ψ (rieszP R c r g) = ψ g`. -/
lemma left_eig_rieszP_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E} {c μ : ℂ} {r : ℝ}
    (HR : IsResolventOn L (nonEig L) R) (hr : 0 < r) (hS : sphere c r ⊆ nonEig L)
    (hRc : ContinuousOn R (sphere c r)) (hμ : dist μ c < r)
    {ψ : E →L[ℂ] ℂ} (hψe : ∀ U : D, ψ (L U) = μ * ψ (U : E)) (g : E) :
    ψ (rieszP R c r g) = ψ g := by
  have hne : ∀ ζ ∈ sphere c r, ζ - μ ≠ 0 := by
    intro ζ hζ h0; rw [sub_eq_zero] at h0; subst h0
    rw [mem_sphere_iff_norm] at hζ; rw [Complex.dist_eq] at hμ; linarith only [hζ, hμ]
  have hpt : EqOn (fun ζ => ψ (R ζ g)) (fun ζ => (ζ - μ)⁻¹ • ψ g) (sphere c r) := by
    intro ζ hζ
    have hR := congrArg ψ (HR.right ζ (hS hζ) g)
    rw [map_sub, map_smul, smul_eq_mul, hψe ⟨R ζ g, HR.mem ζ (hS hζ) g⟩] at hR
    have h2 : (ζ - μ) * ψ (R ζ g) = ψ g := by linear_combination hR
    have h3 := congrArg ((ζ - μ)⁻¹ * ·) h2
    simp only [← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] at h3
    exact h3
  have hint_R : CircleIntegrable (fun ζ => R ζ g) c r :=
    (hRc.clm_apply continuousOn_const).circleIntegrable hr.le
  have hev : (∮ ζ in C(c, r), R ζ) g = ∮ ζ in C(c, r), R ζ g :=
    (clm_circleIntegral (ContinuousLinearMap.apply ℂ _ g) (hRc.circleIntegrable hr.le)).symm
  unfold rieszP cInt
  simp only [smul_apply, one_smul]
  rw [map_smul, hev, ← clm_circleIntegral ψ hint_R, circleIntegral.integral_congr hr.le hpt,
    circleIntegral.integral_smul_const, circleIntegral_sub_inv_in hμ, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]

/-- Helper: if `rieszP R c r` has rank 1, fixes `φ ≠ 0` with `ψ φ = 1` and `ψ (rieszP R c r g) = ψ g`,
then `rieszP R c r g = ψ g • φ` for every `g`. -/
lemma rieszP_eq_rank_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} {φ : E} {ψ : E →L[ℂ] ℂ}
    (hrank : Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1)
    (hfix : P φ = φ) (hψ1 : ψ φ = 1) (hψP : ∀ g, ψ (P g) = ψ g) (g : E) :
    P g = ψ g • φ := by
  have hφ_ne : φ ≠ 0 := by intro h0; rw [h0, map_zero] at hψ1; exact zero_ne_one hψ1
  have hmemφ : φ ∈ LinearMap.range (P : E →ₗ[ℂ] E) := ⟨φ, hfix⟩
  have hmemg : P g ∈ LinearMap.range (P : E →ₗ[ℂ] E) := ⟨g, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) :=
    Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span ℂ ({⟨φ, hmemφ⟩} : Set (LinearMap.range (P : E →ₗ[ℂ] E))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hrank, finrank_span_singleton (Subtype.coe_ne_coe.mp hφ_ne)]
  have hmem_s : (⟨P g, hmemg⟩ : LinearMap.range (P : E →ₗ[ℂ] E)) ∈
      Submodule.span ℂ ({⟨φ, hmemφ⟩} : Set (LinearMap.range (P : E →ₗ[ℂ] E))) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_singleton] at hmem_s
  obtain ⟨c, hc⟩ := hmem_s
  have hPg : P g = c • φ := (congrArg Subtype.val hc).symm
  have hc_eq : c = ψ g := by
    have h1 := congrArg ψ hPg
    rw [hψP g, map_smul, hψ1, smul_eq_mul, mul_one] at h1
    exact h1.symm
  rw [hPg, hc_eq]

/-- Helper: if `P = P₁ + P₂` with `finrank (range P₁) = 1`, `finrank (range P₂) = 1`, `P` fixes
biorthogonal `φ₁, φ₂` with `ψᵢ φⱼ = δᵢⱼ` and `ψᵢ (P g) = ψᵢ g`, then `P g = ψ₁ g • φ₁ + ψ₂ g • φ₂`. -/
lemma rieszP_eq_rank_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P P₁ P₂ : E →L[ℂ] E} {φ₁ φ₂ : E} {ψ₁ ψ₂ : E →L[ℂ] ℂ}
    (hsum : P = P₁ + P₂)
    (h1 : Module.finrank ℂ (LinearMap.range (P₁ : E →ₗ[ℂ] E)) = 1)
    (h2 : Module.finrank ℂ (LinearMap.range (P₂ : E →ₗ[ℂ] E)) = 1)
    (hfix1 : P φ₁ = φ₁) (hfix2 : P φ₂ = φ₂)
    (h11 : ψ₁ φ₁ = 1) (h12 : ψ₁ φ₂ = 0) (h21 : ψ₂ φ₁ = 0) (h22 : ψ₂ φ₂ = 1)
    (hψ1P : ∀ g, ψ₁ (P g) = ψ₁ g) (hψ2P : ∀ g, ψ₂ (P g) = ψ₂ g) (g : E) :
    P g = ψ₁ g • φ₁ + ψ₂ g • φ₂ := by
  let R : Submodule ℂ E := LinearMap.range (P : E →ₗ[ℂ] E)
  have hR_le : R ≤ LinearMap.range (P₁ : E →ₗ[ℂ] E) ⊔ LinearMap.range (P₂ : E →ₗ[ℂ] E) := by
    rintro _ ⟨x, rfl⟩
    change P x ∈ LinearMap.range (P₁ : E →ₗ[ℂ] E) ⊔ LinearMap.range (P₂ : E →ₗ[ℂ] E)
    rw [hsum, add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hfr_le : Module.finrank ℂ R ≤ 2 := by
    have hfd1 : FiniteDimensional ℂ (LinearMap.range (P₁ : E →ₗ[ℂ] E)) :=
      Module.finite_of_finrank_pos (by omega)
    have hfd2 : FiniteDimensional ℂ (LinearMap.range (P₂ : E →ₗ[ℂ] E)) :=
      Module.finite_of_finrank_pos (by omega)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (P₁ : E →ₗ[ℂ] E))
      (LinearMap.range (P₂ : E →ₗ[ℂ] E))
    have hle := Submodule.finrank_mono hR_le
    omega
  let v : Fin 2 → R := ![⟨φ₁, ⟨φ₁, hfix1⟩⟩, ⟨φ₂, ⟨φ₂, hfix2⟩⟩]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : c 0 • φ₁ + c 1 • φ₂ = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, v] using h0
    fin_cases i
    · have := congrArg ψ₁ hval
      rw [map_add, map_smul, map_smul, h11, h12, map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at this
      exact this
    · have := congrArg ψ₂ hval
      rw [map_add, map_smul, map_smul, h21, h22, map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add] at this
      exact this
  have hfdR : FiniteDimensional ℂ R := by
    have hfd1 : FiniteDimensional ℂ (LinearMap.range (P₁ : E →ₗ[ℂ] E)) :=
      Module.finite_of_finrank_pos (by omega)
    have hfd2 : FiniteDimensional ℂ (LinearMap.range (P₂ : E →ₗ[ℂ] E)) :=
      Module.finite_of_finrank_pos (by omega)
    exact Submodule.finiteDimensional_of_le hR_le
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hcard := finrank_span_eq_card hli
    have hle2 : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ Module.finrank ℂ R :=
      Submodule.finrank_le _
    simp only [Fintype.card_fin] at hcard
    omega
  have hmem : (⟨P g, ⟨g, rfl⟩⟩ : R) ∈ Submodule.span ℂ (Set.range v) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hPg : P g = c 0 • φ₁ + c 1 • φ₂ := by
    have h0 := congrArg Subtype.val hc
    simpa [Fin.sum_univ_two, v] using h0.symm
  have hc0 : c 0 = ψ₁ g := by
    have := congrArg ψ₁ hPg
    rw [hψ1P g, map_add, map_smul, map_smul, h11, h12, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at this
    exact this.symm
  have hc1 : c 1 = ψ₂ g := by
    have := congrArg ψ₂ hPg
    rw [hψ2P g, map_add, map_smul, map_smul, h21, h22, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add] at this
    exact this.symm
  rw [hPg, hc0, hc1]

/-- Helper: two real unit-norm eigenpairs `(φ₁, ψ₁)` and `(φ₂, ψ₂)` of a rank-1 Riesz projection
differ only by a sign `t ∈ {±1}`, so their real Riesz densities satisfy `(wu₁, wv₁) = t • (wu₂, wv₂)`
and `‖ψ₁ g‖ = ‖ψ₂ g‖`, and their burning integrands agree pointwise everywhere! -/
lemma real_dual_row_eq_sign {a : ℝ} (_ha : 0 < a)
    {P : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ₁ φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    {ψ₁ ψ₂ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (h1 : ‖φ₁‖ = 1) (h2 : ‖φ₂‖ = 1) (hs1 : star φ₁ = φ₁) (hs2 : star φ₂ = φ₂)
    (hP1 : ∀ g, P g = ψ₁ g • φ₁) (hP2 : ∀ g, P g = ψ₂ g • φ₂)
    (hψ11 : ψ₁ φ₁ = 1) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ φ₂ = (s : ℂ) • φ₁ ∧ (∀ g, ψ₁ g = (s : ℂ) * ψ₂ g) := by
  have hφ1_ne : φ₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hfix2 : P φ₂ = φ₂ := by
    have h := hP2 φ₂
    have hψ22 : ψ₂ φ₂ = 1 := by
      have h3 := hP2 φ₁
      rw [hP1 φ₁, hψ11, one_smul] at h3
      have h4 := congrArg P h3
      rw [hP2 (ψ₂ φ₁ • φ₂), map_smul, hP2 φ₁, h3] at h4
      -- Use `P (P g) = P g` directly from `hP1` and `hψ11`:
      have hPP : ∀ x, P (P x) = P x := fun x => by
        rw [hP1 x, map_smul, hP1 φ₁, hψ11, one_smul]
      have h5 := hPP φ₁
      rw [hP2 φ₁, map_smul, hP2 φ₂, smul_smul] at h5
      have h6 : (ψ₂ φ₁ * ψ₂ φ₂ - ψ₂ φ₁) • φ₂ = 0 := by rw [sub_smul, h5, sub_self]
      have hφ2_ne : φ₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; exact zero_ne_one h2
      have h7 : ψ₂ φ₁ * ψ₂ φ₂ = ψ₂ φ₁ := sub_eq_zero.mp ((smul_eq_zero.mp h6).resolve_right hφ2_ne)
      have hne : ψ₂ φ₁ ≠ 0 := by intro h0; rw [h0, zero_smul] at h3; exact hφ1_ne h3
      exact mul_left_cancel₀ hne (by rw [h7, mul_one])
    rw [hψ22, one_smul] at h; exact h
  let t : ℂ := ψ₁ φ₂
  have hφ2_eq : φ₂ = t • φ₁ := by rw [← hfix2, hP1 φ₂]
  have ht_norm : ‖t‖ = 1 := by
    have := congrArg norm hφ2_eq
    rw [h2, norm_smul, h1, mul_one] at this; exact this.symm
  have ht_re : ((t.re : ℝ) : ℂ) = t := by
    have hst := congrArg star hφ2_eq
    rw [hs2, Prod_Lp_star_smul, hs1] at hst
    have hsub : (t - conj t) • φ₁ = 0 := by rw [sub_smul, ← hφ2_eq, ← hst, sub_self]
    exact Complex.conj_eq_iff_re.mp (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ1_ne)).symm
  refine ⟨t.re, ?_, by rwa [ht_re], fun g => ?_⟩
  · have := ht_norm; rw [← ht_re, Complex.norm_real, Real.norm_eq_abs] at this
    rw [← sq_abs, this, one_pow]
  · have hg := (hP1 g).symm.trans (hP2 g)
    rw [hφ2_eq, smul_smul, mul_comm (ψ₂ g) t] at hg
    have hsub : (ψ₁ g - t * ψ₂ g) • φ₁ = 0 := by rw [sub_smul, hg, sub_self]
    rw [ht_re]; exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ1_ne)

/-- Sharp weak-row burning family (exposing `lamS < 0` and `|lamS| ≤ 1`, enabling direct
eigenvalue alignment against `pocketv4_two_family` on the `ρ = 1/32` disc). -/
private lemma weak_row_sharp_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  let KS : ℝ := 720 / (1 - ν)
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (1 + KS) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17, 1106,
      max (max (max βW βH) (max βG βE)) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3; exact e3.trans H.hPa.1
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith only [h1, this]
    exact weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hPd0 H.hm1.2 hlamS
  have hlamS_le1 : |lamS| ≤ 1 := by
    refine hlS.trans ((div_le_one hPd0).mpr ?_)
    have hpow0 : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by positivity
    nlinarith only [hPS, hpow0]
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [ha]) (by norm_num)) hKw0)
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp, hNp0 := norm_nonneg _, hNp := hψ19, hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0; exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu
    (hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)) hIv
    (hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)) hKsv haν hKS0 hPS hlS
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, D, hψ, hlamS0, hlamS_le1, ?_, ?_⟩
  · rw [D.hPE]; exact hint
  · rw [D.hPE]
    have hPP := Pstar_sq_le ha1 H.hm1.1
    have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (exp_pos _)) (Pstar_bounds ha1).1
    have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
      have := clM10_nonneg; have := clM4_nonneg; positivity
    have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
      have := hCq.le; positivity
    have hR : finR (mZero K K' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
        (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
          ((mZero K K' β ν).2.2.2.1 + 1) ^ 1105 := by
      rw [finR_zero_eq]; exact pow17_aux _ _
    refine hb.trans ?_
    rw [hR, pow1106_aux]
    exact weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
      (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
      (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP

set_option maxHeartbeats 3600000 in
/-- **Aligned left derivative actions (`centralgraphv4:left`) and off-diagonal numerators
for the constructed family**: produces a single aligned base profile `Pr` and biorthogonal
actual central eigenpairs `(lamS, φS, ψS)` and `(lamA, φA, ψA)` satisfying:
* left derivative action bounds `‖ψ_i (β • physOpDomDeriv ... w)‖ ≤ C_left (a+1)^k_left ‖dom0Incl w‖`
  for BOTH `i ∈ {s, amp}` and EVERY `w : dom0Submodule ha`,
* sharp off-diagonal numerators `‖ψA (β • physOpDomDeriv ... φS)‖ ≤ C_num (a+1)^k_num Pr.μ` and
  `‖ψS (β • physOpDomDeriv ... φA)‖ ≤ C_wn (a+1)^k_wn / Pstar a`,
* eigenvalue gap `a^4 / (4 (1 - ν) Pstar a) ≤ |lamS - lamA|`, and norm bounds on `ψS, ψA, φA`. -/
theorem central_left_and_offdiag_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_left C_num C_wn Kw KN : ℝ) (k_left k_num k_wn : ℕ),
      0 ≤ C_left ∧ 0 ≤ C_num ∧ 0 ≤ C_wn ∧ 0 ≤ Kw ∧ 0 ≤ KN ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (Ps lamS lamA : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ a ∧ 0 < Ps ∧ 0 < Pr.μ ∧ Pr.μ ≤ 1 ∧
          Pr.μ * Pstar a ≤ 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9 ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧ 0 < lamA ∧ |lamA| ≤ 1 ∧ lamS ≠ lamA ∧
          a ^ 4 / (4 * (1 - ν) * Pstar a) ≤ |lamS - lamA| ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) • (φS : H₀) ∧
          ‖(φS : H₀)‖ = 1 ∧ star (φS : H₀) = φS ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA = (lamA : ℂ) • (φA : H₀) ∧
          ouRep ha (φA : H₀).1 0 = 1 ∧ star (φA : H₀) = φA ∧
          ψS (φS : H₀) = 1 ∧ ψS (φA : H₀) = 0 ∧ ψA (φS : H₀) = 0 ∧ ψA (φA : H₀) = 1 ∧
          (∀ U : (ouDomain ha).prod (ouDomain ha),
            ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS : ℂ) * ψS (U : H₀)) ∧
          (∀ U : (ouDomain ha).prod (ouDomain ha),
            ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamA : ℂ) * ψA (U : H₀)) ∧
          ‖ψS‖ ≤ Kw * (a + 1) ^ 18 ∧ ‖ψA‖ ≤ KN * (a + 1) ^ 19 ∧ ‖(φA : H₀)‖ ≤ KN * (a + 1) ^ 2 ∧
          (∀ w : dom0Submodule ha,
            ‖ψS (β • physOpDomDeriv K K' ν ha β w)‖ ≤ C_left * (a + 1) ^ k_left * ‖dom0Incl ha w‖) ∧
          (∀ w : dom0Submodule ha,
            ‖ψA (β • physOpDomDeriv K K' ν ha β w)‖ ≤ C_left * (a + 1) ^ k_left * ‖dom0Incl ha w‖) ∧
          ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤ C_num * (a + 1) ^ k_num * Pr.μ ∧
          ‖ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤ C_wn * (a + 1) ^ k_wn / Pstar a := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨C_wn, k_wn, hCwn0, β_wn, hwn⟩ := ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨K_h, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4)
    (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one (Hexp := 3) (by norm_num)
    (q := 2) (by norm_num)
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A_g, _, hgeom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := N₀)
    (by linarith only [four_le_pocketN0, hN₀]) (by norm_num : (0 : ℝ) < 1 / 32)
  obtain ⟨Kw, hKw0, KbS, kbS, β_wr, hwr⟩ := weak_row_sharp_family hF hν1 hν2 hN₀
  obtain ⟨KA, KN, Kp, _, _, hKN0, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨KbA, kbA, β_ab, hab⟩ := amp_burning_family hF (N₀ := N₀) hν1 hν2 KA KN
  obtain ⟨Cq_m, hCqm0, β_dm, hdm⟩ := directHyp_family_max hF
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_E, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  obtain ⟨A_var, hA_var⟩ := CentralSp.variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  obtain ⟨A_thr, hA_thr⟩ := Filter.eventually_atTop.1
    ((eventually_poly_le_exp (max (10 ^ 6 * (1 + Cq_m)) (14400 * 10 ^ 5)) (1 / 3) 12 (by norm_num)).and
      (eventually_poly_le_exp (10 ^ 6) (1 / 3) 4 (by norm_num)))
  obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max (max A_thr A_g) (max A_var 800)))
  let KgS : ℝ := 10 ^ 6 * Kw + 4 * (12000 * (1 + Cq_m) * (1 + |KbS|))
  let kgS : ℕ := kbS + 24
  let KgA : ℝ := 10 ^ 6 * KN + 4 * (10 ^ 7 * (1 + Cq_m) * (1 + |KbA|))
  let kgA : ℕ := kbA + 25
  have hKgS0 : 0 ≤ KgS := by positivity
  have hKgA0 : 0 ≤ KgA := by positivity
  let C_dr : ℝ := Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
    Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)
  have hCdr0 : 0 ≤ C_dr := by positivity
  let C_num : ℝ := (21 / 10) * C_dr + 9 * KN * max KN 1 + Real.sqrt (max KbA 0) * C_R
  let k_num : ℕ := max 291 ((kbA + 1) / 2 + 26)
  let C_lS : ℝ := (21 / 10) * KgS + 11 * Kw + 3 * 10 ^ 9 * (1 + Cq_m) * Real.sqrt (max KbS 0) * 120
  let k_lS : ℕ := max (max kgS 18) ((kbS + 1) / 2 + 2 + 8)
  let C_lA : ℝ := (21 / 10) * KgA + 11 * KN + 3 * 10 ^ 9 * (1 + Cq_m) * Real.sqrt (max KbA 0) * (14400 * 10 ^ 5)
  let k_lA : ℕ := max (max kgA 19) ((kbA + 1) / 2 + 8 + 8)
  let C_left : ℝ := max C_lS C_lA
  let k_left : ℕ := max k_lS k_lA
  refine ⟨C_left, C_num, C_wn, Kw, KN, k_left, k_num, k_wn, by positivity, by positivity, hCwn0, hKw0, hKN0,
    max (max (max (β_asm + 1) β_wn) (max β_var β_re))
      (max (max β_pk β_wr) (max (max β_amp β_ab) (max (max β_dm β_core) (max β_E β_a)))),
    fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨⟨hβ_asm, hβ_wn⟩, hβ_var, hβ_re⟩, ⟨hβ_pk, hβ_wr⟩, ⟨hβ_amp, hβ_ab⟩, ⟨hβ_dm, hβ_core⟩, hβ_E, hβ_a'⟩ := hβ₀
  have hβ_asm_lt : β_asm < β₀ := by linarith only [hβ_asm]
  obtain ⟨ha_wn, Pr_wn, _, lamS_wn, lamA_wn, φS_wn, φA_wn, ψS_wn, _,
    hPE_wn, hPμ_wn, hPF_wn, _, _, hφS_wn_eig, hφS_wn_n, hφS_wn_star,
    hφA_wn_eig, hφA_wn_0, _, hψS_wn_1, _, hψS_wn_eig, _, hactS_wn, hactA_wn, _, hwn_A, _, _, _⟩ :=
    hwn β₀ hβ_wn
  obtain ⟨ha_v, Pr_v, _, Ps_v, lamS_v, _, φS_v, _, _, hPE_v, hPμ_v, hPF_v, _, _, _, _, hDir_v, _,
    hlamS_v_neg, hlamS_v_le1, _, hφS_v_eig, hφS_v_n, _, _, _, _, _, _, _, _, hxh1, hxh2,
    hS_tv2, _, _, _, hS_tvv, _, hS_nat, _, hS_hotu', _⟩ := hvar β₀ hβ_var
  obtain ⟨ha_re, Pr_re, _, _, lamS_re, _, φS_re, _, _, hmemS_re, _,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, _, hφS_re_eig, hφS_re_n, _,
    _, _, _, _, _, hBS_re_n, _⟩ := hreac β₀ hβ_re
  obtain ⟨ha_pk, Pr_pk, R_pk, Ps_pk, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk,
    hPs_pk0, hPs_pk_err, HR_pk, hlamS_pk_ex, hlamS_pk_neg, hlamS_asymp, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ :=
    hpk β₀ hβ_pk
  obtain ⟨ha_wr, Pr_wr, lamS_wr, φS_wr, ψS_wr, wu_wr, wv_wr, D_wr, hψS_wr_n, hlamS_wr_neg, hlamS_wr_le1,
    hburnS_int, hburnS_le⟩ := hwr β₀ hβ_wr
  obtain ⟨ha_am, Pr_am, lamA_am, φA_am, ψA_am, wu_am, wv_am, _, _, Pd_am, D_am, honly_am,
    hφA_am_n, hψA_am_n, hlamA_am_bd, Hpd_am, _, _, _, _, _, _, _, _, hc_hi, hJu_cold, hwv_cold,
    hJu_hot, hwv_hot, _, _, hlamA_am_pos, hc_pos, _⟩ := hamp β₀ hβ_amp
  obtain ⟨ξm_d, hξm_d0, hξm_d_max, hDir_m⟩ := hdm β₀ hβ_dm ν hν1 hν2
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, hPmax_asm, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨ξm_a, hξm_a0, hξm_a_max, _, _, _, _, hWR_deriv, _, _, hF_hot_asm, hEF_far_asm⟩ := hPmax_asm
  obtain ⟨-, -, -, -, -, -, hμpos_core, -, -⟩ := hcore β₀ hβ_core ν hνI
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  have ha₀ : 0 < a₀ := ha_pk
  have ha_ge : max (max A_thr A_g) (max A_var 800) ≤ a₀ := hβ_a β₀ hβ_a'
  have ha_Athr : A_thr ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_ge
  have ha_Ag : A_g ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_ge
  have ha_Avar : A_var ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_ge
  have ha800 : 800 ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha_ge
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  let Pr₀ : CoupledProfile := Pr_pk
  have hPE₀ : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) := hPE_pk
  have hPμ₀ : Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 := hPμ_pk
  have hPF₀ : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0) := hPF_pk
  have hPr₀Ec : Continuous Pr₀.E := by rw [hPE₀, ← D_wr.hPE]; exact D_wr.hEc
  have hPr₀Fc : Continuous Pr₀.F := by
    have : Pr₀.F = Pr_wr.F := funext fun x => (hPF₀ x).trans (D_wr.hPF x).symm
    rw [this]; exact D_wr.hFc
  have hPμ₀_pos : 0 < Pr₀.μ := by rw [hPμ₀]; exact hμpos_core
  -- Scale facts for `Ps₀ := asmP ... ξm_d`
  let Ps₀ : ℝ := asmP K K' β₀ ν (mZero K K' β₀ ν) ξm_d
  have hP_eq_Ps₀ : Real.sqrt (2 * exp (ProfileC1.refW K K' ν β₀ ξm_a) / ν) = Ps₀ := by
    have hweq : ProfileC1.refW K K' ν β₀ ξm_a = asmW K K' β₀ ν (mZero K K' β₀ ν) ξm_d :=
      le_antisymm (hξm_d_max ξm_a hξm_a0) (hξm_a_max ξm_d hξm_d0)
    rw [hweq]; rfl
  have hPs₀_big : 100 ≤ Ps₀ := by linarith only [P_large hDir_m.ha hDir_m.hPa.1]
  have hPs₀_pos : 0 < Ps₀ := by linarith only [hPs₀_big]
  have hPs₀_ge1 : 1 ≤ Ps₀ := by linarith only [hPs₀_big]
  have hPst_pos : 0 < Pstar a₀ := lt_of_lt_of_le (by positivity) (Pstar_bounds (by linarith only [ha800])).1
  have hPs₀_exp_a : max (10 ^ 6 * (1 + Cq_m)) (14400 * 10 ^ 5) * (a₀ + 1) ^ 12 ≤ Ps₀ := by
    have h1 := (hA_thr a₀ ha_Athr).1; rw [show (1 / 3 : ℝ) * a₀ = a₀ / 3 by ring] at h1
    exact h1.trans hDir_m.hPa.1
  have hCq_Ps₀ : Cq_m ≤ Ps₀ := by
    have ha12 : (1 : ℝ) ≤ (a₀ + 1) ^ 12 := one_le_pow₀ ha1
    have hm : 10 ^ 6 * (1 + Cq_m) ≤ max (10 ^ 6 * (1 + Cq_m)) (14400 * 10 ^ 5) := le_max_left _ _
    exact (by nlinarith only [hm, ha12, hCqm0] : Cq_m ≤ max (10 ^ 6 * (1 + Cq_m)) (14400 * 10 ^ 5) * (a₀ + 1) ^ 12).trans hPs₀_exp_a
  have hPs₀_exp_50 : 102000 * Ps₀ * exp (-(Ps₀ / 50)) ≤ 1 := by
    have hPs_106 : 10 ^ 6 ≤ Ps₀ := by
      have ha4 : (1 : ℝ) ≤ (a₀ + 1) ^ 4 := one_le_pow₀ ha1
      have h1 := (hA_thr a₀ ha_Athr).2; rw [show (1 / 3 : ℝ) * a₀ = a₀ / 3 by ring] at h1
      have h2 := h1.trans hDir_m.hPa.1; nlinarith only [ha4, h2]
    have hexp_ge : 1 + (Ps₀ / 50) + (Ps₀ / 50) ^ 2 / 2 + (Ps₀ / 50) ^ 3 / 6 ≤ exp (Ps₀ / 50) := by
      have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ Ps₀ / 50 by positivity) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h2; linarith only [h2]
    have hP2 : 10 ^ 6 * Ps₀ ≤ Ps₀ ^ 2 := by nlinarith only [hPs_106]
    have hP3 : 10 ^ 12 * Ps₀ ≤ Ps₀ ^ 3 := by nlinarith only [hPs_106, hP2]
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    nlinarith only [hPs_106, hP2, hP3, hexp_ge]
  have hμ_Ps₀ : Pr₀.μ ≤ 14400 * 10 ^ 5 * a₀ ^ 8 / Ps₀ := by
    have h1 := hDir_m.hμ.2
    have h2 : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
    rw [h2]
    have h3 : (Ps₀ : ℝ) ^ (-(1 / ν)) ≤ Ps₀ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hPs₀_ge1 (by rw [neg_le_neg_iff, one_le_div hν0]; exact hν2.le)
    rw [Real.rpow_neg_one] at h3
    have h4 : 10 ^ 5 * a₀ ^ 6 * Ps₀ ^ (-(1 / ν)) ≤ 10 ^ 5 * a₀ ^ 6 / Ps₀ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 10 ^ 5 * a₀ ^ 6 ≤ 14400 * 10 ^ 5 * a₀ ^ 8 := by
      have ha2 : (1 : ℝ) ≤ a₀ ^ 2 := one_le_pow₀ (by linarith only [ha800])
      have ha6 : (0 : ℝ) ≤ a₀ ^ 6 := by positivity
      calc 10 ^ 5 * a₀ ^ 6 ≤ 14400 * 10 ^ 5 * (a₀ ^ 6 * a₀ ^ 2) := by nlinarith only [ha2, ha6]
        _ = 14400 * 10 ^ 5 * a₀ ^ 8 := by ring
    exact h1.trans (h4.trans (div_le_div_of_nonneg_right h5 hPs₀_pos.le))
  have hPr₀μ1 : Pr₀.μ ≤ 1 := by
    refine hμ_Ps₀.trans ((div_le_one hPs₀_pos).mpr ?_)
    have ha8 : a₀ ^ 8 ≤ (a₀ + 1) ^ 12 :=
      (pow_le_pow_left₀ ha₀.le (by linarith only) 8).trans (pow_le_pow_right₀ ha1 (by norm_num))
    exact (mul_le_mul (le_max_right _ _) ha8 (by positivity) (by positivity)).trans hPs₀_exp_a
  have hPstar_Ps₀_hi : Pstar a₀ ≤ 480 * (a₀ + 1) * Ps₀ := by
    have h1 := (Pstar_bounds (by linarith only [ha800])).2
    have hsa : Real.sqrt a₀ ≤ a₀ + 1 := by
      have : Real.sqrt a₀ ^ 2 ≤ (a₀ + 1) ^ 2 := by rw [Real.sq_sqrt ha₀.le]; nlinarith only [ha800]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
    have hexp : exp (a₀ / 2) ≤ 120 * Ps₀ := by
      have h := mul_le_mul_of_nonneg_right hDir_m.hm1.1 (exp_pos (a₀ / 2)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; linarith only [h]
    have h2 : Pstar a₀ ≤ 4 * (a₀ + 1) * exp (a₀ / 2) := by
      have := mul_le_mul_of_nonneg_right hsa (exp_pos (a₀ / 2)).le; linarith only [h1, this]
    have h3 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 4 * (a₀ + 1) by positivity)
    linarith only [h2, h3]
  have hPs₀_Pstar_lo : Ps₀ / Pstar a₀ ≤ 120 * (a₀ + 1) ^ 2 := by
    have hPst_lo : exp (a₀ / 2) ≤ Pstar a₀ := by
      have h2 := (Pstar_bounds (by linarith only [ha800])).1
      have hsa : 1 ≤ Real.sqrt a₀ := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith only [ha800])
      nlinarith only [h2, hsa, exp_pos (a₀ / 2)]
    have hPs_hi : Ps₀ ≤ 120 * a₀ ^ 2 * exp (a₀ / 2) := by
      have h3 := mul_le_mul_of_nonneg_right hDir_m.hm1.2 (exp_pos (a₀ / 2)).le
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h3
    rw [div_le_iff₀ hPst_pos]
    exact hPs_hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀.le (by linarith only) 2) (by norm_num))
      hPst_lo (exp_pos _).le (by positivity))
  have hμ_Pstar_bd : Pr₀.μ * Pstar a₀ ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by
    have ha8 : a₀ ^ 8 ≤ (a₀ + 1) ^ 8 := pow_le_pow_left₀ ha₀.le (by linarith only) 8
    calc Pr₀.μ * Pstar a₀ ≤ (14400 * 10 ^ 5 * a₀ ^ 8 / Ps₀) * (480 * (a₀ + 1) * Ps₀) :=
          mul_le_mul hμ_Ps₀ hPstar_Ps₀_hi hPst_pos.le (by positivity)
      _ = 14400 * 10 ^ 5 * 480 * (a₀ ^ 8 * (a₀ + 1)) := by field_simp [hPs₀_pos.ne']
      _ ≤ 14400 * 10 ^ 5 * 480 * ((a₀ + 1) ^ 8 * (a₀ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha8 (by positivity)) (by positivity)
      _ = 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by rw [← pow_succ]
  -- Operator alignment to `L₀ := coupledLin ha₀ Pr₀`
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        coupledOp ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) U = L₀ U := fun Q hQE hQμ hQF U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
      (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) U
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  let r_0 : ℝ := (1 / 32 : ℝ) * a₀
  have hr_s : 0 < r_s := by
    have hcs_pos : 0 < ‖pocketZ0 a₀ ν‖ := by
      rw [norm_pocketZ0 ha₀ hν2]
      have := kumG_pos (show 0 < a₀ / 2 by positivity); positivity
    exact mul_pos (by norm_num) hcs_pos
  have hr_a : 0 < r_a := div_pos (by positivity) (kumG_pos (by positivity))
  have hgeom_a := hgeom a₀ ha_Ag
  have hR_riesz_eq : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → sphere c r ⊆ nonEig L₀ → rieszP R₀ c r = rieszP R_pk c r :=
    fun c r hr hS => by
      unfold rieszP cInt; congr 1
      refine circleIntegral.integral_congr hr fun ζ hζ => ?_
      simp only [one_smul]
      exact HR₀.eq_of_isResolventOn HR_pk (hS hζ)
  -- Align eigenvalues `lamS_pk < 0`, `lamA_pk > 0`, `|lamS_pk| ≤ 1`, `|lamA_pk| ≤ 1`
  have hlamA_am_eq : lamA_am = lamA_pk := by
    obtain ⟨w0, hw0_ne, hw0_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honly_am w0 (lamA_pk : ℂ) hw0_ne
      ((hL_eq_of Pr_am D_am.hPE D_am.hPμ D_am.hPF w0).trans hw0_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))).symm
  have hlamA_pk_pos : 0 < lamA_pk := by rw [← hlamA_am_eq]; exact hlamA_am_pos
  have hlamS_ne_lamA : lamS_pk ≠ lamA_pk := by linarith only [hlamS_pk_neg, hlamA_pk_pos]
  have hlamS_of_neg : ∀ (lam : ℝ) (φ : (ouDomain ha₀).prod (ouDomain ha₀)),
      (φ : H₀) ≠ 0 → L₀ φ = (lam : ℂ) • (φ : H₀) → lam < 0 → |lam| < r_0 → lam = lamS_pk := by
    intro lam φ hne heig hneg hlt
    rcases honly2_pk φ (lam : ℂ) hne heig (by rwa [Complex.norm_real, Real.norm_eq_abs]) with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hneg, hlamA_pk_pos]
  have hlamS_re_eq : lamS_re = lamS_pk := hlamS_of_neg lamS_re φS_re
    (by intro h0; rw [h0, norm_zero] at hφS_re_n; exact zero_ne_one hφS_re_n)
    (by rw [← hL_eq_of Pr_re hPE_re hPμ_re hPF_re]; exact hφS_re_eig) hlamS_re_neg
    (by simp only [r_0]; linarith only [hlamS_re_le1, ha800])
  have hlamS_v_eq : lamS_v = lamS_pk := hlamS_of_neg lamS_v φS_v
    (by intro h0; rw [h0, norm_zero] at hφS_v_n; exact zero_ne_one hφS_v_n)
    (by rw [← hL_eq_of Pr_v hPE_v hPμ_v hPF_v]; exact hφS_v_eig) hlamS_v_neg
    (by simp only [r_0]; linarith only [hlamS_v_le1, ha800])
  have hlamS_wr_eq : lamS_wr = lamS_pk := hlamS_of_neg lamS_wr φS_wr
    (by intro h0; have hφn := D_wr.hφn; rw [h0, norm_zero] at hφn; exact zero_ne_one hφn)
    (by rw [← hL_eq_of Pr_wr D_wr.hPE D_wr.hPμ D_wr.hPF]; exact D_wr.hφe) hlamS_wr_neg
    (by simp only [r_0]; linarith only [hlamS_wr_le1, ha800])
  have hlamS_pk_le1 : |lamS_pk| ≤ 1 := by rw [← hlamS_re_eq]; exact hlamS_re_le1
  have hlamA_pk_le1 : |lamA_pk| ≤ 1 := by
    have hcs_bd : (3 / 4 : ℝ) * ‖c_s‖ ≤ |lamS_pk| := by
      have htri : ‖c_s‖ ≤ ‖(lamS_pk : ℂ)‖ + ‖(lamS_pk : ℂ) - c_s‖ := by
        have := norm_add_le (lamS_pk : ℂ) (c_s - (lamS_pk : ℂ))
        rw [add_sub_cancel, norm_sub_rev] at this; exact this
      rw [Complex.norm_real, Real.norm_eq_abs] at htri; rw [Complex.dist_eq] at hdistS_pk
      linarith only [htri, hdistS_pk]
    have hgeom22 : r_a < (3 / 4 : ℝ) * ‖c_s‖ := hgeom_a.2.2
    exact habsA_pk.le.trans (hgeom22.le.trans (hcs_bd.trans hlamS_pk_le1))
  -- Direct 5-line gap bound `a₀^4 / (4 * (1 - ν) * Pstar a₀) ≤ |lamS_pk - lamA_pk|`
  have hgap_direct : a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀) ≤ |lamS_pk - lamA_pk| := by
    have hPs_pk_le : Ps_pk ≤ 2 * Pstar a₀ := by
      have h1 : |Ps_pk / Pstar a₀ - 1| ≤ 1 / 2 := hPs_pk_err.trans (hβE β₀ hβ_E)
      have h2 := (abs_le.mp h1).2
      rw [show Ps_pk / Pstar a₀ - 1 = (Ps_pk - Pstar a₀) / Pstar a₀ by field_simp [hPst_pos.ne'],
        div_le_iff₀ hPst_pos] at h2
      linarith only [h2, hPst_pos]
    have hlo : lamS_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) ≤ -(1 / 2) := by
      have := (abs_le.mp hlamS_asymp).2; linarith only [this]
    have hneg_lo : a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) ≤ -lamS_pk := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 2 * a₀ ^ 4 by positivity)
      have h2 : lamS_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) * (2 * a₀ ^ 4) = lamS_pk * (2 * (1 - ν) * Ps_pk) := by
        field_simp [ha₀.ne']
      rw [h2] at h1; linarith only [h1]
    have hden_le : 2 * (1 - ν) * Ps_pk ≤ 4 * (1 - ν) * Pstar a₀ := by nlinarith only [hPs_pk_le, h1ν]
    have h1 : a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀) ≤ a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have h2 : -lamS_pk ≤ |lamS_pk - lamA_pk| := by
      rw [abs_of_neg (by linarith only [hlamS_pk_neg, hlamA_pk_pos])]; linarith only [hlamA_pk_pos]
    exact h1.trans (hneg_lo.trans h2)
  -- Align rank-1 Riesz projections at `β₀` for `c_s, r_s` and `0, r_a`
  have hRc_s : ContinuousOn R₀ (sphere c_s r_s) := hR₀d.continuousOn.mono hSs_pk
  have hRc_a : ContinuousOn R₀ (sphere 0 r_a) := hR₀d.continuousOn.mono hSa_pk
  have hks_0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [hR_riesz_eq c_s r_s hr_s.le hSs_pk]; exact hks_pk
  have hka_0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [hR_riesz_eq 0 r_a hr_a.le hSa_pk]; exact hka_pk
  obtain ⟨-, -, -, -, -, hin_s, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_s hSs_pk
  obtain ⟨-, -, -, -, -, hin_a, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_a hSa_pk
  have hdist_a : dist (lamA_pk : ℂ) 0 < r_a := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk
  -- Canonical eigenpairs: `(φS_wr, ψS_wr, wu_wr, wv_wr)` and `(φA_am, ψA_am, wu_am, wv_am)`
  have hφS_wr_eig0 : L₀ φS_wr = (lamS_pk : ℂ) • (φS_wr : H₀) := by
    rw [← hL_eq_of Pr_wr D_wr.hPE D_wr.hPμ D_wr.hPF, ← hlamS_wr_eq]; exact D_wr.hφe
  have hψS_wr_eig0 : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS_wr (L₀ U) = (lamS_pk : ℂ) * ψS_wr (U : H₀) :=
    fun U => by rw [← hL_eq_of Pr_wr D_wr.hPE D_wr.hPμ D_wr.hPF, ← hlamS_wr_eq]; exact D_wr.hψe U
  have hφA_am_eig0 : L₀ φA_am = (lamA_pk : ℂ) • (φA_am : H₀) := by
    rw [← hL_eq_of Pr_am D_am.hPE D_am.hPμ D_am.hPF, ← hlamA_am_eq]; exact D_am.hφe
  have hψA_am_eig0 : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA_am (L₀ U) = (lamA_pk : ℂ) * ψA_am (U : H₀) :=
    fun U => by rw [← hL_eq_of Pr_am D_am.hPE D_am.hPμ D_am.hPF, ← hlamA_am_eq]; exact D_am.hψe U
  have hPs_wr : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS_wr g • (φS_wr : H₀) :=
    rieszP_eq_rank_one hks_0 (hin_s φS_wr (lamS_pk : ℂ) hφS_wr_eig0 hdistS_pk) D_wr.hψ1
      (left_eig_rieszP_eq HR₀ hr_s hSs_pk hRc_s hdistS_pk hψS_wr_eig0)
  have hPa_am : ∀ g : H₀, rieszP R₀ 0 r_a g = ψA_am g • (φA_am : H₀) :=
    rieszP_eq_rank_one hka_0 (hin_a φA_am (lamA_pk : ℂ) hφA_am_eig0 hdist_a) D_am.hψ1
      (left_eig_rieszP_eq HR₀ hr_a hSa_pk hRc_a hdist_a hψA_am_eig0)
  -- Biorthogonality
  have hdiff_ne : ((lamS_pk : ℂ) - (lamA_pk : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlamS_ne_lamA)
  have hψS_φA_0 : ψS_wr (φA_am : H₀) = 0 := by
    have h1 := hψS_wr_eig0 φA_am; rw [hφA_am_eig0, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp (by linear_combination -h1 : ((lamS_pk : ℂ) - (lamA_pk : ℂ)) * ψS_wr (φA_am : H₀) = 0)).resolve_left hdiff_ne
  have hψA_φS_0 : ψA_am (φS_wr : H₀) = 0 := by
    have h1 := hψA_am_eig0 φS_wr; rw [hφS_wr_eig0, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : ((lamS_pk : ℂ) - (lamA_pk : ℂ)) * ψA_am (φS_wr : H₀) = 0)).resolve_left hdiff_ne
  -- Burning & adjoint graph bounds DIRECTLY on `(Pr_wr, wu_wr, wv_wr)` and `(Pr_am, wu_am, wv_am)`
  obtain ⟨hburnA_int, hburnA_le⟩ := hab β₀ hβ_ab ha_am Pr_am lamA_am φA_am ψA_am wu_am wv_am D_am hψA_am_n hlamA_am_bd
  have hDstarS_all := weak_adjoint_core ha₀ hν1 hν2 Pr_wr ψS_wr wu_wr wv_wr lamS_wr D_wr.hψe D_wr.hrep
    D_wr.hwu D_wr.hwv hDir_m hCqm0.le D_wr.hPE (fun x hx => by rw [D_wr.hPF x, max_eq_left hx.le])
    D_wr.hPμ D_wr.hlam hψS_wr_n hburnS_int hburnS_le
  have hDstarA_all := amp_adjoint_core ha₀ hν1 hν2 Pr_am ψA_am wu_am wv_am lamA_am D_am.hψe D_am.hrep
    D_am.hwu D_am.hwv hDir_m hCqm0.le D_am.hPE (fun x hx => by rw [D_am.hPF x, max_eq_left hx.le])
    D_am.hPμ D_am.hlam hψA_am_n hburnA_int hburnA_le
  have hDstarS_bd : ‖DstarOp ha₀ wu_wr‖ + ‖DstarOp ha₀ wv_wr‖ ≤ KgS * (a₀ + 1) ^ kgS := by
    linarith only [hDstarS_all, norm_nonneg (ax2Op ha₀ wu_wr), norm_nonneg (ax2Op ha₀ wv_wr)]
  have hDstarA_bd : ‖DstarOp ha₀ wu_am‖ + ‖DstarOp ha₀ wv_am‖ ≤ KgA * (a₀ + 1) ^ kgA := by
    linarith only [hDstarA_all, norm_nonneg (ax2Op ha₀ wu_am), norm_nonneg (ax2Op ha₀ wv_am)]
  have hburnS_int0 : IntegrableOn (fun x => gw a₀ x * Pr₀.E x *
      (-(ouRep ha₀ (wu_wr : Lp ℂ 2 (ouMeasure a₀)) x).re +
        ν⁻¹ * (ouRep ha₀ (wv_wr : Lp ℂ 2 (ouMeasure a₀)) x).re) ^ 2) (Ioi 0) := by
    rw [hPE₀, ← D_wr.hPE]; exact hburnS_int
  have hburnS_le0 : ∫ x in Ioi (0 : ℝ), gw a₀ x * Pr₀.E x *
      (-(ouRep ha₀ (wu_wr : Lp ℂ 2 (ouMeasure a₀)) x).re +
        ν⁻¹ * (ouRep ha₀ (wv_wr : Lp ℂ 2 (ouMeasure a₀)) x).re) ^ 2 ≤
      KbS * (a₀ + 1) ^ kbS * (Pstar a₀)⁻¹ ^ 2 := by
    rw [hPE₀, ← D_wr.hPE]; simpa only [div_eq_mul_inv, inv_pow] using hburnS_le
  have hburnA_int0 : IntegrableOn (fun x => gw a₀ x * Pr₀.E x *
      (-(ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) x).re +
        ν⁻¹ * (ouRep ha₀ (wv_am : Lp ℂ 2 (ouMeasure a₀)) x).re) ^ 2) (Ioi 0) := by
    rw [hPE₀, ← D_am.hPE]; exact hburnA_int
  have hburnA_le0 : ∫ x in Ioi (0 : ℝ), gw a₀ x * Pr₀.E x *
      (-(ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) x).re +
        ν⁻¹ * (ouRep ha₀ (wv_am : Lp ℂ 2 (ouMeasure a₀)) x).re) ^ 2 ≤
      KbA * (a₀ + 1) ^ kbA * Pr₀.μ ^ 2 := by
    rw [hPE₀, ← D_am.hPE, hPμ₀]; exact hburnA_le
  -- Apply `central_left_action_at` to BOTH `ψS_wr` and `ψA_am`!
  have hDir0 : DirectHyp a₀ ν Pr₀.μ Ps₀ innerC0 Cq_m Pr₀.E Pr₀.F (ProfileC1.refF K K' ν β₀)
      (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
    have hF_eq : Pr₀.F = fun x => profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0) :=
      funext hPF₀
    rw [hPE₀, hPμ₀, hF_eq]; exact hDir_m
  have hE_xc0 : ∀ s ∈ Icc 0 (stripX Ps₀ (-(100 * log Ps₀))), Pr₀.E s ≤ Cq_m * Ps₀ ^ 2 * (Ps₀ ^ 100)⁻¹ := fun s hs => by
    have h := hDir0.hH4 s hs
    rwa [exp_neg, show 100 * log Ps₀ = ((100 : ℕ) : ℝ) * log Ps₀ by norm_num,
      exp_nat_mul, exp_log hPs₀_pos] at h
  have hE_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.1
  have hR_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.2
  have hW_pt_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀ := fun ξ hξ =>
    (((hFW_pt ξ hξ).2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ_asm_lt)).differentiableAt one_ne_zero
  have ha_vel0 : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hW_deriv0 : ∀ ξ ≥ 0, |β₀ * deriv (fun t => ProfileC1.refW K K' ν t ξ) β₀| ≤
      1000 * (1 + max 0 (-(innerC0 + Ps₀ * (ξ - 1)))) := fun ξ hξ => by
    rw [← hP_eq_Ps₀]; exact (hWR_deriv ξ hξ).1
  have hR_deriv0 : ∀ ξ ≥ 0, |β₀ * deriv (fun t => ProfileC1.refR K K' ν t ξ) β₀| ≤
      51000 * (1 + |innerC0 + Ps₀ * (ξ - 1)|) * ProfileC1.refR K K' ν β₀ ξ := fun ξ hξ => by
    rw [← hP_eq_Ps₀]; exact (hWR_deriv ξ hξ).2
  have hF_hot0 : ∀ ξ, 20 ≤ innerC0 + Ps₀ * (ξ - 1) → ξ ≤ 2 →
      ProfileC1.refF K K' ν β₀ ξ ≤ 23 * exp (-((innerC0 + Ps₀ * (ξ - 1) - 20) / 50)) := fun ξ h1 h2 => by
    rw [← hP_eq_Ps₀] at h1 ⊢; exact hF_hot_asm ξ h1 h2
  have hEF_far0 : ∀ ξ ≥ 2, ProfileC1.refE K K' ν β₀ ξ * ProfileC1.refF K K' ν β₀ ξ ≤
      exp (-(Ps₀ / 50)) / (1 + ξ) := fun ξ hξ => by
    rw [← hP_eq_Ps₀]; exact hEF_far_asm ξ hξ
  have hPE_ref0 : ∀ x ≥ 0, Pr₀.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
    rw [hPE₀]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx]
  have hleftS : ∀ w : dom0Submodule ha₀,
      ‖ψS_wr (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖ ≤ C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖ := fun w => by
    have h1 := central_left_action_at (B_scale := (Pstar a₀)⁻¹) (B_prod := 120) (k_prod := 2)
      ha800 hν1 hν2 hβ_asm_lt hCqm0 hCq_Ps₀ hPs₀_exp_50 hKgS0 hKw0 (inv_nonneg.mpr hPst_pos.le) (by norm_num)
      (by rw [inv_mul_eq_div]; exact hPs₀_Pstar_lo)
      hE_cd hR_cd hE_val_all hR_val_all hW_pt_all ha_vel0 hvel.2.2.1 hW_deriv0 hR_deriv0 hF_hot0 hEF_far0
      Pr₀ hPr₀Ec hPE_ref0 hE_xc0 hPμ₀ hPμ₀_pos.le hPr₀μ1 hDir0
      D_wr.hwu D_wr.hwv D_wr.hrep hψS_wr_n hDstarS_bd (row_dil_pairing ha₀ ψS_wr wu_wr wv_wr D_wr.hrep)
      hburnS_int0 hburnS_le0 w
    have hC : C_lS ≤ C_left := le_max_left _ _
    have hk : (a₀ + 1) ^ k_lS ≤ (a₀ + 1) ^ k_left := pow_le_pow_right₀ ha1 (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hC hk (by positivity) (by positivity)) (norm_nonneg _))
  have hleftA : ∀ w : dom0Submodule ha₀,
      ‖ψA_am (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖ ≤ C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖ := fun w => by
    have hBprodA : Pr₀.μ * Ps₀ ≤ 14400 * 10 ^ 5 * (a₀ + 1) ^ 8 := by
      have h1 : Pr₀.μ * Ps₀ ≤ 14400 * 10 ^ 5 * a₀ ^ 8 := by
        have := mul_le_mul_of_nonneg_right hμ_Ps₀ hPs₀_pos.le
        rwa [div_mul_cancel₀ _ hPs₀_pos.ne'] at this
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀.le (by linarith only) 8) (by positivity))
    have h1 := central_left_action_at (B_scale := Pr₀.μ) (B_prod := 14400 * 10 ^ 5) (k_prod := 8)
      ha800 hν1 hν2 hβ_asm_lt hCqm0 hCq_Ps₀ hPs₀_exp_50 hKgA0 hKN0 hPμ₀_pos.le (by positivity) hBprodA
      hE_cd hR_cd hE_val_all hR_val_all hW_pt_all ha_vel0 hvel.2.2.1 hW_deriv0 hR_deriv0 hF_hot0 hEF_far0
      Pr₀ hPr₀Ec hPE_ref0 hE_xc0 hPμ₀ hPμ₀_pos.le hPr₀μ1 hDir0
      D_am.hwu D_am.hwv D_am.hrep hψA_am_n hDstarA_bd (row_dil_pairing ha₀ ψA_am wu_am wv_am D_am.hrep)
      hburnA_int0 hburnA_le0 w
    have hC : C_lA ≤ C_left := le_max_right _ _
    have hk : (a₀ + 1) ^ k_lA ≤ (a₀ + 1) ^ k_left := pow_le_pow_right₀ ha1 (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hC hk (by positivity) (by positivity)) (norm_nonneg _))
  -- Off-diagonal (1): `‖ψS_wr (β₀ • physOpDomDeriv ... φA_am)‖ ≤ C_wn (a₀ + 1)^k_wn / Pstar a₀`
  have hactS_eq_pk : actualLamS K K' ν β₀ = lamS_pk :=
    actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk
  have hactA_eq_pk : actualLamA K K' ν N₀ β₀ = lamA_pk :=
    actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hoff_sa : ‖ψS_wr (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA_am))‖ ≤
      C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ := by
    have hlamS_wn_eq : lamS_wn = lamS_pk := hactS_wn.symm.trans hactS_eq_pk
    have hPs_wn : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS_wn g • (φS_wn : H₀) :=
      rieszP_eq_rank_one hks_0
        (hin_s φS_wn (lamS_pk : ℂ) (by rw [← hL_eq_of Pr_wn hPE_wn hPμ_wn hPF_wn, ← hlamS_wn_eq]; exact hφS_wn_eig) hdistS_pk)
        hψS_wn_1
        (left_eig_rieszP_eq HR₀ hr_s hSs_pk hRc_s hdistS_pk fun U => by
          rw [← hL_eq_of Pr_wn hPE_wn hPμ_wn hPF_wn, ← hlamS_wn_eq]; exact hψS_wn_eig U)
    obtain ⟨s_wn, hs_wn_sq, _, hψS_wn_rel⟩ :=
      real_dual_row_eq_sign ha₀ D_wr.hφn hφS_wn_n D_wr.hφr hφS_wn_star hPs_wr hPs_wn D_wr.hψ1
    have hφA_wn_eq : φA_wn = φA_am := by
      have hlamA_wn_eq : lamA_wn = lamA_pk := hactA_wn.symm.trans hactA_eq_pk
      have hfix : rieszP R₀ 0 r_a (φA_wn : H₀) = (φA_wn : H₀) :=
        hin_a φA_wn (lamA_pk : ℂ) (by rw [← hL_eq_of Pr_wn hPE_wn hPμ_wn hPF_wn, ← hlamA_wn_eq]; exact hφA_wn_eig) hdist_a
      rw [hPa_am] at hfix
      have hc1 : ψA_am (φA_wn : H₀) = 1 := by
        have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hfix
        have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA_am : H₀).1, (Submodule.mem_prod.mp φA_am.2).1⟩
        rw [Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
          D_am.hφ0, hφA_wn_0, mul_one] at h1
        exact h1
      rw [hc1, one_smul] at hfix; exact Subtype.ext hfix.symm
    have hs_abs : |s_wn| = 1 := by
      have hsq : |s_wn| ^ 2 = 1 := by rw [sq_abs]; exact hs_wn_sq
      nlinarith only [hsq, abs_nonneg s_wn]
    rw [hψS_wn_rel, ← hφA_wn_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
    exact hwn_A
  -- Off-diagonal (2): `‖ψA_am (β₀ • physOpDomDeriv ... φS_wr)‖ ≤ C_num (a₀ + 1)^k_num Pr₀.μ`
  have hoff_as : ‖ψA_am (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS_wr))‖ ≤
      C_num * (a₀ + 1) ^ k_num * Pr₀.μ := by
    have hfix_v : rieszP R₀ c_s r_s (φS_v : H₀) = (φS_v : H₀) :=
      hin_s φS_v (lamS_pk : ℂ) (by rw [← hL_eq_of Pr_v hPE_v hPμ_v hPF_v, ← hlamS_v_eq]; exact hφS_v_eig) hdistS_pk
    rw [hPs_wr] at hfix_v
    have htv_n : ‖ψS_wr (φS_v : H₀)‖ = 1 := by
      have := congrArg norm hfix_v; rw [norm_smul, D_wr.hφn, hφS_v_n, mul_one] at this; exact this
    have hfix_re : rieszP R₀ c_s r_s (φS_re : H₀) = (φS_re : H₀) :=
      hin_s φS_re (lamS_pk : ℂ) (by rw [← hL_eq_of Pr_re hPE_re hPμ_re hPF_re, ← hlamS_re_eq]; exact hφS_re_eig) hdistS_pk
    rw [hPs_wr] at hfix_re
    have htre_n : ‖ψS_wr (φS_re : H₀)‖ = 1 := by
      have := congrArg norm hfix_re; rw [norm_smul, D_wr.hφn, hφS_re_n, mul_one] at this; exact this
    obtain ⟨hPs_xc_a', _, _, _, hPs_mu⟩ := hA_var a₀ ha_Avar Ps_v hDir_v.hPa.1 hDir_v.hPa.2
    have hPs_v_big : 160801 ≤ Ps_v := P_large hDir_v.ha hDir_v.hPa.1
    have hPs_xc_a : a₀ * (200 * log Ps_v + 4) ≤ Ps_v := hPs_xc_a'.trans (by nlinarith only [hν2, hPs_v_big])
    obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA_var a₀ ha_Avar Pd_am Hpd_am.hPa.1 Hpd_am.hPa.2
    have hPd_big : 160801 ≤ Pd_am := P_large Hpd_am.ha Hpd_am.hPa.1
    have hPd_xc_a : a₀ * (200 * log Pd_am + 4) ≤ Pd_am := hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
    have hp130 : (a₀ + 1) ^ 130 ≤ (a₀ + 1) ^ 260 := pow_le_pow_right₀ ha1 (by norm_num)
    have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd_am (-(100 * log Pd_am))),
        gw a₀ x * |(ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) x).re -
            (ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) 0).re *
              (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) /
              hRat a₀ ν x| ≤ Kp * (a₀ + 1) ^ 260 * Pr_v.μ := fun x hx => by
      rw [hPμ_v]
      exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp130 hKp0) hμpos_core.le)
    have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hPdrS := CentralSp.amp_drift_pairing_at
      (N_c := Kp * (a₀ + 1) ^ 65) (N_J := Kp * (a₀ + 1) ^ 260)
      (N_tv := C_tv2 * (a₀ + 1) ^ 28) (N_nat := C_nat * (a₀ + 1) ^ 35)
      (N_hot := 27 * C_h * (a₀ + 1) ^ 22) (N_v := C_v1 * (a₀ + 1) ^ 29)
      ha₀ ha800 hν1 hν2 hDir_v Hpd_am.hm1.2 hPd_big hPd_xc_a hPs_xc_a' hPs_mu (by rw [hPμ_v]; exact hμpos_core)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (xi_minus_facts hDir_v).1 (xi_minus_le_one hDir_v).1
      (xi_minus_facts Hpd_am).1 (xi_minus_le_one Hpd_am).1 hxh1 hxh2
      ψA_am wu_am wv_am D_am.hrep D_am.hwu D_am.hwv rfl ⟨hc_pos.le, hc_hi⟩
      hJu_cold' (fun x hx => by rw [hPμ_v]; exact hJu_hot x hx)
      (fun x hx => by rw [hPμ_v]; exact hwv_cold x hx)
      (fun x hx => by rw [hPμ_v]; exact hwv_hot x hx)
      φS_v hS_nat hS_tv2 ⟨hS_hotu'.1, by rw [← h3cube]; exact hS_hotu'.2⟩ hS_tvv
    have hdrS_v : ‖ψA_am (dom0Dil ha₀ (dom0OfDom ha₀ φS_v))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
      rw [hPμ₀, ← hPμ_v]
      exact hPdrS.2.2.2.trans (mul_le_mul_of_nonneg_right (amp_drift_poly_collapse ha₀ hKp0 hCnat0 hCtv20 hCh0 hCv10)
        (by rw [hPμ_v]; exact hμpos_core.le))
    have htv_ne : ψS_wr (φS_v : H₀) ≠ 0 := norm_ne_zero_iff.mp (by rw [htv_n]; exact one_ne_zero)
    have htre_ne : ψS_wr (φS_re : H₀) ≠ 0 := norm_ne_zero_iff.mp (by rw [htre_n]; exact one_ne_zero)
    have hdrS_re : ‖ψA_am (dom0Dil ha₀ (dom0OfDom ha₀ φS_re))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
      let c_re : ℂ := ψS_wr (φS_re : H₀)
      let c_v : ℂ := ψS_wr (φS_v : H₀)
      have heq_dom : dom0OfDom ha₀ φS_re = (c_re * c_v⁻¹) • dom0OfDom ha₀ φS_v := by
        apply dom0Incl_injective ha₀
        rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]
        change (φS_re : H₀) = (c_re * c_v⁻¹) • (φS_v : H₀)
        rw [← hfix_re, ← hfix_v, smul_smul, mul_assoc]
        change c_re • (φS_wr : H₀) = (c_re * (c_v⁻¹ * c_v)) • (φS_wr : H₀)
        rw [inv_mul_cancel₀ htv_ne, mul_one]
      rw [heq_dom, map_smul, map_smul, norm_smul, norm_mul, norm_inv]
      change ‖ψS_wr (φS_re : H₀)‖ * ‖ψS_wr (φS_v : H₀)‖⁻¹ * _ ≤ _
      rw [htre_n, htv_n, inv_one, mul_one, one_mul]
      exact hdrS_v
    have hφS_re_le : ‖(φS_re : H₀)‖ ≤ max KN 1 * (a₀ + 1) ^ 2 := by
      rw [hφS_re_n]; have h1 : (1 : ℝ) ≤ max KN 1 := le_max_right _ _
      have ha2 : (1 : ℝ) ≤ (a₀ + 1) ^ 2 := one_le_pow₀ ha1
      nlinarith only [h1, ha2]
    have hnum_re := ampparamv4_lambda_num_at ha₀ hν0 hPμ₀_pos.le hKN0 hCdr0 hCR0 hβ_asm_lt
      hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all ha_vel0 (by rw [hPμ₀]; exact hvel.2.2.1)
      (P' := Pr₀) (fun x hx => hPE_ref0 x hx.le) D_am.hwu D_am.hwv D_am.hrep hψA_am_n
      hburnA_int0 hburnA_le0 φS_re (hmemS_re.toLp _) hφS_re_le hdrS_re
      hmemS_re.coeFn_toLp hBS_re_n
    let c_re : ℂ := ψS_wr (φS_re : H₀)
    have heq_dom : dom0OfDom ha₀ φS_wr = c_re⁻¹ • dom0OfDom ha₀ φS_re := by
      apply dom0Incl_injective ha₀
      rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]
      change (φS_wr : H₀) = c_re⁻¹ • (φS_re : H₀)
      rw [← hfix_re, smul_smul]
      change (φS_wr : H₀) = (c_re⁻¹ * c_re) • (φS_wr : H₀)
      rw [inv_mul_cancel₀ htre_ne, one_smul]
    have hsm_comm : β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS_wr) =
        c_re⁻¹ • (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS_re)) := by
      rw [heq_dom, map_smul, smul_comm]
    rw [hsm_comm, map_smul, norm_smul, norm_inv]
    change ‖ψS_wr (φS_re : H₀)‖⁻¹ * _ ≤ _
    rw [htre_n, inv_one, one_mul]
    exact hnum_re
  exact ⟨ha₀, Pr₀, Ps₀, lamS_pk, lamA_pk, φS_wr, φA_am, ψS_wr, ψA_am,
    hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, ha800, hPs₀_pos, hPμ₀_pos, hPr₀μ1, hμ_Pstar_bd,
    hlamS_pk_neg, hlamS_pk_le1, hlamA_pk_pos, hlamA_pk_le1, hlamS_ne_lamA, hgap_direct,
    hφS_wr_eig0, D_wr.hφn, D_wr.hφr, hφA_am_eig0, D_am.hφ0, D_am.hφr,
    D_wr.hψ1, hψS_φA_0, hψA_φS_0, D_am.hψ1, hψS_wr_eig0, hψA_am_eig0,
    hψS_wr_n, hψA_am_n, hφA_am_n, hleftS, hleftA, hoff_as, hoff_sa⟩

set_option maxHeartbeats 2400000 in
/-- Base-point quantitative ingredients for `central_proj_deriv_family`: bundles the canonical
resolvent `R₀`, aligned central eigenpairs `(lamS₀, φS₀, ψS₀)` and `(lamA₀, φA₀, ψA₀)`,
`formNormSq` bounds on `φS₀`, base Riesz projection decompositions (`rieszP R₀ c_s r_s`,
`rieszP R₀ 0 r_a`, `rieszP R₀ 0 r_0`), and all four-block input bounds (`hleftS`, `hleftA`,
`hSQ_op`, `hright_S`, `hright_A`, `hoff_as_div`, `hoff_sa_div`). -/
private lemma central_proj_base_data (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_left C_SQ C_rS C_rA C_o1 C_o2 Kw KN N_D : ℝ)
      (k_left k_SQ k_rS k_rA k_o1 k_o2 : ℕ),
      0 ≤ C_left ∧ 0 ≤ C_SQ ∧ 0 ≤ C_rS ∧ 0 ≤ C_rA ∧ 0 ≤ C_o1 ∧ 0 ≤ C_o2 ∧
      0 ≤ Kw ∧ 0 ≤ KN ∧ 0 ≤ N_D ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
          (R₀ : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))
          (lamS₀ lamA₀ : ℝ)
          (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          let r_0 := (1 / 32 : ℝ) * a₀
          let c_s := pocketZ0 a₀ ν
          let r_s := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
          let r_a := 2 * a₀ * N₀ / kumG (a₀ / 2)
          800 ≤ a₀ ∧
          Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
          Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
          (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
          Continuous Pr₀.E ∧ Continuous Pr₀.F ∧ 0 < Pr₀.μ ∧ Pr₀.μ ≤ 1 ∧
          lamS₀ < 0 ∧ |lamS₀| ≤ 1 ∧ 0 < lamA₀ ∧ |lamA₀| ≤ 1 ∧ lamS₀ ≠ lamA₀ ∧
          actualLamS K K' ν β₀ = lamS₀ ∧ actualLamA K K' ν N₀ β₀ = lamA₀ ∧
          dist (lamS₀ : ℂ) c_s < r_s ∧ dist (lamA₀ : ℂ) 0 < r_a ∧
          IsResolventOn L₀ (nonEig L₀) R₀ ∧ IsOpen (nonEig L₀) ∧
          DifferentiableOn ℂ R₀ (nonEig L₀) ∧ (∀ z, IsCompactOperator (R₀ z)) ∧
          sphere (0 : ℂ) r_0 ⊆ nonEig L₀ ∧ sphere c_s r_s ⊆ nonEig L₀ ∧ sphere (0 : ℂ) r_a ⊆ nonEig L₀ ∧
          Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 ∧
          Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_a : H₀ →ₗ[ℂ] H₀)) = 1 ∧
          L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) ∧ ‖(φS₀ : H₀)‖ = 1 ∧ star (φS₀ : H₀) = φS₀ ∧
          formNormSq ha₀ (φS₀ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          formNormSq ha₀ (φS₀ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) ∧ ouRep ha₀ (φA₀ : H₀).1 0 = 1 ∧ star (φA₀ : H₀) = φA₀ ∧
          ψS₀ (φS₀ : H₀) = 1 ∧ ψS₀ (φA₀ : H₀) = 0 ∧ ψA₀ (φS₀ : H₀) = 0 ∧ ψA₀ (φA₀ : H₀) = 1 ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) ∧
          ‖ψS₀‖ ≤ Kw * (a₀ + 1) ^ 18 ∧ ‖ψA₀‖ ≤ KN * (a₀ + 1) ^ 19 ∧ ‖(φA₀ : H₀)‖ ≤ KN * (a₀ + 1) ^ 2 ∧
          (∀ g : H₀, rieszP R₀ c_s r_s g = ψS₀ g • (φS₀ : H₀)) ∧
          (∀ g : H₀, rieszP R₀ 0 r_a g = ψA₀ g • (φA₀ : H₀)) ∧
          (∀ g : H₀, rieszP R₀ 0 r_0 g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀)) ∧
          (∀ w : dom0Submodule ha₀, ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖ ≤ C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖) ∧
          (∀ w : dom0Submodule ha₀, ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖ ≤ C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖) ∧
          ‖cauchyRes R₀ 0 r_0 (lamS₀ : ℂ)‖ ≤ C_SQ * (a₀ + 1) ^ k_SQ ∧
          ‖cauchyRes R₀ 0 r_0 (lamA₀ : ℂ)‖ ≤ C_SQ * (a₀ + 1) ^ k_SQ ∧
          ‖cauchyRes R₀ 0 r_0 (lamS₀ : ℂ) (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ ≤ C_rS * (a₀ + 1) ^ k_rS ∧
          ‖cauchyRes R₀ 0 r_0 (lamA₀ : ℂ) (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ ≤ C_rA * (a₀ + 1) ^ k_rA ∧
          ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ / |lamS₀ - lamA₀| ≤ C_o1 * (a₀ + 1) ^ k_o1 ∧
          ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ / |lamS₀ - lamA₀| ≤ C_o2 * (a₀ + 1) ^ k_o2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hμ₀ : 0 < (1 - ν) / 400 := by linarith only [hν2]
  obtain ⟨C_left, C_num, C_wn, Kw, KN, k_left, k_num, k_wn,
    hCl0, hCn0, hCwn0, hKw0, hKN0, β_lo, hlo⟩ := central_left_and_offdiag_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨K_h, C_h, _, N_D, _, _, _, _, _, hCh0, _, hND0, _, _, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨C_amb, _, _, _, _, _, hCamb0, _, _, _, _, _, β_bl, hbl⟩ :=
    BurnRows.burnlowv4_theorem_family hF hν1 hν2 hρ0 le_rfl (M := 0) le_rfl
      tentBump_continuous tentBump_support tentBump_integral_ne_zero
  obtain ⟨C_ord, D_ord, _, _, hCord0, hDord0, _, _, β_pl, hpl⟩ :=
    BurnRows.prelow_local_amplitude_family hF hν1 hν2 (ρ := 1 / 64) (by norm_num) (by norm_num)
      (B := 3 / 2) le_rfl (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨β_cen, Kc, _, hcen⟩ := central_count_family_data hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max (Kc + 1) 800))
  obtain ⟨k_SQ, hkSQ⟩ : ∃ k : ℕ, k = Nat.ceil D_ord := ⟨_, rfl⟩
  obtain ⟨C_SQ, hCSQ⟩ : ∃ x : ℝ, x = 2 * C_ord := ⟨_, rfl⟩
  obtain ⟨C_dil, hCdil⟩ : ∃ x : ℝ, x = 2 * N_D + 6 * C_h := ⟨_, rfl⟩
  obtain ⟨C_rS, hCrS⟩ : ∃ x : ℝ, x = (21 / 10) * C_SQ * C_dil + 9 * C_SQ * 1 + 2 * C_amb * C_R := ⟨_, rfl⟩
  obtain ⟨k_rS, hkrS⟩ : ∃ k : ℕ, k = max (max (k_SQ + 22) (k_SQ + 0)) 26 := ⟨_, rfl⟩
  obtain ⟨C_rA, hCrA⟩ : ∃ x : ℝ, x = (21 / 10) * C_SQ * C_dil + 9 * C_SQ * KN + 2 * C_amb * C_R := ⟨_, rfl⟩
  obtain ⟨k_rA, hkrA⟩ : ∃ k : ℕ, k = max (max (k_SQ + 22) (k_SQ + 2)) 26 := ⟨_, rfl⟩
  obtain ⟨C_o1, hCo1⟩ : ∃ x : ℝ, x = 4 * C_num * (14400 * 10 ^ 5 * 480) := ⟨_, rfl⟩
  obtain ⟨k_o1, hko1⟩ : ∃ k : ℕ, k = k_num + 9 := ⟨_, rfl⟩
  obtain ⟨C_o2, hCo2⟩ : ∃ x : ℝ, x = 4 * C_wn := ⟨_, rfl⟩
  have hCSQ0 : 0 ≤ C_SQ := by rw [hCSQ]; positivity
  have hCdil0 : 0 ≤ C_dil := by rw [hCdil]; positivity
  have hCrS0 : 0 ≤ C_rS := by rw [hCrS]; positivity
  have hCrA0 : 0 ≤ C_rA := by rw [hCrA]; positivity
  have hCo10 : 0 ≤ C_o1 := by rw [hCo1]; positivity
  have hCo20 : 0 ≤ C_o2 := by rw [hCo2]; positivity
  refine ⟨C_left, C_SQ, C_rS, C_rA, C_o1, C_o2, Kw, KN, N_D,
    k_left, k_SQ, k_rS, k_rA, k_o1, k_wn,
    hCl0, hCSQ0, hCrS0, hCrA0, hCo10, hCo20, hKw0, hKN0, hND0,
    max (max (max β_lo β_re) (max β_hot β_bl)) (max (max β_pl (β_asm + 1)) (max (max β_pk β_cen) β_a)),
    fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨⟨hβ_lo, hβ_re⟩, hβ_hot, hβ_bl⟩, ⟨hβ_pl, hβ_asm⟩, ⟨hβ_pk, hβ_cen⟩, hβ_a'⟩ := hβ₀
  have hβ_asm_lt : β_asm < β₀ := by linarith only [hβ_asm]
  obtain ⟨ha₀, Pr₀, _, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀,
    hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, ha800, _, hPμ₀_pos, hPr₀μ1, hμ_Pstar_bd,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hgap_direct,
    hφS₀_eig, hφS₀_n, hφS₀_star, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig,
    hψS₀_n, hψA₀_n, hφA₀_n, hleftS, hleftA, hoff_as, hoff_sa⟩ := hlo β₀ hβ_lo
  obtain ⟨_, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt,
    hφS_re_eig, hφS_re_n, _, hφA_re_eig, hφA_re_0, _, _, _, hBS_re_n, hBA_re_n⟩ := hreac β₀ hβ_re
  obtain ⟨_, Pr_hot, _, Ps_hot, lamS_hot, lamA_hot, φS_hot, φA_hot, _,
    hPE_hot, hPμ_hot, hPF_hot, _, _, _, _, hDir_hot, _,
    hlamS_hot_neg, hlamS_hot_le1, _, hφS_hot_eig, hφS_hot_n, _, _, _, hlamA_hot_lt, _, hlamA_hot_le1,
    hφA_hot_eig, hφA_hot_0, _, _, _, _, _, _, _, _, hφS_f1, hφS_f2, hφA_f1, hφA_f2,
    _, hxh2, hS_pt, hA_pt, _, _, _, _, _, _, _, _⟩ := hhot β₀ hβ_hot
  obtain ⟨_, Pr_bl, R_bl, _, _, projS_bl, projA_bl, hPE_bl, hPμ_bl, hPF_bl, HR_bl,
    _, _, _, _, hprojC_bl, hfrS_bl, hfrA_bl, _, _, _, _, _, _, _, _, _, _, hSQ_bl, _, _⟩ := hbl β₀ hβ_bl
  obtain ⟨_, Pr_pl, _, _, R_pl, hPE_pl, hPμ_pl, hPF_pl, _, _, HR_pl, hpl_ann⟩ := hpl β₀ hβ_pl
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨_, Pr_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk,
    _, _, HR_pk, hlamS_pk_ex, hlamS_pk_neg, _, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ := hpk β₀ hβ_pk
  obtain ⟨_, Pr_c, _, _, R_c, _, _, _, hPE_c, hPμ_c, hPF_c, D_c⟩ := hcen β₀ hβ_cen
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have ha_ge : max (Kc + 1) 800 ≤ a₀ := hβ_a β₀ hβ_a'
  have ha_Kc : Kc < a₀ := by have := le_max_left (Kc + 1) 800; linarith only [this, ha_ge]
  have hPst_pos : 0 < Pstar a₀ := lt_of_lt_of_le (by positivity) (Pstar_bounds (by linarith only [ha800])).1
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        coupledOp ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) U = L₀ U := fun Q hQE hQμ hQF U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
      (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) U
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r_0 : ℝ := (1 / 32 : ℝ) * a₀
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  have hr_0 : 0 < r_0 := by positivity
  have hr_s : 0 < r_s := by
    have : 0 < ‖pocketZ0 a₀ ν‖ := by
      rw [norm_pocketZ0 ha₀ hν2]; have := kumG_pos (show 0 < a₀ / 2 by positivity); positivity
    exact mul_pos (by norm_num) this
  have hN0_pos : 0 < N₀ := by linarith only [four_le_pocketN0, hN₀]
  have hr_a : 0 < r_a := div_pos (by positivity) (kumG_pos (by positivity))
  have hS0 : sphere (0 : ℂ) r_0 ⊆ nonEig L₀ := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_c.Vm Pr_c.Bm (Pr_c.Cm hν0) (Pr_c.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_c hPE_c hPμ_c hPF_c U).symm
    rw [hL_eq]; exact D_c.hRS
  have hSs : sphere c_s r_s ⊆ nonEig L₀ := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk U).symm
    rw [hL_eq]; exact hSs_pk
  have hSa : sphere (0 : ℂ) r_a ⊆ nonEig L₀ := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk U).symm
    rw [hL_eq]; exact hSa_pk
  have hHR_pk0 : IsResolventOn L₀ (nonEig L₀) R_pk := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk U).symm
    rw [hL_eq]; exact HR_pk
  have hHR_c0 : IsResolventOn L₀ (nonEig L₀) R_c := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_c.Vm Pr_c.Bm (Pr_c.Cm hν0) (Pr_c.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_c hPE_c hPμ_c hPF_c U).symm
    rw [hL_eq]; exact D_c.HR
  have hHR_bl0 : IsResolventOn L₀ (nonEig L₀) R_bl := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_bl.Vm Pr_bl.Bm (Pr_bl.Cm hν0) (Pr_bl.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_bl hPE_bl hPμ_bl hPF_bl U).symm
    rw [hL_eq]; exact HR_bl
  have hHR_pl0 : IsResolventOn L₀ (nonEig L₀) R_pl := by
    have hL_eq : L₀ = coupledLin ha₀ hν1 hν2.le Pr_pl.Vm Pr_pl.Bm (Pr_pl.Cm hν0) (Pr_pl.Rm hν0) :=
      LinearMap.ext fun U => (hL_eq_of Pr_pl hPE_pl hPμ_pl hPF_pl U).symm
    rw [hL_eq]; exact HR_pl
  have hrank0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_0 : H₀ →ₗ[ℂ] H₀)) = 2 := by
    rw [rieszP_congr_res HR₀ hHR_c0 hr_0.le hS0]; exact central_count_two D_c ha_Kc
  have hrank_s : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ hHR_pk0 hr_s.le hSs]; exact hks_pk
  have hrank_a : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ hHR_pk0 hr_a.le hSa]; exact hka_pk
  have hlamS_eq_pk : lamS₀ = lamS_pk := by
    have hφne : (φS₀ : H₀) ≠ 0 := by intro h0; rw [h0, norm_zero] at hφS₀_n; exact zero_ne_one hφS₀_n
    have heig : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φS₀ =
        (lamS₀ : ℂ) • (φS₀ : H₀) := (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φS₀).trans hφS₀_eig
    rcases honly2_pk φS₀ (lamS₀ : ℂ) hφne heig (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS₀_le1, ha800]) with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h
      have hφAne : (φA₀ : H₀) ≠ 0 := by
        intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at hφA₀_0; exact zero_ne_one hφA₀_0
      have heigA : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φA₀ =
          (lamA₀ : ℂ) • (φA₀ : H₀) := (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φA₀).trans hφA₀_eig
      rcases honly2_pk φA₀ (lamA₀ : ℂ) hφAne heigA (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamA₀_le1, ha800]) with hA | hA
      · have h1 := Complex.ofReal_injective hA; linarith only [h1, hlamS_pk_neg, hlamA₀_pos]
      · have h1 := Complex.ofReal_injective hA; linarith only [this, h1, hlamS₀_neg, hlamA₀_pos]
  have hlamA_eq_pk : lamA₀ = lamA_pk := by
    have hφAne : (φA₀ : H₀) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at hφA₀_0; exact zero_ne_one hφA₀_0
    have heigA : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φA₀ =
        (lamA₀ : ℂ) • (φA₀ : H₀) := (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φA₀).trans hφA₀_eig
    rcases honly2_pk φA₀ (lamA₀ : ℂ) hφAne heigA (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamA₀_le1, ha800]) with hA | hA
    · exfalso; have := Complex.ofReal_injective hA; linarith only [this, hlamS_pk_neg, hlamA₀_pos]
    · exact Complex.ofReal_injective hA
  have hactS₀ : actualLamS K K' ν β₀ = lamS₀ := by
    rw [hlamS_eq_pk]; exact actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk
  have hactA₀ : actualLamA K K' ν N₀ β₀ = lamA₀ := by
    rw [hlamA_eq_pk]; exact actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hdistS₀ : dist (lamS₀ : ℂ) c_s < r_s := by rw [hlamS_eq_pk]; exact hdistS_pk
  have hdistA₀ : dist (lamA₀ : ℂ) 0 < r_a := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hlamA_eq_pk]; exact habsA_pk
  have hdistS_0 : dist (lamS₀ : ℂ) 0 < r_0 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; simp only [r_0]; linarith only [hlamS₀_le1, ha800]
  have hdistA_0 : dist (lamA₀ : ℂ) 0 < r_0 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; simp only [r_0]; linarith only [hlamA₀_le1, ha800]
  have hRc_0 : ContinuousOn R₀ (sphere 0 r_0) := hR₀d.continuousOn.mono hS0
  have hRc_s : ContinuousOn R₀ (sphere c_s r_s) := hR₀d.continuousOn.mono hSs
  have hRc_a : ContinuousOn R₀ (sphere 0 r_a) := hR₀d.continuousOn.mono hSa
  obtain ⟨-, -, -, -, -, hin_0, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_0 hS0
  obtain ⟨-, -, -, -, -, hin_s, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_s hSs
  obtain ⟨-, -, -, -, -, hin_a, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_a hSa
  have hPs₀_eq : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS₀ g • (φS₀ : H₀) :=
    rieszP_eq_rank_one hrank_s (hin_s φS₀ (lamS₀ : ℂ) hφS₀_eig hdistS₀) hψS₀_1
      (left_eig_rieszP_eq HR₀ hr_s hSs hRc_s hdistS₀ hψS₀_eig)
  have hPa₀_eq : ∀ g : H₀, rieszP R₀ 0 r_a g = ψA₀ g • (φA₀ : H₀) :=
    rieszP_eq_rank_one hrank_a (hin_a φA₀ (lamA₀ : ℂ) hφA₀_eig hdistA₀) hψA₀_1
      (left_eig_rieszP_eq HR₀ hr_a hSa hRc_a hdistA₀ hψA₀_eig)
  have hP0_sum : rieszP R₀ 0 r_0 = projS_bl + projA_bl :=
    (rieszP_congr_res HR₀ hHR_bl0 hr_0.le hS0).trans hprojC_bl
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r_0 g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀) :=
    rieszP_eq_rank_two hP0_sum hfrS_bl hfrA_bl
      (hin_0 φS₀ (lamS₀ : ℂ) hφS₀_eig hdistS_0) (hin_0 φA₀ (lamA₀ : ℂ) hφA₀_eig hdistA_0)
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
      (left_eig_rieszP_eq HR₀ hr_0 hS0 hRc_0 hdistS_0 hψS₀_eig)
      (left_eig_rieszP_eq HR₀ hr_0 hS0 hRc_0 hdistA_0 hψA₀_eig)
  -- Dilation norm & `formNormSq` on `φS₀`, `φA₀`
  have hφS_hot_align : ∃ cS : ℂ, ‖cS‖ = 1 ∧ (φS₀ : H₀) = cS • (φS_hot : H₀) := by
    have hne : (φS_hot : H₀) ≠ 0 := by intro h0; rw [h0, norm_zero] at hφS_hot_n; exact zero_ne_one hφS_hot_n
    have heig : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φS_hot =
        (lamS_hot : ℂ) • (φS_hot : H₀) :=
      (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φS_hot).trans
        ((hL_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot φS_hot).symm.trans hφS_hot_eig)
    have hlam_eq : lamS_hot = lamS₀ := by
      rcases honly2_pk φS_hot (lamS_hot : ℂ) hne heig
        (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_hot_le1, ha800]) with h | h
      · exact (Complex.ofReal_injective h).trans hlamS_eq_pk.symm
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamA_eq_pk, hlamS_hot_neg, hlamA₀_pos]
    have hfix : rieszP R₀ c_s r_s (φS_hot : H₀) = (φS_hot : H₀) :=
      hin_s φS_hot (lamS₀ : ℂ) (by rw [← hL_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot, ← hlam_eq]; exact hφS_hot_eig) hdistS₀
    rw [hPs₀_eq] at hfix
    let c : ℂ := ψS₀ (φS_hot : H₀)
    have hcn : ‖c‖ = 1 := by
      have := congrArg norm hfix; rw [norm_smul, hφS₀_n, hφS_hot_n, mul_one] at this; exact this
    have hcne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; exact one_ne_zero)
    refine ⟨c⁻¹, by rw [norm_inv, hcn, inv_one], ?_⟩
    rw [← hfix, smul_smul]; change (φS₀ : H₀) = (c⁻¹ * c) • (φS₀ : H₀)
    rw [inv_mul_cancel₀ hcne, one_smul]
  obtain ⟨cS_hot, hcS_hot_n, hφS_hot_eq⟩ := hφS_hot_align
  have hφS₀_f1 : formNormSq ha₀ (φS₀ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 := by
    have h1 : (φS₀ : H₀).1 = cS_hot • (φS_hot : H₀).1 := congrArg Prod.fst hφS_hot_eq
    rw [h1, CentralSp.formNormSq_smul ha₀ cS_hot, hcS_hot_n, one_pow, one_mul]; exact hφS_f1
  have hφS₀_f2 : formNormSq ha₀ (φS₀ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 := by
    have h1 : (φS₀ : H₀).2 = cS_hot • (φS_hot : H₀).2 := congrArg Prod.snd hφS_hot_eq
    rw [h1, CentralSp.formNormSq_smul ha₀ cS_hot, hcS_hot_n, one_pow, one_mul]; exact hφS_f2
  have hφA_hot_eq : (φA₀ : H₀) = (φA_hot : H₀) := by
    have hne : (φA_hot : H₀) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at hφA_hot_0; exact zero_ne_one hφA_hot_0
    have heig : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φA_hot =
        (lamA_hot : ℂ) • (φA_hot : H₀) :=
      (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φA_hot).trans
        ((hL_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot φA_hot).symm.trans hφA_hot_eig)
    have hlam_eq : lamA_hot = lamA₀ :=
      (Complex.ofReal_injective (honlyA_pk φA_hot (lamA_hot : ℂ) hne heig
        (by rwa [Complex.norm_real, Real.norm_eq_abs]))).trans hlamA_eq_pk.symm
    have hfix : rieszP R₀ 0 r_a (φA_hot : H₀) = (φA_hot : H₀) :=
      hin_a φA_hot (lamA₀ : ℂ) (by rw [← hL_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot, ← hlam_eq]; exact hφA_hot_eig) hdistA₀
    rw [hPa₀_eq] at hfix
    have hc1 : ψA₀ (φA_hot : H₀) = 1 := by
      have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hfix
      have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
      rw [Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA₀_0, hφA_hot_0, mul_one] at h1; exact h1
    rw [hc1, one_smul] at hfix; exact hfix
  have hP_hot1 : 1 ≤ Ps_hot := by linarith only [P_large hDir_hot.ha hDir_hot.hPa.1]
  have hPm1 : Ps_hot ^ (-(1 : ℝ)) ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hP_hot1 (by norm_num : -(1 : ℝ) ≤ 0); rwa [Real.rpow_zero] at this
  have hdil_of_hot : ∀ (φ : (ouDomain ha₀).prod (ouDomain ha₀)) (lam : ℝ), |lam| ≤ 1 →
      formNormSq ha₀ (φ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 →
      formNormSq ha₀ (φ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 →
      (∀ x ≥ xof Ps_hot innerC0 (K_h * Real.log Ps_hot),
        ‖ouRepD ha₀ (φ : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_hot ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha₀ (φ : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (|lam| + Ps_hot ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ‖dom0Dil ha₀ (dom0OfDom ha₀ φ)‖ ≤ C_dil * (a₀ + 1) ^ 22 := by
    intro φ lam hlam1 hf1 hf2 hpt
    have hp17 : (a₀ + 1) ^ 17 ≤ (a₀ + 1) ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    change ‖(dilOp ha₀ ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩,
      dilOp ha₀ ⟨(φ : H₀).2, (Submodule.mem_prod.mp φ.2).2⟩)‖ ≤ _
    rw [Prod.norm_def, hCdil]
    refine max_le ?_ ?_
    · have h1 := CentralSp.dilation_norm_comp_at ha₀ (by linarith only [ha800]) (by positivity) (by positivity)
        ⟨(φ : H₀).1, (Submodule.mem_prod.mp φ.2).1⟩ hf1 (fun x hx => (hpt x (by linarith only [hxh2, hx])).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hPm1)
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (show 0 ≤ 2 * N_D by positivity)
      have h3 : 0 ≤ 3 * C_h * (a₀ + 1) ^ 22 := by positivity
      linarith only [h1, h2, h3]
    · have h1 := CentralSp.dilation_norm_comp_at (F := N_D * (a₀ + 1) ^ 17) (D_h := 2 * C_h * (a₀ + 1) ^ 22)
        ha₀ (by linarith only [ha800]) (by positivity) (by positivity)
        ⟨(φ : H₀).2, (Submodule.mem_prod.mp φ.2).2⟩ hf2 (fun x hx => (hpt x (by linarith only [hxh2, hx])).2.trans
          (mul_le_mul_of_nonneg_right (by
            have hle2 : |lam| + Ps_hot ^ (-(1 : ℝ)) ≤ 2 := by linarith only [hlam1, hPm1]
            calc C_h * (a₀ + 1) ^ 22 * (|lam| + Ps_hot ^ (-(1 : ℝ)))
                ≤ C_h * (a₀ + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
              _ = 2 * C_h * (a₀ + 1) ^ 22 := by ring)
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (show 0 ≤ 2 * N_D by positivity)
      linarith only [h1, h2]
  have hdil_S : ‖dom0Dil ha₀ (dom0OfDom ha₀ φS₀)‖ ≤ C_dil * (a₀ + 1) ^ 22 := by
    have h1 := hdil_of_hot φS_hot lamS_hot hlamS_hot_le1 hφS_f1 hφS_f2
      (fun x hx => ⟨(hS_pt x hx).2.2.1, (hS_pt x hx).2.2.2.2⟩)
    have hdom : dom0OfDom ha₀ φS₀ = cS_hot • dom0OfDom ha₀ φS_hot :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]; exact hφS_hot_eq)
    rw [hdom, map_smul, norm_smul, hcS_hot_n, one_mul]; exact h1
  have hdil_A : ‖dom0Dil ha₀ (dom0OfDom ha₀ φA₀)‖ ≤ C_dil * (a₀ + 1) ^ 22 := by
    have h1 := hdil_of_hot φA_hot lamA_hot hlamA_hot_le1 hφA_f1 hφA_f2
      (fun x hx => ⟨(hA_pt x hx).2.2.1, (hA_pt x hx).2.2.2.2⟩)
    have hdom : dom0OfDom ha₀ φA₀ = dom0OfDom ha₀ φA_hot :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, dom0Incl_dom0OfDom]; exact hφA_hot_eq)
    rw [hdom]; exact h1
  -- Reaction-derivative alignment
  have hre_align_S : ∃ (c_re : ℂ), ‖c_re‖ = 1 ∧ (φS₀ : H₀) = c_re • (φS_re : H₀) := by
    have hne : (φS_re : H₀) ≠ 0 := by intro h0; rw [h0, norm_zero] at hφS_re_n; exact zero_ne_one hφS_re_n
    have heig : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φS_re =
        (lamS_re : ℂ) • (φS_re : H₀) :=
      (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φS_re).trans
        ((hL_eq_of Pr_re hPE_re hPμ_re hPF_re φS_re).symm.trans hφS_re_eig)
    have hlam_eq : lamS_re = lamS₀ := by
      rcases honly2_pk φS_re (lamS_re : ℂ) hne heig
        (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_re_le1, ha800]) with h | h
      · exact (Complex.ofReal_injective h).trans hlamS_eq_pk.symm
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamA_eq_pk, hlamS_re_neg, hlamA₀_pos]
    have hfix : rieszP R₀ c_s r_s (φS_re : H₀) = (φS_re : H₀) :=
      hin_s φS_re (lamS₀ : ℂ) (by rw [← hL_eq_of Pr_re hPE_re hPμ_re hPF_re, ← hlam_eq]; exact hφS_re_eig) hdistS₀
    rw [hPs₀_eq] at hfix
    let c : ℂ := ψS₀ (φS_re : H₀)
    have hcn : ‖c‖ = 1 := by
      have := congrArg norm hfix; rw [norm_smul, hφS₀_n, hφS_re_n, mul_one] at this; exact this
    have hcne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcn]; exact one_ne_zero)
    refine ⟨c⁻¹, by rw [norm_inv, hcn, inv_one], ?_⟩
    rw [← hfix, smul_smul]; change (φS₀ : H₀) = (c⁻¹ * c) • (φS₀ : H₀)
    rw [inv_mul_cancel₀ hcne, one_smul]
  obtain ⟨cS_re, hcS_re_n, hφS_re_eq⟩ := hre_align_S
  have hφA_re_eq : (φA₀ : H₀) = (φA_re : H₀) := by
    have hne : (φA_re : H₀) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at hφA_re_0; exact zero_ne_one hφA_re_0
    have heig : coupledOp ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) φA_re =
        (lamA_re : ℂ) • (φA_re : H₀) :=
      (hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk φA_re).trans
        ((hL_eq_of Pr_re hPE_re hPμ_re hPF_re φA_re).symm.trans hφA_re_eig)
    have hlam_eq : lamA_re = lamA₀ :=
      (Complex.ofReal_injective (honlyA_pk φA_re (lamA_re : ℂ) hne heig
        (by rwa [Complex.norm_real, Real.norm_eq_abs]))).trans hlamA_eq_pk.symm
    have hfix : rieszP R₀ 0 r_a (φA_re : H₀) = (φA_re : H₀) :=
      hin_a φA_re (lamA₀ : ℂ) (by rw [← hL_eq_of Pr_re hPE_re hPμ_re hPF_re, ← hlam_eq]; exact hφA_re_eig) hdistA₀
    rw [hPa₀_eq] at hfix
    have hc1 : ψA₀ (φA_re : H₀) = 1 := by
      have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hfix
      have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
      rw [Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA₀_0, hφA_re_0, mul_one] at h1; exact h1
    rw [hc1, one_smul] at hfix; exact hfix
  have hSQ_op : ∀ lam : ℝ, |lam| ≤ 1 → ‖cauchyRes R₀ 0 r_0 (lam : ℂ)‖ ≤ C_SQ * (a₀ + 1) ^ k_SQ := fun lam hl => by
    rw [hCSQ]
    have h1 := SQ_norm_of_prelow_at ha800 hCord0 hl HR₀ hHR_pl0 hS0
      (fun b hb h12 h1 => (hpl_ann b hb h12 h1).2.1)
    have hpow : a₀ ^ D_ord ≤ (a₀ + 1) ^ k_SQ := by
      calc a₀ ^ D_ord ≤ (a₀ + 1) ^ D_ord := Real.rpow_le_rpow ha₀.le (by linarith only) hDord0
        _ ≤ (a₀ + 1) ^ (k_SQ : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hkSQ]; exact Nat.le_ceil D_ord)
        _ = (a₀ + 1) ^ k_SQ := Real.rpow_natCast _ _
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hSQ_burn : ∀ lam : ℝ, |lam| ≤ 1 → ∀ h : Lp ℂ 2 (ouMeasure a₀),
      ‖cauchyRes R₀ 0 r_0 (lam : ℂ) (R10.burnSource ν Pr₀ h)‖ ≤ 2 * C_amb * ‖h‖ := fun lam hl h => by
    have hcr_eq : cauchyRes R₀ 0 r_0 (lam : ℂ) = cauchyRes R_bl 0 r_0 (lam : ℂ) := by
      rw [cauchyRes_eq, cauchyRes_eq]; unfold cInt; congr 1
      refine circleIntegral.integral_congr hr_0.le fun ζ hζ => ?_
      congr 1; exact HR₀.eq_of_isResolventOn hHR_bl0 (hS0 hζ)
    have hbs_eq : R10.burnSource ν Pr₀ h = R10.burnSource ν Pr_bl h := by
      have hEeq : Pr₀.E = Pr_bl.E := hPE₀.trans hPE_bl.symm
      have hSE : (Pr₀.SE.op h : Lp ℂ 2 (ouMeasure a₀)) = Pr_bl.SE.op h := by
        apply Lp.ext
        filter_upwards [Pr₀.SE.op_ae h, Pr_bl.SE.op_ae h] with x h1 h2
        rw [h1, h2]; simp only [CoupledProfile.SE, hEeq]
      simp only [R10.burnSource, ContinuousLinearMap.prod_apply, neg_apply, smul_apply, hSE]
    have hmem : (lam : ℂ) ∈ closedBall (0 : ℂ) (r_0 / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; simp only [r_0]; linarith only [hl, ha800]
    have h1 := (hSQ_bl (lam : ℂ) hmem h).1
    have ha_mhalf : a₀ ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ha800]) (by norm_num)
    rw [hcr_eq, hbs_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ha_mhalf) (norm_nonneg h))
  have hE_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.1
  have hR_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ :=
    fun t ht ξ => (hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ |>.2
  have hW_pt_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀ := fun ξ hξ =>
    (((hFW_pt ξ hξ).2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ_asm_lt)).differentiableAt one_ne_zero
  have ha_vel0 : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hPE_ref0 : ∀ x, 0 < x → Pr₀.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
    rw [hPE₀]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
  have hright_S : ‖cauchyRes R₀ 0 r_0 (lamS₀ : ℂ) (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ ≤
      C_rS * (a₀ + 1) ^ k_rS := by
    have hB_S_ae : ((cS_re • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        reactionDerivFactor K K' ν β₀ (ouRep ha₀ (φS₀ : H₀).1) (ouRep ha₀ (φS₀ : H₀).2) := by
      filter_upwards [Lp.coeFn_smul cS_re (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hsm hlp hpos
      rw [hsm, Pi.smul_apply, smul_eq_mul, hlp]
      have h1 : (φS₀ : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)).1 =
          cS_re • (φS_re : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)).1 := congrArg Prod.fst hφS_re_eq
      have h2 : (φS₀ : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)).2 =
          cS_re • (φS_re : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)).2 := congrArg Prod.snd hφS_re_eq
      have hfm1 := mem_formDomain_of_ouDomain ha₀ ⟨(φS_re : H₀).1, (Submodule.mem_prod.mp φS_re.2).1⟩
      have hfm2 := mem_formDomain_of_ouDomain ha₀ ⟨(φS_re : H₀).2, (Submodule.mem_prod.mp φS_re.2).2⟩
      unfold reactionDerivFactor
      rw [h1, h2, ouRep_smul_of_mem ha₀ cS_re hfm1 (smul_mem_formDomain ha₀ cS_re hfm1) hpos.le,
        ouRep_smul_of_mem ha₀ cS_re hfm2 (smul_mem_formDomain ha₀ cS_re hfm2) hpos.le]
      ring
    have hB_S_n : ‖(cS_re • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure a₀))‖ ≤ C_R * (a₀ + 1) ^ 26 := by
      rw [norm_smul, hcS_re_n, one_mul]; exact hBS_re_n
    rw [hCrS, hkrS]
    exact central_proj_right_bd_at (K_φ := 1) (k_φ := 0) ha800 hν0 hβ_asm_lt hCSQ0 hCdil0 hCR0
      hCamb0.le zero_le_one hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all ha_vel0 hvel.2.2.1
      Pr₀ hPE_ref0 hPμ₀ hPr₀μ1 hB_S_ae (hSQ_op lamS₀ hlamS₀_le1) (hSQ_burn lamS₀ hlamS₀_le1 _)
      hdil_S (by rw [hφS₀_n, pow_zero, mul_one]) hB_S_n
  have hright_A : ‖cauchyRes R₀ 0 r_0 (lamA₀ : ℂ) (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ ≤
      C_rA * (a₀ + 1) ^ k_rA := by
    have hB_A_ae : ((hmemA_re.toLp _ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        reactionDerivFactor K K' ν β₀ (ouRep ha₀ (φA₀ : H₀).1) (ouRep ha₀ (φA₀ : H₀).2) := by
      rw [hφA_re_eq]; exact hmemA_re.coeFn_toLp
    rw [hCrA, hkrA]
    exact central_proj_right_bd_at (K_φ := KN) (k_φ := 2) ha800 hν0 hβ_asm_lt hCSQ0 hCdil0 hCR0
      hCamb0.le hKN0 hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all ha_vel0 hvel.2.2.1
      Pr₀ hPE_ref0 hPμ₀ hPr₀μ1 hB_A_ae (hSQ_op lamA₀ hlamA₀_le1) (hSQ_burn lamA₀ hlamA₀_le1 _)
      hdil_A hφA₀_n hBA_re_n
  have hgap_simple : 1 / (4 * Pstar a₀) ≤ |lamS₀ - lamA₀| := by
    have ha4 : (1 : ℝ) ≤ a₀ ^ 4 := one_le_pow₀ (by linarith only [ha800])
    have h1ν_le : 4 * (1 - ν) * Pstar a₀ ≤ 4 * Pstar a₀ := by
      have : 1 - ν ≤ 1 := by linarith only [hν1]
      nlinarith only [this, hPst_pos]
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    calc 1 / (4 * Pstar a₀) ≤ 1 / (4 * (1 - ν) * Pstar a₀) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) h1ν_le
      _ ≤ a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀) := div_le_div_of_nonneg_right ha4 (by positivity)
      _ ≤ |lamS₀ - lamA₀| := hgap_direct
  have hoff_as_div : ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ / |lamS₀ - lamA₀| ≤
      C_o1 * (a₀ + 1) ^ k_o1 := by
    rw [hCo1, hko1]
    calc ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ / |lamS₀ - lamA₀|
        ≤ (C_num * (a₀ + 1) ^ k_num * Pr₀.μ) / (1 / (4 * Pstar a₀)) :=
          div_le_div₀ (by positivity) hoff_as (by positivity) hgap_simple
      _ = 4 * C_num * (a₀ + 1) ^ k_num * (Pr₀.μ * Pstar a₀) := by field_simp [hPst_pos.ne']
      _ ≤ 4 * C_num * (a₀ + 1) ^ k_num * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) :=
          mul_le_mul_of_nonneg_left hμ_Pstar_bd (by positivity)
      _ = 4 * C_num * (14400 * 10 ^ 5 * 480) * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ 9) := by ring
      _ = 4 * C_num * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_num + 9) := by rw [← pow_add]
  have hoff_sa_div : ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ / |lamS₀ - lamA₀| ≤
      C_o2 * (a₀ + 1) ^ k_wn := by
    rw [hCo2]
    calc ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ / |lamS₀ - lamA₀|
        ≤ (C_wn * (a₀ + 1) ^ k_wn / Pstar a₀) / (1 / (4 * Pstar a₀)) :=
          div_le_div₀ (by positivity) hoff_sa (by positivity) hgap_simple
      _ = 4 * C_wn * (a₀ + 1) ^ k_wn := by field_simp [hPst_pos.ne']
  exact ⟨ha₀, Pr₀, R₀, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀,
    ha800, hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, hPμ₀_pos, hPr₀μ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀, hdistS₀, hdistA₀,
    HR₀, hU₀, hR₀d, hcpt₀, hS0, hSs, hSa, hrank_s, hrank_a,
    hφS₀_eig, hφS₀_n, hφS₀_star, hφS₀_f1, hφS₀_f2, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig, hψS₀_n, hψA₀_n, hφA₀_n,
    hPs₀_eq, hPa₀_eq, hP0_split, hleftS, hleftA,
    hSQ_op lamS₀ hlamS₀_le1, hSQ_op lamA₀ hlamA₀_le1, hright_S, hright_A, hoff_as_div, hoff_sa_div⟩

set_option maxHeartbeats 800000 in
/-- Abstract single-mode local `C¹` Riesz projection builder on `ball β₀ δ`, keeping all operators
completely opaque so `leftPertInt_C1`, `rank_one_eigen_C1`, and `central_proj_full_props` run
with minimal heartbeats. -/
private lemma central_proj_build_one_C1 {a₀ β₀ r δ_d : ℝ} {c z₀ : ℂ} (ha₀ : 0 < a₀)
    (hr : 0 < r) (hδ_d : 0 < δ_d)
    {L₀ : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {Tβ : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))}
    {L_dom : ℝ → dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {K_op Kd_op : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {lam_fn : ℝ → ℝ} {lam₀ : ℝ}
    {φ₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    {ψ₀ : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig L₀)
    (hS : sphere c r ⊆ nonEig L₀)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R₀ c r :
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 1)
    (hLdom_Tβ : ∀ t w, L_dom t w = Tβ t (dom0ToDom ha₀ w))
    (hK_eq : ∀ t g, K_op t g = Tβ t ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hK0 : K_op β₀ = 0)
    (hKd_ev : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t)
    (hKdc_ev : ∀ᶠ t in 𝓝 β₀, ContinuousAt Kd_op t)
    (hP₀_eq : ∀ g, rieszP R₀ c r g = ψ₀ g • (φ₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β₀ δ_d))
    (hlam_at : lam_fn β₀ = lam₀)
    (hdist₀ : dist (lam₀ : ℂ) c < r)
    (hne_eig : ∀ t ∈ ball β₀ δ_d, ∃ w : dom0Submodule ha₀,
      dom0Incl ha₀ w ≠ 0 ∧ L_dom t w = (lam_fn t : ℂ) • dom0Incl ha₀ w) :
    ∃ (δ : ℝ)
      (Pi_dom : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀),
      0 < δ ∧
      ContDiffOn ℝ 1 Pi_dom (ball β₀ δ) ∧
      (∀ t ∈ ball β₀ δ,
        (∀ g, Pi_dom t (dom0Incl ha₀ (Pi_dom t g)) = Pi_dom t g) ∧
        (∀ g, L_dom t (Pi_dom t g) = (lam_fn t : ℂ) • dom0Incl ha₀ (Pi_dom t g)) ∧
        (∀ w : dom0Submodule ha₀, Pi_dom t (L_dom t w) = (lam_fn t : ℂ) • Pi_dom t (dom0Incl ha₀ w)) ∧
        (∀ w : dom0Submodule ha₀, L_dom t w = (lam_fn t : ℂ) • dom0Incl ha₀ w →
          Pi_dom t (dom0Incl ha₀ w) = w) ∧
        Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_dom t)) :
          (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 1) ∧
      (∀ g, dom0Incl ha₀ (Pi_dom β₀ g) =
        ψ₀ g • (φ₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) := by
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  have hRc : ContinuousOn R₀ (sphere c r) := hR₀d.continuousOn.mono hS
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨R₀_dom, hR₀_dom⟩ : ∃ F : H₀ →L[ℂ] dom0Submodule ha₀,
      F = dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) := ⟨_, rfl⟩
  have hdom0Incl_R₀ : (dom0Incl ha₀).comp R₀_dom = R₀ z₀ := by
    rw [hR₀_dom, dom0Incl_comp_dom0Lift]
  obtain ⟨Pi_dom, hPi_def⟩ : ∃ F : ℝ → (H₀ →L[ℂ] dom0Submodule ha₀),
      F = fun t => R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ c r) := ⟨_, rfl⟩
  have hP_c1 := leftPertInt_C1 hr hGc hRc z₀ hK0 hKd_ev hKdc_ev
  obtain ⟨δ_c1, hδ_c1, hball_c1⟩ := Metric.eventually_nhds_iff.mp hP_c1
  have hfr_ev := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr hS hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  obtain ⟨δ_fr, hδ_fr, hball_fr⟩ := Metric.eventually_nhds_iff.mp hfr_ev
  obtain ⟨δ_e, hδ_e, μ, _, hμ_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr hS hrank hz₀ hK_eq hK0 hKd_ev hKdc_ev
  have hlam_ev : ∀ᶠ t in 𝓝 β₀, dist (lam_fn t : ℂ) c < r := by
    have hc : ContinuousAt (fun t => (lam_fn t : ℂ)) β₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hlam_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_d))).continuousAt)
    exact (continuousAt_id.dist continuousAt_const |>.comp hc).eventually
      (gt_mem_nhds (by change dist (lam_fn β₀ : ℂ) c < r; rw [hlam_at]; exact hdist₀))
  obtain ⟨δ_l, hδ_l, hball_l⟩ := Metric.eventually_nhds_iff.mp hlam_ev
  let δ : ℝ := min (min δ_c1 δ_fr) (min δ_e (min δ_l δ_d))
  have hδ : 0 < δ := lt_min (lt_min hδ_c1 hδ_fr) (lt_min hδ_e (lt_min hδ_l hδ_d))
  have hsub_c1 : ball β₀ δ ⊆ ball β₀ δ_c1 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub_fr : ball β₀ δ ⊆ ball β₀ δ_fr := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsub_e : ball β₀ δ ⊆ ball β₀ δ_e := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub_l : ball β₀ δ ⊆ ball β₀ δ_l :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hsub_d : ball β₀ δ ⊆ ball β₀ δ_d :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hPi_cd : ContDiffOn ℝ 1 Pi_dom (ball β₀ δ) := by
    rw [hPi_def]
    exact contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun t ht => hasDerivAt_comp_left_clm R₀_dom (hball_c1 (hsub_c1 ht)).1)
      (fun t ht => (continuousAt_comp_left_clm R₀_dom (hball_c1 (hsub_c1 ht)).2).continuousWithinAt)
  have hPi_at : ∀ g : H₀, dom0Incl ha₀ (Pi_dom β₀ g) = ψ₀ g • (φ₀ : H₀) := fun g => by
    have hcomp : (dom0Incl ha₀).comp (Pi_dom β₀) = rieszP (pertRes R₀ (K_op β₀) z₀) c r := by
      rw [hPi_def, rieszP_pert_rebase HR₀ hr hz₀ hS hRc (fun z _ => by simp [relComp, hK0])]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, hdom0Incl_R₀]; rfl
    have hbase : pertRes R₀ (K_op β₀) z₀ = R₀ := by funext z; simp [pertRes, relComp, hK0]
    have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) hcomp
    have h2 : dom0Incl ha₀ (Pi_dom β₀ g) = rieszP R₀ c r g := by
      simpa only [hbase, ContinuousLinearMap.comp_apply] using h1
    exact h2.trans (hP₀_eq g)
  refine ⟨δ, Pi_dom, hδ, hPi_cd, fun t ht => ?_, hPi_at⟩
  obtain ⟨_, hsub_t, hfr_t⟩ := hball_fr (hsub_fr ht)
  have hdist_t : dist (lam_fn t : ℂ) c < r := hball_l (hsub_l ht)
  obtain ⟨_, _, _, _, hμ_only⟩ := hμ_spec t (hsub_e ht)
  obtain ⟨w_ne, hw_ne, hw_eig⟩ := hne_eig t (hsub_d ht)
  have hTeig : Tβ t (dom0ToDom ha₀ w_ne) = (lam_fn t : ℂ) • (dom0ToDom ha₀ w_ne : H₀) := by
    rw [← hLdom_Tβ t]; exact hw_eig
  have hμ_eq : (lam_fn t : ℂ) = μ t := hμ_only (dom0ToDom ha₀ w_ne) (lam_fn t : ℂ) hw_ne hTeig hdist_t
  have hP_incl : (dom0Incl ha₀).comp (Pi_dom t) = rieszP (pertRes R₀ (K_op t) z₀) c r := by
    rw [hPi_def, rieszP_pert_rebase HR₀ hr hz₀ hS hRc (fun z hz => (hsub_t hz).2)]
    change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
    rw [← ContinuousLinearMap.comp_assoc, hdom0Incl_R₀]; rfl
  have hfr_eq : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ (K_op t) z₀) c r : H₀ →ₗ[ℂ] H₀)) = 1 :=
    hfr_t.trans hrank
  obtain ⟨hid, hri, hle, hfi⟩ := central_proj_full_props ha₀ (hLdom_Tβ t)
    HR₀ hU₀ hR₀d hcpt₀ hz₀ hr (hK_eq t) hsub_t hfr_eq hdist_t
    (fun w z hne hTw hdz => (hμ_only w z hne hTw hdz).trans hμ_eq.symm) hP_incl
  refine ⟨hid, hri, hle, hfi, ?_⟩; rw [hP_incl]; exact hfr_eq

set_option maxHeartbeats 3200000 in
/-- Pointwise local `C¹` builder for `Pi_s_dom`, `Pi_amp_dom`, `φ_amp_dom`, and `ℓ_amp` at a
fixed base parameter `β₀`, calling `central_proj_build_one_C1` twice. -/
private lemma central_proj_build_C1 {ν N₀ β_asm β₀ C_col : ℝ} {k_col : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hβ_asm_lt : β_asm < β₀)
    (hA_cd : ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (Ici β_asm))
    (hMu_cd : ContDiffOn ℝ 1 (ProfileC1.refMu K K' ν) (Ici β_asm))
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β_asm))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β_asm))
    {ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1} {Pr₀ Pr_d Pr_col : CoupledProfile}
    {δ_d δ_col : ℝ} (hδ_d : 0 < δ_d) (hδ_col : 0 < δ_col)
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))}
    {lamS₀ lamA₀ : ℝ} {φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    {ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ}
    {Pi_s_d : ℝ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀}
    {φ_a_d φ_col : ℝ → dom0Submodule ha₀}
    (hPE₀ : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hPμ₀ : Pr₀.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hPF₀ : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0))
    (hPE_d : Pr_d.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hPμ_d : Pr_d.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hPF_d : ∀ x, Pr_d.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0))
    (hPE_col : Pr_col.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hPμ_col : Pr_col.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hPF_col : ∀ x, Pr_col.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0))
    (hactS₀ : actualLamS K K' ν β₀ = lamS₀) (hactA₀ : actualLamA K K' ν N₀ β₀ = lamA₀)
    (hdistS₀ : dist (lamS₀ : ℂ) (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν) <
      (1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖)
    (hdistA₀ : dist (lamA₀ : ℂ) 0 < 2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β₀ ν).2.2.2.1 / 2))
    (HR₀ : IsResolventOn (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
      (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R₀)
    (hU₀ : IsOpen (nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
      (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
      (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hS0 : sphere (0 : ℂ) ((1 / 32 : ℝ) * (mZero K K' β₀ ν).2.2.2.1) ⊆
      nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hSs : sphere (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν)
        ((1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖) ⊆
      nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hSa : sphere (0 : ℂ) (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ /
        kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)) ⊆
      nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hrank_s : Module.finrank ℂ (LinearMap.range (rieszP R₀ (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν)
      ((1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖) :
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1)
    (hrank_a : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0
      (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)) :
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1)
    (hφA₀_0 : ouRep ha₀ (φA₀ : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)).1 0 = 1)
    (hψA₀_1 : ψA₀ (φA₀ : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) = 1)
    (hPs₀_eq : ∀ g, rieszP R₀ (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν)
      ((1 / 4 : ℝ) * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖) g = ψS₀ g • (φS₀ : _))
    (hPa₀_eq : ∀ g, rieszP R₀ 0 (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)) g = ψA₀ g • (φA₀ : _))
    (hlamS_cd_d : ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ_d))
    (hlamA_cd_d : ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ_d))
    (hPi_d_s : ∀ t ∈ ball β₀ δ_d,
      Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_d t)) :
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1 ∧
      ∀ g, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_d.Vm Pr_d.Bm
          (Pr_d.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr_d.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t (Pi_s_d t g) =
        (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (Pi_s_d t g))
    (hφa_d_props : ∀ t ∈ ball β₀ δ_d,
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_d.Vm Pr_d.Bm
        (Pr_d.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr_d.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t (φ_a_d t) =
        (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_a_d t) ∧
      dom0EvalU0 ha₀ (φ_a_d t) = 1)
    (hφcol_props : ∀ t ∈ ball β₀ δ_col,
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_col.Vm Pr_col.Bm
        (Pr_col.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr_col.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) t (φ_col t) =
        (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_col t) ∧
      dom0EvalU0 ha₀ (φ_col t) = 1)
    (hcol_bd : ‖dom0Incl ha₀ (β₀ • deriv φ_col β₀)‖ ≤ C_col * ((mZero K K' β₀ ν).2.2.2.1 + 1) ^ k_col) :
    ∃ (δ : ℝ)
      (Pi_s_dom Pi_amp_dom : ℝ →
        (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀)
      (φ_amp_dom : ℝ → dom0Submodule ha₀),
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
      let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
        (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      0 < δ ∧
      ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (ball β₀ δ) ∧
      ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) ∧
      ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) ∧
      (∀ t ∈ ball β₀ δ, HasDerivAt L_dom (physOpDomDeriv K K' ν ha₀ t) t) ∧
      ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
      ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
      ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
      (∀ t ∈ ball β₀ δ,
        (∀ g, Pi_s_dom t (dom0Incl ha₀ (Pi_s_dom t g)) = Pi_s_dom t g) ∧
        (∀ g, L_dom t (Pi_s_dom t g) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (Pi_s_dom t g)) ∧
        (∀ w : dom0Submodule ha₀, Pi_s_dom t (L_dom t w) =
          (actualLamS K K' ν t : ℂ) • Pi_s_dom t (dom0Incl ha₀ w)) ∧
        (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ w →
          Pi_s_dom t (dom0Incl ha₀ w) = w) ∧
        Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
        (∀ g, Pi_amp_dom t (dom0Incl ha₀ (Pi_amp_dom t g)) = Pi_amp_dom t g) ∧
        (∀ g, L_dom t (Pi_amp_dom t g) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (Pi_amp_dom t g)) ∧
        (∀ w : dom0Submodule ha₀, Pi_amp_dom t (L_dom t w) =
          (actualLamA K K' ν N₀ t : ℂ) • Pi_amp_dom t (dom0Incl ha₀ w)) ∧
        (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ w →
          Pi_amp_dom t (dom0Incl ha₀ w) = w) ∧
        Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
        L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
        dom0EvalU0 ha₀ (φ_amp_dom t) = 1) ∧
      (∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψS₀ g • (φS₀ : H₀)) ∧
      (∀ g, dom0Incl ha₀ (Pi_amp_dom β₀ g) = ψA₀ g • (φA₀ : H₀)) ∧
      φ_amp_dom β₀ = dom0OfDom ha₀ φA₀ ∧
      ‖dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have hLdom_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      ∀ t w, physOpDom K K' β₀ ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) t w = L_dom t w :=
    fun Q hQE hQμ hQF t w => by
      dsimp only [L_dom]
      rw [physOpDom_apply_eq_driftFamily, physOpDom_apply_eq_driftFamily]
      simp only [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
      have hce := CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
        (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) (dom0ToDom ha₀ w)
      exact congrArg (fun x => x - ((ProfileC1.refA K K' ν t - a₀ : ℝ) : ℂ) • dilProd ha₀ (dom0ToDom ha₀ w) +
        physMultPert K K' ν β₀ ha₀ t (dom0ToDom ha₀ w : H₀)) hce
  let r_0 : ℝ := (1 / 32 : ℝ) * a₀
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  have hr_0 : 0 < r_0 := by positivity
  have hr_s : 0 < r_s := by
    have : 0 < ‖pocketZ0 a₀ ν‖ := by
      rw [norm_pocketZ0 ha₀ hν2]; have := kumG_pos (show 0 < a₀ / 2 by positivity); positivity
    exact mul_pos (by norm_num) this
  have hN0_pos : 0 < N₀ := by linarith only [four_le_pocketN0, hN₀]
  have hr_a : 0 < r_a := div_pos (by positivity) (kumG_pos (by positivity))
  let z₀ : ℂ := (r_0 : ℂ)
  have hz₀ : z₀ ∈ nonEig L₀ := hS0 (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_0])
  obtain ⟨Tβ, hTβ_def⟩ : ∃ F : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀),
      F = driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) := ⟨_, rfl⟩
  have hLdom_Tβ : ∀ t w, L_dom t w = Tβ t (dom0ToDom ha₀ w) := fun t w => by
    rw [hTβ_def]; exact physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) t w
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  obtain ⟨K_op, hK_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun β => (-(ProfileC1.refA K K' ν β - a₀)) • L_dil + (physMultPert K K' ν β₀ ha₀ β) * R₀ z₀ := ⟨_, rfl⟩
  obtain ⟨Kd_op, hKd_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun β => (-(deriv (ProfileC1.refA K K' ν) β)) • L_dil + (physMultPertDeriv K K' ν ha₀ β) * R₀ z₀ := ⟨_, rfl⟩
  have hK_eq : ∀ β g, K_op β g = Tβ β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := fun β g => by
    rw [hK_def, hTβ_def]
    simp only [driftFamily, add_apply, smul_apply, hL_dil, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA K K' ν β - a₀)) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]; change _ + physMultPert K K' ν β₀ ha₀ β (R₀ z₀ g) = _; abel
  have hK0 : K_op β₀ = 0 := by
    apply ContinuousLinearMap.ext; intro g
    rw [hK_def]
    simp only [ProfileC1.refA, a₀, sub_self, neg_zero, zero_smul, physMultPert_self,
      zero_mul, add_zero, zero_apply]
  obtain ⟨_, hM_d⟩ := physMultPert_C1 ha₀ (β₀ := β₀) hMu_cd hE_cd hR_cd
  have hK_c1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt K_op (Kd_op β) β ∧ ContinuousAt Kd_op β := by
    rw [hK_def, hKd_def]
    filter_upwards [isOpen_Ioi.mem_nhds hβ_asm_lt] with β hβ
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β) β :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA K K' ν)) β :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO hβ
    exact ⟨(((hdA.sub_const a₀).neg).smul_const L_dil).add ((hM_d β hβ).1.mul_const (R₀ z₀)),
      (hcA'.neg.smul continuousAt_const).add ((hM_d β hβ).2.mul continuousAt_const)⟩
  have hKd_ev : ∀ᶠ β in 𝓝 β₀, HasDerivAt K_op (Kd_op β) β := hK_c1.mono fun _ h => h.1
  have hKdc_ev : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd_op β := hK_c1.mono fun _ h => h.2
  have hne_s : ∀ t ∈ ball β₀ δ_d, ∃ w : dom0Submodule ha₀,
      dom0Incl ha₀ w ≠ 0 ∧ L_dom t w = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ w := fun t ht => by
    have hfr_d := (hPi_d_s t ht).1
    have hne : ∃ g : H₀, dom0Incl ha₀ (Pi_s_d t g) ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : LinearMap.range (((dom0Incl ha₀).comp (Pi_s_d t)) : H₀ →ₗ[ℂ] H₀) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨g, rfl⟩; exact hall g
      rw [hbot, finrank_bot] at hfr_d; exact zero_ne_one hfr_d
    obtain ⟨g, hg⟩ := hne
    refine ⟨Pi_s_d t g, hg, ?_⟩
    have h1 := (hPi_d_s t ht).2 g
    rwa [hLdom_eq_of Pr_d hPE_d hPμ_d hPF_d t (Pi_s_d t g)] at h1
  have hne_a : ∀ t ∈ ball β₀ δ_d, ∃ w : dom0Submodule ha₀,
      dom0Incl ha₀ w ≠ 0 ∧ L_dom t w = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ w := fun t ht => by
    refine ⟨φ_a_d t, ?_, ?_⟩
    · intro h0
      have h1 := (hφa_d_props t ht).2
      rw [dom0EvalU0_apply, h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at h1
      exact zero_ne_one h1
    · have h1 := (hφa_d_props t ht).1
      rwa [hLdom_eq_of Pr_d hPE_d hPμ_d hPF_d t (φ_a_d t)] at h1
  obtain ⟨δ_s, Pi_s_dom, hδ_s, hPs_cd_s, hPs_full_s, hPs_at_β₀⟩ :=
    central_proj_build_one_C1 ha₀ hr_s hδ_d HR₀ hU₀ hR₀d hcpt₀ hz₀ hSs hrank_s
      hLdom_Tβ hK_eq hK0 hKd_ev hKdc_ev hPs₀_eq hlamS_cd_d hactS₀ hdistS₀ hne_s
  obtain ⟨δ_a, Pi_amp_dom, hδ_a, hPa_cd_a, hPa_full_a, hPa_at_β₀⟩ :=
    central_proj_build_one_C1 ha₀ hr_a hδ_d HR₀ hU₀ hR₀d hcpt₀ hz₀ hSa hrank_a
      hLdom_Tβ hK_eq hK0 hKd_ev hKdc_ev hPa₀_eq hlamA_cd_d hactA₀ hdistA₀ hne_a
  have heval_base : dom0EvalU0 ha₀ (Pi_amp_dom β₀ (φA₀ : H₀)) = 1 := by
    rw [dom0EvalU0_apply, hPa_at_β₀ (φA₀ : H₀), hψA₀_1, one_smul]; exact hφA₀_0
  have hsec_cd_a : ContDiffOn ℝ 1 (fun t => Pi_amp_dom t (φA₀ : H₀)) (ball β₀ δ_a) :=
    contDiffOn_apply_clm (φA₀ : H₀) hPa_cd_a
  have hden_cd_a : ContDiffOn ℝ 1 (fun t => dom0EvalU0 ha₀ (Pi_amp_dom t (φA₀ : H₀))) (ball β₀ δ_a) :=
    contDiffOn_clm_map (dom0EvalU0 ha₀) hsec_cd_a
  have heval_ne : ∀ᶠ t in 𝓝 β₀, dom0EvalU0 ha₀ (Pi_amp_dom t (φA₀ : H₀)) ≠ 0 := by
    have hc := (hden_cd_a.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_a))).continuousAt
    refine hc.eventually_ne ?_; rw [heval_base]; exact one_ne_zero
  obtain ⟨δ_ev, hδ_ev, hball_ev⟩ := Metric.eventually_nhds_iff.mp heval_ne
  obtain ⟨δ_asm, hδ_asm, hball_asm⟩ := Metric.eventually_nhds_iff.mp (isOpen_Ioi.mem_nhds (show β₀ ∈ Ioi β_asm from hβ_asm_lt))
  let δ : ℝ := min (min δ_s δ_a) (min (min δ_ev δ_asm) (min δ_d δ_col))
  have hδ : 0 < δ := lt_min (lt_min hδ_s hδ_a) (lt_min (lt_min hδ_ev hδ_asm) (lt_min hδ_d hδ_col))
  have hsub_s : ball β₀ δ ⊆ ball β₀ δ_s := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub_a : ball β₀ δ ⊆ ball β₀ δ_a := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsub_ev : ball β₀ δ ⊆ ball β₀ δ_ev :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hsub_asm : ball β₀ δ ⊆ Ioi β_asm := fun t ht =>
    hball_asm (Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) ht)
  have hsub_d : ball β₀ δ ⊆ ball β₀ δ_d :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hsub_col : ball β₀ δ ⊆ ball β₀ δ_col :=
    Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨_, hOp_d⟩ := physOpDom_C1 ha₀ (β₀ := β₀) hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
    hA_cd hMu_cd hE_cd hR_cd
  obtain ⟨φ_amp_dom, hφa_def⟩ : ∃ f : ℝ → dom0Submodule ha₀,
      f = fun t => (dom0EvalU0 ha₀ (Pi_amp_dom t (φA₀ : H₀)))⁻¹ • Pi_amp_dom t (φA₀ : H₀) := ⟨_, rfl⟩
  have hφ_amp_cd : ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) := by
    rw [hφa_def]
    exact ((hden_cd_a.mono hsub_a).inv fun t ht => hball_ev (hsub_ev ht)).smul (hsec_cd_a.mono hsub_a)
  have hφ_amp_props : ∀ t ∈ ball β₀ δ,
      L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
      dom0EvalU0 ha₀ (φ_amp_dom t) = 1 := fun t ht => by
    have hne : dom0EvalU0 ha₀ (Pi_amp_dom t (φA₀ : H₀)) ≠ 0 := hball_ev (hsub_ev ht)
    rw [hφa_def]
    exact ⟨by rw [map_smul, (hPa_full_a t (hsub_a ht)).2.1 (φA₀ : H₀), map_smul, smul_comm],
      by simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]⟩
  have hφ_amp_at_β₀ : φ_amp_dom β₀ = dom0OfDom ha₀ φA₀ := by
    apply dom0Incl_injective ha₀
    rw [hφa_def]
    simp only [heval_base, inv_one, one_smul, hPa_at_β₀ (φA₀ : H₀), hψA₀_1, dom0Incl_dom0OfDom]
  have hφ_eq_col : ∀ t ∈ ball β₀ δ, φ_amp_dom t = φ_col t := fun t ht => by
    have heig_col : L_dom t (φ_col t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_col t) := by
      have h1 := (hφcol_props t (hsub_col ht)).1
      rw [hLdom_eq_of Pr_col hPE_col hPμ_col hPF_col t (φ_col t)] at h1; exact h1
    have hfix_col : Pi_amp_dom t (dom0Incl ha₀ (φ_col t)) = φ_col t :=
      (hPa_full_a t (hsub_a ht)).2.2.2.1 _ heig_col
    have hne : dom0Incl ha₀ (φ_amp_dom t) ≠ 0 := by
      intro h0
      have h1 := (hφ_amp_props t ht).2; rw [dom0EvalU0_apply, h0, Prod.fst_zero,
        CentralSp.ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1
    have hmem_a : dom0Incl ha₀ (φ_amp_dom t) ∈
        LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀) :=
      ⟨dom0Incl ha₀ (φ_amp_dom t), by
        change dom0Incl ha₀ (Pi_amp_dom t (dom0Incl ha₀ (φ_amp_dom t))) = _
        rw [(hPa_full_a t (hsub_a ht)).2.2.2.1 _ (hφ_amp_props t ht).1]⟩
    have hmem_c : dom0Incl ha₀ (φ_col t) ∈
        LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀) :=
      ⟨dom0Incl ha₀ (φ_col t), by
        change dom0Incl ha₀ (Pi_amp_dom t (dom0Incl ha₀ (φ_col t))) = _; rw [hfix_col]⟩
    let V := LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀)
    have hneV : (⟨dom0Incl ha₀ (φ_amp_dom t), hmem_a⟩ : V) ≠ 0 :=
      fun h0 => hne (congrArg Subtype.val h0)
    obtain ⟨c, hcV⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp
      (hPa_full_a t (hsub_a ht)).2.2.2.2 ⟨dom0Incl ha₀ (φ_col t), hmem_c⟩
    have hc : c • dom0Incl ha₀ (φ_amp_dom t) = dom0Incl ha₀ (φ_col t) := congrArg Subtype.val hcV
    have hdom_eq : c • φ_amp_dom t = φ_col t := dom0Incl_injective ha₀ (by rw [map_smul]; exact hc)
    have hc1 : c = 1 := by
      have h1 := congrArg (dom0EvalU0 ha₀) hdom_eq
      rw [map_smul, smul_eq_mul, (hφ_amp_props t ht).2, (hφcol_props t (hsub_col ht)).2, mul_one] at h1
      exact h1
    rw [hc1, one_smul] at hdom_eq; exact hdom_eq
  have hcol_bd₀ : ‖dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col := by
    have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    have hderiv_eq : deriv φ_amp_dom β₀ = deriv φ_col β₀ :=
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds hφ_eq_col)
    rw [hderiv_eq]; exact hcol_bd
  exact ⟨δ, Pi_s_dom, Pi_amp_dom, φ_amp_dom, hδ,
    hA_cd.mono (hsub_asm.trans Ioi_subset_Ici_self), hlamS_cd_d.mono hsub_d, hlamA_cd_d.mono hsub_d,
    fun t ht => hOp_d t (hsub_asm ht), hPs_cd_s.mono hsub_s, hPa_cd_a.mono hsub_a, hφ_amp_cd,
    fun t ht => ⟨(hPs_full_s t (hsub_s ht)).1, (hPs_full_s t (hsub_s ht)).2.1,
      (hPs_full_s t (hsub_s ht)).2.2.1, (hPs_full_s t (hsub_s ht)).2.2.2.1,
      (hPs_full_s t (hsub_s ht)).2.2.2.2,
      (hPa_full_a t (hsub_a ht)).1, (hPa_full_a t (hsub_a ht)).2.1,
      (hPa_full_a t (hsub_a ht)).2.2.1, (hPa_full_a t (hsub_a ht)).2.2.2.1,
      (hPa_full_a t (hsub_a ht)).2.2.2.2,
      (hφ_amp_props t ht).1, (hφ_amp_props t ht).2⟩,
    hPs_at_β₀, hPa_at_β₀, hφ_amp_at_β₀, hcol_bd₀⟩

/-- **Abstract physical row derivative identity (`centralgraphv4:rowformula`)**: for any `C¹`
rank-1 projection `Pi_dom : ℝ → H →L[ℂ] D`, `C¹` section `φ_dom : ℝ → D`, and `C¹` dual row
`ψ_fn : ℝ → H →L[ℂ] ℂ` satisfying `ψ_fn t (incl (Pi_dom t g)) = ψ_fn t g` and
`ψ_fn t (incl (φ_dom t)) = 1` on `ball β δ`, with `incl (Pi_dom β g) = ψ₀ g • φ₀`,
`incl (φ_dom β) = φ₀`, and `ψ_fn β = ψ₀`, we have:
1. `(β • deriv ψ_fn β) φ₀ + ψ₀ (incl (β • deriv φ_dom β)) = 0`,
2. `∀ g, (β • deriv ψ_fn β) g = ψ₀ ((β • deriv (fun t => incl.comp (Pi_dom t)) β) g) -
     ψ₀ g * ψ₀ (incl (β • deriv φ_dom β))`,
3. `‖β • deriv ψ_fn β‖ ≤ ‖ψ₀‖ * ‖β • deriv (fun t => incl.comp (Pi_dom t)) β‖ +
     ‖ψ₀‖ * ‖ψ₀ (incl (β • deriv φ_dom β))‖`. -/
lemma phys_row_deriv_identity_and_bound
    {H D : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {β δ : ℝ} (hδ : 0 < δ) (incl : D →L[ℂ] H)
    {Pi_dom : ℝ → H →L[ℂ] D} {φ_dom : ℝ → D} {ψ_fn : ℝ → H →L[ℂ] ℂ}
    {φ₀ : H} {ψ₀ : H →L[ℂ] ℂ}
    (hPi_cd : ContDiffOn ℝ 1 Pi_dom (ball β δ))
    (hφ_cd : ContDiffOn ℝ 1 φ_dom (ball β δ))
    (hψ_cd : ContDiffOn ℝ 1 ψ_fn (ball β δ))
    (hψ_proj : ∀ t ∈ ball β δ, ∀ g : H, ψ_fn t (incl (Pi_dom t g)) = ψ_fn t g)
    (hψ_norm : ∀ t ∈ ball β δ, ψ_fn t (incl (φ_dom t)) = 1)
    (hPi_at : ∀ g : H, incl (Pi_dom β g) = ψ₀ g • φ₀)
    (hφ_at : incl (φ_dom β) = φ₀) (hψ_at : ψ_fn β = ψ₀) :
    ((β • deriv ψ_fn β) φ₀ + ψ₀ (incl (β • deriv φ_dom β)) = 0) ∧
    (∀ g : H, (β • deriv ψ_fn β) g =
      ψ₀ ((β • deriv (fun t => incl.comp (Pi_dom t)) β) g) -
        ψ₀ g * ψ₀ (incl (β • deriv φ_dom β))) ∧
    ‖β • deriv ψ_fn β‖ ≤
      ‖ψ₀‖ * ‖β • deriv (fun t => incl.comp (Pi_dom t)) β‖ +
        ‖ψ₀‖ * ‖ψ₀ (incl (β • deriv φ_dom β))‖ := by
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_ψ : HasDerivAt ψ_fn (deriv ψ_fn β) β :=
    ((hψ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_Pi : HasDerivAt Pi_dom (deriv Pi_dom β) β :=
    ((hPi_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_PiH : HasDerivAt (fun t => incl.comp (Pi_dom t)) (incl.comp (deriv Pi_dom β)) β :=
    hasDerivAt_comp_left_clm incl hd_Pi
  have hderiv_PiH : deriv (fun t => incl.comp (Pi_dom t)) β = incl.comp (deriv Pi_dom β) := hd_PiH.deriv
  have hd_φ : HasDerivAt φ_dom (deriv φ_dom β) β :=
    ((hφ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_φH : HasDerivAt (fun t => incl (φ_dom t)) (incl (deriv φ_dom β)) β :=
    (incl.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φ
  have hcancel : (β • deriv ψ_fn β) φ₀ + ψ₀ (incl (β • deriv φ_dom β)) = 0 := by
    have hd_pair := hasDerivAt_clm_apply_clm hd_ψ hd_φH
    have hev1 : (fun t => ψ_fn t (incl (φ_dom t))) =ᶠ[𝓝 β] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem hnhds hψ_norm
    have hraw := (hd_pair.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const β (1 : ℂ))
    rw [hφ_at, hψ_at] at hraw
    have h1 := congrArg (β • ·) hraw
    rw [smul_add, smul_zero, ← ψ₀.map_smul_of_tower, ← incl.map_smul_of_tower] at h1
    exact h1
  have hdiag : (β • deriv ψ_fn β) φ₀ = -ψ₀ (incl (β • deriv φ_dom β)) :=
    eq_neg_of_add_eq_zero_left hcancel
  have hrow_id : ∀ g : H, (β • deriv ψ_fn β) g =
      ψ₀ ((β • deriv (fun t => incl.comp (Pi_dom t)) β) g) -
        ψ₀ g * ψ₀ (incl (β • deriv φ_dom β)) := fun g => by
    have hd_Pig : HasDerivAt (fun t => incl (Pi_dom t g)) (incl (deriv Pi_dom β g)) β :=
      (incl.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β
        (hasDerivAt_clm_apply_clm hd_Pi (hasDerivAt_const β g) |>.congr_deriv (by simp))
    have hd_lhs := hasDerivAt_clm_apply_clm hd_ψ hd_Pig
    have hd_rhs : HasDerivAt (fun t => ψ_fn t g) (deriv ψ_fn β g) β :=
      (hasDerivAt_clm_apply_clm hd_ψ (hasDerivAt_const β g)).congr_deriv (by simp)
    have hev : (fun t => ψ_fn t (incl (Pi_dom t g))) =ᶠ[𝓝 β] fun t => ψ_fn t g :=
      Filter.eventually_of_mem hnhds fun t ht => hψ_proj t ht g
    have hraw := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    rw [hPi_at g, map_smul, hψ_at] at hraw
    have h1 := congrArg (β • ·) hraw
    have h2 : β • (ψ₀ g • deriv ψ_fn β φ₀) = ψ₀ g * (β • deriv ψ_fn β) φ₀ := by
      rw [smul_comm]; rfl
    have h3 : β • ψ₀ (incl (deriv Pi_dom β g)) =
        ψ₀ ((β • deriv (fun t => incl.comp (Pi_dom t)) β) g) := by
      rw [hderiv_PiH]
      change β • ψ₀ (incl (deriv Pi_dom β g)) = ψ₀ (β • incl (deriv Pi_dom β g))
      rw [ψ₀.map_smul_of_tower]
    rw [smul_add, h2, h3, hdiag] at h1
    change _ = (β • deriv ψ_fn β) g at h1
    rw [← h1]; ring
  refine ⟨hcancel, hrow_id, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_⟩
  rw [hrow_id g]
  have h1 : ‖ψ₀ ((β • deriv (fun t => incl.comp (Pi_dom t)) β) g)‖ ≤
      ‖ψ₀‖ * ‖β • deriv (fun t => incl.comp (Pi_dom t)) β‖ * ‖g‖ := by
    calc ‖ψ₀ _‖ ≤ ‖ψ₀‖ * ‖(β • deriv (fun t => incl.comp (Pi_dom t)) β) g‖ := ψ₀.le_opNorm _
      _ ≤ ‖ψ₀‖ * (‖β • deriv (fun t => incl.comp (Pi_dom t)) β‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((β • deriv (fun t => incl.comp (Pi_dom t)) β).le_opNorm g) (norm_nonneg _)
      _ = _ := by ring
  have h2 : ‖ψ₀ g * ψ₀ (incl (β • deriv φ_dom β))‖ ≤
      ‖ψ₀‖ * ‖ψ₀ (incl (β • deriv φ_dom β))‖ * ‖g‖ := by
    rw [norm_mul]
    calc ‖ψ₀ g‖ * ‖ψ₀ (incl (β • deriv φ_dom β))‖
        ≤ (‖ψ₀‖ * ‖g‖) * ‖ψ₀ (incl (β • deriv φ_dom β))‖ :=
          mul_le_mul_of_nonneg_right (ψ₀.le_opNorm g) (norm_nonneg _)
      _ = _ := by ring
  exact (norm_sub_le _ _).trans (by linarith only [h1, h2])

set_option maxHeartbeats 3600000 in
/-- **Quantitative projection and physical row derivative bounds for the constructed family**
(`centralgraphv4:projections` + `centralgraphv4:rows`): constructs locally `C¹` central Riesz
projections `Pi_s_dom, Pi_amp_dom : ℝ → (𝓗₀ →L[ℂ] 𝒟₀)`, core-normalized amplitude column
`φ_amp_dom`, and physical dual row `ℓ_amp(t) = (dom0EvalU0 ha₀).comp (Pi_amp_dom t)` on an open
ball `ball β₀ δ`, proving ALL spectral equations, idempotency, base-point identifications,
`formNormSq` bounds on `φS₀`, and polynomial operator-norm derivative bounds
`‖β₀ • deriv ((dom0Incl ha₀).comp ∘ Pi_i) β₀‖ ≤ C_proj (a₀ + 1)^k_proj` (`i ∈ {s, amp}`) and
`‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row (a₀ + 1)^k_row`. -/
theorem central_proj_deriv_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_proj C_row C_col Kw KN N_D : ℝ) (k_proj k_row k_col : ℕ),
      0 ≤ C_proj ∧ 0 ≤ C_row ∧ 0 ≤ C_col ∧ 0 ≤ Kw ∧ 0 ≤ KN ∧ 0 ≤ N_D ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (δ : ℝ)
          (Pi_s_dom Pi_amp_dom : ℝ →
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀)
          (φ_amp_dom : ℝ → dom0Submodule ha₀)
          (lamS₀ lamA₀ : ℝ)
          (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
          0 < δ ∧ 800 ≤ a₀ ∧
          Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
          Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
          (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
          Continuous Pr₀.E ∧ Continuous Pr₀.F ∧
          0 < Pr₀.μ ∧ Pr₀.μ ≤ 1 ∧
          lamS₀ < 0 ∧ |lamS₀| ≤ 1 ∧ 0 < lamA₀ ∧ |lamA₀| ≤ 1 ∧ lamS₀ ≠ lamA₀ ∧
          actualLamS K K' ν β₀ = lamS₀ ∧ actualLamA K K' ν N₀ β₀ = lamA₀ ∧
          coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) ∧
          ‖(φS₀ : H₀)‖ = 1 ∧ star (φS₀ : H₀) = φS₀ ∧
          formNormSq ha₀ (φS₀ : H₀).1 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          formNormSq ha₀ (φS₀ : H₀).2 ≤ (N_D * (a₀ + 1) ^ 17) ^ 2 ∧
          coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) ∧
          ouRep ha₀ (φA₀ : H₀).1 0 = 1 ∧ star (φA₀ : H₀) = φA₀ ∧
          ψS₀ (φS₀ : H₀) = 1 ∧ ψS₀ (φA₀ : H₀) = 0 ∧ ψA₀ (φS₀ : H₀) = 0 ∧ ψA₀ (φA₀ : H₀) = 1 ∧
          ‖ψS₀‖ ≤ Kw * (a₀ + 1) ^ 18 ∧ ‖ψA₀‖ ≤ KN * (a₀ + 1) ^ 19 ∧ ‖(φA₀ : H₀)‖ ≤ KN * (a₀ + 1) ^ 2 ∧
          ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (ball β₀ δ) ∧
          ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) ∧
          ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) ∧
          (∀ t ∈ ball β₀ δ, HasDerivAt L_dom (physOpDomDeriv K K' ν ha₀ t) t) ∧
          ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
          ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) ∧
          (∀ t ∈ ball β₀ δ,
            (∀ g, Pi_s_dom t (dom0Incl ha₀ (Pi_s_dom t g)) = Pi_s_dom t g) ∧
            (∀ g, L_dom t (Pi_s_dom t g) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (Pi_s_dom t g)) ∧
            (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ w →
              Pi_s_dom t (dom0Incl ha₀ w) = w) ∧
            Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
            (∀ g, Pi_amp_dom t (dom0Incl ha₀ (Pi_amp_dom t g)) = Pi_amp_dom t g) ∧
            (∀ g, L_dom t (Pi_amp_dom t g) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (Pi_amp_dom t g)) ∧
            (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ w →
              Pi_amp_dom t (dom0Incl ha₀ w) = w) ∧
            Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
            L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
            dom0EvalU0 ha₀ (φ_amp_dom t) = 1) ∧
          (∀ g, dom0Incl ha₀ (Pi_s_dom β₀ g) = ψS₀ g • (φS₀ : H₀)) ∧
          (∀ g, dom0Incl ha₀ (Pi_amp_dom β₀ g) = ψA₀ g • (φA₀ : H₀)) ∧
          φ_amp_dom β₀ = dom0OfDom ha₀ φA₀ ∧
          ℓ_amp β₀ = ψA₀ ∧
          ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col ∧
          ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
            ψS₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) ∧
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
            ψA₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_left, C_SQ, C_rS, C_rA, C_o1, C_o2, Kw, KN, N_D,
    k_left, k_SQ, k_rS, k_rA, k_o1, k_o2,
    hCl0, hCSQ0, hCrS0, hCrA0, hCo10, hCo20, hKw0, hKN0, hND0, β_base, hbase⟩ :=
    central_proj_base_data hF hν1 hν2 hN₀
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨C_col, k_col, hCcol0, β_col, hcol⟩ := ampdiagv4_column_family hF hν1 hν2 hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, _, _⟩ := hasm_all ν hνI
  obtain ⟨C_pS, hCpS⟩ : ∃ x : ℝ, x = Kw * C_rS + Kw * C_o1 * KN + C_left * C_SQ * 1 + KN * C_o2 * 1 := ⟨_, rfl⟩
  obtain ⟨k_pS, hkpS⟩ : ∃ k : ℕ, k = max (max (18 + k_rS) (18 + k_o1 + 2)) (max (k_left + k_SQ) (19 + k_o2)) := ⟨_, rfl⟩
  obtain ⟨C_pA, hCpA⟩ : ∃ x : ℝ, x = KN * C_rA + KN * C_o2 * 1 + C_left * C_SQ * KN + Kw * C_o1 * KN := ⟨_, rfl⟩
  obtain ⟨k_pA, hkpA⟩ : ∃ k : ℕ, k = max (max (19 + k_rA) (19 + k_o2)) (max (k_left + k_SQ + 2) (18 + k_o1 + 2)) := ⟨_, rfl⟩
  obtain ⟨C_proj, hCproj⟩ : ∃ x : ℝ, x = max C_pS C_pA := ⟨_, rfl⟩
  obtain ⟨k_proj, hkproj⟩ : ∃ k : ℕ, k = max k_pS k_pA := ⟨_, rfl⟩
  obtain ⟨C_row, hCrow⟩ : ∃ x : ℝ, x = KN * C_proj + KN * KN * C_col := ⟨_, rfl⟩
  obtain ⟨k_row, hkrow⟩ : ∃ k : ℕ, k = max (19 + k_proj) (19 + 19 + k_col) := ⟨_, rfl⟩
  have hCpS0 : 0 ≤ C_pS := by rw [hCpS]; positivity
  have hCpA0 : 0 ≤ C_pA := by rw [hCpA]; positivity
  have hCproj0 : 0 ≤ C_proj := by rw [hCproj]; positivity
  have hCrow0 : 0 ≤ C_row := by rw [hCrow]; positivity
  refine ⟨C_proj, C_row, C_col, Kw, KN, N_D, k_proj, k_row, k_col,
    hCproj0, hCrow0, hCcol0, hKw0, hKN0, hND0,
    max (max β_base β_dom) (max β_col (β_asm + 1)), fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_base, hβ_dom⟩, hβ_col, hβ_asm⟩ := hβ₀
  have hβ_asm_lt : β_asm < β₀ := by linarith only [hβ_asm]
  obtain ⟨ha₀, Pr₀, R₀, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀,
    ha800, hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, hPμ₀_pos, hPr₀μ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀, hdistS₀, hdistA₀,
    HR₀, hU₀, hR₀d, hcpt₀, hS0, hSs, hSa, hrank_s, hrank_a,
    hφS₀_eig, hφS₀_n, hφS₀_star, hφS₀_f1, hφS₀_f2, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig, hψS₀_n, hψA₀_n, hφA₀_n,
    hPs₀_eq, hPa₀_eq, hP0_split, hleftS, hleftA,
    hSQ_op_S, hSQ_op_A, hright_S, hright_A, hoff_as_div, hoff_sa_div⟩ := hbase β₀ hβ_base
  obtain ⟨_, Pr_d, δ_d, _, Pi_s_d, _, φ_a_d, hδ_d, hPE_d, hPμ_d, hPF_d,
    _, _, _, _, _, hPi_d_props, _, hlamS_cd_d, hlamA_cd_d, _, hφa_d_props⟩ := hdom β₀ hβ_dom
  obtain ⟨_, Pr_col, δ_col, _, φ_col, _, _, _, _, _,
    hδ_col, hPE_col, hPμ_col, hPF_col, _, _, _, _, _, hφcol_props, _, _, _, _, _, _, _,
    hcol_bd, _, _, _⟩ := hcol β₀ hβ_col
  obtain ⟨δ, Pi_s_dom, Pi_amp_dom, φ_amp_dom, hδ, hA_cd_b, hlamS_cd, hlamA_cd,
    hOp_d_b, hPs_cd, hPa_cd, hφ_amp_cd, hball_props,
    hPs_at_β₀, hPa_at_β₀, hφ_amp_at_β₀, hcol_bd₀⟩ :=
    central_proj_build_C1 hν1 hν2 hN₀ hβ_asm_lt hA_cd hMu_cd hE_cd hR_cd
      hδ_d hδ_col hPE₀ hPμ₀ hPF₀ hPE_d hPμ_d hPF_d hPE_col hPμ_col hPF_col
      hactS₀ hactA₀ hdistS₀ hdistA₀ HR₀ hU₀ hR₀d hcpt₀ hS0 hSs hSa hrank_s hrank_a
      hφA₀_0 hψA₀_1 hPs₀_eq hPa₀_eq hlamS_cd_d hlamA_cd_d
      (fun t ht => ⟨(hPi_d_props t ht).1, (hPi_d_props t ht).2.2.1⟩)
      (fun t ht => ⟨(hφa_d_props t ht).1, (hφa_d_props t ht).2.1⟩)
      (fun t ht => ⟨(hφcol_props t ht).1, (hφcol_props t ht).2.2⟩) hcol_bd
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r_0 : ℝ := (1 / 32 : ℝ) * a₀
  have hr_0 : 0 < r_0 := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hRc_0 : ContinuousOn R₀ (sphere 0 r_0) := hR₀d.continuousOn.mono hS0
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
  let compEval : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
    ({ toFun := fun T => (dom0EvalU0 ha₀).comp T
       map_add' := fun S T => ContinuousLinearMap.comp_add _ S T
       map_smul' := fun r T => ContinuousLinearMap.ext fun g => by
         change dom0EvalU0 ha₀ (r • T g) = r • dom0EvalU0 ha₀ (T g)
         exact (dom0EvalU0 ha₀).map_smul_of_tower r (T g) } :
      (H₀ →L[ℂ] dom0Submodule ha₀) →ₗ[ℝ] (H₀ →L[ℂ] ℂ)).mkContinuous
      ‖dom0EvalU0 ha₀‖ fun T => ContinuousLinearMap.opNorm_comp_le _ T
  have hℓ_cd : ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) := by
    change ContDiffOn ℝ 1 (⇑compEval ∘ Pi_amp_dom) (ball β₀ δ)
    exact compEval.contDiff.comp_contDiffOn hPa_cd
  have hℓ_at_β₀ : ℓ_amp β₀ = ψA₀ := by
    apply ContinuousLinearMap.ext; intro g
    change ouRep ha₀ (dom0Incl ha₀ (Pi_amp_dom β₀ g)).1 0 = ψA₀ g
    rw [hPa_at_β₀ g, Prod.smul_fst]
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
    rw [ouRep_smul_of_mem ha₀ (ψA₀ g) hfm (smul_mem_formDomain ha₀ (ψA₀ g) hfm) le_rfl, hφA₀_0, mul_one]
  have hL_at_β₀ : ∀ w : dom0Submodule ha₀, L_dom β₀ w = L₀ (dom0ToDom ha₀ w) := fun w => by
    dsimp only [L_dom]
    rw [physOpDom_apply_eq_driftFamily]
    simp only [driftFamily, ProfileC1.refA, sub_self, Complex.ofReal_zero, zero_smul, sub_zero,
      physMultPert_self, LinearMap.add_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
      zero_apply, add_zero]
    rfl
  have hdistS_0 : dist (lamS₀ : ℂ) 0 < r_0 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; simp only [r_0]; linarith only [hlamS₀_le1, ha800]
  have hdistA_0 : dist (lamA₀ : ℂ) 0 < r_0 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; simp only [r_0]; linarith only [hlamA₀_le1, ha800]
  have hSQ_kill_S : cauchyRes R₀ 0 r_0 (lamS₀ : ℂ) (φS₀ : H₀) = 0 :=
    cauchyRes_apply_eigen HR₀ hr_0 hS0 hRc_0 hdistS_0 hdistS_0 φS₀ hφS₀_eig
  have hSQ_kill_A : cauchyRes R₀ 0 r_0 (lamA₀ : ℂ) (φA₀ : H₀) = 0 :=
    cauchyRes_apply_eigen HR₀ hr_0 hS0 hRc_0 hdistA_0 hdistA_0 φA₀ hφA₀_eig
  have hderiv_Ps : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_s_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    have hraw := central_proj_deriv_block_at ha₀ hδ hr_0 L₀ (hOp_d_b β₀ (Metric.mem_ball_self hδ)) hL_at_β₀ hPs_cd
      hlamS_cd hactS₀
      (fun t ht => (hball_props t ht).1) (fun t ht => (hball_props t ht).2.1)
      (fun t ht => (hball_props t ht).2.2.1)
      HR₀ hS0 hRc_0 (by simp only [r_0]; linarith only [hlamS₀_le1, ha800]) hlam_ne hPs_at_β₀ hP0_split
      hφS₀_eig hφA₀_eig hψS₀_eig hψA₀_eig hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hSQ_kill_S
      hleftS hright_S hSQ_op_S hoff_as_div hoff_sa_div
      hψS₀_n hψA₀_n hφS₀_n.le hφA₀_n
    have h1 : Kw * (a₀ + 1) ^ 18 * (C_rS * (a₀ + 1) ^ k_rS) ≤ Kw * C_rS * (a₀ + 1) ^ k_pS := by
      have hp : (a₀ + 1) ^ (18 + k_rS) ≤ (a₀ + 1) ^ k_pS :=
        pow_le_pow_right₀ ha1 (by rw [hkpS]; exact (le_max_left _ _).trans (le_max_left _ _))
      calc _ = Kw * C_rS * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ k_rS) := by ring
        _ = Kw * C_rS * (a₀ + 1) ^ (18 + k_rS) := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h2 : Kw * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN * (a₀ + 1) ^ 2) ≤
        Kw * C_o1 * KN * (a₀ + 1) ^ k_pS := by
      have hp : (a₀ + 1) ^ (18 + k_o1 + 2) ≤ (a₀ + 1) ^ k_pS :=
        pow_le_pow_right₀ ha1 (by rw [hkpS]; exact (le_max_right _ _).trans (le_max_left _ _))
      calc _ = Kw * C_o1 * KN * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ k_o1 * (a₀ + 1) ^ 2) := by ring
        _ = Kw * C_o1 * KN * (a₀ + 1) ^ (18 + k_o1 + 2) := by rw [← pow_add, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h3 : C_left * (a₀ + 1) ^ k_left * (C_SQ * (a₀ + 1) ^ k_SQ) * 1 ≤
        C_left * C_SQ * 1 * (a₀ + 1) ^ k_pS := by
      have hp : (a₀ + 1) ^ (k_left + k_SQ) ≤ (a₀ + 1) ^ k_pS :=
        pow_le_pow_right₀ ha1 (by rw [hkpS]; exact (le_max_left _ _).trans (le_max_right _ _))
      calc _ = C_left * C_SQ * 1 * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ k_SQ) := by ring
        _ = C_left * C_SQ * 1 * (a₀ + 1) ^ (k_left + k_SQ) := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h4 : KN * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 ≤ KN * C_o2 * 1 * (a₀ + 1) ^ k_pS := by
      have hp : (a₀ + 1) ^ (19 + k_o2) ≤ (a₀ + 1) ^ k_pS :=
        pow_le_pow_right₀ ha1 (by rw [hkpS]; exact (le_max_right _ _).trans (le_max_right _ _))
      calc _ = KN * C_o2 * 1 * ((a₀ + 1) ^ 19 * (a₀ + 1) ^ k_o2) := by ring
        _ = KN * C_o2 * 1 * (a₀ + 1) ^ (19 + k_o2) := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have hsum : C_pS * (a₀ + 1) ^ k_pS ≤ C_proj * (a₀ + 1) ^ k_proj :=
      mul_le_mul (by rw [hCproj]; exact le_max_left _ _)
        (pow_le_pow_right₀ ha1 (by rw [hkproj]; exact le_max_left _ _)) (by positivity) hCproj0
    have hmid : Kw * (a₀ + 1) ^ 18 * (C_rS * (a₀ + 1) ^ k_rS) +
        Kw * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN * (a₀ + 1) ^ 2) +
        C_left * (a₀ + 1) ^ k_left * (C_SQ * (a₀ + 1) ^ k_SQ) * 1 +
        KN * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 ≤ C_pS * (a₀ + 1) ^ k_pS := by
      rw [hCpS, add_mul, add_mul, add_mul]; linarith only [h1, h2, h3, h4]
    exact hraw.trans (hmid.trans hsum)
  have hderiv_Pa : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    have hP0_swap : ∀ g : H₀, rieszP R₀ 0 r_0 g = ψA₀ g • (φA₀ : H₀) + ψS₀ g • (φS₀ : H₀) := fun g => by
      rw [hP0_split g, add_comm]
    have hraw := central_proj_deriv_block_at ha₀ hδ hr_0 L₀ (hOp_d_b β₀ (Metric.mem_ball_self hδ)) hL_at_β₀ hPa_cd
      hlamA_cd hactA₀
      (fun t ht => (hball_props t ht).2.2.2.2.2.1) (fun t ht => (hball_props t ht).2.2.2.2.2.2.1)
      (fun t ht => (hball_props t ht).2.2.2.2.2.2.2.1)
      HR₀ hS0 hRc_0 (by simp only [r_0]; linarith only [hlamA₀_le1, ha800]) hlam_ne.symm hPa_at_β₀ hP0_swap
      hφA₀_eig hφS₀_eig hψA₀_eig hψS₀_eig hψA₀_1 hψA₀_S hψS₀_A hψS₀_1 hSQ_kill_A
      hleftA hright_A hSQ_op_A
      (by simpa only [abs_sub_comm lamA₀ lamS₀] using hoff_sa_div)
      (by simpa only [abs_sub_comm lamA₀ lamS₀] using hoff_as_div)
      hψA₀_n hψS₀_n hφA₀_n hφS₀_n.le
    have h1 : KN * (a₀ + 1) ^ 19 * (C_rA * (a₀ + 1) ^ k_rA) ≤ KN * C_rA * (a₀ + 1) ^ k_pA := by
      have hp : (a₀ + 1) ^ (19 + k_rA) ≤ (a₀ + 1) ^ k_pA :=
        pow_le_pow_right₀ ha1 (by rw [hkpA]; exact (le_max_left _ _).trans (le_max_left _ _))
      calc _ = KN * C_rA * ((a₀ + 1) ^ 19 * (a₀ + 1) ^ k_rA) := by ring
        _ = KN * C_rA * (a₀ + 1) ^ (19 + k_rA) := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h2 : KN * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 ≤ KN * C_o2 * 1 * (a₀ + 1) ^ k_pA := by
      have hp : (a₀ + 1) ^ (19 + k_o2) ≤ (a₀ + 1) ^ k_pA :=
        pow_le_pow_right₀ ha1 (by rw [hkpA]; exact (le_max_right _ _).trans (le_max_left _ _))
      calc _ = KN * C_o2 * 1 * ((a₀ + 1) ^ 19 * (a₀ + 1) ^ k_o2) := by ring
        _ = KN * C_o2 * 1 * (a₀ + 1) ^ (19 + k_o2) := by rw [← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h3 : C_left * (a₀ + 1) ^ k_left * (C_SQ * (a₀ + 1) ^ k_SQ) * (KN * (a₀ + 1) ^ 2) ≤
        C_left * C_SQ * KN * (a₀ + 1) ^ k_pA := by
      have hp : (a₀ + 1) ^ (k_left + k_SQ + 2) ≤ (a₀ + 1) ^ k_pA :=
        pow_le_pow_right₀ ha1 (by rw [hkpA]; exact (le_max_left _ _).trans (le_max_right _ _))
      calc _ = C_left * C_SQ * KN * ((a₀ + 1) ^ k_left * (a₀ + 1) ^ k_SQ * (a₀ + 1) ^ 2) := by ring
        _ = C_left * C_SQ * KN * (a₀ + 1) ^ (k_left + k_SQ + 2) := by rw [← pow_add, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have h4 : Kw * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN * (a₀ + 1) ^ 2) ≤
        Kw * C_o1 * KN * (a₀ + 1) ^ k_pA := by
      have hp : (a₀ + 1) ^ (18 + k_o1 + 2) ≤ (a₀ + 1) ^ k_pA :=
        pow_le_pow_right₀ ha1 (by rw [hkpA]; exact (le_max_right _ _).trans (le_max_right _ _))
      calc _ = Kw * C_o1 * KN * ((a₀ + 1) ^ 18 * (a₀ + 1) ^ k_o1 * (a₀ + 1) ^ 2) := by ring
        _ = Kw * C_o1 * KN * (a₀ + 1) ^ (18 + k_o1 + 2) := by rw [← pow_add, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have hsum : C_pA * (a₀ + 1) ^ k_pA ≤ C_proj * (a₀ + 1) ^ k_proj :=
      mul_le_mul (by rw [hCproj]; exact le_max_right _ _)
        (pow_le_pow_right₀ ha1 (by rw [hkproj]; exact le_max_right _ _)) (by positivity) hCproj0
    have hmid : KN * (a₀ + 1) ^ 19 * (C_rA * (a₀ + 1) ^ k_rA) +
        KN * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 +
        C_left * (a₀ + 1) ^ k_left * (C_SQ * (a₀ + 1) ^ k_SQ) * (KN * (a₀ + 1) ^ 2) +
        Kw * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN * (a₀ + 1) ^ 2) ≤ C_pA * (a₀ + 1) ^ k_pA := by
      rw [hCpA, add_mul, add_mul, add_mul]; linarith only [h1, h2, h3, h4]
    exact hraw.trans (hmid.trans hsum)
  have hderiv_ℓ : ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    have hraw := (phys_row_deriv_identity_and_bound hδ (dom0Incl ha₀) hPa_cd hφ_amp_cd hℓ_cd
      (fun t ht g => by
        change dom0EvalU0 ha₀ (Pi_amp_dom t (dom0Incl ha₀ (Pi_amp_dom t g))) = dom0EvalU0 ha₀ (Pi_amp_dom t g)
        rw [(hball_props t ht).2.2.2.2.2.1 g])
      (fun t ht => by
        change dom0EvalU0 ha₀ (Pi_amp_dom t (dom0Incl ha₀ (φ_amp_dom t))) = 1
        obtain ⟨_, _, _, _, _, _, _, _, hfiA, _, hφe, hφu⟩ := hball_props t ht
        rw [hfiA _ hφe, hφu])
      hPa_at_β₀ (by rw [hφ_amp_at_β₀, dom0Incl_dom0OfDom]) hℓ_at_β₀).2.2
    have hT1 : ‖ψA₀‖ * ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖ ≤
        KN * C_proj * (a₀ + 1) ^ k_row := by
      have hp : (a₀ + 1) ^ (19 + k_proj) ≤ (a₀ + 1) ^ k_row :=
        pow_le_pow_right₀ ha1 (by rw [hkrow]; exact le_max_left _ _)
      calc ‖ψA₀‖ * ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_amp_dom t)) β₀‖
          ≤ (KN * (a₀ + 1) ^ 19) * (C_proj * (a₀ + 1) ^ k_proj) :=
            mul_le_mul hψA₀_n hderiv_Pa (norm_nonneg _) (by positivity)
        _ = KN * C_proj * ((a₀ + 1) ^ 19 * (a₀ + 1) ^ k_proj) := by ring
        _ = KN * C_proj * (a₀ + 1) ^ (19 + k_proj) := by rw [← pow_add]
        _ ≤ KN * C_proj * (a₀ + 1) ^ k_row := mul_le_mul_of_nonneg_left hp (by positivity)
    have hT2 : ‖ψA₀‖ * ‖ψA₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ ≤
        KN * KN * C_col * (a₀ + 1) ^ k_row := by
      have hp : (a₀ + 1) ^ (19 + 19 + k_col) ≤ (a₀ + 1) ^ k_row :=
        pow_le_pow_right₀ ha1 (by rw [hkrow]; exact le_max_right _ _)
      calc ‖ψA₀‖ * ‖ψA₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖
          ≤ (KN * (a₀ + 1) ^ 19) * (KN * (a₀ + 1) ^ 19 * (C_col * (a₀ + 1) ^ k_col)) :=
            mul_le_mul hψA₀_n ((ψA₀.le_opNorm _).trans (mul_le_mul hψA₀_n hcol_bd₀ (norm_nonneg _) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = KN * KN * C_col * ((a₀ + 1) ^ 19 * (a₀ + 1) ^ 19 * (a₀ + 1) ^ k_col) := by ring
        _ = KN * KN * C_col * (a₀ + 1) ^ (19 + 19 + k_col) := by rw [← pow_add, ← pow_add]
        _ ≤ KN * KN * C_col * (a₀ + 1) ^ k_row := mul_le_mul_of_nonneg_left hp (by positivity)
    exact hraw.trans ((add_le_add hT1 hT2).trans_eq (by rw [hCrow, add_mul]))
  have hball_out : ∀ t ∈ ball β₀ δ,
      (∀ g, Pi_s_dom t (dom0Incl ha₀ (Pi_s_dom t g)) = Pi_s_dom t g) ∧
      (∀ g, L_dom t (Pi_s_dom t g) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (Pi_s_dom t g)) ∧
      (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ w →
        Pi_s_dom t (dom0Incl ha₀ w) = w) ∧
      Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
      (∀ g, Pi_amp_dom t (dom0Incl ha₀ (Pi_amp_dom t g)) = Pi_amp_dom t g) ∧
      (∀ g, L_dom t (Pi_amp_dom t g) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (Pi_amp_dom t g)) ∧
      (∀ w : dom0Submodule ha₀, L_dom t w = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ w →
        Pi_amp_dom t (dom0Incl ha₀ w) = w) ∧
      Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 ∧
      L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
      dom0EvalU0 ha₀ (φ_amp_dom t) = 1 := fun t ht => by
    obtain ⟨h1, h2, _, h4, h5, h6, h7, _, h9, h10, h11, h12⟩ := hball_props t ht
    exact ⟨h1, h2, h4, h5, h6, h7, h9, h10, h11, h12⟩
  exact ⟨ha₀, Pr₀, δ, Pi_s_dom, Pi_amp_dom, φ_amp_dom, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀,
    hδ, ha800, hPE₀, hPμ₀, hPF₀, hPr₀Ec, hPr₀Fc, hPμ₀_pos, hPr₀μ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_n, hφS₀_star, hφS₀_f1, hφS₀_f2, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_n, hψA₀_n, hφA₀_n,
    hA_cd_b, hlamS_cd, hlamA_cd, hOp_d_b, hPs_cd, hPa_cd, hφ_amp_cd, hℓ_cd,
    hball_out, hPs_at_β₀, hPa_at_β₀, hφ_amp_at_β₀, hℓ_at_β₀, hderiv_Ps, hderiv_Pa, hcol_bd₀, hderiv_ℓ,
    hψS₀_eig, hψA₀_eig⟩

end CentralProjDeriv

end ThermoBlowup.Wave2
