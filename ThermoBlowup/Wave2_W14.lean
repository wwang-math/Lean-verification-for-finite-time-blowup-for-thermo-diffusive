/-
Copyright (c) 2026. All rights reserved.

# Track W (Wave 2) — Module W14: Pin-Mode Derivatives (`pinmodesv4:theorem`, `pinmodesv4:b`,
  actual-vector `pinmodesv4:gram`, `pinmodesv4:sigma`) and Unconditional `C¹` Discharges

Unconditional operator-level formalization on the constructed family `ColdFamily K K'` for:
1. **Unconditional `C¹` discharges of Lemma `pinmodesv4:F0` and Lemma `pinparamv4:row`**
   (`pinmodesv4_F0_C1_family`, `pinparamv4_row_C1_family`):
   discharges the derivative-continuity hypotheses of `Wave2_W2.pinmodesv4_F0_C1_of_deriv_cont` and
   `Wave2_W2.pinparamv4_row_C1_of_deriv_cont` directly via `ProfileC1.cutv3_global_C1` and
   `ProfileC1.assemblev3_theorem`.
2. **Theorem `pinmodesv4:theorem`** (`pinmodesv4_theorem_family`, `paper.txt` lines 16537–16611):
   local physical column derivative bounds `sup_{I_K} |φ̇_i| ≤ N_K(a)` (`pinmodesv4:localderivative`)
   and compact geometric pin coefficient bounds `|c_i| + |ℓ φ̇_i| + |ċ_i| ≤ N(a) / P_b`
   (`pinmodesv4:c`) for BOTH normalized actual central columns `i ∈ {s, amp}`, together with
   exact rank-1 spectral projection factorizations on `ball β₀ δ`.
3. **Corollary `pinmodesv4:b`** (`pinmodesv4_b_family`, `paper.txt` lines 16649–16690):
   exact frame identity `b_i = ψ_i(F_a) = 2 μ ψ_i(F₀) / (λ_i - 2a)`, `C¹` physical pairing
   derivative formula, and `|b_i| + |ḃ_i| ≤ N(a) μ P_b` (`pinmodesv4:bbound`) for `i ∈ {s, amp}`.
4. **Actual-vector Corollary `pinmodesv4:gram`** (`pinmodesv4_gram_actual_family`,
   `paper.txt` lines 16692–16731):
   instantiates `Wave2_W3.pinmodesv4_gram_abstract`, `Wave2_W3.pinmodesv4_gram_family`, and
   `Wave2_W3.gram_pairing_fin2_complex` on the ACTUAL vectors `b = (b_s, b_amp)ᵀ` and
   `c = (c_s, c_amp)ᵀ` of the constructed family.
5. **Corollary `pinmodesv4:sigma`** (`pinmodesv4_sigma_family`, `paper.txt` lines 16733–16764):
   for `σ = ℓ (Π_s + Π_amp) = c_s ψ_s + c_amp ψ_amp`, constructs the bounded extension `σ D` on the
   common Gaussian space via `CentralAdj.weak_adjoint_family` and `CentralAdj.amp_adjoint_family`,
   proves the exact rank-two physical derivative `σ̇_phys = ∑_i (ċ_i ψ_i + c_i ψ̇_{i,phys})`, and
   proves `‖σ‖ + ‖σ D‖ + ‖σ̇_phys‖ ≤ N(a) / P_b` (`pinmodesv4:sigmabound`).
-/
import ThermoBlowup.Wave2_W12
import ThermoBlowup.Wave2_W13
import ThermoBlowup.BurnRows2
import ThermoBlowup.CentralAdj
import ThermoBlowup.CentralSp12a
import ThermoBlowup.AmpFamilyStated

open Real Complex MeasureTheory Set Filter Topology Metric Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal BoundedContinuousFunction

namespace ThermoBlowup.Wave2

/-! ### Section 1: Unconditional `C¹` Discharges of `pinmodesv4:F0` and `pinparamv4:row` -/

section UnconditionalC1Discharges

variable {K K' : ℝ → ℝ → ℝ}

/-- Joint chain rule for `t ↦ F t (x t)` where `F : ℝ → (Icc 0 X →ᵇ ℝ)` is `C¹` at `t₀` and
`F t₀` has spatial derivative `v_x` at `x(t₀) ∈ (0, X)`. -/
private lemma bcf_eval_comp_hasDerivAt {X t₀ x₀ x' v_x : ℝ}
    {F : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ)} {F' : Icc (0 : ℝ) X →ᵇ ℝ} {x : ℝ → ℝ}
    (hF : HasDerivAt F F' t₀) (hx : HasDerivAt x x' t₀)
    (hx₀_eq : x t₀ = x₀) (hx₀_in : x₀ ∈ Ioo (0 : ℝ) X)
    (hspatial : HasDerivAt (fun ξ => if h : ξ ∈ Icc (0 : ℝ) X then F t₀ ⟨ξ, h⟩ else 0) v_x x₀) :
    HasDerivAt (fun t => if h : x t ∈ Icc (0 : ℝ) X then F t ⟨x t, h⟩ else 0)
      (F' ⟨x₀, Ioo_subset_Icc_self hx₀_in⟩ + v_x * x') t₀ := by
  have hx_cont : ContinuousAt x t₀ := hx.continuousAt
  have hx_mem : ∀ᶠ t in 𝓝 t₀, x t ∈ Ioo (0 : ℝ) X :=
    hx_cont.eventually (isOpen_Ioo.mem_nhds (by rwa [hx₀_eq]))
  have h1 : Tendsto (fun t => (t - t₀)⁻¹ *
      ((if h : x t ∈ Icc (0 : ℝ) X then F t ⟨x t, h⟩ else 0) -
        (if h : x t ∈ Icc (0 : ℝ) X then F t₀ ⟨x t, h⟩ else 0)))
      (𝓝[≠] t₀) (𝓝 (F' ⟨x₀, Ioo_subset_Icc_self hx₀_in⟩)) := by
    have hF_slope : Tendsto (fun t => (t - t₀)⁻¹ • (F t - F t₀)) (𝓝[≠] t₀) (𝓝 F') :=
      (hasDerivAt_iff_tendsto_slope.mp hF).congr fun t => by simp [slope_def_module]
    have hF'_lim : Tendsto (fun t => if h : x t ∈ Icc (0 : ℝ) X then F' ⟨x t, h⟩ else 0)
        (𝓝[≠] t₀) (𝓝 (F' ⟨x₀, Ioo_subset_Icc_self hx₀_in⟩)) := by
      have hc : ContinuousAt (fun ξ => if h : ξ ∈ Icc (0 : ℝ) X then F' ⟨ξ, h⟩ else 0) x₀ := by
        have hF'_cont : Continuous fun p : Icc (0 : ℝ) X => F' p := F'.continuous
        have h_sub : ContinuousOn (fun ξ => if h : ξ ∈ Icc (0 : ℝ) X then F' ⟨ξ, h⟩ else 0)
            (Icc 0 X) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact hF'_cont.congr fun ⟨ξ, hξ⟩ => by simp only [Set.domRestrict_apply, hξ, ↓reduceDIte]
        exact h_sub.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀_in) Ioo_subset_Icc_self)
      have hx_t : Tendsto x (𝓝 t₀) (𝓝 x₀) := hx₀_eq ▸ hx_cont.tendsto
      have hres := (hc.tendsto.comp hx_t).mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
      simpa only [Function.comp_def, Ioo_subset_Icc_self hx₀_in, ↓reduceDIte] using hres
    have hdiff_zero : Tendsto (fun t =>
        (if h : x t ∈ Icc (0 : ℝ) X then ((t - t₀)⁻¹ • (F t - F t₀) - F') ⟨x t, h⟩ else 0))
        (𝓝[≠] t₀) (𝓝 0) := by
      have hnorm : Tendsto (fun t => ‖(t - t₀)⁻¹ • (F t - F t₀) - F'‖) (𝓝[≠] t₀) (𝓝 0) := by
        simpa [sub_self] using (hF_slope.sub (tendsto_const_nhds (x := F'))).norm
      refine squeeze_zero_norm' ?_ hnorm
      filter_upwards with t
      by_cases h : x t ∈ Icc (0 : ℝ) X
      · simp only [h, ↓reduceDIte]
        exact BoundedContinuousFunction.norm_coe_le_norm ((t - t₀)⁻¹ • (F t - F t₀) - F') ⟨x t, h⟩
      · simp only [h, ↓reduceDIte, norm_zero]; exact norm_nonneg _
    have hsum := hdiff_zero.add hF'_lim
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hx_mem] with t ht
    have htI : x t ∈ Icc (0 : ℝ) X := Ioo_subset_Icc_self ht
    simp only [htI, ↓reduceDIte, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : Tendsto (fun t => (t - t₀)⁻¹ *
      ((if h : x t ∈ Icc (0 : ℝ) X then F t₀ ⟨x t, h⟩ else 0) -
        (if h : x t₀ ∈ Icc (0 : ℝ) X then F t₀ ⟨x t₀, h⟩ else 0)))
      (𝓝[≠] t₀) (𝓝 (v_x * x')) := by
    have hcomp : HasDerivAt (fun t => if h : x t ∈ Icc (0 : ℝ) X then F t₀ ⟨x t, h⟩ else 0)
        (v_x * x') t₀ := by
      have hsp : HasDerivAt (fun ξ => if h : ξ ∈ Icc (0 : ℝ) X then F t₀ ⟨ξ, h⟩ else 0) v_x (x t₀) :=
        hx₀_eq.symm ▸ hspatial
      have := hsp.comp t₀ hx
      simpa only [Function.comp_def] using this
    exact (hasDerivAt_iff_tendsto_slope.mp hcomp).congr fun t => by
      simp [slope_def_field, div_eq_inv_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h1.add h2).congr fun t => ?_
  simp only [slope_def_field, div_eq_inv_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- **Unconditional `C¹` Lemma `pinmodesv4:F0`** (`paper.txt` lines 16613–16647):
discharges the derivative-continuity assumption of `Wave2_W2.pinmodesv4_F0_C1_of_deriv_cont`
via `ProfileC1.assemblev3_theorem`, giving a locally `C¹` fixed-space fuel column
`F₀ : ℝ → 𝓗₀ × 𝓗₀` on `ball β₀ (1/4)` together with the global bound
`‖F₀ β₀‖ + ‖(β₀ : ℝ) • F₀' β₀‖ ≤ C * (1 + a₀) * Pstar a₀`. -/
theorem pinmodesv4_F0_C1_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      ∃ F₀ F₀' : ℝ → Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀),
        (∀ β ∈ ball β₀ (1 / 2),
          ((F₀ β).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            (fun x => ((asmF K K' β ν (mZero K K' β ν) x : ℝ) : ℂ)) ∧
          (F₀ β).2 = 0) ∧
        (∀ β ∈ ball β₀ (1 / 4),
          ((F₀' β).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            (fun x => ((deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
          (F₀' β).2 = 0 ∧
          HasDerivAt F₀ (F₀' β) β ∧
          ContinuousAt F₀' β) ∧
        ContDiffOn ℝ 1 F₀ (ball β₀ (1 / 4)) ∧
        ‖F₀ β₀‖ + ‖(β₀ : ℝ) • F₀' β₀‖ ≤ C * (1 + a₀) * Pstar a₀ := by
  obtain ⟨C, hC0, βF, hF0⟩ := pinmodesv4_F0_family hF
  obtain ⟨βC1, hC1⟩ := pinmodesv4_F0_C1_of_deriv_cont hF
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem hF
  refine ⟨C, hC0, max (max βF βC1) (βA + 1), fun β₀ hβ₀ ν hν => ?_⟩
  have hβF : βF ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβC1 : βC1 ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβA1 : βA + 1 ≤ β₀ := (le_max_right _ _).trans hβ₀
  obtain ⟨_, _, _, _, _, _, hFW_pt, _⟩ := hA ν hν
  have hcont_d : ∀ x ≥ 0, ∀ β ∈ ball β₀ (1 / 4),
      ContinuousAt (fun b => deriv (fun t => asmF K K' t ν (mZero K K' t ν) x) b) β := by
    intro x hx β hβ
    rw [mem_ball, Real.dist_eq] at hβ
    have hβ_gt : βA < β := by linarith only [(abs_lt.mp hβ).1, hβA1]
    exact continuousAt_deriv_of_contDiffOn_one isOpen_Ioi
      ((hFW_pt x hx).1.mono Ioi_subset_Ici_self) hβ_gt
  obtain ⟨F₀, F₀', hF0_rep, hF0_c1⟩ := hC1 β₀ hβC1 ν hν hcont_d
  obtain ⟨G₀, hG0_rep, _, G₀'₀, hG0'₀_d, hG0_bd⟩ := hF0 β₀ hβF ν hν
  have hF0_cd : ContDiffOn ℝ 1 F₀ (ball β₀ (1 / 4)) :=
    contDiffOn_one_of_hasDerivAt isOpen_ball (fun t ht => (hF0_c1 t ht).2.2.1)
      (fun t ht => (hF0_c1 t ht).2.2.2.continuousWithinAt)
  have hFG_ev : F₀ =ᶠ[𝓝 β₀] G₀ := by
    filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    have ht2 : t ∈ ball β₀ (1 / 2) := Metric.ball_subset_ball (by norm_num) ht
    have h1 := hF0_rep t ht2
    have h2 := hG0_rep t ht2
    exact Prod.ext (Lp.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
  have hF0_eq : F₀ β₀ = G₀ β₀ := hFG_ev.eq_of_nhds
  have hF0'_eq : F₀' β₀ = G₀'₀ :=
    ((hF0_c1 β₀ (mem_ball_self (by norm_num))).2.2.1.congr_of_eventuallyEq hFG_ev.symm).unique hG0'₀_d
  refine ⟨F₀, F₀', hF0_rep, hF0_c1, hF0_cd, ?_⟩
  rw [hF0_eq, hF0'_eq]; exact hG0_bd

/-- Opaque wrapper around `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
on a compact box `ball β r × Icc a b` so kernel `whnf` never unfolds large integrand `let`s. -/
private lemma intervalIntegral_hasDerivAt_of_box {a b β₀ β r M : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hβc : β ∈ closedBall β₀ (1 / 4))
    {G G' : ℝ → ℝ → ℝ}
    (hGc : ∀ t ∈ ball β r, ContinuousOn (fun η => G t η) (Icc a b))
    (hG'c : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (closedBall β₀ (1 / 4) ×ˢ Icc a b))
    (hM : ∀ t ∈ ball β r, ∀ η ∈ Icc a b, ‖G' t η‖ ≤ M)
    (hGd : ∀ t ∈ ball β r, ∀ η ∈ Icc a b, HasDerivAt (fun s => G s η) (G' t η) t) :
    HasDerivAt (fun t => ∫ η in a..b, G t η) (∫ η in a..b, G' β η) β := by
  have hG'β : ContinuousOn (fun η => G' β η) (Icc a b) :=
    hG'c.comp (continuousOn_const.prodMk continuousOn_id) fun η hη => ⟨hβc, hη⟩
  have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (bound := fun _ => M) (μ := volume) (a := a) (b := b) (x₀ := β)
    (Metric.ball_mem_nhds β hr)
    (by
      filter_upwards [Metric.ball_mem_nhds β hr] with t ht
      rw [uIoc_of_le hab]
      exact ((hGc t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hGc β (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc hab)
    (by
      rw [uIoc_of_le hab]
      exact (hG'β.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ fun η hη t ht => by
      rw [uIoc_of_le hab] at hη
      exact hM t ht η (Ioc_subset_Icc_self hη))
    intervalIntegrable_const
    (ae_of_all _ fun η hη t ht => by
      rw [uIoc_of_le hab] at hη
      exact hGd t ht η (Ioc_subset_Icc_self hη))
  exact h1.2

/-- Opaque wrapper around `MeasureTheory.continuousAt_of_dominated` for `β ↦ ∫ η in a..b, G' β η`
on a compact box `closedBall β₀ (1 / 4) × Icc a b`. -/
private lemma intervalIntegral_continuousAt_of_box {a b β₀ M : ℝ} (hab : a ≤ b)
    {G' : ℝ → ℝ → ℝ}
    (hG'c : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (closedBall β₀ (1 / 4) ×ˢ Icc a b))
    (hM : ∀ p ∈ closedBall β₀ (1 / 4) ×ˢ Icc a b, ‖G' p.1 p.2‖ ≤ M) :
    ContinuousAt (fun β => ∫ η in a..b, G' β η) β₀ := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M)
    (by
      filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      have hc : ContinuousOn (fun η => G' t η) (Icc a b) :=
        hG'c.comp (continuousOn_const.prodMk continuousOn_id)
          fun η hη => ⟨ball_subset_closedBall ht, hη⟩
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun η hη =>
        hM (t, η) ⟨ball_subset_closedBall ht, Ioc_subset_Icc_self hη⟩)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun η hη =>
        (hG'c.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
          ⟨ht, Ioc_subset_Icc_self hη⟩).continuousAt
          (Filter.mem_of_superset (Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4))
            ball_subset_closedBall))

set_option maxHeartbeats 1600000 in
/-- **Unconditional `C¹` Lemma `pinparamv4:row`** (`paper.txt` lines 16305–16354):
discharges BOTH `ContinuousAt (deriv P_b) β₀` and `ContinuousAt (deriv j) β₀` in
`Wave2_W2.pinparamv4_row_C1_of_deriv_cont` directly via `ProfileC1.cutv3_global_C1` and `PhysODE`,
combining `ContDiffOn ℝ 1` of `ℓ_raw, ℓ` near `β₀` with ALL quantitative formulas and bounds of
`Wave2_W2.pinparamv4_row_family`. -/
theorem pinparamv4_row_C1_family (hF : ColdFamily K K') {ω ω' : ℝ → ℝ}
    (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a₀ := (mZero K K' β₀ ν).2.2.2.1
      let P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1
      let j : ℝ → ℝ := fun β =>
        R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν))
      let d₀ := ∫ η, ω η * deriv innerTheta η
      ∃ (ha₀ : 0 < a₀) (ℓ_raw ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ)
        (ℓ_raw' ℓ' : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ) (j' : ℝ),
        (∀ β ∈ ball β₀ (1 / 4), ∃ hP : 0 < P_b β,
          ℓ_raw β = R10.pinRawCLM a₀ ω (P_b β) hP hω hωs ∧
          ℓ β = R10.pinCLM a₀ ω (P_b β) (asmW' K K' β ν (mZero K K' β ν)) hP hω hωs ∧
          DifferentiableAt ℝ ℓ_raw β ∧ DifferentiableAt ℝ ℓ β) ∧
        HasDerivAt ℓ_raw ℓ_raw' β₀ ∧
        HasDerivAt ℓ ℓ' β₀ ∧
        HasDerivAt j j' β₀ ∧
        ContinuousAt (deriv ℓ_raw) β₀ ∧
        ContinuousAt (deriv ℓ) β₀ ∧
        1 / 2 ≤ j β₀ ∧ j β₀ ≤ 3 / 2 ∧
        |β₀ * j'| ≤ C ∧
        (∀ U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀), U.2 ∈ formDomain ha₀ →
          ((β₀ : ℝ) • ℓ_raw') U =
            ((β₀ * deriv P_b β₀ / (P_b β₀ * d₀) : ℝ) : ℂ) *
              ∫ x in Ioi (0 : ℝ),
                ((((innerC0 + P_b β₀ * (x - 1) - innerC0) *
                    ω' (innerC0 + P_b β₀ * (x - 1)) : ℝ) : ℂ) *
                  ouRep ha₀ U.2 x)) ∧
        (β₀ : ℝ) • ℓ' =
          (((j β₀)⁻¹ : ℝ) : ℂ) • ((β₀ : ℝ) • ℓ_raw') -
            ((((j β₀)⁻¹ * (β₀ * j') : ℝ) : ℂ) • ℓ β₀) ∧
        (∀ (U : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) (S : ℝ),
          U.2 ∈ formDomain ha₀ →
          (∀ x, |innerC0 + P_b β₀ * (x - 1)| ≤ 1 → ‖ouRep ha₀ U.2 x‖ ≤ S) →
          ‖ℓ β₀ U‖ + ‖((β₀ : ℝ) • ℓ') U‖ ≤ C * S / P_b β₀) ∧
        ‖ℓ_raw β₀‖ + ‖(β₀ : ℝ) • ℓ_raw'‖ + ‖ℓ β₀‖ + ‖(β₀ : ℝ) • ℓ'‖ ≤ C := by
  obtain ⟨C, hC0, βR, hR⟩ := pinparamv4_row_family hF hω hω' hωd hωs hd₀
  obtain ⟨βC1, hC1⟩ := pinparamv4_row_C1_of_deriv_cont hF hω hω' hωd hωs hd₀
  obtain ⟨βG, hG⟩ := ProfileC1.cutv3_global_C1 hF
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βAsm, hAsm⟩ := asm_facts hF
  refine ⟨C, hC0, max (max (max βR βC1) (max (βG + 1) (βA + 1))) (max (βZ + 1) (βAsm + 1)),
    fun β₀ hβ₀ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨⟨hβR, hβC1⟩, hβG1, hβA1⟩, hβZ1, hβAsm1⟩ := hβ₀
  obtain ⟨_, cA, _, _, cPb, _, cIcc, _, _⟩ := hG ν hν
  obtain ⟨_, _, _, _, _, _, _, hasm_pt⟩ := hA ν hν
  obtain ⟨cF2, _, cW2, cW'2⟩ := cIcc 2 (by norm_num)
  let P_b : ℝ → ℝ := fun β => Pstar (mZero K K' β ν).2.2.2.1
  let j : ℝ → ℝ := fun β => R10.pinNormDenom ω (P_b β) (asmW' K K' β ν (mZero K K' β ν))
  have hPb_eq : P_b = ProfileC1.refPb K K' ν := rfl
  have hPb_cd : ContDiffOn ℝ 1 P_b (Ioi βG) := by
    rw [hPb_eq]; exact cPb.mono Ioi_subset_Ici_self
  have hP'cont : ContinuousAt (deriv P_b) β₀ :=
    continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hPb_cd (show βG < β₀ by linarith only [hβG1])
  have hj'cont : ContinuousAt (deriv j) β₀ := by
    let F2 := ProfileC1.refFBcfIcc K K' ν 2
    let W2 := ProfileC1.refWBcfIcc K K' ν 2
    let W'2 := ProfileC1.refW'BcfIcc K K' ν 2
    have hball_ge : ∀ β ∈ closedBall β₀ (1 / 4),
        βG < β ∧ βA < β ∧ βZ ≤ β ∧ βAsm ≤ β := fun β hβ => by
      rw [mem_closedBall, Real.dist_eq] at hβ
      exact ⟨by linarith only [(abs_le.mp hβ).1, hβG1],
        by linarith only [(abs_le.mp hβ).1, hβA1],
        by linarith only [(abs_le.mp hβ).1, hβZ1],
        by linarith only [(abs_le.mp hβ).1, hβAsm1]⟩
    have hc0_abs : |innerC0| ≤ 2 := by
      have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have hPb_ge16 : ∀ β ∈ closedBall β₀ (1 / 4), 16 ≤ P_b β := fun β hβ => by
      have hg := hball_ge β hβ
      obtain ⟨hy, hy0⟩ := hZ β hg.2.2.1 ν hν
      have Fβ := hAsm β hg.2.2.2 ν hν _ hy hy0
      have h1 := (abs_le.mp Fβ.hPβ).1
      have h2 : β * 50000 ≤ β * (mZero K K' β ν).2.2.2.1 :=
        mul_le_mul_of_nonneg_left Fβ.ha Fβ.hβ.le
      have hβ1 : 1 ≤ β := by
        have hlt : (0 : ℝ) < Real.log β := by linarith only [Fβ.hlog]
        have h1' := Real.exp_lt_exp.mpr hlt
        rw [Real.exp_zero, Real.exp_log Fβ.hβ] at h1'; exact h1'.le
      change 16 ≤ Pstar (mZero K K' β ν).2.2.2.1
      nlinarith only [h1, h2, Fβ.hβ, hβ1]
    have hode_all : ∀ β ∈ closedBall β₀ (1 / 4), ∀ ξ ≥ 0,
        PhysODE (ProfileC1.refA K K' ν β) (ProfileC1.refMu K K' ν β) ν
          (ProfileC1.refF K K' ν β) (ProfileC1.refF' K K' ν β)
          (ProfileC1.refW K K' ν β) (ProfileC1.refW' K K' ν β) ξ := fun β hβ =>
      (hasm_pt β (hball_ge β hβ).2.1.le).1
    have hF2_val : ∀ β ∈ closedBall β₀ (1 / 4), ∀ x (hx : x ∈ Icc (0 : ℝ) 2),
        F2 β ⟨x, hx⟩ = ProfileC1.refF K K' ν β x := fun β hβ x hx => by
      have hc : ContinuousOn (ProfileC1.refF K K' ν β) (Icc 0 2) := fun ξ hξ =>
        (hode_all β hβ ξ hξ.1).1.continuousAt.continuousWithinAt
      change ProfileC1.refFBcfIcc K K' ν 2 β ⟨x, hx⟩ = _
      simp only [ProfileC1.refFBcfIcc, hc, ↓reduceDIte]; rfl
    have hW2_val : ∀ β ∈ closedBall β₀ (1 / 4), ∀ x (hx : x ∈ Icc (0 : ℝ) 2),
        W2 β ⟨x, hx⟩ = ProfileC1.refW K K' ν β x := fun β hβ x hx => by
      have hc : ContinuousOn (ProfileC1.refW K K' ν β) (Icc 0 2) := fun ξ hξ =>
        (hode_all β hβ ξ hξ.1).2.2.1.continuousAt.continuousWithinAt
      change ProfileC1.refWBcfIcc K K' ν 2 β ⟨x, hx⟩ = _
      simp only [ProfileC1.refWBcfIcc, hc, ↓reduceDIte]; rfl
    have hW'2_val : ∀ β ∈ closedBall β₀ (1 / 4), ∀ x (hx : x ∈ Icc (0 : ℝ) 2),
        W'2 β ⟨x, hx⟩ = ProfileC1.refW' K K' ν β x := fun β hβ x hx => by
      have hc : ContinuousOn (ProfileC1.refW' K K' ν β) (Icc 0 2) := fun ξ hξ =>
        (hode_all β hβ ξ hξ.1).2.2.2.continuousAt.continuousWithinAt
      change ProfileC1.refW'BcfIcc K K' ν 2 β ⟨x, hx⟩ = _
      simp only [ProfileC1.refW'BcfIcc, hc, ↓reduceDIte]; rfl
    let X : ℝ → ℝ → ℝ := fun β η => 1 + (η - innerC0) / P_b β
    have hX_in : ∀ β ∈ closedBall β₀ (1 / 4), ∀ η ∈ Icc (-1 : ℝ) 1, X β η ∈ Ioo (0 : ℝ) 2 := by
      intro β hβ η hη
      have hP16 : 16 ≤ P_b β := hPb_ge16 β hβ
      have hP0 : 0 < P_b β := by linarith only [hP16]
      have hnum : |η - innerC0| ≤ 3 := by
        have h1 : |η| ≤ 1 := abs_le.mpr hη
        exact (abs_sub _ _).trans (by linarith only [h1, hc0_abs])
      have hfrac : |(η - innerC0) / P_b β| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith only [hnum, hP16]
      obtain ⟨h1, h2⟩ := abs_le.mp hfrac
      exact ⟨by linarith only [h1], by linarith only [h2]⟩
    let W'ext : ℝ → ℝ → ℝ := fun β ξ => if h : ξ ∈ Icc (0 : ℝ) 2 then W'2 β ⟨ξ, h⟩ else 0
    let W'' : ℝ → ℝ → ℝ := fun β ξ =>
      if h : ξ ∈ Icc (0 : ℝ) 2 then
        ProfileC1.refA K K' ν β * ξ * W'2 β ⟨ξ, h⟩ -
          1 / ν * Real.exp (W2 β ⟨ξ, h⟩) * F2 β ⟨ξ, h⟩ + 2 * ProfileC1.refA K K' ν β
      else 0
    let X' : ℝ → ℝ → ℝ := fun β η => -((η - innerC0) * deriv P_b β / P_b β ^ 2)
    let G : ℝ → ℝ → ℝ := fun β η => ω η * (-(X β η * W'ext β (X β η)) - 2)
    let G' : ℝ → ℝ → ℝ := fun β η =>
      ω η * (-(X' β η * W'ext β (X β η) +
        X β η * ((if h : X β η ∈ Icc (0 : ℝ) 2 then deriv W'2 β ⟨X β η, h⟩ else 0) +
          W'' β (X β η) * X' β η)))
    have hG_hd : ∀ β ∈ ball β₀ (1 / 4), ∀ η ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun t => G t η) (G' β η) β := by
      intro β hβ η hη
      have hβc : β ∈ closedBall β₀ (1 / 4) := ball_subset_closedBall hβ
      have hP16 : 16 ≤ P_b β := hPb_ge16 β hβc
      have hP0 : 0 < P_b β := by linarith only [hP16]
      have hβG : βG < β := (hball_ge β hβc).1
      have hd_Pb : HasDerivAt P_b (deriv P_b β) β :=
        ((hPb_cd.contDiffAt (isOpen_Ioi.mem_nhds hβG)).differentiableAt one_ne_zero).hasDerivAt
      have hd_W'2 : HasDerivAt W'2 (deriv W'2 β) β :=
        (((cW'2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβG)).differentiableAt one_ne_zero).hasDerivAt
      have hd_X : HasDerivAt (fun t => X t η) (X' β η) β := by
        have h1 : HasDerivAt (fun t => (η - innerC0) / P_b t) (X' β η) β := by
          have := (hasDerivAt_const β (η - innerC0)).div hd_Pb hP0.ne'
          refine this.congr_deriv ?_; simp only [X']; ring
        simpa only [X] using h1.const_add 1
      have hXin : X β η ∈ Ioo (0 : ℝ) 2 := hX_in β hβc η hη
      have hspatial : HasDerivAt (W'ext β) (W'' β (X β η)) (X β η) := by
        have hode := (hode_all β hβc (X β η) hXin.1.le).2.2.2
        have hW''_eq : W'' β (X β η) =
            ProfileC1.refA K K' ν β * X β η * ProfileC1.refW' K K' ν β (X β η) -
              1 / ν * Real.exp (ProfileC1.refW K K' ν β (X β η)) * ProfileC1.refF K K' ν β (X β η) +
              2 * ProfileC1.refA K K' ν β := by
          simp only [W'', Ioo_subset_Icc_self hXin, ↓reduceDIte,
            hW'2_val β hβc _ (Ioo_subset_Icc_self hXin),
            hW2_val β hβc _ (Ioo_subset_Icc_self hXin),
            hF2_val β hβc _ (Ioo_subset_Icc_self hXin)]
        rw [hW''_eq]
        refine hode.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hXin] with ξ hξ
        simp only [W'ext, Ioo_subset_Icc_self hξ, ↓reduceDIte, hW'2_val β hβc ξ (Ioo_subset_Icc_self hξ)]
      have hd_W'comp : HasDerivAt (fun t => W'ext t (X t η))
          ((if h : X β η ∈ Icc (0 : ℝ) 2 then deriv W'2 β ⟨X β η, h⟩ else 0) +
            W'' β (X β η) * X' β η) β := by
        have h0 := bcf_eval_comp_hasDerivAt hd_W'2 hd_X rfl hXin hspatial
        simpa only [W'ext, Ioo_subset_Icc_self hXin, ↓reduceDIte] using h0
      have hd_prod := hd_X.mul hd_W'comp
      exact (((hd_prod.neg).sub_const 2).const_mul (ω η)).congr_deriv (by ring)
    have hG'_cont : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2)
        (closedBall β₀ (1 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
      have hsubG : closedBall β₀ (1 / 4) ⊆ Ioi βG := fun β hβ => (hball_ge β hβ).1
      have hA_c : ContinuousOn (ProfileC1.refA K K' ν) (closedBall β₀ (1 / 4)) :=
        (cA.continuousOn.mono Ioi_subset_Ici_self).mono hsubG
      have hPb_c : ContinuousOn P_b (closedBall β₀ (1 / 4)) := hPb_cd.continuousOn.mono hsubG
      have hdPb_c : ContinuousOn (deriv P_b) (closedBall β₀ (1 / 4)) := fun β hβ =>
        (continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hPb_cd (hsubG hβ)).continuousWithinAt
      have hF2_c : ContinuousOn F2 (closedBall β₀ (1 / 4)) :=
        (cF2.continuousOn.mono Ioi_subset_Ici_self).mono hsubG
      have hW2_c : ContinuousOn W2 (closedBall β₀ (1 / 4)) :=
        (cW2.continuousOn.mono Ioi_subset_Ici_self).mono hsubG
      have hW'2_c : ContinuousOn W'2 (closedBall β₀ (1 / 4)) :=
        (cW'2.continuousOn.mono Ioi_subset_Ici_self).mono hsubG
      have hdW'2_c : ContinuousOn (deriv W'2) (closedBall β₀ (1 / 4)) := fun β hβ =>
        (continuousAt_deriv_of_contDiffOn_one isOpen_Ioi (cW'2.mono Ioi_subset_Ici_self)
          (hsubG hβ)).continuousWithinAt
      let S_box : Set (ℝ × ℝ) := closedBall β₀ (1 / 4) ×ˢ Icc (-1 : ℝ) 1
      have hX_c : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) S_box :=
        continuousOn_const.add ((continuousOn_snd.sub continuousOn_const).div
          (hPb_c.comp (continuousOn_fst (s := S_box)) (fun p (hp : p ∈ S_box) => hp.1))
          fun p (hp : p ∈ S_box) => ne_of_gt (show 0 < P_b p.1 by linarith only [hPb_ge16 p.1 hp.1]))
      have hX'_c : ContinuousOn (fun p : ℝ × ℝ => X' p.1 p.2) S_box :=
        (((continuousOn_snd.sub continuousOn_const).mul
          (hdPb_c.comp (continuousOn_fst (s := S_box)) (fun p (hp : p ∈ S_box) => hp.1))).div
          ((hPb_c.comp (continuousOn_fst (s := S_box)) (fun p (hp : p ∈ S_box) => hp.1)).pow 2)
          fun p (hp : p ∈ S_box) =>
            pow_ne_zero 2 (ne_of_gt (show 0 < P_b p.1 by linarith only [hPb_ge16 p.1 hp.1]))).neg
      have h_eval_cont : ∀ {H : ℝ → (Icc (0 : ℝ) 2 →ᵇ ℝ)},
          ContinuousOn H (closedBall β₀ (1 / 4)) →
          ContinuousOn (fun p : ℝ × ℝ =>
            if h : X p.1 p.2 ∈ Icc (0 : ℝ) 2 then H p.1 ⟨X p.1 p.2, h⟩ else 0) S_box := by
        intro H hHc
        let g : S_box → (Icc (0 : ℝ) 2 →ᵇ ℝ) × Icc (0 : ℝ) 2 := fun q =>
          (H q.1.1, ⟨X q.1.1 q.1.2, Ioo_subset_Icc_self (hX_in q.1.1 q.2.1 q.1.2 q.2.2)⟩)
        have hg_cont : Continuous g :=
          (continuousOn_iff_continuous_domRestrict.mp
            (hHc.comp (continuousOn_fst (s := S_box)) (fun p (hp : p ∈ S_box) => hp.1))).prodMk
            (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hX_c) _)
        have hev_cont : Continuous (fun z : (Icc (0 : ℝ) 2 →ᵇ ℝ) × Icc (0 : ℝ) 2 => z.1 z.2) := by
          rw [Metric.continuous_iff]
          intro ⟨f₀, x₀⟩ ε hε
          obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.continuous_iff.mp f₀.continuous x₀ (ε / 2) (by linarith)
          refine ⟨min (ε / 2) δ₁, lt_min (by linarith) hδ₁, fun ⟨f, x⟩ hdist => ?_⟩
          have hf_d : dist f f₀ < ε / 2 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
          have hx_d : dist x x₀ < δ₁ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
          have h1 : dist (f x) (f₀ x) ≤ dist f f₀ := BoundedContinuousFunction.dist_coe_le_dist x
          have h2 : dist (f₀ x) (f₀ x₀) < ε / 2 := hmod x hx_d
          exact (dist_triangle (f x) (f₀ x) (f₀ x₀)).trans_lt (by linarith only [h1, hf_d, h2])
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hev_cont.comp hg_cont).congr fun q => by
          simp only [Function.comp_apply, Set.domRestrict_apply, g,
            Ioo_subset_Icc_self (hX_in q.1.1 q.2.1 q.1.2 q.2.2), ↓reduceDIte]
      have hW'ext_c := h_eval_cont hW'2_c
      have hdW'ext_c := h_eval_cont hdW'2_c
      have hFext_c := h_eval_cont hF2_c
      have hWext_c := h_eval_cont hW2_c
      have hW''_c : ContinuousOn (fun p : ℝ × ℝ => W'' p.1 (X p.1 p.2)) S_box := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ =>
            ProfileC1.refA K K' ν p.1 * X p.1 p.2 *
              (if h : X p.1 p.2 ∈ Icc (0 : ℝ) 2 then W'2 p.1 ⟨X p.1 p.2, h⟩ else 0) -
            1 / ν * Real.exp (if h : X p.1 p.2 ∈ Icc (0 : ℝ) 2 then W2 p.1 ⟨X p.1 p.2, h⟩ else 0) *
              (if h : X p.1 p.2 ∈ Icc (0 : ℝ) 2 then F2 p.1 ⟨X p.1 p.2, h⟩ else 0) +
            2 * ProfileC1.refA K K' ν p.1) S_box :=
          ((((hA_c.comp (continuousOn_fst (s := S_box)) fun p (hp : p ∈ S_box) => hp.1).mul hX_c).mul hW'ext_c).sub
            ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hWext_c)).mul hFext_c)).add
            (continuousOn_const.mul (hA_c.comp (continuousOn_fst (s := S_box)) fun p (hp : p ∈ S_box) => hp.1))
        exact h1.congr fun p hp => by
          simp only [W'', Ioo_subset_Icc_self (hX_in p.1 hp.1 p.2 hp.2), ↓reduceDIte]
      exact (hω.continuousOn.comp (continuousOn_snd (s := S_box)) fun p (hp : p ∈ S_box) => hp.2).mul
        (((hX'_c.mul hW'ext_c).add (hX_c.mul (hdW'ext_c.add (hW''_c.mul hX'_c)))).neg)
    obtain ⟨MG', hMG'⟩ := ((isCompact_closedBall β₀ (1 / 4)).prod isCompact_Icc).exists_bound_of_continuousOn hG'_cont
    let d₀ : ℝ := ∫ η, ω η * deriv innerTheta η
    have hj_eq : ∀ β ∈ ball β₀ (1 / 4), j β = d₀⁻¹ * ((P_b β)⁻¹ * ∫ η in (-1 : ℝ)..1, G β η) := by
      intro β hβ
      have hβc : β ∈ closedBall β₀ (1 / 4) := ball_subset_closedBall hβ
      have hP16 : 16 ≤ P_b β := hPb_ge16 β hβc
      have hP0 : 0 < P_b β := by linarith only [hP16]
      have hpos : ∀ x, |innerC0 + P_b β * (x - 1)| ≤ 1 → 0 < x := fun x hx => by
        have h1 : |P_b β * (x - 1)| ≤ 3 := by
          have e : P_b β * (x - 1) = (innerC0 + P_b β * (x - 1)) - innerC0 := by ring
          rw [e]; exact (abs_sub _ _).trans (by linarith only [hx, hc0_abs])
        rw [abs_mul, abs_of_pos hP0] at h1
        have h2 : |x - 1| ≤ 1 / 4 := by nlinarith only [h1, hP16]
        linarith only [(abs_le.mp h2).1]
      unfold j R10.pinNormDenom pinRaw
      dsimp only [d₀]
      congr 1
      rw [pin_setIntegral_eq hωs hpos]
      have hfun : (fun x => ω (innerC0 + P_b β * (x - 1)) *
            (-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2)) =
          fun x => ω (innerC0 + P_b β * (x - 1)) *
            (-(X β (innerC0 + P_b β * (x - 1)) *
              asmW' K K' β ν (mZero K K' β ν) (X β (innerC0 + P_b β * (x - 1)))) - 2) := by
        funext x
        have hx : X β (innerC0 + P_b β * (x - 1)) = x := by
          simp only [X]; field_simp [hP0.ne']; ring
        rw [hx]
      rw [hfun, integral_comp_pin
        (fun η => ω η * (-(X β η * asmW' K K' β ν (mZero K K' β ν) (X β η)) - 2)) innerC0 hP0]
      congr 1
      have hsupp : ∫ η, ω η * (-(X β η * asmW' K K' β ν (mZero K K' β ν) (X β η)) - 2) =
          ∫ η in Ioc (-1 : ℝ) 1, ω η * (-(X β η * asmW' K K' β ν (mZero K K' β ν) (X β η)) - 2) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro η hη
        have h1 : 1 ≤ |η| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
          rcases hη with h | h
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl h.le)
        rw [hωs η h1, zero_mul]
      rw [hsupp, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine intervalIntegral.integral_congr fun η hη => ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hη
      have hXin := Ioo_subset_Icc_self (hX_in β hβc η hη)
      simp only [G, W'ext, hXin, ↓reduceDIte, hW'2_val β hβc _ hXin]
      rfl
    have hI_hd : ∀ β ∈ ball β₀ (1 / 4),
        HasDerivAt (fun t => ∫ η in (-1 : ℝ)..1, G t η) (∫ η in (-1 : ℝ)..1, G' β η) β := by
      intro β hβ
      obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hβ)
      exact intervalIntegral_hasDerivAt_of_box (G := G) (G' := G') (by norm_num : (-1 : ℝ) ≤ 1)
        hr0 (ball_subset_closedBall hβ)
        (fun t ht => by
          have htc : t ∈ closedBall β₀ (1 / 4) := ball_subset_closedBall (hr_sub ht)
          have hX_ct : ContinuousOn (fun η => X t η) (Icc (-1 : ℝ) 1) :=
            continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const _)
          have hW't : ContinuousOn (fun η => W'ext t (X t η)) (Icc (-1 : ℝ) 1) := by
            have h1' : ContinuousOn (ProfileC1.refW' K K' ν t) (Icc 0 2) := fun ξ hξ =>
              (hode_all t htc ξ hξ.1).2.2.2.continuousAt.continuousWithinAt
            exact (h1'.comp hX_ct fun η hη => Ioo_subset_Icc_self (hX_in t htc η hη)).congr fun η hη => by
              simp only [W'ext, Ioo_subset_Icc_self (hX_in t htc η hη), ↓reduceDIte,
                hW'2_val t htc _ (Ioo_subset_Icc_self (hX_in t htc η hη)), Function.comp_apply]
          exact hω.continuousOn.mul (((hX_ct.mul hW't).neg).sub continuousOn_const))
        hG'_cont
        (fun t ht η hη => hMG' (t, η) ⟨ball_subset_closedBall (hr_sub ht), hη⟩)
        (fun t ht η hη => hG_hd t (hr_sub ht) η hη)
    have hdj_ev : deriv j =ᶠ[𝓝 β₀] fun β =>
        d₀⁻¹ * (-(deriv P_b β / P_b β ^ 2) * (∫ η in (-1 : ℝ)..1, G β η) +
          (P_b β)⁻¹ * ∫ η in (-1 : ℝ)..1, G' β η) := by
      filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with β hβ
      have hβc : β ∈ closedBall β₀ (1 / 4) := ball_subset_closedBall hβ
      have hPne : P_b β ≠ 0 := ne_of_gt (by linarith only [hPb_ge16 β hβc])
      have hdP : HasDerivAt P_b (deriv P_b β) β :=
        ((hPb_cd.contDiffAt (isOpen_Ioi.mem_nhds (hball_ge β hβc).1)).differentiableAt one_ne_zero).hasDerivAt
      have hdPinv : HasDerivAt (fun t => (P_b t)⁻¹) (-(deriv P_b β / P_b β ^ 2)) β :=
        (hdP.inv hPne).congr_deriv (by ring)
      have h1 : HasDerivAt j (d₀⁻¹ * (-(deriv P_b β / P_b β ^ 2) * (∫ η in (-1 : ℝ)..1, G β η) +
          (P_b β)⁻¹ * ∫ η in (-1 : ℝ)..1, G' β η)) β := by
        refine ((hdPinv.mul (hI_hd β hβ)).const_mul d₀⁻¹).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hβ] with t ht
        exact hj_eq t ht
      exact h1.deriv
    have hcont_I : ContinuousAt (fun β => ∫ η in (-1 : ℝ)..1, G β η) β₀ :=
      (hI_hd β₀ (Metric.mem_ball_self (by norm_num))).continuousAt
    have hcont_I' : ContinuousAt (fun β => ∫ η in (-1 : ℝ)..1, G' β η) β₀ :=
      intervalIntegral_continuousAt_of_box (G' := G') (by norm_num : (-1 : ℝ) ≤ 1) hG'_cont hMG'
    have hPb_c0 : ContinuousAt P_b β₀ := (hPb_cd.contDiffAt (isOpen_Ioi.mem_nhds (show βG < β₀ by linarith only [hβG1]))).continuousAt
    have hPne0 : P_b β₀ ≠ 0 := ne_of_gt (by linarith only [hPb_ge16 β₀ (Metric.mem_closedBall_self (by norm_num))])
    have hcont_rhs : ContinuousAt (fun β =>
        d₀⁻¹ * (-(deriv P_b β / P_b β ^ 2) * (∫ η in (-1 : ℝ)..1, G β η) +
          (P_b β)⁻¹ * ∫ η in (-1 : ℝ)..1, G' β η)) β₀ :=
      continuousAt_const.mul
        ((((hP'cont.div (hPb_c0.pow 2) (pow_ne_zero 2 hPne0)).neg).mul hcont_I).add
          ((hPb_c0.inv₀ hPne0).mul hcont_I'))
    exact hcont_rhs.congr hdj_ev.symm
  obtain ⟨ha₀, ℓ_raw, ℓ, ℓ_raw', ℓ', j', hball_r, hd_raw, hd_ℓ, hd_j, hj_lo, hj_hi, hj'_bd,
    hexact, hnorm_eq, hloc, hop⟩ := hR β₀ hβR ν hν
  obtain ⟨ℓ_raw_c, ℓ_c, hball_c, hraw'_cont, hℓ'_cont⟩ := hC1 β₀ hβC1 ν hν hP'cont hj'cont
  have hraw_ev : ℓ_raw =ᶠ[𝓝 β₀] ℓ_raw_c := by
    filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with β hβ
    obtain ⟨hP1, h1, _, _, _⟩ := hball_r β hβ
    obtain ⟨hP2, h2, _, _, _⟩ := hball_c β hβ
    rw [h1, h2]
  have hℓ_ev : ℓ =ᶠ[𝓝 β₀] ℓ_c := by
    filter_upwards [Metric.ball_mem_nhds β₀ (by norm_num : (0 : ℝ) < 1 / 4)] with β hβ
    obtain ⟨hP1, _, h1, _, _⟩ := hball_r β hβ
    obtain ⟨hP2, _, h2, _, _⟩ := hball_c β hβ
    rw [h1, h2]
  refine ⟨ha₀, ℓ_raw, ℓ, ℓ_raw', ℓ', j', hball_r, hd_raw, hd_ℓ, hd_j,
    hraw'_cont.congr (hraw_ev.deriv.symm), hℓ'_cont.congr (hℓ_ev.deriv.symm),
    hj_lo, hj_hi, hj'_bd, hexact, hnorm_eq, hloc, hop⟩

end UnconditionalC1Discharges

/-! ### Section 2: Theorem `pinmodesv4:theorem` (`paper.txt` lines 16537–16611) -/

section PinModesTheorem

variable {K K' : ℝ → ℝ → ℝ}

/-- Atomic-`a` spectral decomposition of an actual `C¹` eigenmode derivative (`paper.txt` line 16560):
differentiating `L_dom t (φ_i_dom t) = lam_i(t) • φ_i_dom t` at `β` yields
`φ̇_i = ψ_i(φ̇_i) • φ_i + (ψ_j(𝓛̇ φ_i) / (λ_i - λ_j)) • φ_j + cauchyRes R 0 r₀ λ_i (𝓛̇ φ_i)`. -/
private lemma pinmodesv4_deriv_decomp_at {a β δ r₀ lam_i lam_j : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (L₀ : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Ld_dom : dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ_i_dom : ℝ → dom0Submodule ha} {lam_i_fn : ℝ → ℝ}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ_i φ_j : (ouDomain ha).prod (ouDomain ha)}
    {ψ_i ψ_j : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hL_hd : HasDerivAt L_dom Ld_dom β)
    (hL_at_β : ∀ w : dom0Submodule ha, L_dom β w = L₀ (dom0ToDom ha w))
    (hφ_cd : ContDiffOn ℝ 1 φ_i_dom (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_i_fn (ball β δ))
    (hφ_at_β : φ_i_dom β = dom0OfDom ha φ_i)
    (hlam_at : lam_i_fn β = lam_i)
    (heig_ball : ∀ t ∈ ball β δ, L_dom t (φ_i_dom t) = (lam_i_fn t : ℂ) • dom0Incl ha (φ_i_dom t))
    (HR : IsResolventOn L₀ (nonEig L₀) R)
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀)
    (hRc0 : ContinuousOn R (sphere (0 : ℂ) r₀))
    (hlam_in : |lam_i| < r₀)
    (hlam_ne : lam_i ≠ lam_j)
    (hP0_split : ∀ g, rieszP R 0 r₀ g =
      ψ_i g • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
      ψ_j g • (φ_j : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφi_eig : L₀ φ_i = (lam_i : ℂ) • (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψj_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ_j (L₀ U) = (lam_j : ℂ) * ψ_j (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψj_φi : ψ_j (φ_i : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0) :
    let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let φdot : H₀ := dom0Incl ha (β • deriv φ_i_dom β)
    φdot =
      (ψ_i φdot) • (φ_i : H₀) +
      (ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) / ((lam_i : ℂ) - (lam_j : ℂ))) • (φ_j : H₀) +
      cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i)) := by
  intro H₀ φdot
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_φ : HasDerivAt φ_i_dom (deriv φ_i_dom β) β :=
    ((hφ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lam : HasDerivAt lam_i_fn (deriv lam_i_fn β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lhs : HasDerivAt (fun t => L_dom t (φ_i_dom t))
      (Ld_dom (φ_i_dom β) + L_dom β (deriv φ_i_dom β)) β :=
    hasDerivAt_clm_apply_clm hL_hd hd_φ
  have hd_rhs : HasDerivAt (fun t => (lam_i_fn t : ℂ) • dom0Incl ha (φ_i_dom t))
      (((deriv lam_i_fn β : ℝ) : ℂ) • dom0Incl ha (φ_i_dom β) +
        (lam_i_fn β : ℂ) • dom0Incl ha (deriv φ_i_dom β)) β := by
    have h1 := hd_lam.ofReal_comp
    have h2 := hasDerivAt_clm_map (dom0Incl ha) hd_φ
    exact (h1.smul h2).congr_deriv (add_comm _ _)
  have hev : (fun t => L_dom t (φ_i_dom t)) =ᶠ[𝓝 β]
      (fun t => (lam_i_fn t : ℂ) • dom0Incl ha (φ_i_dom t)) := by
    filter_upwards [hnhds] with t ht; exact heig_ball t ht
  have hraw : Ld_dom (dom0OfDom ha φ_i) + L₀ (dom0ToDom ha (deriv φ_i_dom β)) =
      ((deriv lam_i_fn β : ℝ) : ℂ) • (φ_i : H₀) +
        (lam_i : ℂ) • dom0Incl ha (deriv φ_i_dom β) := by
    have h := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    rwa [hφ_at_β, hlam_at, hL_at_β, dom0Incl_dom0OfDom] at h
  have hβ_eq : (lam_i : ℂ) • φdot - L₀ (dom0ToDom ha (β • deriv φ_i_dom β)) =
      β • Ld_dom (dom0OfDom ha φ_i) - ((β * deriv lam_i_fn β : ℝ) : ℂ) • (φ_i : H₀) := by
    have h1 := congrArg (β • ·) hraw
    simp only [smul_add] at h1
    have hLsm : β • L₀ (dom0ToDom ha (deriv φ_i_dom β)) = L₀ (dom0ToDom ha (β • deriv φ_i_dom β)) := by
      have hsm : dom0ToDom ha (β • deriv φ_i_dom β) = (β : ℂ) • dom0ToDom ha (deriv φ_i_dom β) := by
        apply Subtype.ext
        change dom0Incl ha (β • deriv φ_i_dom β) = (β : ℂ) • dom0Incl ha (deriv φ_i_dom β)
        exact ((dom0Incl ha).map_smul_of_tower β _).trans (IsScalarTower.algebraMap_smul ℂ β _).symm
      rw [hsm, map_smul]
      exact (IsScalarTower.algebraMap_smul ℂ β _).symm
    have hR1 : β • ((deriv lam_i_fn β : ℝ) : ℂ) • (φ_i : H₀) =
        ((β * deriv lam_i_fn β : ℝ) : ℂ) • (φ_i : H₀) := by
      rw [← IsScalarTower.algebraMap_smul ℂ β _, smul_smul]
      congr 1; exact (Complex.ofReal_mul β (deriv lam_i_fn β)).symm
    have hR2 : β • (lam_i : ℂ) • dom0Incl ha (deriv φ_i_dom β) = (lam_i : ℂ) • φdot := by
      dsimp only [φdot]
      rw [(dom0Incl ha).map_smul_of_tower, smul_comm]
    rw [hLsm, hR1, hR2] at h1
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ((lam_i : ℂ) • φdot)]; exact h1.symm)
  have hψj_dot : ψ_j φdot = ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) / ((lam_i : ℂ) - (lam_j : ℂ)) := by
    have h1 := congrArg ψ_j hβ_eq
    rw [map_sub, map_sub, ψ_j.map_smul (lam_i : ℂ), hψj_eig,
      ψ_j.map_smul ((β * deriv lam_i_fn β : ℝ) : ℂ), hψj_φi, smul_eq_mul, smul_eq_mul,
      mul_zero, sub_zero] at h1
    have hval : (dom0ToDom ha (β • deriv φ_i_dom β) : H₀) = φdot := rfl
    rw [hval] at h1
    have hne : ((lam_i : ℂ) - (lam_j : ℂ)) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne)
    rw [eq_div_iff hne]
    linear_combination h1
  have hdist : dist (lam_i : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam_in
  have hQ_dot : φdot - rieszP R 0 r₀ φdot =
      cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i)) := by
    have h1 := congrArg (cauchyRes R 0 r₀ (lam_i : ℂ)) hβ_eq
    have hLHS := cauchyRes_apply_sub HR hr₀ hS0 hRc0 hdist (dom0ToDom ha (β • deriv φ_i_dom β))
    have hval : (dom0ToDom ha (β • deriv φ_i_dom β) : H₀) = φdot := rfl
    rw [hval] at hLHS
    have hkill := cauchyRes_apply_eigen HR hr₀ hS0 hRc0 hdist hdist φ_i hφi_eig
    rw [hLHS, map_sub, (cauchyRes R 0 r₀ (lam_i : ℂ)).map_smul ((β * deriv lam_i_fn β : ℝ) : ℂ),
      hkill, smul_zero, sub_zero] at h1
    exact h1
  dsimp only [φdot] at hQ_dot hψj_dot ⊢
  rw [← hQ_dot, ← hψj_dot, ← hP0_split]
  abel

/-- Pointwise triangle inequality for a linear combination of 5 `pairFormDomain` vectors. -/
private lemma ouRep_comb5_bound {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x)
    {c₁ c₂ c₃ c₄ : ℂ} {U₁ U₂ U₃ U₄ U₅ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (h₁ : R10.pairFormDomain ha U₁) (h₂ : R10.pairFormDomain ha U₂)
    (h₃ : R10.pairFormDomain ha U₃) (h₄ : R10.pairFormDomain ha U₄) (h₅ : R10.pairFormDomain ha U₅) :
    let V := c₁ • U₁ + c₂ • U₂ + (c₃ • U₃ + c₄ • U₄ + U₅)
    ‖ouRep ha V.1 x‖ + ‖ouRep ha V.2 x‖ ≤
      ‖c₁‖ * (‖ouRep ha U₁.1 x‖ + ‖ouRep ha U₁.2 x‖) +
      ‖c₂‖ * (‖ouRep ha U₂.1 x‖ + ‖ouRep ha U₂.2 x‖) +
      ‖c₃‖ * (‖ouRep ha U₃.1 x‖ + ‖ouRep ha U₃.2 x‖) +
      ‖c₄‖ * (‖ouRep ha U₄.1 x‖ + ‖ouRep ha U₄.2 x‖) +
      (‖ouRep ha U₅.1 x‖ + ‖ouRep ha U₅.2 x‖) := by
  intro V
  have hs1 := h₁.smul c₁; have hs2 := h₂.smul c₂; have hs3 := h₃.smul c₃; have hs4 := h₄.smul c₄
  have h12 := hs1.add hs2; have h34 := hs3.add hs4; have h345 := h34.add h₅; have hV := h12.add h345
  have hfst : ouRep ha V.1 x =
      c₁ * ouRep ha U₁.1 x + c₂ * ouRep ha U₂.1 x +
        (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x + ouRep ha U₅.1 x) := by
    change ouRep ha ((c₁ • U₁ + c₂ • U₂).1 + (c₃ • U₃ + c₄ • U₄ + U₅).1) x = _
    rw [ouRep_add_of_mem ha h12.1 h345.1 hV.1 hx,
      Prod.fst_add (c₁ • U₁) (c₂ • U₂), ouRep_add_of_mem ha hs1.1 hs2.1 h12.1 hx,
      Prod.fst_add (c₃ • U₃ + c₄ • U₄) U₅, ouRep_add_of_mem ha h34.1 h₅.1 h345.1 hx,
      Prod.fst_add (c₃ • U₃) (c₄ • U₄), ouRep_add_of_mem ha hs3.1 hs4.1 h34.1 hx,
      Prod.smul_fst, Prod.smul_fst, Prod.smul_fst, Prod.smul_fst,
      ouRep_smul_of_mem ha c₁ h₁.1 hs1.1 hx, ouRep_smul_of_mem ha c₂ h₂.1 hs2.1 hx,
      ouRep_smul_of_mem ha c₃ h₃.1 hs3.1 hx, ouRep_smul_of_mem ha c₄ h₄.1 hs4.1 hx]
  have hsnd : ouRep ha V.2 x =
      c₁ * ouRep ha U₁.2 x + c₂ * ouRep ha U₂.2 x +
        (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x + ouRep ha U₅.2 x) := by
    change ouRep ha ((c₁ • U₁ + c₂ • U₂).2 + (c₃ • U₃ + c₄ • U₄ + U₅).2) x = _
    rw [ouRep_add_of_mem ha h12.2 h345.2 hV.2 hx,
      Prod.snd_add (c₁ • U₁) (c₂ • U₂), ouRep_add_of_mem ha hs1.2 hs2.2 h12.2 hx,
      Prod.snd_add (c₃ • U₃ + c₄ • U₄) U₅, ouRep_add_of_mem ha h34.2 h₅.2 h345.2 hx,
      Prod.snd_add (c₃ • U₃) (c₄ • U₄), ouRep_add_of_mem ha hs3.2 hs4.2 h34.2 hx,
      Prod.smul_snd, Prod.smul_snd, Prod.smul_snd, Prod.smul_snd,
      ouRep_smul_of_mem ha c₁ h₁.2 hs1.2 hx, ouRep_smul_of_mem ha c₂ h₂.2 hs2.2 hx,
      ouRep_smul_of_mem ha c₃ h₃.2 hs3.2 hx, ouRep_smul_of_mem ha c₄ h₄.2 hs4.2 hx]
  have hb1 : ‖ouRep ha V.1 x‖ ≤ ‖c₁‖ * ‖ouRep ha U₁.1 x‖ + ‖c₂‖ * ‖ouRep ha U₂.1 x‖ +
      ‖c₃‖ * ‖ouRep ha U₃.1 x‖ + ‖c₄‖ * ‖ouRep ha U₄.1 x‖ + ‖ouRep ha U₅.1 x‖ := by
    rw [hfst]
    have t1 := norm_add_le (c₁ * ouRep ha U₁.1 x + c₂ * ouRep ha U₂.1 x)
      (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x + ouRep ha U₅.1 x)
    have t2 := norm_add_le (c₁ * ouRep ha U₁.1 x) (c₂ * ouRep ha U₂.1 x)
    have t3 := norm_add_le (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x) (ouRep ha U₅.1 x)
    have t4 := norm_add_le (c₃ * ouRep ha U₃.1 x) (c₄ * ouRep ha U₄.1 x)
    simp only [norm_mul] at t2 t4
    linarith only [t1, t2, t3, t4]
  have hb2 : ‖ouRep ha V.2 x‖ ≤ ‖c₁‖ * ‖ouRep ha U₁.2 x‖ + ‖c₂‖ * ‖ouRep ha U₂.2 x‖ +
      ‖c₃‖ * ‖ouRep ha U₃.2 x‖ + ‖c₄‖ * ‖ouRep ha U₄.2 x‖ + ‖ouRep ha U₅.2 x‖ := by
    rw [hsnd]
    have t1 := norm_add_le (c₁ * ouRep ha U₁.2 x + c₂ * ouRep ha U₂.2 x)
      (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x + ouRep ha U₅.2 x)
    have t2 := norm_add_le (c₁ * ouRep ha U₁.2 x) (c₂ * ouRep ha U₂.2 x)
    have t3 := norm_add_le (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x) (ouRep ha U₅.2 x)
    have t4 := norm_add_le (c₃ * ouRep ha U₃.2 x) (c₄ * ouRep ha U₄.2 x)
    simp only [norm_mul] at t2 t4
    linarith only [t1, t2, t3, t4]
  linarith only [hb1, hb2]

/-- Symmetric observation-strip inclusion `obsStrip Ps M ⊆ obsStrip P_b (M + 1)` and pin-support
inclusion `{x | |c₀ + P_b (x - 1)| ≤ 1} ⊆ obsStrip Ps M` for `M ≥ 1` and `|Ps / P_b - 1|` small. -/
private lemma obsStrip_inclusions {Ps P_b M : ℝ}
    (hPs16 : 16 ≤ Ps) (hPb16 : 16 ≤ P_b) (hM1 : 1 ≤ M)
    (hlogPs4 : 4 ≤ Real.log Ps) (hlogPb4 : 4 ≤ Real.log P_b)
    (hrat : |Ps / P_b - 1| ≤ 1 / (8 * (M + 1))) :
    R10.obsStrip Ps M ⊆ R10.obsStrip P_b (M + 1) ∧
    ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip Ps M := by
  have hPs0 : 0 < Ps := by linarith only [hPs16]
  have hPb0 : 0 < P_b := by linarith only [hPb16]
  have hc0 : |innerC0| ≤ 2 := by
    have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hrat_half : |Ps / P_b - 1| ≤ 1 / 2 :=
    hrat.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1])
  have hPs_lo : P_b / 2 ≤ Ps := by
    have h1 := (abs_le.mp hrat_half).1
    have h2 : 1 / 2 ≤ Ps / P_b := by linarith only [h1]
    rw [le_div_iff₀ hPb0] at h2; linarith only [h2]
  have hPs_hi : Ps ≤ 2 * P_b := by
    have h1 := (abs_le.mp hrat_half).2
    have h2 : Ps / P_b ≤ 3 / 2 := by linarith only [h1]
    rw [div_le_iff₀ hPb0] at h2; linarith only [h2, hPb0]
  have hPb_rat : |P_b / Ps - 1| ≤ 1 / (4 * (M + 1)) := by
    have h1 : P_b / Ps - 1 = -(P_b / Ps) * (Ps / P_b - 1) := by field_simp [hPs0.ne', hPb0.ne']; ring
    rw [h1, abs_mul, abs_neg, abs_div, abs_of_pos hPb0, abs_of_pos hPs0]
    have hPbPs : P_b / Ps ≤ 2 := (div_le_iff₀ hPs0).mpr (by linarith only [hPs_lo])
    calc P_b / Ps * |Ps / P_b - 1| ≤ 2 * (1 / (8 * (M + 1))) :=
          mul_le_mul hPbPs hrat (abs_nonneg _) (by norm_num)
      _ = 1 / (4 * (M + 1)) := by field_simp; ring
  have hlog_diff : Real.log Ps ≤ Real.log P_b + 1 / (8 * (M + 1)) := by
    have h1 : Real.log (Ps / P_b) ≤ Ps / P_b - 1 := Real.log_le_sub_one_of_pos (div_pos hPs0 hPb0)
    rw [Real.log_div hPs0.ne' hPb0.ne'] at h1
    linarith only [h1, (abs_le.mp hrat).2]
  constructor
  · intro x ⟨hx0, hη⟩
    refine ⟨hx0, ?_⟩
    have hsplit : innerC0 + P_b * (x - 1) =
        (P_b / Ps) * (innerC0 + Ps * (x - 1)) - (P_b / Ps - 1) * innerC0 := by
      field_simp [hPs0.ne']; ring
    rw [hsplit]
    have hPbPs_le : P_b / Ps ≤ 1 + 1 / (4 * (M + 1)) := by linarith only [(abs_le.mp hPb_rat).2]
    have ht1 : |(P_b / Ps) * (innerC0 + Ps * (x - 1))| ≤ (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps) := by
      rw [abs_mul, abs_of_pos (div_pos hPb0 hPs0)]
      exact mul_le_mul hPbPs_le hη (abs_nonneg _) (by positivity)
    have ht2 : |(P_b / Ps - 1) * innerC0| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |P_b / Ps - 1| * |innerC0| ≤ (1 / (4 * (M + 1))) * 2 :=
            mul_le_mul hPb_rat hc0 (abs_nonneg _) (by positivity)
        _ ≤ (1 / 4) * 2 := by
            have h4 : (4 : ℝ) ≤ 4 * (M + 1) := by linarith only [hM1]
            have : 1 / (4 * (M + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
            linarith only [this]
        _ = 1 / 2 := by norm_num
    have hM_div : 1 / (4 * (M + 1)) * M ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1]
    have hprod : (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps) ≤ (M + 1 / 4) * Real.log P_b + 1 / 4 := by
      have h1 : (1 + 1 / (4 * (M + 1))) * M ≤ M + 1 / 4 := by
        rw [add_mul, one_mul]; linarith only [hM_div]
      have h2 : (M + 1 / 4) * (1 / (8 * (M + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1]
      calc (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps)
          = ((1 + 1 / (4 * (M + 1))) * M) * Real.log Ps := by ring
        _ ≤ (M + 1 / 4) * (Real.log P_b + 1 / (8 * (M + 1))) :=
            mul_le_mul h1 hlog_diff (by linarith only [hlogPs4]) (by positivity)
        _ = (M + 1 / 4) * Real.log P_b + (M + 1 / 4) * (1 / (8 * (M + 1))) := by ring
        _ ≤ (M + 1 / 4) * Real.log P_b + 1 / 4 := by linarith only [h2]
    have hfin : (M + 1 / 4) * Real.log P_b + 1 / 4 + 1 / 2 ≤ (M + 1) * Real.log P_b := by
      nlinarith only [hlogPb4]
    exact (abs_sub _ _).trans (by linarith only [ht1, ht2, hprod, hfin])
  · intro x hx
    have hdx : |P_b * (x - 1)| ≤ 3 := by
      have e : P_b * (x - 1) = (innerC0 + P_b * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith only [hx, hc0])
    rw [abs_mul, abs_of_pos hPb0] at hdx
    have hx0 : 0 ≤ x := by
      have : |x - 1| ≤ 1 / 4 := by nlinarith only [hdx, hPb16]
      linarith only [(abs_le.mp this).1]
    refine ⟨hx0, ?_⟩
    have hsplit : innerC0 + Ps * (x - 1) =
        (Ps / P_b) * (innerC0 + P_b * (x - 1)) - (Ps / P_b - 1) * innerC0 := by
      field_simp [hPb0.ne']; ring
    rw [hsplit]
    have ht1 : |(Ps / P_b) * (innerC0 + P_b * (x - 1))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (div_pos hPs0 hPb0)]
      have hPsPb : Ps / P_b ≤ 2 := (div_le_iff₀ hPb0).mpr hPs_hi
      calc Ps / P_b * |innerC0 + P_b * (x - 1)| ≤ 2 * 1 := mul_le_mul hPsPb hx (abs_nonneg _) (by norm_num)
        _ = 2 := mul_one _
    have ht2 : |(Ps / P_b - 1) * innerC0| ≤ 1 := by
      rw [abs_mul]
      calc |Ps / P_b - 1| * |innerC0| ≤ (1 / 2) * 2 := mul_le_mul hrat_half hc0 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_sub _ _).trans (by nlinarith only [ht1, ht2, hM1, hlogPs4])

/-- Real-valuedness of `R10.pinCLM` on any conjugation-invariant vector `star U = U`. -/
private lemma pinCLM_im_eq_zero_of_star {a P : ℝ} {ω w' : ℝ → ℝ}
    (hP : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hU : star U = U) :
    (R10.pinCLM a ω P w' hP hω hωs U).im = 0 := by
  have hU2 : star U.2 = U.2 := congrArg Prod.snd hU
  have hU2_ae : ∀ᵐ x ∂(ouMeasure a), (U.2 : ℝ → ℂ) x = conj ((U.2 : ℝ → ℂ) x) := by
    have h1 := Lp_star_ae U.2
    have h2 : ((star U.2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] (U.2 : ℝ → ℂ) := by
      rw [hU2]
    filter_upwards [h1, h2] with x hx1 hx2
    exact hx2.symm.trans hx1
  have hW_mem := R10.memLp_pinWeight a hP hω hωs
  have hin_im : (inner ℂ (hW_mem.toLp (R10.pinWeight a ω P)) U.2).im = 0 := by
    rw [L2.inner_def]
    have h_ae : (fun x => inner ℂ ((hW_mem.toLp (R10.pinWeight a ω P) : Lp ℂ 2 (ouMeasure a)) x)
        ((U.2 : Lp ℂ 2 (ouMeasure a)) x)) =ᵐ[ouMeasure a]
        fun x => (((ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re : ℝ)) : ℂ) := by
      filter_upwards [hW_mem.coeFn_toLp, hU2_ae] with x hW hUre
      rw [hW, RCLike.inner_apply']
      have him : ((U.2 : ℝ → ℂ) x).im = 0 := by
        have := congrArg Complex.im hUre; simp only [Complex.conj_im] at this; linarith
      have hU_eq : (U.2 : ℝ → ℂ) x = (((U.2 : ℝ → ℂ) x).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      rw [R10.pinWeight, Complex.conj_ofReal]
      conv_lhs => rw [hU_eq]
      exact (Complex.ofReal_mul _ _).symm
    rw [integral_congr_ae h_ae,
      show (∫ x, (((ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re : ℝ)) : ℂ) ∂ouMeasure a) =
        ((∫ x, ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re ∂ouMeasure a : ℝ) : ℂ) from
        integral_ofReal, Complex.ofReal_im]
  unfold R10.pinCLM R10.pinRawCLM
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hin_im, mul_zero, zero_mul, add_zero]

/-- Real-valuedness of `ψ U` when `ψ (star g) = conj (ψ g)` and `star U = U`. -/
private lemma dual_im_eq_zero_of_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Star E] {ψ : E →L[ℂ] ℂ} (hψ : ∀ g, ψ (star g) = conj (ψ g)) {U : E} (hU : star U = U) :
    (ψ U).im = 0 := by
  have h1 : ψ U = conj (ψ U) := by conv_lhs => rw [← hU]; exact hψ U
  have h2 := congrArg Complex.im h1
  simp only [Complex.conj_im] at h2
  linarith

/-- Atomic-`a` helper aligning two real eigenvectors `φ₁, φ₂` of the same 1D spectral projection
`P g = ψ₁ g • φ₁ = ψ₂ g • φ₂`, where `1 / √2 ≤ ‖φ₁‖ ≤ 1` (Hilbert unit) and `‖φ₂‖ = 1` (`Prod` unit). -/
private lemma weak_col_align_at {a : ℝ}
    {P : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ₁ φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    {ψ₁ ψ₂ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (h1_lo : 1 / Real.sqrt 2 ≤ ‖φ₁‖) (h1_hi : ‖φ₁‖ ≤ 1) (h2 : ‖φ₂‖ = 1)
    (hs1 : star φ₁ = φ₁) (hs2 : star φ₂ = φ₂)
    (hP1 : ∀ g, P g = ψ₁ g • φ₁) (hP2 : ∀ g, P g = ψ₂ g • φ₂)
    (hψ22 : ψ₂ φ₂ = 1) :
    ∃ s : ℝ, 1 ≤ |s| ∧ |s| ≤ Real.sqrt 2 ∧ s ≠ 0 ∧
      φ₂ = (s : ℂ) • φ₁ ∧ (∀ g, ψ₁ g = (s : ℂ) * ψ₂ g) := by
  have hφ1_ne : φ₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1_lo
    have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith only [h1_lo, this]
  have hφ2_eq : φ₂ = ψ₁ φ₂ • φ₁ := by
    have h := hP1 φ₂
    rw [hP2 φ₂, hψ22, one_smul] at h
    exact h
  have hnorm_eq : ‖ψ₁ φ₂‖ * ‖φ₁‖ = 1 := by
    have := congrArg norm hφ2_eq; rw [h2, norm_smul] at this; exact this.symm
  have hstar_eq : conj (ψ₁ φ₂) = ψ₁ φ₂ := by
    have h := congrArg star hφ2_eq
    rw [hs2, Prod_Lp_star_smul, hs1] at h
    have hsub : (conj (ψ₁ φ₂) - ψ₁ φ₂) • φ₁ = 0 := by
      rw [sub_smul, ← h, ← hφ2_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ1_ne)
  have him : (ψ₁ φ₂).im = 0 := by
    have := congrArg Complex.im hstar_eq; simp only [Complex.conj_im] at this; linarith
  let s : ℝ := (ψ₁ φ₂).re
  have hsC : ψ₁ φ₂ = (s : ℂ) := Complex.ext rfl (by simp [him])
  rw [hsC] at hφ2_eq hnorm_eq
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hs_lo : 1 ≤ |s| := by nlinarith only [hnorm_eq, h1_hi, abs_nonneg s]
  have hs_hi : |s| ≤ Real.sqrt 2 := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h1 : |s| * (1 / Real.sqrt 2) ≤ 1 := by
      calc |s| * (1 / Real.sqrt 2) ≤ |s| * ‖φ₁‖ := mul_le_mul_of_nonneg_left h1_lo (abs_nonneg s)
        _ = 1 := hnorm_eq
    rwa [mul_one_div, div_le_one hsq2] at h1
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs_lo; linarith only [hs_lo]
  refine ⟨s, hs_lo, hs_hi, hs_ne, hφ2_eq, fun g => ?_⟩
  have hPg := (hP1 g).symm.trans (hP2 g)
  rw [hφ2_eq, smul_smul] at hPg
  have hsub : (ψ₁ g - ψ₂ g * (s : ℂ)) • φ₁ = 0 := by rw [sub_smul, hPg, sub_self]
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ1_ne)
  rw [heq, mul_comm]

/-- Helper: `1 / √2 ≤ ‖U‖ ≤ 1` for a Hilbert-unit vector `‖U.1‖² + ‖U.2‖² = 1`. -/
private lemma prod_norm_bounds_of_hilb_unit {H : Type*} [NormedAddCommGroup H]
    {U : H × H} (hU : ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2 = 1) :
    1 / Real.sqrt 2 ≤ ‖U‖ ∧ ‖U‖ ≤ 1 := by
  have h1 : ‖U.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖U.2‖, norm_nonneg U.1]
  have h2 : ‖U.2‖ ≤ 1 := by nlinarith [sq_nonneg ‖U.1‖, norm_nonneg U.2]
  have hhi : ‖U‖ ≤ 1 := by rw [Prod.norm_def]; exact max_le h1 h2
  have hlo : 1 / Real.sqrt 2 ≤ ‖U‖ := by
    have hsq : 1 / 2 ≤ ‖U‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖U.1‖ ‖U.2‖ with hle | hle
      · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖U.1‖, sq_nonneg ‖U.2‖, hle, norm_nonneg U.1, norm_nonneg U.2, hU]
      · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖U.1‖, sq_nonneg ‖U.2‖, hle, norm_nonneg U.1, norm_nonneg U.2, hU]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg U), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
    exact hsqrt
  exact ⟨hlo, hhi⟩

/-- Helper: `cauchyRes R 0 r z = reducedResOp R r z`. -/
private lemma cauchyRes_eq_reducedResOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℂ → E →L[ℂ] E) (r : ℝ) (z : ℂ) :
    cauchyRes R 0 r z = reducedResOp R r z := by
  unfold cauchyRes reducedResOp; rfl

set_option maxHeartbeats 1600000 in
/-- Atomic-`a` engine for **Theorem `pinmodesv4:theorem`**:
combines the spectral decomposition of `φ̇_i` (`i ∈ {s, amp}`), `physOpDom_Ldot_eq`, the three
local reduced resolvent bounds (drift source, ordinary `M φ`, burning `C_r ℬ_β φ`), and
`pinparamv4:localrow` to deduce both `(pinmodesv4:localderivative)` and `(pinmodesv4:c)`. -/
private lemma pinmodesv4_local_deriv_at {a β δ r₀ Ps P_b M_use ν lamS lamA : ℝ}
    {C_loc_m C_wg C_col C_o1 C_o2 C_dr C_ord C_mix C_R C_pin KN : ℝ}
    {k_wg k_col k_o1 k_o2 D_dr D_ord D_mix : ℕ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hδ : 0 < δ) (hr₀ : r₀ = (1 / 32 : ℝ) * a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (hPs0 : 0 < Ps) (hPb0 : 0 < P_b) (hPb1 : 1 ≤ P_b) (hPs_le_2Pb : Ps ≤ 2 * P_b)
    (hstrip_sub : R10.obsStrip Ps M_use ⊆ R10.obsStrip P_b (M_use + 1))
    (hpin_sub : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip Ps M_use)
    (hCloc0 : 0 ≤ C_loc_m) (hCwg0 : 0 ≤ C_wg) (hCcol0 : 0 ≤ C_col)
    (hCo10 : 0 ≤ C_o1) (hCo20 : 0 ≤ C_o2) (hCdr0 : 0 ≤ C_dr) (hCord0 : 0 ≤ C_ord)
    (hCmix0 : 0 ≤ C_mix) (hCR0 : 0 ≤ C_R) (hCpin0 : 0 ≤ C_pin) (hKN0 : 0 ≤ KN)
    (Pr : CoupledProfile)
    (hμ0 : 0 < Pr.μ) (hμ_P : Pr.μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9)
    (hlamS_le1 : |lamS| ≤ 1) (hlamA_le1 : |lamA| ≤ 1) (hlam_ne : lamS ≠ lamA)
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {Ld_dom : dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φ_s_dom φ_amp_dom : ℝ → dom0Submodule ha}
    {lamS_fn lamA_fn : ℝ → ℝ}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φS φA : (ouDomain ha).prod (ouDomain ha)}
    {ψS ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {ℓ : ℝ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {ℓ' : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hL_hd : HasDerivAt L_dom Ld_dom β)
    (hL_at_β : ∀ w : dom0Submodule ha,
      L_dom β w = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha w))
    (hφs_cd : ContDiffOn ℝ 1 φ_s_dom (ball β δ))
    (hφa_cd : ContDiffOn ℝ 1 φ_amp_dom (ball β δ))
    (hlamS_cd : ContDiffOn ℝ 1 lamS_fn (ball β δ))
    (hlamA_cd : ContDiffOn ℝ 1 lamA_fn (ball β δ))
    (hφs_at : φ_s_dom β = dom0OfDom ha φS) (hφa_at : φ_amp_dom β = dom0OfDom ha φA)
    (hlamS_at : lamS_fn β = lamS) (hlamA_at : lamA_fn β = lamA)
    (hφs_eig_b : ∀ t ∈ ball β δ, L_dom t (φ_s_dom t) = (lamS_fn t : ℂ) • dom0Incl ha (φ_s_dom t))
    (hφa_eig_b : ∀ t ∈ ball β δ, L_dom t (φ_amp_dom t) = (lamA_fn t : ℂ) • dom0Incl ha (φ_amp_dom t))
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS0 : sphere (0 : ℂ) r₀ ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc0 : ContinuousOn R (sphere (0 : ℂ) r₀))
    (hP0_split : ∀ g, rieszP R 0 r₀ g =
      ψS g • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
      ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS =
      (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA =
      (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψS_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
        (lamS : ℂ) * ψS (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψA_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
        (lamA : ℂ) * ψA (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψS_A : ψS (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψA_S : ψA (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ 1)
    (hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ KN * (a + 1) ^ 2)
    (hψA_n : ‖ψA‖ ≤ KN * (a + 1) ^ 19)
    (hγS : ‖ψS (dom0Incl ha (β • deriv φ_s_dom β))‖ ≤ C_wg * (a + 1) ^ k_wg)
    (hφA_dot_n : ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * (a + 1) ^ k_col)
    (hd_as : ‖ψA (β • Ld_dom (dom0OfDom ha φS))‖ / |lamS - lamA| ≤ C_o1 * (a + 1) ^ k_o1)
    (hd_sa : ‖ψS (β • Ld_dom (dom0OfDom ha φA))‖ / |lamA - lamS| ≤ C_o2 * (a + 1) ^ k_o2)
    (hφS_loc : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_loc_m * (a + 1) ^ 22)
    (hφA_loc : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_loc_m * (a + 1) ^ 22)
    {adot mudot : ℝ} (hadot : |adot| ≤ 21 / 10) (hmudot : |mudot| ≤ 9 * Pr.μ)
    {BS BA : Lp ℂ 2 (ouMeasure a)}
    (hBS_n : ‖BS‖ ≤ C_R * (a + 1) ^ 26) (hBA_n : ‖BA‖ ≤ C_R * (a + 1) ^ 26)
    (hLdS : β • Ld_dom (dom0OfDom ha φS) =
      (adot : ℂ) • (-dom0Dil ha (dom0OfDom ha φS)) +
      (mudot : ℂ) • ((φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, 0) +
      R10.burnSource ν Pr BS)
    (hLdA : β • Ld_dom (dom0OfDom ha φA) =
      (adot : ℂ) • (-dom0Dil ha (dom0OfDom ha φA)) +
      (mudot : ℂ) • ((φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, 0) +
      R10.burnSource ν Pr BA)
    (hDr_S : R10.pairFormDomain ha (cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS))) ∧
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS))).1 x‖ +
        ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS))).2 x‖ ≤
          C_dr * (a + 1) ^ D_dr)
    (hDr_A : R10.pairFormDomain ha (cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA))) ∧
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA))).1 x‖ +
        ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA))).2 x‖ ≤
          C_dr * (a + 1) ^ D_dr)
    (hOrd : ∀ (z : ℂ), z ∈ closedBall (0 : ℂ) (r₀ / 2) →
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (cauchyRes R 0 r₀ z g) ∧
        ∀ x ∈ R10.obsStrip Ps M_use,
          ‖ouRep ha (cauchyRes R 0 r₀ z g).1 x‖ + ‖ouRep ha (cauchyRes R 0 r₀ z g).2 x‖ ≤
            4 * C_ord * (a + 1) ^ D_ord * Real.sqrt Ps * ‖g‖)
    (hBurn : ∀ (z : ℂ), z ∈ closedBall (0 : ℂ) (r₀ / 2) →
      ∀ h : Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (cauchyRes R 0 r₀ z (R10.burnSource ν Pr h)) ∧
        R10.stripSup ha P_b (M_use + 1) (cauchyRes R 0 r₀ z (R10.burnSource ν Pr h)) ≤
          2 * C_mix * (a + 1) ^ D_mix * ‖h‖)
    (hℓ_hd : HasDerivAt ℓ ℓ' β)
    (hℓ_loc : ∀ (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (S : ℝ),
      U.2 ∈ formDomain ha →
      (∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → ‖ouRep ha U.2 x‖ ≤ S) →
      ‖ℓ β U‖ + ‖(β • ℓ') U‖ ≤ C_pin * S / P_b) :
    let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let C_ld : ℝ :=
      (C_wg + KN * C_col + C_o1 + C_o2) * C_loc_m + (21 / 10) * C_dr +
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) + 4 * C_mix * C_R
    let D_ld : ℕ :=
      max (max (max (k_wg + 22) (19 + k_col + 22)) (max (k_o1 + 22) (k_o2 + 22)))
        (max D_dr (max (D_ord + 11) (D_mix + 26)))
    let c_s : ℝ → ℂ := fun t => ℓ t (dom0Incl ha (φ_s_dom t))
    let c_a : ℝ → ℂ := fun t => ℓ t (dom0Incl ha (φ_amp_dom t))
    (∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).1 x‖ +
        ‖ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).2 x‖ ≤ C_ld * (a + 1) ^ D_ld) ∧
    (∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ +
        ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).2 x‖ ≤ C_ld * (a + 1) ^ D_ld) ∧
    R10.stripSup ha Ps M_use (dom0Incl ha (β • deriv φ_s_dom β)) ≤ C_ld * (a + 1) ^ D_ld ∧
    R10.stripSup ha Ps M_use (dom0Incl ha (β • deriv φ_amp_dom β)) ≤ C_ld * (a + 1) ^ D_ld ∧
    HasDerivAt c_s (ℓ' (φS : H₀) + ℓ β (dom0Incl ha (deriv φ_s_dom β))) β ∧
    HasDerivAt c_a (ℓ' (φA : H₀) + ℓ β (dom0Incl ha (deriv φ_amp_dom β))) β ∧
    ‖c_s β‖ + ‖ℓ β (dom0Incl ha (β • deriv φ_s_dom β))‖ + ‖β • deriv c_s β‖ ≤
      (2 * C_pin * (C_loc_m + C_ld)) * (a + 1) ^ (max 22 D_ld) / P_b ∧
    ‖c_a β‖ + ‖ℓ β (dom0Incl ha (β • deriv φ_amp_dom β))‖ + ‖β • deriv c_a β‖ ≤
      (2 * C_pin * (C_loc_m + C_ld)) * (a + 1) ^ (max 22 D_ld) / P_b := by
  intro H₀ C_ld D_ld c_s c_a
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; positivity
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hlamS_in : |lamS| < r₀ := by rw [hr₀]; linarith only [hlamS_le1, ha800]
  have hlamA_in : |lamA| < r₀ := by rw [hr₀]; linarith only [hlamA_le1, ha800]
  have hlamS_cb : (lamS : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, hr₀]; linarith only [hlamS_le1, ha800]
  have hlamA_cb : (lamA : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, hr₀]; linarith only [hlamA_le1, ha800]
  have hφS_dom : R10.pairFormDomain ha (φS : H₀) := R10.pairFormDomain.of_ouDomain φS.2
  have hφA_dom : R10.pairFormDomain ha (φA : H₀) := R10.pairFormDomain.of_ouDomain φA.2
  have hμ_sqPs : Pr.μ * Real.sqrt Ps ≤ 2 * 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9 := by
    have hPs_le : Real.sqrt Ps ≤ 2 * P_b := by
      rcases le_or_gt Ps 1 with h1 | h1
      · have hsq1 : Real.sqrt Ps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        linarith only [hsq1, hPb1]
      · have hsq : Real.sqrt Ps ≤ Ps := by
          have : Real.sqrt Ps ^ 2 = Ps := Real.sq_sqrt hPs0.le
          nlinarith only [this, h1, Real.sqrt_nonneg Ps]
        exact hsq.trans hPs_le_2Pb
    calc Pr.μ * Real.sqrt Ps ≤ Pr.μ * (2 * P_b) := mul_le_mul_of_nonneg_left hPs_le hμ0.le
      _ = 2 * (Pr.μ * P_b) := by ring
      _ ≤ 2 * (14400 * 10 ^ 5 * 480 * (a + 1) ^ 9) := by linarith only [hμ_P]
      _ = 2 * 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9 := by ring
  have hγA : ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ ≤ KN * C_col * (a + 1) ^ (19 + k_col) := by
    calc ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖
        ≤ ‖ψA‖ * ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ := ψA.le_opNorm _
      _ ≤ (KN * (a + 1) ^ 19) * (C_col * (a + 1) ^ k_col) :=
          mul_le_mul hψA_n hφA_dot_n (norm_nonneg _) (by positivity)
      _ = KN * C_col * ((a + 1) ^ 19 * (a + 1) ^ k_col) := by ring
      _ = KN * C_col * (a + 1) ^ (19 + k_col) := by rw [← pow_add]
  have hS_decomp : dom0Incl ha (β • deriv φ_s_dom β) =
      (ψS (dom0Incl ha (β • deriv φ_s_dom β))) • (φS : H₀) +
      (ψA (β • Ld_dom (dom0OfDom ha φS)) / ((lamS : ℂ) - (lamA : ℂ))) • (φA : H₀) +
      ((adot : ℂ) • cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS)) +
        (mudot : ℂ) • cauchyRes R 0 r₀ (lamS : ℂ) ((φS : H₀).1, 0) +
        cauchyRes R 0 r₀ (lamS : ℂ) (R10.burnSource ν Pr BS)) := by
    have h0 := pinmodesv4_deriv_decomp_at ha hδ hr₀_pos
      (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      hL_hd hL_at_β hφs_cd hlamS_cd hφs_at hlamS_at hφs_eig_b
      HR hS0 hRc0 hlamS_in hlam_ne hP0_split hφS_eig hψA_eig hψA_S
    nth_rw 1 [h0]; congr 1
    rw [hLdS, map_add, map_add, (cauchyRes R 0 r₀ (lamS : ℂ)).map_smul (adot : ℂ),
      (cauchyRes R 0 r₀ (lamS : ℂ)).map_smul (mudot : ℂ)]
  have hA_decomp : dom0Incl ha (β • deriv φ_amp_dom β) =
      (ψA (dom0Incl ha (β • deriv φ_amp_dom β))) • (φA : H₀) +
      (ψS (β • Ld_dom (dom0OfDom ha φA)) / ((lamA : ℂ) - (lamS : ℂ))) • (φS : H₀) +
      ((adot : ℂ) • cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA)) +
        (mudot : ℂ) • cauchyRes R 0 r₀ (lamA : ℂ) ((φA : H₀).1, 0) +
        cauchyRes R 0 r₀ (lamA : ℂ) (R10.burnSource ν Pr BA)) := by
    have h0 := pinmodesv4_deriv_decomp_at ha hδ hr₀_pos
      (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      hL_hd hL_at_β hφa_cd hlamA_cd hφa_at hlamA_at hφa_eig_b
      HR hS0 hRc0 hlamA_in hlam_ne.symm (fun g => by rw [hP0_split g, add_comm]) hφA_eig hψS_eig hψS_A
    nth_rw 1 [h0]; congr 1
    rw [hLdA, map_add, map_add, (cauchyRes R 0 r₀ (lamA : ℂ)).map_smul (adot : ℂ),
      (cauchyRes R 0 r₀ (lamA : ℂ)).map_smul (mudot : ℂ)]
  -- Exponent inequalities into `D_ld`
  have hp_wg : (a + 1) ^ (k_wg + 22) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hp_col : (a + 1) ^ (19 + k_col + 22) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hp_o1 : (a + 1) ^ (k_o1 + 22) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hp_o2 : (a + 1) ^ (k_o2 + 22) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hp_dr : (a + 1) ^ D_dr ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_right _ _))
  have hp_ord : (a + 1) ^ (D_ord + 11) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hp_mix : (a + 1) ^ (D_mix + 26) ≤ (a + 1) ^ D_ld :=
    pow_le_pow_right₀ ha1 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h1Kn : 1 ≤ (1 + KN) * (a + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hKN0]) (one_le_pow₀ ha1)
  have hCld0 : 0 ≤ C_ld := by positivity
  -- Local derivative bound for `φ_s_dom` on `R10.obsStrip Ps M_use`
  have hlocS : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).1 x‖ +
        ‖ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).2 x‖ ≤ C_ld * (a + 1) ^ D_ld := by
    intro x hx
    rw [hS_decomp]
    have hOrdS := hOrd (lamS : ℂ) hlamS_cb ((φS : H₀).1, 0)
    have hBurnS := hBurn (lamS : ℂ) hlamS_cb BS
    have h5 := ouRep_comb5_bound ha hx.1
      (c₁ := ψS (dom0Incl ha (β • deriv φ_s_dom β)))
      (c₂ := ψA (β • Ld_dom (dom0OfDom ha φS)) / ((lamS : ℂ) - (lamA : ℂ)))
      (c₃ := (adot : ℂ)) (c₄ := (mudot : ℂ))
      hφS_dom hφA_dom hDr_S.1 hOrdS.1 hBurnS.1
    refine h5.trans ?_
    have hT1 : ‖ψS (dom0Incl ha (β • deriv φ_s_dom β))‖ *
        (‖ouRep ha (φS : H₀).1 x‖ + ‖ouRep ha (φS : H₀).2 x‖) ≤ C_wg * C_loc_m * (a + 1) ^ D_ld := by
      calc _ ≤ (C_wg * (a + 1) ^ k_wg) * (C_loc_m * (a + 1) ^ 22) :=
            mul_le_mul hγS (hφS_loc x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = C_wg * C_loc_m * (a + 1) ^ (k_wg + 22) := by rw [pow_add]; ring
        _ ≤ C_wg * C_loc_m * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_wg (by positivity)
    have hT2 : ‖ψA (β • Ld_dom (dom0OfDom ha φS)) / ((lamS : ℂ) - (lamA : ℂ))‖ *
        (‖ouRep ha (φA : H₀).1 x‖ + ‖ouRep ha (φA : H₀).2 x‖) ≤ C_o1 * C_loc_m * (a + 1) ^ D_ld := by
      have hdiv : ‖ψA (β • Ld_dom (dom0OfDom ha φS)) / ((lamS : ℂ) - (lamA : ℂ))‖ ≤ C_o1 * (a + 1) ^ k_o1 := by
        rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hd_as
      calc _ ≤ (C_o1 * (a + 1) ^ k_o1) * (C_loc_m * (a + 1) ^ 22) :=
            mul_le_mul hdiv (hφA_loc x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = C_o1 * C_loc_m * (a + 1) ^ (k_o1 + 22) := by rw [pow_add]; ring
        _ ≤ C_o1 * C_loc_m * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_o1 (by positivity)
    have hT3 : ‖(adot : ℂ)‖ *
        (‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS))).1 x‖ +
          ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (-dom0Dil ha (dom0OfDom ha φS))).2 x‖) ≤
        (21 / 10) * C_dr * (a + 1) ^ D_ld := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (21 / 10) * (C_dr * (a + 1) ^ D_dr) :=
            mul_le_mul hadot (hDr_S.2 x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ = (21 / 10) * C_dr * (a + 1) ^ D_dr := by ring
        _ ≤ (21 / 10) * C_dr * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_dr (by positivity)
    have hT4 : ‖(mudot : ℂ)‖ *
        (‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) ((φS : H₀).1, 0)).1 x‖ +
          ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) ((φS : H₀).1, 0)).2 x‖) ≤
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a + 1) ^ D_ld := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hgn : ‖((φS : H₀).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ (1 + KN) * (a + 1) ^ 2 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact ((norm_fst_le (φS : H₀)).trans hφS_nle).trans h1Kn
      calc _ ≤ (9 * Pr.μ) * (4 * C_ord * (a + 1) ^ D_ord * Real.sqrt Ps * ((1 + KN) * (a + 1) ^ 2)) :=
            mul_le_mul hmudot
              ((hOrdS.2 x hx).trans (mul_le_mul_of_nonneg_left hgn (by positivity)))
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 36 * C_ord * (Pr.μ * Real.sqrt Ps) * (1 + KN) * ((a + 1) ^ D_ord * (a + 1) ^ 2) := by ring
        _ ≤ 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9) * (1 + KN) * ((a + 1) ^ D_ord * (a + 1) ^ 2) := by
            gcongr
        _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a + 1) ^ (D_ord + 11) := by
            have : (a + 1) ^ 9 * ((a + 1) ^ D_ord * (a + 1) ^ 2) = (a + 1) ^ (D_ord + 11) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) *
                  ((a + 1) ^ 9 * ((a + 1) ^ D_ord * (a + 1) ^ 2)) := by ring
              _ = _ := by rw [this]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp_ord (by positivity)
    have hT5 : ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (R10.burnSource ν Pr BS)).1 x‖ +
        ‖ouRep ha (cauchyRes R 0 r₀ (lamS : ℂ) (R10.burnSource ν Pr BS)).2 x‖ ≤
        4 * C_mix * C_R * (a + 1) ^ D_ld := by
      have hx' := hstrip_sub hx
      have hf1 := (R10.norm_ouRep_fst_le_stripSup hPb0 hBurnS.1 hx').trans hBurnS.2
      have hf2 := (R10.norm_ouRep_snd_le_stripSup hPb0 hBurnS.1 hx').trans hBurnS.2
      calc _ ≤ 4 * C_mix * (a + 1) ^ D_mix * ‖BS‖ := by linarith only [hf1, hf2]
        _ ≤ 4 * C_mix * (a + 1) ^ D_mix * (C_R * (a + 1) ^ 26) :=
            mul_le_mul_of_nonneg_left hBS_n (by positivity)
        _ = 4 * C_mix * C_R * (a + 1) ^ (D_mix + 26) := by rw [pow_add]; ring
        _ ≤ 4 * C_mix * C_R * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_mix (by positivity)
    have hnn1 : 0 ≤ (KN * C_col + C_o2) * C_loc_m * (a + 1) ^ D_ld := by positivity
    dsimp only [C_ld]; linarith only [hT1, hT2, hT3, hT4, hT5, hnn1]
  -- Local derivative bound for `φ_amp_dom` on `R10.obsStrip Ps M_use`
  have hlocA : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x‖ +
        ‖ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).2 x‖ ≤ C_ld * (a + 1) ^ D_ld := by
    intro x hx
    rw [hA_decomp]
    have hOrdA := hOrd (lamA : ℂ) hlamA_cb ((φA : H₀).1, 0)
    have hBurnA := hBurn (lamA : ℂ) hlamA_cb BA
    have h5 := ouRep_comb5_bound ha hx.1
      (c₁ := ψA (dom0Incl ha (β • deriv φ_amp_dom β)))
      (c₂ := ψS (β • Ld_dom (dom0OfDom ha φA)) / ((lamA : ℂ) - (lamS : ℂ)))
      (c₃ := (adot : ℂ)) (c₄ := (mudot : ℂ))
      hφA_dom hφS_dom hDr_A.1 hOrdA.1 hBurnA.1
    refine h5.trans ?_
    have hT1 : ‖ψA (dom0Incl ha (β • deriv φ_amp_dom β))‖ *
        (‖ouRep ha (φA : H₀).1 x‖ + ‖ouRep ha (φA : H₀).2 x‖) ≤ KN * C_col * C_loc_m * (a + 1) ^ D_ld := by
      calc _ ≤ (KN * C_col * (a + 1) ^ (19 + k_col)) * (C_loc_m * (a + 1) ^ 22) :=
            mul_le_mul hγA (hφA_loc x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = KN * C_col * C_loc_m * (a + 1) ^ (19 + k_col + 22) := by rw [pow_add]; ring
        _ ≤ KN * C_col * C_loc_m * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_col (by positivity)
    have hT2 : ‖ψS (β • Ld_dom (dom0OfDom ha φA)) / ((lamA : ℂ) - (lamS : ℂ))‖ *
        (‖ouRep ha (φS : H₀).1 x‖ + ‖ouRep ha (φS : H₀).2 x‖) ≤ C_o2 * C_loc_m * (a + 1) ^ D_ld := by
      have hdiv : ‖ψS (β • Ld_dom (dom0OfDom ha φA)) / ((lamA : ℂ) - (lamS : ℂ))‖ ≤ C_o2 * (a + 1) ^ k_o2 := by
        rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hd_sa
      calc _ ≤ (C_o2 * (a + 1) ^ k_o2) * (C_loc_m * (a + 1) ^ 22) :=
            mul_le_mul hdiv (hφS_loc x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = C_o2 * C_loc_m * (a + 1) ^ (k_o2 + 22) := by rw [pow_add]; ring
        _ ≤ C_o2 * C_loc_m * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_o2 (by positivity)
    have hT3 : ‖(adot : ℂ)‖ *
        (‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA))).1 x‖ +
          ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (-dom0Dil ha (dom0OfDom ha φA))).2 x‖) ≤
        (21 / 10) * C_dr * (a + 1) ^ D_ld := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (21 / 10) * (C_dr * (a + 1) ^ D_dr) :=
            mul_le_mul hadot (hDr_A.2 x hx) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ = (21 / 10) * C_dr * (a + 1) ^ D_dr := by ring
        _ ≤ (21 / 10) * C_dr * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_dr (by positivity)
    have hT4 : ‖(mudot : ℂ)‖ *
        (‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) ((φA : H₀).1, 0)).1 x‖ +
          ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) ((φA : H₀).1, 0)).2 x‖) ≤
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a + 1) ^ D_ld := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hgn : ‖((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ (1 + KN) * (a + 1) ^ 2 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact ((norm_fst_le (φA : H₀)).trans hφA_nle).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hKN0]) (sq_nonneg _))
      calc _ ≤ (9 * Pr.μ) * (4 * C_ord * (a + 1) ^ D_ord * Real.sqrt Ps * ((1 + KN) * (a + 1) ^ 2)) :=
            mul_le_mul hmudot
              ((hOrdA.2 x hx).trans (mul_le_mul_of_nonneg_left hgn (by positivity)))
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 36 * C_ord * (Pr.μ * Real.sqrt Ps) * (1 + KN) * ((a + 1) ^ D_ord * (a + 1) ^ 2) := by ring
        _ ≤ 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480 * (a + 1) ^ 9) * (1 + KN) * ((a + 1) ^ D_ord * (a + 1) ^ 2) := by
            gcongr
        _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a + 1) ^ (D_ord + 11) := by
            have : (a + 1) ^ 9 * ((a + 1) ^ D_ord * (a + 1) ^ 2) = (a + 1) ^ (D_ord + 11) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) *
                  ((a + 1) ^ 9 * ((a + 1) ^ D_ord * (a + 1) ^ 2)) := by ring
              _ = _ := by rw [this]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp_ord (by positivity)
    have hT5 : ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (R10.burnSource ν Pr BA)).1 x‖ +
        ‖ouRep ha (cauchyRes R 0 r₀ (lamA : ℂ) (R10.burnSource ν Pr BA)).2 x‖ ≤
        4 * C_mix * C_R * (a + 1) ^ D_ld := by
      have hx' := hstrip_sub hx
      have hf1 := (R10.norm_ouRep_fst_le_stripSup hPb0 hBurnA.1 hx').trans hBurnA.2
      have hf2 := (R10.norm_ouRep_snd_le_stripSup hPb0 hBurnA.1 hx').trans hBurnA.2
      calc _ ≤ 4 * C_mix * (a + 1) ^ D_mix * ‖BA‖ := by linarith only [hf1, hf2]
        _ ≤ 4 * C_mix * (a + 1) ^ D_mix * (C_R * (a + 1) ^ 26) :=
            mul_le_mul_of_nonneg_left hBA_n (by positivity)
        _ = 4 * C_mix * C_R * (a + 1) ^ (D_mix + 26) := by rw [pow_add]; ring
        _ ≤ 4 * C_mix * C_R * (a + 1) ^ D_ld := mul_le_mul_of_nonneg_left hp_mix (by positivity)
    have hnn1 : 0 ≤ (C_wg + C_o1) * C_loc_m * (a + 1) ^ D_ld := by positivity
    dsimp only [C_ld]; linarith only [hT1, hT2, hT3, hT4, hT5, hnn1]
  have hsupS : R10.stripSup ha Ps M_use (dom0Incl ha (β • deriv φ_s_dom β)) ≤ C_ld * (a + 1) ^ D_ld :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocS x hx, norm_nonneg (ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).2 x)],
       by linarith only [hlocS x hx, norm_nonneg (ouRep ha (dom0Incl ha (β • deriv φ_s_dom β)).1 x)]⟩
  have hsupA : R10.stripSup ha Ps M_use (dom0Incl ha (β • deriv φ_amp_dom β)) ≤ C_ld * (a + 1) ^ D_ld :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocA x hx, norm_nonneg (ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).2 x)],
       by linarith only [hlocA x hx, norm_nonneg (ouRep ha (dom0Incl ha (β • deriv φ_amp_dom β)).1 x)]⟩
  -- Pin coefficients `c_s`, `c_a` and equation `(pinmodesv4:c)`
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_φs : HasDerivAt φ_s_dom (deriv φ_s_dom β) β :=
    ((hφs_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_φa : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
    ((hφa_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_cs : HasDerivAt c_s (ℓ' (φS : H₀) + ℓ β (dom0Incl ha (deriv φ_s_dom β))) β := by
    have h := hasDerivAt_clm_apply_clm hℓ_hd (hasDerivAt_clm_map (dom0Incl ha) hd_φs)
    rwa [hφs_at, dom0Incl_dom0OfDom] at h
  have hd_ca : HasDerivAt c_a (ℓ' (φA : H₀) + ℓ β (dom0Incl ha (deriv φ_amp_dom β))) β := by
    have h := hasDerivAt_clm_apply_clm hℓ_hd (hasDerivAt_clm_map (dom0Incl ha) hd_φa)
    rwa [hφa_at, dom0Incl_dom0OfDom] at h
  have hpin_c_of : ∀ {φ_d : ℝ → dom0Submodule ha} {φ : (ouDomain ha).prod (ouDomain ha)}
      (hφ_at : φ_d β = dom0OfDom ha φ)
      (hφ_loc' : ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha (φ : H₀).1 x‖ + ‖ouRep ha (φ : H₀).2 x‖ ≤ C_loc_m * (a + 1) ^ 22)
      (hφd_loc' : ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha (dom0Incl ha (β • deriv φ_d β)).1 x‖ +
          ‖ouRep ha (dom0Incl ha (β • deriv φ_d β)).2 x‖ ≤ C_ld * (a + 1) ^ D_ld)
      (hd_c : HasDerivAt (fun t => ℓ t (dom0Incl ha (φ_d t)))
        (ℓ' (φ : H₀) + ℓ β (dom0Incl ha (deriv φ_d β))) β),
      ‖ℓ β (dom0Incl ha (φ_d β))‖ + ‖ℓ β (dom0Incl ha (β • deriv φ_d β))‖ +
        ‖β • deriv (fun t => ℓ t (dom0Incl ha (φ_d t))) β‖ ≤
      (2 * C_pin * (C_loc_m + C_ld)) * (a + 1) ^ (max 22 D_ld) / P_b := by
    intro φ_d φ hφ_at hφ_loc' hφd_loc' hd_c
    have hdom_φ : (φ : H₀).2 ∈ formDomain ha := (R10.pairFormDomain.of_ouDomain φ.2).2
    have hdom_φd : (dom0Incl ha (β • deriv φ_d β)).2 ∈ formDomain ha :=
      (R10.pairFormDomain.of_ouDomain (dom0ToDom ha (β • deriv φ_d β)).2).2
    have h1 := hℓ_loc (φ : H₀) (C_loc_m * (a + 1) ^ 22) hdom_φ fun x hx =>
      le_trans (by linarith only [norm_nonneg (ouRep ha (φ : H₀).1 x)]) (hφ_loc' x (hpin_sub x hx))
    have h2 := hℓ_loc (dom0Incl ha (β • deriv φ_d β)) (C_ld * (a + 1) ^ D_ld) hdom_φd fun x hx =>
      le_trans (by linarith only [norm_nonneg (ouRep ha (dom0Incl ha (β • deriv φ_d β)).1 x)])
        (hφd_loc' x (hpin_sub x hx))
    have h2a : ‖ℓ β (dom0Incl ha (β • deriv φ_d β))‖ ≤ C_pin * (C_ld * (a + 1) ^ D_ld) / P_b :=
      le_trans (by linarith only [norm_nonneg ((β • ℓ') (dom0Incl ha (β • deriv φ_d β)))]) h2
    have hderiv_eq : β • deriv (fun t => ℓ t (dom0Incl ha (φ_d t))) β =
        (β • ℓ') (φ : H₀) + ℓ β (dom0Incl ha (β • deriv φ_d β)) := by
      rw [hd_c.deriv, smul_add]
      congr 1
      rw [(dom0Incl ha).map_smul_of_tower, (ℓ β).map_smul_of_tower]
    have hdtri : ‖β • deriv (fun t => ℓ t (dom0Incl ha (φ_d t))) β‖ ≤
        ‖(β • ℓ') (φ : H₀)‖ + ‖ℓ β (dom0Incl ha (β • deriv φ_d β))‖ := by
      rw [hderiv_eq]; exact norm_add_le _ _
    have hval_eq : ℓ β (dom0Incl ha (φ_d β)) = ℓ β (φ : H₀) := by rw [hφ_at, dom0Incl_dom0OfDom]
    have hp1 : (a + 1) ^ 22 ≤ (a + 1) ^ (max 22 D_ld) := pow_le_pow_right₀ ha1 (le_max_left _ _)
    have hp2 : (a + 1) ^ D_ld ≤ (a + 1) ^ (max 22 D_ld) := pow_le_pow_right₀ ha1 (le_max_right _ _)
    have h1' : C_pin * (C_loc_m * (a + 1) ^ 22) / P_b ≤
        C_pin * C_loc_m * (a + 1) ^ (max 22 D_ld) / P_b := by
      rw [← mul_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hPb0.le
    have h2' : C_pin * (C_ld * (a + 1) ^ D_ld) / P_b ≤
        C_pin * C_ld * (a + 1) ^ (max 22 D_ld) / P_b := by
      rw [← mul_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hPb0.le
    have hnn : 0 ≤ C_pin * C_loc_m * (a + 1) ^ (max 22 D_ld) / P_b := by positivity
    rw [hval_eq]
    calc ‖ℓ β (φ : H₀)‖ + ‖ℓ β (dom0Incl ha (β • deriv φ_d β))‖ +
          ‖β • deriv (fun t => ℓ t (dom0Incl ha (φ_d t))) β‖
        ≤ (‖ℓ β (φ : H₀)‖ + ‖(β • ℓ') (φ : H₀)‖) + 2 * ‖ℓ β (dom0Incl ha (β • deriv φ_d β))‖ := by
          linarith only [hdtri]
      _ ≤ C_pin * C_loc_m * (a + 1) ^ (max 22 D_ld) / P_b +
          2 * (C_pin * C_ld * (a + 1) ^ (max 22 D_ld) / P_b) := by linarith only [h1, h1', h2a, h2']
      _ ≤ (2 * C_pin * (C_loc_m + C_ld)) * (a + 1) ^ (max 22 D_ld) / P_b := by
          have : (2 * C_pin * (C_loc_m + C_ld)) * (a + 1) ^ (max 22 D_ld) / P_b =
              2 * (C_pin * C_loc_m * (a + 1) ^ (max 22 D_ld) / P_b) +
                2 * (C_pin * C_ld * (a + 1) ^ (max 22 D_ld) / P_b) := by ring
          linarith only [this, hnn]
  exact ⟨hlocS, hlocA, hsupS, hsupA, hd_cs, hd_ca,
    hpin_c_of hφs_at hφS_loc hlocS hd_cs,
    hpin_c_of hφa_at hφA_loc hlocA hd_ca⟩

/-- Helper: if `ℓ : ℝ → E →L[ℂ] ℂ` is differentiable on `ball β₀ δ` with `deriv ℓ` continuous at `β₀`,
and `v : ℝ → E` is `ContDiffOn ℝ 1` on `ball β₀ δ`, then `deriv (fun t => ℓ t (v t))` is continuous at `β₀`. -/
private lemma continuousAt_deriv_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β₀ δ : ℝ} (hδ : 0 < δ) {ℓ : ℝ → E →L[ℂ] ℂ} {v : ℝ → E}
    (hℓ_d : ∀ t ∈ ball β₀ δ, DifferentiableAt ℝ ℓ t)
    (hℓ'_c : ContinuousAt (deriv ℓ) β₀)
    (hv_cd : ContDiffOn ℝ 1 v (ball β₀ δ)) :
    ContinuousAt (deriv (fun t => ℓ t (v t))) β₀ := by
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have heq : deriv (fun t => ℓ t (v t)) =ᶠ[𝓝 β₀]
      fun t => (deriv ℓ t) (v t) + ℓ t (deriv v t) := by
    filter_upwards [hnhds] with t ht
    have hv_d : DifferentiableAt ℝ v t :=
      (hv_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
    exact (hasDerivAt_clm_apply_clm (hℓ_d t ht).hasDerivAt hv_d.hasDerivAt).deriv
  have hℓ_c : ContinuousAt ℓ β₀ := (hℓ_d β₀ (Metric.mem_ball_self hδ)).continuousAt
  have hv_c : ContinuousAt v β₀ := (hv_cd.contDiffAt hnhds).continuousAt
  have hv'_c : ContinuousAt (deriv v) β₀ :=
    continuousAt_deriv_of_contDiffOn_one isOpen_ball hv_cd (Metric.mem_ball_self hδ)
  have happ : Continuous fun p : (E →L[ℂ] ℂ) × E => p.1 p.2 :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := ℂ)).continuous
  have h1 : ContinuousAt (fun t => (deriv ℓ t) (v t)) β₀ :=
    (happ.continuousAt).comp (hℓ'_c.prodMk hv_c)
  have h2 : ContinuousAt (fun t => ℓ t (deriv v t)) β₀ :=
    (happ.continuousAt).comp (hℓ_c.prodMk hv'_c)
  exact (h1.add h2).congr heq.symm

/-- Atomic-`a` central rank-2 spectral alignment helper: given the canonical resolvent `R₀` on
`sphere 0 r₀`, a rank-2 Riesz projection decomposition `rieszP R_bl 0 r₀ = projS + projA`, and
biorthogonal central basis `(φS₀, φA₀, ψS₀, ψA₀)` for `L₀`, returns:
1. `hP0_split : ∀ g, rieszP R₀ 0 r₀ g = ψS₀ g • φS₀ + ψA₀ g • φA₀`,
2. `heig_classify`, `halign_S`, `halign_A`,
3. left-eigenvector alignments `halign_ψA` and `halign_ψS`. -/
private lemma central_basis_align_at {a r₀ lamS₀ lamA₀ : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hr₀ : r₀ = (1 / 32 : ℝ) * a)
    {L₀ : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    {R₀ R_bl : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {projS_bl projA_bl : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {φS₀ φA₀ : (ouDomain ha).prod (ouDomain ha)}
    {ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀)
    (hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀))
    (hR_bl_eq : ∀ z ∈ sphere (0 : ℂ) r₀, R_bl z = R₀ z)
    (hprojC_bl : rieszP R_bl 0 r₀ = projS_bl + projA_bl)
    (hfrS_bl : Module.finrank ℂ (LinearMap.range (projS_bl :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    (hfrA_bl : Module.finrank ℂ (LinearMap.range (projA_bl :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    (hlamS₀_le1 : |lamS₀| ≤ 1) (hlamA₀_pos : 0 < lamA₀) (hlamA₀_le1 : |lamA₀| ≤ 1)
    (hlam_ne : lamS₀ ≠ lamA₀)
    (hφS₀_eig : L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS₀_hilb : ‖(φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ^ 2 +
      ‖(φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ^ 2 = 1)
    (hφS₀_star : star (φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS₀)
    (hφA₀_eig : L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA₀_0 : ouRep ha (φA₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hψS₀_1 : ψS₀ (φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψS₀_A : ψS₀ (φA₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψA₀_S : ψA₀ (φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψA₀_1 : ψA₀ (φA₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψS₀_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψA₀_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) :
    let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    (∀ g : H₀, rieszP R₀ 0 r₀ g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀)) ∧
    (∀ (U : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ),
      (U : H₀) ≠ 0 → L₀ U = (lam : ℂ) • (U : H₀) → |lam| < r₀ →
      (lam = lamS₀ ∧ (U : H₀) = ψS₀ (U : H₀) • (φS₀ : H₀)) ∨
      (lam = lamA₀ ∧ (U : H₀) = ψA₀ (U : H₀) • (φA₀ : H₀))) ∧
    (∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lamS : ℝ),
      L₀ φ = (lamS : ℂ) • (φ : H₀) → lamS < 0 → |lamS| ≤ 1 →
      ‖(φ : H₀)‖ = 1 → star (φ : H₀) = φ →
      lamS = lamS₀ ∧ ∃ s : ℝ, 1 ≤ |s| ∧ |s| ≤ Real.sqrt 2 ∧ s ≠ 0 ∧ (φ : H₀) = (s : ℂ) • (φS₀ : H₀)) ∧
    (∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lamA : ℝ),
      L₀ φ = (lamA : ℂ) • (φ : H₀) → |lamA| < r₀ → lamA ≠ lamS₀ →
      ouRep ha (φ : H₀).1 0 = 1 → lamA = lamA₀ ∧ φ = φA₀) ∧
    (∀ (ψA' : H₀ →L[ℂ] ℂ),
      (∀ U : (ouDomain ha).prod (ouDomain ha), ψA' (L₀ U) = (lamA₀ : ℂ) * ψA' (U : H₀)) →
      ψA' (φA₀ : H₀) = 1 → ψA' = ψA₀) ∧
    (∀ (ψS' : H₀ →L[ℂ] ℂ) (s : ℝ),
      (∀ U : (ouDomain ha).prod (ouDomain ha), ψS' (L₀ U) = (lamS₀ : ℂ) * ψS' (U : H₀)) →
      ψS' ((s : ℂ) • (φS₀ : H₀)) = 1 → ∀ g : H₀, ψS₀ g = (s : ℂ) * ψS' g) := by
  intro H₀
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; positivity
  have hriesz_bl_eq : rieszP R₀ 0 r₀ = rieszP R_bl 0 r₀ := by
    unfold rieszP cInt; congr 1
    refine circleIntegral.integral_congr hr₀_pos.le fun ζ hζ => ?_
    simp only [one_smul]; rw [hR_bl_eq ζ hζ]
  have hdS0 : dist (lamS₀ : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hr₀]; linarith only [hlamS₀_le1, ha800]
  have hdA0 : dist (lamA₀ : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hr₀]; linarith only [hlamA₀_le1, ha800]
  have hP0_fix_S : rieszP R₀ 0 r₀ (φS₀ : H₀) = (φS₀ : H₀) :=
    rieszP_eigen_in HR₀ hr₀_pos.le hS0 hRc0 φS₀ hφS₀_eig hdS0
  have hP0_fix_A : rieszP R₀ 0 r₀ (φA₀ : H₀) = (φA₀ : H₀) :=
    rieszP_eigen_in HR₀ hr₀_pos.le hS0 hRc0 φA₀ hφA₀_eig hdA0
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀) :=
    rieszP_eq_rank_two (hriesz_bl_eq.trans hprojC_bl) hfrS_bl hfrA_bl hP0_fix_S hP0_fix_A
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
      (left_eig_rieszP_eq HR₀ hr₀_pos hS0 hRc0 hdS0 hψS₀_eig)
      (left_eig_rieszP_eq HR₀ hr₀_pos hS0 hRc0 hdA0 hψA₀_eig)
  have heig_classify : ∀ (U : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ),
      (U : H₀) ≠ 0 → L₀ U = (lam : ℂ) • (U : H₀) → |lam| < r₀ →
      (lam = lamS₀ ∧ (U : H₀) = ψS₀ (U : H₀) • (φS₀ : H₀)) ∨
      (lam = lamA₀ ∧ (U : H₀) = ψA₀ (U : H₀) • (φA₀ : H₀)) := by
    intro U lam hUne hUe hlam
    have hdlam : dist (lam : ℂ) 0 < r₀ := by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hUeq : (U : H₀) = ψS₀ (U : H₀) • (φS₀ : H₀) + ψA₀ (U : H₀) • (φA₀ : H₀) :=
      (rieszP_eigen_in HR₀ hr₀_pos.le hS0 hRc0 U hUe hdlam).symm.trans (hP0_split (U : H₀))
    have h1 : ((lamS₀ : ℂ) - (lam : ℂ)) * ψS₀ (U : H₀) = 0 := by
      have h := hψS₀_eig U; rw [hUe, map_smul, smul_eq_mul] at h; linear_combination -h
    have h2 : ((lamA₀ : ℂ) - (lam : ℂ)) * ψA₀ (U : H₀) = 0 := by
      have h := hψA₀_eig U; rw [hUe, map_smul, smul_eq_mul] at h; linear_combination -h
    rcases mul_eq_zero.mp h1 with hS | hS0'
    · have hlamS : lam = lamS₀ := Complex.ofReal_injective (sub_eq_zero.mp hS).symm
      have hA0 : ψA₀ (U : H₀) = 0 := (mul_eq_zero.mp h2).resolve_left (by
        rw [hlamS]; exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
      rw [hA0, zero_smul, add_zero] at hUeq
      exact Or.inl ⟨hlamS, hUeq⟩
    · rcases mul_eq_zero.mp h2 with hA | hA0'
      · have hlamA : lam = lamA₀ := Complex.ofReal_injective (sub_eq_zero.mp hA).symm
        rw [hS0', zero_smul, zero_add] at hUeq
        exact Or.inr ⟨hlamA, hUeq⟩
      · exfalso; rw [hS0', hA0', zero_smul, zero_smul, add_zero] at hUeq; exact hUne hUeq
  have hφS₀_bd := prod_norm_bounds_of_hilb_unit hφS₀_hilb
  have hφS₀_ne : (φS₀ : H₀) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS₀_bd; have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith only [hφS₀_bd.1, this]
  have halign_S : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lamS : ℝ),
      L₀ φ = (lamS : ℂ) • (φ : H₀) → lamS < 0 → |lamS| ≤ 1 →
      ‖(φ : H₀)‖ = 1 → star (φ : H₀) = φ →
      lamS = lamS₀ ∧ ∃ s : ℝ, 1 ≤ |s| ∧ |s| ≤ Real.sqrt 2 ∧ s ≠ 0 ∧ (φ : H₀) = (s : ℂ) • (φS₀ : H₀) := by
    intro φ lamS hφe hneg hle1 hnorm hst
    have hne : (φ : H₀) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
    have hlt : |lamS| < r₀ := by rw [hr₀]; linarith only [hle1, ha800]
    rcases heig_classify φ lamS hne hφe hlt with ⟨hlam, hvec⟩ | ⟨hlam, _⟩
    · have hnorm_eq : ‖ψS₀ (φ : H₀)‖ * ‖(φS₀ : H₀)‖ = 1 := by
        have := congrArg norm hvec; rw [hnorm, norm_smul] at this; exact this.symm
      have hstar_eq : conj (ψS₀ (φ : H₀)) = ψS₀ (φ : H₀) := by
        have h := congrArg star hvec
        rw [hst, Prod_Lp_star_smul, hφS₀_star] at h
        have hsub : (conj (ψS₀ (φ : H₀)) - ψS₀ (φ : H₀)) • (φS₀ : H₀) = 0 := by
          rw [sub_smul, ← h, ← hvec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS₀_ne)
      have him : (ψS₀ (φ : H₀)).im = 0 := by
        have := congrArg Complex.im hstar_eq; simp only [Complex.conj_im] at this; linarith
      let s : ℝ := (ψS₀ (φ : H₀)).re
      have hsC : ψS₀ (φ : H₀) = (s : ℂ) := Complex.ext rfl (by simp [him])
      rw [hsC] at hvec hnorm_eq
      rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
      have hs_lo : 1 ≤ |s| := by nlinarith only [hnorm_eq, hφS₀_bd.2, abs_nonneg s]
      have hs_hi : |s| ≤ Real.sqrt 2 := by
        have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        have h1 : |s| * (1 / Real.sqrt 2) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hφS₀_bd.1 (abs_nonneg s)).trans hnorm_eq.le
        rwa [mul_one_div, div_le_one hsq2] at h1
      have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs_lo; linarith only [hs_lo]
      exact ⟨hlam, s, hs_lo, hs_hi, hs_ne, hvec⟩
    · exfalso; linarith only [hlam, hneg, hlamA₀_pos]
  have halign_A : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lamA : ℝ),
      L₀ φ = (lamA : ℂ) • (φ : H₀) → |lamA| < r₀ → lamA ≠ lamS₀ →
      ouRep ha (φ : H₀).1 0 = 1 → lamA = lamA₀ ∧ φ = φA₀ := by
    intro φ lamA hφe hlt hneS hu0
    have hne : (φ : H₀) ≠ 0 := by
      intro h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at hu0; exact zero_ne_one hu0
    rcases heig_classify φ lamA hne hφe hlt with ⟨hlam, _⟩ | ⟨hlam, hvec⟩
    · exact absurd hlam hneS
    · have hfm := mem_formDomain_of_ouDomain ha ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
      have hc : ψA₀ (φ : H₀) = 1 := by
        have h1 := congrArg (fun p : H₀ => ouRep ha p.1 0) hvec
        rw [hu0, Prod.smul_fst,
          ouRep_smul_of_mem ha (ψA₀ (φ : H₀)) hfm (smul_mem_formDomain ha _ hfm) le_rfl,
          hφA₀_0, mul_one] at h1
        exact h1.symm
      rw [hc, one_smul] at hvec
      exact ⟨hlam, Subtype.ext hvec⟩
  have halign_ψA : ∀ (ψA' : H₀ →L[ℂ] ℂ),
      (∀ U : (ouDomain ha).prod (ouDomain ha), ψA' (L₀ U) = (lamA₀ : ℂ) * ψA' (U : H₀)) →
      ψA' (φA₀ : H₀) = 1 → ψA' = ψA₀ := fun ψA' hψA'e hψA'1 => by
    have hψA'_S0 : ψA' (φS₀ : H₀) = 0 := by
      have h := hψA'e φS₀; rw [hφS₀_eig, map_smul, smul_eq_mul] at h
      have hsub : ((lamS₀ : ℂ) - (lamA₀ : ℂ)) * ψA' (φS₀ : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀_pos hS0 hRc0 hdA0 hψA'e g
    rw [hP0_split g, map_add, map_smul, map_smul, hψA'_S0, smul_eq_mul, mul_zero, zero_add,
      hψA'1, smul_eq_mul, mul_one] at hP
    exact hP.symm
  have halign_ψS : ∀ (ψS' : H₀ →L[ℂ] ℂ) (s : ℝ),
      (∀ U : (ouDomain ha).prod (ouDomain ha), ψS' (L₀ U) = (lamS₀ : ℂ) * ψS' (U : H₀)) →
      ψS' ((s : ℂ) • (φS₀ : H₀)) = 1 → ∀ g : H₀, ψS₀ g = (s : ℂ) * ψS' g := fun ψS' s hψS'e hψS'1 => by
    have hψS'_A0 : ψS' (φA₀ : H₀) = 0 := by
      have h := hψS'e φA₀; rw [hφA₀_eig, map_smul, smul_eq_mul] at h
      have hsub : ((lamA₀ : ℂ) - (lamS₀ : ℂ)) * ψS' (φA₀ : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
    have hψS'_S0 : (s : ℂ) * ψS' (φS₀ : H₀) = 1 := by
      rwa [map_smul, smul_eq_mul] at hψS'1
    intro g
    have hP := left_eig_rieszP_eq HR₀ hr₀_pos hS0 hRc0 hdS0 hψS'e g
    rw [hP0_split g, map_add, map_smul, map_smul, hψS'_A0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hP
    calc ψS₀ g = ψS₀ g * ((s : ℂ) * ψS' (φS₀ : H₀)) := by rw [hψS'_S0, mul_one]
      _ = (s : ℂ) * (ψS₀ g * ψS' (φS₀ : H₀)) := by ring
      _ = (s : ℂ) * ψS' g := by rw [hP]
  exact ⟨hP0_split, heig_classify, halign_S, halign_A, halign_ψA, halign_ψS⟩

/-- Atomic-`a` burning-factor and `physOpDom_Ldot_eq` helper for `(φS₀, φA₀)`. -/
private lemma pinmodesv4_Ldot_burn_at {K K' : ℝ → ℝ → ℝ} {a ν β_asm β₀ s_re C_R : ℝ}
    (ha : 0 < a) (hν0 : 0 < ν) (hβ_asm_lt : β_asm < β₀)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β_asm))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β_asm))
    (hE_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β₀ ξ)
    (hW_pt_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀)
    (Pr₀ : CoupledProfile) (hPE_ref0 : ∀ x, 0 < x → Pr₀.E x = ProfileC1.refE K K' ν β₀ x)
    (φS₀ φA₀ φS_re φA_re : (ouDomain ha).prod (ouDomain ha))
    (hs_re_lo : 1 ≤ |s_re|) (hs_re_ne : s_re ≠ 0)
    (hφS_re_eq : (φS_re : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (s_re : ℂ) • (φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_re_eq : φA_re = φA₀)
    (hmemS_re : MemLp (reactionDerivFactor K K' ν β₀
      (ouRep ha (φS_re : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
      (ouRep ha (φS_re : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2)) 2 (ouMeasure a))
    (hmemA_re : MemLp (reactionDerivFactor K K' ν β₀
      (ouRep ha (φA_re : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
      (ouRep ha (φA_re : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2)) 2 (ouMeasure a))
    (hBS_re_n : ‖hmemS_re.toLp _‖ ≤ C_R * (a + 1) ^ 26)
    (hBA_re_n : ‖hmemA_re.toLp _‖ ≤ C_R * (a + 1) ^ 26) :
    ∃ BS BA : Lp ℂ 2 (ouMeasure a),
      ‖BS‖ ≤ C_R * (a + 1) ^ 26 ∧ ‖BA‖ ≤ C_R * (a + 1) ^ 26 ∧
      β₀ • physOpDomDeriv K K' ν ha β₀ (dom0OfDom ha φS₀) =
        ((β₀ * deriv (ProfileC1.refA K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha (dom0OfDom ha φS₀)) +
        ((β₀ * deriv (ProfileC1.refMu K K' ν) β₀ : ℝ) : ℂ) • ((φS₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, 0) +
        R10.burnSource ν Pr₀ BS ∧
      β₀ • physOpDomDeriv K K' ν ha β₀ (dom0OfDom ha φA₀) =
        ((β₀ * deriv (ProfileC1.refA K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha (dom0OfDom ha φA₀)) +
        ((β₀ * deriv (ProfileC1.refMu K K' ν) β₀ : ℝ) : ℂ) • ((φA₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, 0) +
        R10.burnSource ν Pr₀ BA := by
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let BS : Lp ℂ 2 (ouMeasure a) := ((s_re : ℂ)⁻¹) • hmemS_re.toLp _
  let BA : Lp ℂ 2 (ouMeasure a) := hmemA_re.toLp _
  have hBS_n : ‖BS‖ ≤ C_R * (a + 1) ^ 26 := by
    simp only [BS, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs_re_lo)).trans hBS_re_n
  have hBS_ae : (BS : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β₀ (ouRep ha (φS₀ : H₀).1) (ouRep ha (φS₀ : H₀).2) := by
    filter_upwards [Lp.coeFn_smul ((s_re : ℂ)⁻¹) (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hsm hlp hpos
    rw [hsm, Pi.smul_apply, smul_eq_mul, hlp]
    have hfm1 := mem_formDomain_of_ouDomain ha ⟨(φS₀ : H₀).1, (Submodule.mem_prod.mp φS₀.2).1⟩
    have hfm2 := mem_formDomain_of_ouDomain ha ⟨(φS₀ : H₀).2, (Submodule.mem_prod.mp φS₀.2).2⟩
    have ho1 : ouRep ha (φS_re : H₀).1 x = (s_re : ℂ) * ouRep ha (φS₀ : H₀).1 x := by
      rw [congrArg Prod.fst hφS_re_eq]
      exact ouRep_smul_of_mem ha (s_re : ℂ) hfm1 (smul_mem_formDomain ha _ hfm1) hpos.le
    have ho2 : ouRep ha (φS_re : H₀).2 x = (s_re : ℂ) * ouRep ha (φS₀ : H₀).2 x := by
      rw [congrArg Prod.snd hφS_re_eq]
      exact ouRep_smul_of_mem ha (s_re : ℂ) hfm2 (smul_mem_formDomain ha _ hfm2) hpos.le
    have hsC : (s_re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_re_ne
    unfold reactionDerivFactor; rw [ho1, ho2]; field_simp [hsC]
  have hBA_ae : (BA : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β₀ (ouRep ha (φA₀ : H₀).1) (ouRep ha (φA₀ : H₀).2) := by
    rw [← hφA_re_eq]; exact hmemA_re.coeFn_toLp
  have hburn_ae : ∀ h : Lp ℂ 2 (ouMeasure a),
      ((R10.burnSource ν Pr₀ h).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => -((Real.sqrt (ProfileC1.refE K K' ν β₀ x) : ℝ) : ℂ) * (h : ℝ → ℂ) x) ∧
      ((R10.burnSource ν Pr₀ h).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
        (fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β₀ x) : ℝ) : ℂ) * (h : ℝ → ℂ) x) := fun h => by
    constructor
    · filter_upwards [Lp.coeFn_neg (Pr₀.SE.op h), Pr₀.SE.op_ae h,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
      change ((-(Pr₀.SE.op h) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
      rw [hn, Pi.neg_apply, hop]; change -(((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _) = _
      rw [hPE_ref0 x hpos, neg_mul]
    · filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr₀.SE.op h), Pr₀.SE.op_ae h,
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
      change ((((ν : ℂ)⁻¹ • Pr₀.SE.op h) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _
      rw [hs, Pi.smul_apply, hop, smul_eq_mul]
      change (ν : ℂ)⁻¹ * (((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _) = _
      rw [hPE_ref0 x hpos]; push_cast; rw [mul_assoc]
  have hLdS := physOpDom_Ldot_eq ha hν0 hβ_asm_lt hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all
    (dom0OfDom ha φS₀) hBS_ae (hburn_ae BS).1 (hburn_ae BS).2
  have hLdA := physOpDom_Ldot_eq ha hν0 hβ_asm_lt hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all
    (dom0OfDom ha φA₀) hBA_ae (hburn_ae BA).1 (hburn_ae BA).2
  exact ⟨BS, BA, hBS_n, hBA_re_n, by simpa only [dom0Incl_dom0OfDom] using hLdS,
    by simpa only [dom0Incl_dom0OfDom] using hLdA⟩

set_option maxHeartbeats 2800000 in
/-- Spectral/resolvent/Ldot alignment bundle for `pinmodesv4_theorem_family`:
gathers `central_left_and_offdiag_family`, `driftsourcev4_theorem_family`,
`pinmodesv4_ordinary_unconditional_family`, `BurnRows.burnlowv4_theorem_family`,
`CentralSp.centralspacev4_local_family`, `ampparamv4_reaction_family`, and `assemblev3_theorem`
at any base central eigenbasis `(Pr₀, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀)`. -/
private lemma pinmodesv4_resolved_data_family (hF : ColdFamily K K') {ν N₀ M_use : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hM1 : 1 ≤ M_use)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_loc_m C_o1 C_o2 C_dr4 C_ord C_mix C_R : ℝ) (k_o1 k_o2 D_dr D_ord D_mix : ℕ),
      0 ≤ C_loc_m ∧ 0 ≤ C_o1 ∧ 0 ≤ C_o2 ∧ 0 ≤ C_dr4 ∧ 0 < C_ord ∧ 0 ≤ C_mix ∧ 0 ≤ C_R ∧
      ∃ β_res : ℝ, ∀ β₀ ≥ β_res,
        ∀ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
          (lamS₀ lamA₀ : ℝ)
          (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let P_b := Pstar a₀
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let r₀ := (1 / 32 : ℝ) * a₀
          800 ≤ a₀ →
          Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
          Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
          (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
          0 < Pr₀.μ → lamS₀ < 0 → |lamS₀| ≤ 1 → 0 < lamA₀ → |lamA₀| ≤ 1 → lamS₀ ≠ lamA₀ →
          L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) →
          ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 → star (φS₀ : H₀) = φS₀ →
          L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) →
          ouRep ha₀ (φA₀ : H₀).1 0 = 1 →
          ψS₀ (φS₀ : H₀) = 1 → ψS₀ (φA₀ : H₀) = 0 →
          ψA₀ (φS₀ : H₀) = 0 → ψA₀ (φA₀ : H₀) = 1 →
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) →
          (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) →
          ∃ (R₀ : ℂ → H₀ →L[ℂ] H₀) (Ps : ℝ) (BS BA : Lp ℂ 2 (ouMeasure a₀)),
            0 < Ps ∧ 0 < P_b ∧ 16 ≤ P_b ∧ Ps ≤ 2 * P_b ∧ P_b ≤ 2 * Ps ∧
            (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
                asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
              Ps = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
            R10.obsStrip Ps M_use ⊆ R10.obsStrip P_b (M_use + 1) ∧
            (∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip Ps M_use) ∧
            Pr₀.μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 ∧
            IsResolventOn L₀ (nonEig L₀) R₀ ∧
            sphere (0 : ℂ) r₀ ⊆ nonEig L₀ ∧
            ContinuousOn R₀ (sphere (0 : ℂ) r₀) ∧
            (∀ g : H₀, rieszP R₀ 0 r₀ g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀)) ∧
            ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ / |lamS₀ - lamA₀| ≤
              C_o1 * (a₀ + 1) ^ k_o1 ∧
            ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ / |lamA₀ - lamS₀| ≤
              C_o2 * (a₀ + 1) ^ k_o2 ∧
            (∀ x ∈ R10.obsStrip Ps M_use,
              ‖ouRep ha₀ (φS₀ : H₀).1 x‖ + ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ≤ C_loc_m * (a₀ + 1) ^ 22) ∧
            (∀ x ∈ R10.obsStrip Ps M_use,
              ‖ouRep ha₀ (φA₀ : H₀).1 x‖ + ‖ouRep ha₀ (φA₀ : H₀).2 x‖ ≤ C_loc_m * (a₀ + 1) ^ 22) ∧
            |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 ∧
            |β₀ * deriv (ProfileC1.refMu K K' ν) β₀| ≤ 9 * Pr₀.μ ∧
            ‖BS‖ ≤ C_R * (a₀ + 1) ^ 26 ∧ ‖BA‖ ≤ C_R * (a₀ + 1) ^ 26 ∧
            β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀) =
              ((β₀ * deriv (ProfileC1.refA K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀)) +
              ((β₀ * deriv (ProfileC1.refMu K K' ν) β₀ : ℝ) : ℂ) • ((φS₀ : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) +
              R10.burnSource ν Pr₀ BS ∧
            β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀) =
              ((β₀ * deriv (ProfileC1.refA K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀)) +
              ((β₀ * deriv (ProfileC1.refMu K K' ν) β₀ : ℝ) : ℂ) • ((φA₀ : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) +
              R10.burnSource ν Pr₀ BA ∧
            (R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))) ∧
              ∀ x ∈ R10.obsStrip Ps M_use,
                ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))).1 x‖ +
                ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))).2 x‖ ≤
                  C_dr4 * (a₀ + 1) ^ D_dr) ∧
            (R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))) ∧
              ∀ x ∈ R10.obsStrip Ps M_use,
                ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))).1 x‖ +
                ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))).2 x‖ ≤
                  C_dr4 * (a₀ + 1) ^ D_dr) ∧
            (∀ z ∈ closedBall (0 : ℂ) (r₀ / 2), ∀ g : H₀,
              R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ z g) ∧
              ∀ x ∈ R10.obsStrip Ps M_use,
                ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ z g).1 x‖ + ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ z g).2 x‖ ≤
                  4 * C_ord * (a₀ + 1) ^ D_ord * Real.sqrt Ps * ‖g‖) ∧
            (∀ z ∈ closedBall (0 : ℂ) (r₀ / 2), ∀ h : Lp ℂ 2 (ouMeasure a₀),
              R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) ∧
              R10.stripSup ha₀ P_b (M_use + 1) (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) ≤
                2 * C_mix * (a₀ + 1) ^ D_mix * ‖h‖) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hM0 : 0 ≤ M_use := by linarith only [hM1]
  obtain ⟨_, C_num, C_wn, _, _, _, k_num, k_wn, _, hCnum0, hCwn0, _, _, β_lo, hlo⟩ :=
    central_left_and_offdiag_family hF hν1 hν2 hN₀
  obtain ⟨C_dr, hCdr0, D_dr, β_dr, hdr⟩ :=
    driftsourcev4_theorem_family hF hν1 hν2 hρ0 le_rfl hN₀ (r := 1 / 4) (by norm_num) le_rfl hM0
      hω hω' hωd hωs hd₀
  obtain ⟨C_ord, hCord0, D_ord, β_ord, hord⟩ :=
    pinmodesv4_ordinary_unconditional_family hF hν1 hν2 hρ0 le_rfl hM0
  obtain ⟨_, C_mix, D_mix_r, _, _, _, _, hCmix0, hDmix0, _, _, _, β_bl, hbl⟩ :=
    BurnRows.burnlowv4_theorem_family hF hν1 hν2 hρ0 le_rfl (M := M_use + 1) (by linarith only [hM1])
      hω hωs hd₀
  obtain ⟨_, _, N_mode, _, _, _, _, _, hNmode0, _, _, _, β_loc, hloc_fam⟩ :=
    CentralSp.centralspacev4_local_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl hM0
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_rat, hrat_ev⟩ :=
    scale_error_eventually (δ := min (1 / (8 * (M_use + 1))) (1 / 2)) (lt_min (by positivity) (by norm_num))
  obtain ⟨β_aN, hβ_aN⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max (24 * N₀ + 1) 800))
  obtain ⟨β_P, hβP_all⟩ : ∃ β_P : ℝ, ∀ β ≥ β_P,
      32 ≤ Pstar (mZero K K' β ν).2.2.2.1 ∧ 5 ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) := by
    obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
      ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (20 : ℝ))
    refine ⟨β_a, fun β hβ => ?_⟩
    have ha20 : 20 ≤ (mZero K K' β ν).2.2.2.1 := hβ_a β hβ
    have h1 := (Pstar_bounds (by linarith only [ha20])).1
    have hsq : (1 : ℝ) ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 :=
      Real.one_le_sqrt.mpr (by linarith only [ha20])
    have he10 : Real.exp 10 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      calc Real.exp 10 ≤ Real.exp ((mZero K K' β ν).2.2.2.1 / 2) :=
            Real.exp_le_exp.mpr (by linarith only [ha20])
        _ = 1 * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) := (one_mul _).symm
        _ ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ ≤ Pstar (mZero K K' β ν).2.2.2.1 := h1
    have h32 : 32 ≤ Real.exp 10 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num); linarith only [this]
    refine ⟨h32.trans he10, ?_⟩
    have := Real.log_le_log (Real.exp_pos 10) he10
    rw [Real.log_exp] at this; linarith only [this]
  obtain ⟨D_mix, hDmix_def⟩ : ∃ k : ℕ, k = Nat.ceil D_mix_r := ⟨_, rfl⟩
  obtain ⟨C_o1, hCo1_def⟩ : ∃ x : ℝ, x = 4 * C_num * (14400 * 10 ^ 5 * 480) := ⟨_, rfl⟩
  obtain ⟨k_o1, hko1_def⟩ : ∃ k : ℕ, k = k_num + 9 := ⟨_, rfl⟩
  obtain ⟨C_o2, hCo2_def⟩ : ∃ x : ℝ, x = 4 * Real.sqrt 2 * C_wn := ⟨_, rfl⟩
  obtain ⟨k_o2, hko2_def⟩ : ∃ k : ℕ, k = k_wn := ⟨_, rfl⟩
  obtain ⟨C_loc_m, hClocm_def⟩ : ∃ x : ℝ, x = N_mode := ⟨_, rfl⟩
  obtain ⟨C_dr4, hCdr4_def⟩ : ∃ x : ℝ, x = 4 * C_dr := ⟨_, rfl⟩
  have hCo10 : 0 ≤ C_o1 := by rw [hCo1_def]; positivity
  have hCo20 : 0 ≤ C_o2 := by rw [hCo2_def]; positivity
  have hClocm0 : 0 ≤ C_loc_m := by rw [hClocm_def]; exact hNmode0
  have hCdr40 : 0 ≤ C_dr4 := by rw [hCdr4_def]; positivity
  let β_res : ℝ :=
    max (max (max β_lo β_dr) (max β_ord β_bl))
      (max (max β_loc β_re) (max (max (β_asm + 1) β_rat) (max β_aN β_P)))
  refine ⟨C_loc_m, C_o1, C_o2, C_dr4, C_ord, C_mix, C_R, k_o1, k_o2, D_dr, D_ord, D_mix,
    hClocm0, hCo10, hCo20, hCdr40, hCord0, hCmix0, hCR0, β_res,
    fun β₀ hβ₀ ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ ψS₀ ψA₀ ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_pos
      hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig => ?_⟩
  have h1m : max (max β_lo β_dr) (max β_ord β_bl) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_loc β_re) (max (max (β_asm + 1) β_rat) (max β_aN β_P)) ≤ β₀ :=
    (le_max_right _ _).trans hβ₀
  have h2b : max (max (β_asm + 1) β_rat) (max β_aN β_P) ≤ β₀ := (le_max_right _ _).trans h2m
  have hβ_lo : β_lo ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_dr : β_dr ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_ord : β_ord ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_bl : β_bl ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_loc : β_loc ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_re : β_re ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_asm_lt : β_asm < β₀ := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans h2b; linarith only [this]
  have hβ_rat : β_rat ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2b
  have hβ_aN' : β_aN ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans h2b)
  have hβ_P : β_P ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans h2b)
  obtain ⟨_, Pr_lo, _, lamS_lo, lamA_lo, φS_lo, φA_lo, ψS_lo, ψA_lo,
    hPE_lo, hPμ_lo, hPF_lo, _, _, _, _, _, _, hμP_lo,
    hlamS_lo_neg, hlamS_lo_le1, hlamA_lo_pos, hlamA_lo_le1, _, hgap_lo,
    hφS_lo_eig, hφS_lo_n, hφS_lo_star, hφA_lo_eig, hφA_lo_0, _,
    hψS_lo_1, _, _, hψA_lo_1, hψS_lo_eig, hψA_lo_eig, _, _, _, _, _, hoff_as_lo, hoff_sa_lo⟩ := hlo β₀ hβ_lo
  obtain ⟨_, Pr_dr, _, _, R_dr, Ps, lamS_dr, lamA_dr, hPs0, hPb0, φS_dr, φA_dr,
    hPE_dr, hPμ_dr, hPF_dr, _, _, HR_dr, _, hS0_dr, ⟨ξm, hξm0, hmax, hPs_eq⟩,
    hlamS_dr_neg, hlamS_dr_lt, hlamA_dr_lt, hlam_dr_ne, hφS_dr_eig, hφS_dr_hilb, _,
    hφA_dr_eig, hφA_dr_0, _, _, hDr_modes⟩ := hdr β₀ hβ_dr
  obtain ⟨_, Pr_ord, _, _, R_ord, Ps_ord, _, hPE_ord, hPμ_ord, hPF_ord, _, _, HR_ord, _, _,
    hPs_ord_max, _, hOrd_half⟩ := hord β₀ hβ_ord
  obtain ⟨_, Pr_bl, R_bl, _, _, projS_bl, projA_bl,
    hPE_bl, hPμ_bl, hPF_bl, HR_bl, _, _, _, _, hprojC_bl, hfrS_bl, hfrA_bl,
    _, _, _, _, _, _, _, _, _, _, hBurn_half, _, _⟩ := hbl β₀ hβ_bl
  obtain ⟨_, Pr_loc, _, Ps_loc, lamS_loc, lamA_loc, φS_loc, φA_loc, _,
    hPE_loc, hPμ_loc, hPF_loc, _, _, _, _, hrat_loc, hξ_loc, _,
    hlamS_loc_neg, hlamS_loc_le1, hlamS_loc_asymp, hφS_loc_eig, hφS_loc_n, hφS_loc_star, _,
    _, hlamA_loc_lt, hra_loc, hlamA_loc_le1, hφA_loc_eig, hφA_loc_0, _, _, _,
    _, _, _, _, _, _, _, hS_loc_m, hA_loc_m, _, _, _, _⟩ := hloc_fam β₀ hβ_loc
  obtain ⟨_, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt,
    hφS_re_eig, hφS_re_n, hφS_re_star, hφA_re_eig, hφA_re_0, _, _, _, hBS_re_n, hBA_re_n⟩ := hreac β₀ hβ_re
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have ha_24N : 24 * N₀ + 1 ≤ a₀ := (le_max_left _ _).trans (hβ_aN β₀ hβ_aN')
  have hPs_uniq : ∀ ξ' ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
      asmW K K' β₀ ν (mZero K K' β₀ ν) ξ') → asmP K K' β₀ ν (mZero K K' β₀ ν) ξ' = Ps := by
    intro ξ' hξ' hmax'
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax ξ' hξ') (hmax' ξm hξm0)]
  have hPs_ord_eq : Ps_ord = Ps := by obtain ⟨ξ', hξ', hm', rfl⟩ := hPs_ord_max; exact hPs_uniq ξ' hξ' hm'
  subst Ps_ord
  have hPs_loc_eq : Ps_loc = Ps := by obtain ⟨ξ', hξ', hm', rfl⟩ := hξ_loc; exact hPs_uniq ξ' hξ' hm'
  subst Ps_loc
  have hrat_full : |Ps / P_b - 1| ≤ min (1 / (8 * (M_use + 1))) (1 / 2) :=
    hrat_loc.trans (hrat_ev β₀ hβ_rat)
  have hrat_half : |Ps / P_b - 1| ≤ 1 / 2 := hrat_full.trans (min_le_right _ _)
  have hrat_M : |Ps / P_b - 1| ≤ 1 / (8 * (M_use + 1)) := hrat_full.trans (min_le_left _ _)
  have hPs_le_2Pb : Ps ≤ 2 * P_b := by
    have h := (abs_le.mp hrat_half).2; rw [div_sub_one hPb0.ne', div_le_iff₀ hPb0] at h
    dsimp only [P_b] at h ⊢; linarith only [h, hPb0]
  have hPb_le_2Ps : P_b ≤ 2 * Ps := by
    have h := (abs_le.mp hrat_half).1; rw [div_sub_one hPb0.ne', le_div_iff₀ hPb0] at h
    dsimp only [P_b] at h ⊢; linarith only [h, hPb0]
  obtain ⟨hPb32, hlogPb5⟩ := hβP_all β₀ hβ_P
  have hPb16 : 16 ≤ P_b := by dsimp only [P_b]; linarith only [hPb32]
  have hPs16 : 16 ≤ Ps := by linarith only [hPb_le_2Ps, hPb32]
  have hlogPb4 : 4 ≤ Real.log P_b := by dsimp only [P_b]; linarith only [hlogPb5]
  have hlogPs4 : 4 ≤ Real.log Ps := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h1 := Real.log_le_log (show (0 : ℝ) < P_b / 2 by positivity)
      (by linarith only [hPb_le_2Ps] : P_b / 2 ≤ Ps)
    rw [Real.log_div hPb0.ne' (by norm_num)] at h1
    have hlogPb5' : 5 ≤ Real.log P_b := hlogPb5
    linarith only [h1, hlogPb5', hlog2]
  obtain ⟨hstrip_sub, hpin_sub⟩ := obsStrip_inclusions hPs16 hPb16 hM1 hlogPs4 hlogPb4 hrat_M
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
        (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) U
  have hL_dr : coupledLin ha₀ hν1 hν2.le Pr_dr.Vm Pr_dr.Bm (Pr_dr.Cm hν0) (Pr_dr.Rm hν0) = L₀ :=
    hL_eq_of Pr_dr hPE_dr hPμ_dr hPF_dr
  have hL_ord : coupledLin ha₀ hν1 hν2.le Pr_ord.Vm Pr_ord.Bm (Pr_ord.Cm hν0) (Pr_ord.Rm hν0) = L₀ :=
    hL_eq_of Pr_ord hPE_ord hPμ_ord hPF_ord
  have hL_bl : coupledLin ha₀ hν1 hν2.le Pr_bl.Vm Pr_bl.Bm (Pr_bl.Cm hν0) (Pr_bl.Rm hν0) = L₀ :=
    hL_eq_of Pr_bl hPE_bl hPμ_bl hPF_bl
  have hL_lo : coupledLin ha₀ hν1 hν2.le Pr_lo.Vm Pr_lo.Bm (Pr_lo.Cm hν0) (Pr_lo.Rm hν0) = L₀ :=
    hL_eq_of Pr_lo hPE_lo hPμ_lo hPF_lo
  have hL_loc : coupledLin ha₀ hν1 hν2.le Pr_loc.Vm Pr_loc.Bm (Pr_loc.Cm hν0) (Pr_loc.Rm hν0) = L₀ :=
    hL_eq_of Pr_loc hPE_loc hPμ_loc hPF_loc
  have hL_re : coupledLin ha₀ hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) = L₀ :=
    hL_eq_of Pr_re hPE_re hPμ_re hPF_re
  obtain ⟨R₀, HR₀, hR₀d, _, _⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀ := by rw [← hL_dr]; exact hS0_dr
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := hR₀d.continuousOn.mono hS0
  have hR_eq_on : ∀ {R' : ℂ → H₀ →L[ℂ] H₀}, IsResolventOn L₀ (nonEig L₀) R' →
      ∀ z ∈ sphere (0 : ℂ) r₀, R' z = R₀ z := fun HR' z hz => HR'.eq_of_isResolventOn HR₀ (hS0 hz)
  have hR_dr_eq : ∀ z ∈ sphere (0 : ℂ) r₀, R_dr z = R₀ z := hR_eq_on (hL_dr ▸ HR_dr)
  have hR_ord_eq : ∀ z ∈ sphere (0 : ℂ) r₀, R_ord z = R₀ z := hR_eq_on (hL_ord ▸ HR_ord)
  have hR_bl_eq : ∀ z ∈ sphere (0 : ℂ) r₀, R_bl z = R₀ z := hR_eq_on (hL_bl ▸ HR_bl)
  have hcauchy_eq : ∀ {R' : ℂ → H₀ →L[ℂ] H₀}, (∀ z ∈ sphere (0 : ℂ) r₀, R' z = R₀ z) →
      ∀ z : ℂ, cauchyRes R' 0 r₀ z = cauchyRes R₀ 0 r₀ z := fun hEq z => by
    unfold cauchyRes; congr 1
    exact circleIntegral.integral_congr hr₀.le fun ζ hζ => by rw [hEq ζ hζ]
  have hφS₀_bd := prod_norm_bounds_of_hilb_unit hφS₀_hilb
  obtain ⟨hP0_split, heig_classify, halign_S, halign_A, halign_ψA, halign_ψS⟩ :=
    central_basis_align_at ha₀ ha800 rfl HR₀ hS0 hRc0 hR_bl_eq hprojC_bl hfrS_bl hfrA_bl
      hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig
  obtain ⟨hlamS_loc_eq, s_loc, hs_loc_lo, _, hs_loc_ne, hφS_loc_eq⟩ :=
    halign_S φS_loc lamS_loc (by change L₀ φS_loc = _; rw [← hL_loc]; exact hφS_loc_eig)
      hlamS_loc_neg hlamS_loc_le1 hφS_loc_n hφS_loc_star
  have hra_lt_lamS₀ : 2 * a₀ * N₀ / kumG (a₀ / 2) < |lamS₀| := by
    have h1ν_pos : 0 < 1 - ν := by linarith only [hν2]
    have h1ν_le : 2 * (1 - ν) ≤ 1 := by linarith only [hν1]
    have hlow : a₀ ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS₀| := by
      have h1 := (abs_le.mp hlamS_loc_asymp).2; rw [hlamS_loc_eq] at h1
      have h2 : (-lamS₀) * ((1 - ν) * Ps / a₀ ^ 4) ≥ 1 / 2 := by linarith only [h1]
      rw [abs_of_neg hlamS₀_neg]
      have h3 : a₀ ^ 4 / (2 * (1 - ν) * Ps) = (1 / 2) / ((1 - ν) * Ps / a₀ ^ 4) := by
        field_simp [h1ν_pos.ne', hPs0.ne', ha₀.ne']
      rw [h3, div_le_iff₀ (by positivity)]; linarith only [h2]
    have hmid : 12 * N₀ * a₀ ^ 2 / Ps < a₀ ^ 4 / (2 * (1 - ν) * Ps) := by
      have hN0_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
      have ha2_gt : 12 * N₀ < a₀ ^ 2 := by nlinarith only [ha_24N, ha800, hN0_pos]
      have hnum : 12 * N₀ * a₀ ^ 2 < a₀ ^ 4 := by
        calc 12 * N₀ * a₀ ^ 2 < a₀ ^ 2 * a₀ ^ 2 := mul_lt_mul_of_pos_right ha2_gt (by positivity)
          _ = a₀ ^ 4 := by ring
      have hden : 2 * (1 - ν) * Ps ≤ Ps := by nlinarith only [h1ν_le, hPs0]
      calc 12 * N₀ * a₀ ^ 2 / Ps < a₀ ^ 4 / Ps := div_lt_div_of_pos_right hnum hPs0
        _ ≤ a₀ ^ 4 / (2 * (1 - ν) * Ps) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact (hra_loc.trans_lt hmid).trans_le hlow
  have hra_lt_r₀ : 2 * a₀ * N₀ / kumG (a₀ / 2) < r₀ :=
    hra_lt_lamS₀.trans (by dsimp only [r₀]; linarith only [hlamS₀_le1, ha800])
  obtain ⟨hlamS_lo_eq, s_lo, hs_lo_lo, hs_lo_hi, hs_lo_ne, hφS_lo_eq⟩ :=
    halign_S φS_lo lamS_lo (by change L₀ φS_lo = _; rw [← hL_lo]; exact hφS_lo_eig)
      hlamS_lo_neg hlamS_lo_le1 hφS_lo_n hφS_lo_star
  obtain ⟨hlamA_lo_eq, hφA_lo_eq⟩ :=
    halign_A φA_lo lamA_lo (by change L₀ φA_lo = _; rw [← hL_lo]; exact hφA_lo_eig)
      (by linarith only [hlamA_lo_le1, ha800]) (by linarith only [hlamA_lo_pos, hlamS₀_neg]) hφA_lo_0
  have hψA_lo_eq : ψA_lo = ψA₀ :=
    halign_ψA ψA_lo (fun U => by change ψA_lo (L₀ U) = _; rw [← hL_lo, ← hlamA_lo_eq]; exact hψA_lo_eig U)
      (by rwa [← hφA_lo_eq])
  have hψS_lo_eq : ∀ g : H₀, ψS₀ g = (s_lo : ℂ) * ψS_lo g :=
    halign_ψS ψS_lo s_lo (fun U => by change ψS_lo (L₀ U) = _; rw [← hL_lo, ← hlamS_lo_eq]; exact hψS_lo_eig U)
      (by rwa [← hφS_lo_eq])
  obtain ⟨_, hφA_loc_eq⟩ :=
    halign_A φA_loc lamA_loc (by change L₀ φA_loc = _; rw [← hL_loc]; exact hφA_loc_eig)
      (hlamA_loc_lt.trans hra_lt_r₀) (fun h => by rw [h] at hlamA_loc_lt; linarith only [hlamA_loc_lt, hra_lt_lamS₀]) hφA_loc_0
  obtain ⟨_, s_re, hs_re_lo, _, hs_re_ne, hφS_re_eq⟩ :=
    halign_S φS_re lamS_re (by change L₀ φS_re = _; rw [← hL_re]; exact hφS_re_eig)
      hlamS_re_neg hlamS_re_le1 hφS_re_n hφS_re_star
  obtain ⟨_, hφA_re_eq⟩ :=
    halign_A φA_re lamA_re (by change L₀ φA_re = _; rw [← hL_re]; exact hφA_re_eig)
      (hlamA_re_lt.trans hra_lt_r₀) (fun h => by rw [h] at hlamA_re_lt; linarith only [hlamA_re_lt, hra_lt_lamS₀]) hφA_re_0
  have hlamS_dr_eq : lamS_dr = lamS₀ := by
    have hne : (φS_dr : H₀) ≠ 0 := by intro h0; have := hφS_dr_hilb; rw [h0] at this; simp at this
    rcases heig_classify φS_dr lamS_dr hne
      (by change L₀ φS_dr = _; rw [← hL_dr]; exact hφS_dr_eig) hlamS_dr_lt with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; linarith only [h, hlamS_dr_neg, hlamA₀_pos]
  have hlamA_dr_eq : lamA_dr = lamA₀ :=
    (halign_A φA_dr lamA_dr (by change L₀ φA_dr = _; rw [← hL_dr]; exact hφA_dr_eig)
      hlamA_dr_lt (by rw [← hlamS_dr_eq]; exact hlam_dr_ne.symm) hφA_dr_0).1
  have hgap_simple : 1 / (4 * P_b) ≤ |lamS₀ - lamA₀| := by
    rw [← hlamS_lo_eq, ← hlamA_lo_eq]
    have ha4 : (1 : ℝ) ≤ a₀ ^ 4 := one_le_pow₀ (by linarith only [ha800])
    have h1ν_le : 4 * (1 - ν) * P_b ≤ 4 * P_b := by nlinarith only [hν1, hPb0]
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    calc 1 / (4 * P_b) ≤ 1 / (4 * (1 - ν) * P_b) := div_le_div_of_nonneg_left zero_le_one (by positivity) h1ν_le
      _ ≤ a₀ ^ 4 / (4 * (1 - ν) * P_b) := div_le_div_of_nonneg_right ha4 (by positivity)
      _ ≤ |lamS_lo - lamA_lo| := hgap_lo
  have hμP_0 : Pr₀.μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by rwa [hPμ₀, ← hPμ_lo]
  have hd_as : ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ / |lamS₀ - lamA₀| ≤
      C_o1 * (a₀ + 1) ^ k_o1 := by
    have hsc : dom0OfDom ha₀ φS_lo = (s_lo : ℂ) • dom0OfDom ha₀ φS₀ :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, (dom0Incl ha₀).map_smul, dom0Incl_dom0OfDom, hφS_lo_eq])
    have hnum_le : ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ ≤
        C_num * (a₀ + 1) ^ k_num * Pr₀.μ := by
      have h1 := hoff_as_lo
      rw [hψA_lo_eq, hsc, (physOpDomDeriv K K' ν ha₀ β₀).map_smul,
        ← IsScalarTower.algebraMap_smul ℂ β₀ _, Complex.coe_algebraMap, smul_smul,
        ψA₀.map_smul, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hPμ_lo, ← hPμ₀] at h1
      have hgoal : ‖ψA₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ =
          |β₀| * ‖ψA₀ (physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ := by
        rw [← IsScalarTower.algebraMap_smul ℂ β₀ (physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀)),
          Complex.coe_algebraMap, ψA₀.map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hgoal]
      have h1' : |s_lo| * (|β₀| * ‖ψA₀ (physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖) ≤
          C_num * (a₀ + 1) ^ k_num * Pr₀.μ := by
        calc |s_lo| * (|β₀| * ‖ψA₀ (physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖)
            = |β₀| * |s_lo| * ‖ψA₀ (physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS₀))‖ := by ring
          _ ≤ C_num * (a₀ + 1) ^ k_num * Pr₀.μ := h1
      exact (le_mul_of_one_le_left (mul_nonneg (abs_nonneg β₀) (norm_nonneg _)) hs_lo_lo).trans h1'
    rw [hCo1_def, hko1_def]
    calc _ ≤ (C_num * (a₀ + 1) ^ k_num * Pr₀.μ) / (1 / (4 * P_b)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hgap_simple
      _ = 4 * C_num * (a₀ + 1) ^ k_num * (Pr₀.μ * P_b) := by field_simp [hPb0.ne']
      _ ≤ 4 * C_num * (a₀ + 1) ^ k_num * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) :=
          mul_le_mul_of_nonneg_left hμP_0 (by positivity)
      _ = 4 * C_num * (14400 * 10 ^ 5 * 480) * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ 9) := by ring
      _ = 4 * C_num * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_num + 9) := by rw [← pow_add]
  have hd_sa : ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ / |lamA₀ - lamS₀| ≤
      C_o2 * (a₀ + 1) ^ k_o2 := by
    have hnum_le : ‖ψS₀ (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA₀))‖ ≤
        Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / P_b := by
      rw [hψS_lo_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hφA_lo_eq]
      calc |s_lo| * ‖ψS_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA_lo))‖
          ≤ Real.sqrt 2 * (C_wn * (a₀ + 1) ^ k_wn / P_b) :=
            mul_le_mul hs_lo_hi hoff_sa_lo (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / P_b := by ring
    rw [hCo2_def, hko2_def, abs_sub_comm]
    calc _ ≤ (Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / P_b) / (1 / (4 * P_b)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hgap_simple
      _ = 4 * Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn := by field_simp [hPb0.ne']
  have hφS₀_loc : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (φS₀ : H₀).1 x‖ + ‖ouRep ha₀ (φS₀ : H₀).2 x‖ ≤ C_loc_m * (a₀ + 1) ^ 22 := by
    intro x hx
    let η : ℝ := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 η = x := by simp only [xof, η]; field_simp [hPs0.ne']; ring
    have hm := hS_loc_m η hx.2; rw [hxη] at hm
    have h1 : ‖ouRep ha₀ (φS_loc : H₀).1 x‖ + ‖ouRep ha₀ (φS_loc : H₀).2 x‖ ≤ C_loc_m * (a₀ + 1) ^ 22 := by
      rw [hClocm_def]; linarith only [hm, norm_nonneg (ouRepD ha₀ (φS_loc : H₀).1 x / (Ps : ℂ)),
        norm_nonneg (ouRepD ha₀ (φS_loc : H₀).2 x / (Ps : ℂ))]
    have hfm1 := mem_formDomain_of_ouDomain ha₀ ⟨(φS₀ : H₀).1, (Submodule.mem_prod.mp φS₀.2).1⟩
    have hfm2 := mem_formDomain_of_ouDomain ha₀ ⟨(φS₀ : H₀).2, (Submodule.mem_prod.mp φS₀.2).2⟩
    have ho1 : ouRep ha₀ (φS_loc : H₀).1 x = (s_loc : ℂ) * ouRep ha₀ (φS₀ : H₀).1 x := by
      rw [congrArg Prod.fst hφS_loc_eq]
      exact ouRep_smul_of_mem ha₀ (s_loc : ℂ) hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx.1
    have ho2 : ouRep ha₀ (φS_loc : H₀).2 x = (s_loc : ℂ) * ouRep ha₀ (φS₀ : H₀).2 x := by
      rw [congrArg Prod.snd hφS_loc_eq]
      exact ouRep_smul_of_mem ha₀ (s_loc : ℂ) hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx.1
    rw [ho1, ho2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add] at h1
    have h2 : 1 * (‖ouRep ha₀ (φS₀ : H₀).1 x‖ + ‖ouRep ha₀ (φS₀ : H₀).2 x‖) ≤
        |s_loc| * (‖ouRep ha₀ (φS₀ : H₀).1 x‖ + ‖ouRep ha₀ (φS₀ : H₀).2 x‖) :=
      mul_le_mul_of_nonneg_right hs_loc_lo (add_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith only [h1, h2]
  have hφA₀_loc : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (φA₀ : H₀).1 x‖ + ‖ouRep ha₀ (φA₀ : H₀).2 x‖ ≤ C_loc_m * (a₀ + 1) ^ 22 := by
    intro x hx
    let η : ℝ := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 η = x := by simp only [xof, η]; field_simp [hPs0.ne']; ring
    have hm := hA_loc_m η hx.2; rw [hxη, hφA_loc_eq] at hm
    rw [hClocm_def]; linarith only [hm, norm_nonneg (ouRepD ha₀ (φA₀ : H₀).1 x / (Ps : ℂ)),
      norm_nonneg (ouRepD ha₀ (φA₀ : H₀).2 x / (Ps : ℂ))]
  have hE_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ :=
    fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1
  have hR_val_all : ∀ t ≥ β_asm, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ :=
    fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2
  have hW_pt_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β₀ := fun ξ hξ =>
    (((hFW_pt ξ hξ).2.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ_asm_lt)).differentiableAt one_ne_zero
  have hadot_bd : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hmudot_bd : |β₀ * deriv (ProfileC1.refMu K K' ν) β₀| ≤ 9 * Pr₀.μ := by
    rw [hPμ₀]; exact hvel.2.2.1
  have hPE_ref0 : ∀ x, 0 < x → Pr₀.E x = ProfileC1.refE K K' ν β₀ x := fun x hx => by
    rw [hPE₀]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
  obtain ⟨BS, BA, hBS_n, hBA_n, hLdS, hLdA⟩ :=
    pinmodesv4_Ldot_burn_at ha₀ hν0 hβ_asm_lt hE_cd hR_cd hE_val_all hR_val_all hf_pos hW_pt_all
      Pr₀ hPE_ref0 φS₀ φA₀ φS_re φA_re hs_re_lo hs_re_ne hφS_re_eq hφA_re_eq
      hmemS_re hmemA_re hBS_re_n hBA_re_n
  have hlamS_cb : (lamS₀ : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS₀_le1, ha800]
  have hlamA_cb : (lamA₀ : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA₀_le1, ha800]
  have hDr_S : R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))) ∧
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))).1 x‖ +
        ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))).2 x‖ ≤
          C_dr4 * (a₀ + 1) ^ D_dr := by
    have h := (hDr_modes φS₀ (Or.inl ⟨by
      change coupledLin _ _ _ _ _ _ _ φS₀ = _; rw [hL_dr, hlamS_dr_eq]; exact hφS₀_eig, hφS₀_bd.2⟩)).2
      (lamS₀ : ℂ) hlamS_cb
    have heq : reducedResOp R_dr r₀ (lamS₀ : ℂ) = cauchyRes R₀ 0 r₀ (lamS₀ : ℂ) := by
      rw [← cauchyRes_eq_reducedResOp, hcauchy_eq hR_dr_eq]
    rw [heq] at h
    exact ⟨h.1, fun x hx => by rw [hCdr4_def]; exact h.2.2.1 x hx⟩
  have hDr_A : R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))) ∧
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))).1 x‖ +
        ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))).2 x‖ ≤
          C_dr4 * (a₀ + 1) ^ D_dr := by
    have h := (hDr_modes φA₀ (Or.inr ⟨by
      change coupledLin _ _ _ _ _ _ _ φA₀ = _; rw [hL_dr, hlamA_dr_eq]; exact hφA₀_eig, hφA₀_0⟩)).2
      (lamA₀ : ℂ) hlamA_cb
    have heq : reducedResOp R_dr r₀ (lamA₀ : ℂ) = cauchyRes R₀ 0 r₀ (lamA₀ : ℂ) := by
      rw [← cauchyRes_eq_reducedResOp, hcauchy_eq hR_dr_eq]
    rw [heq] at h
    exact ⟨h.1, fun x hx => by rw [hCdr4_def]; exact h.2.2.1 x hx⟩
  have hOrd : ∀ z ∈ closedBall (0 : ℂ) (r₀ / 2), ∀ g : H₀,
      R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ z g) ∧
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ z g).1 x‖ + ‖ouRep ha₀ (cauchyRes R₀ 0 r₀ z g).2 x‖ ≤
          4 * C_ord * (a₀ + 1) ^ D_ord * Real.sqrt Ps * ‖g‖ := fun z hz g => by
    have h := hOrd_half z hz g
    have heq : reducedResOp R_ord r₀ z = cauchyRes R₀ 0 r₀ z := by
      rw [← cauchyRes_eq_reducedResOp, hcauchy_eq hR_ord_eq]
    rw [heq] at h
    refine ⟨h.1, fun x hx => (h.2.2 x hx).trans_eq (by ring)⟩
  have hBurn : ∀ z ∈ closedBall (0 : ℂ) (r₀ / 2), ∀ h : Lp ℂ 2 (ouMeasure a₀),
      R10.pairFormDomain ha₀ (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) ∧
      R10.stripSup ha₀ P_b (M_use + 1) (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) ≤
        2 * C_mix * (a₀ + 1) ^ D_mix * ‖h‖ := fun z hz h => by
    have hSE : (Pr_bl.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) = Pr₀.SE.op :=
      BurnRows.mult_op_eq_of_eq Pr_bl.SE Pr₀.SE fun x => by
        show Real.sqrt (Pr_bl.E x) = Real.sqrt (Pr₀.E x); rw [hPE_bl, hPE₀]
    have hbs : R10.burnSource ν Pr_bl h = R10.burnSource ν Pr₀ h := by
      unfold R10.burnSource; rw [hSE]
    have hb := hBurn_half z hz h
    rw [hcauchy_eq hR_bl_eq z, hbs] at hb
    refine ⟨hb.2.1, ?_⟩
    have hsup_le : R10.stripSup ha₀ P_b (M_use + 1) (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) ≤
        R10.y0Norm ha₀ Pr_bl P_b (M_use + 1) (cauchyRes R₀ 0 r₀ z (R10.burnSource ν Pr₀ h)) := by
      unfold R10.y0Norm; exact le_add_of_nonneg_right (by positivity)
    have hpow : a₀ ^ D_mix_r ≤ (a₀ + 1) ^ D_mix := by
      calc a₀ ^ D_mix_r ≤ (a₀ + 1) ^ D_mix_r := Real.rpow_le_rpow ha₀.le (by linarith only) hDmix0
        _ ≤ (a₀ + 1) ^ (D_mix : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDmix_def]; exact Nat.le_ceil D_mix_r)
        _ = (a₀ + 1) ^ D_mix := Real.rpow_natCast _ _
    exact (hsup_le.trans hb.2.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg h))
  have hPs_ex : ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
      asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧ Ps = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm :=
    ⟨ξm, hξm0, hmax, hPs_eq⟩
  exact ⟨R₀, Ps, BS, BA, hPs0, hPb0, hPb16, hPs_le_2Pb, hPb_le_2Ps, hPs_ex, hstrip_sub, hpin_sub,
    hμP_0, HR₀, hS0, hRc0, hP0_split, hd_as, hd_sa, hφS₀_loc, hφA₀_loc, hadot_bd, hmudot_bd,
    hBS_n, hBA_n, hLdS, hLdA, hDr_S, hDr_A, hOrd, hBurn⟩

set_option maxHeartbeats 2800000 in
/-- **Theorem `pinmodesv4:theorem`** (`paper.txt` lines 16537–16611) for the constructed family
(`ColdFamily K K'`):
For every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, observation strip width `K_strip ≥ 0`, and
`C¹` compactly supported pin `(ω, ω')` on `[-1, 1]` with `∫ ω ϑ' ≠ 0`, there exist uniform
polynomial constants `(C, D)` and `β_min` such that at every base parameter `β₀ ≥ β_min`:
1. On an open ball `ball β₀ δ`, the actual `C¹` normalized central columns `φ_s_dom, φ_amp_dom`,
   physical dual rows `ψ_s_phys, ℓ_amp`, Riesz projections `Pi_s_dom, Pi_amp_dom`, and compact
   geometric pin row `ℓ` all satisfy exact rank-1 factorizations
   `dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t)` and
   `dom0Incl ha₀ (Pi_amp_dom t g) = ℓ_amp t g • dom0Incl ha₀ (φ_amp_dom t)`.
2. **Equation `(pinmodesv4:localderivative)`**: for BOTH actual normalized central columns `i ∈ {s, amp}`,
   `sup_{I_{K_strip}} |φ̇_i| ≤ C * (a₀ + 1)^D` (evaluated on the base profile's observation strip
   `R10.obsStrip Ps K_strip`).
3. **Equation `(pinmodesv4:c)`**: putting `c_i(t) := ℓ(t) (dom0Incl ha₀ (φ_i_dom t))`, BOTH
   `c_s, c_amp` are differentiable at `β₀` with continuous derivative at `β₀`, real at `β₀`
   (`(c_s β₀).im = 0`, `(c_amp β₀).im = 0`), and obey
   `‖c_i β₀‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_i_dom β₀))‖ + ‖β₀ • deriv c_i β₀‖ ≤ C * (a₀ + 1)^D / P_b`
   (and `≤ 2 * C * (a₀ + 1)^D / Ps`). -/
theorem pinmodesv4_theorem_family (hF : ColdFamily K K') {ν N₀ K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (_hK_strip : 0 ≤ K_strip)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C C_row : ℝ) (D D_row : ℕ), 0 < C ∧ 0 ≤ C_row ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (δ Ps lamS₀ lamA₀ : ℝ)
        (Pi_s_dom Pi_amp_dom : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀)
        (φ_s_dom φ_amp_dom : ℝ → dom0Submodule ha₀)
        (ψ_s_phys ℓ : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
        (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
        (ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let P_b := Pstar a₀
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
        let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
        let c_s : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t))
        let c_a : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t))
        0 < δ ∧ 800 ≤ a₀ ∧ 0 < Ps ∧ 0 < P_b ∧ Ps ≤ 2 * P_b ∧ P_b ≤ 2 * Ps ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
            asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
          Ps = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
        Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
        0 < Pr₀.μ ∧ lamS₀ < 0 ∧ |lamS₀| ≤ 1 ∧ 0 < lamA₀ ∧ |lamA₀| ≤ 1 ∧ lamS₀ ≠ lamA₀ ∧
        actualLamS K K' ν β₀ = lamS₀ ∧ actualLamA K K' ν N₀ β₀ = lamA₀ ∧
        coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) ∧
        ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 ∧ star (φS₀ : H₀) = φS₀ ∧
        coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) ∧
        ouRep ha₀ (φA₀ : H₀).1 0 = 1 ∧ star (φA₀ : H₀) = φA₀ ∧
        ψ_s_phys β₀ (φS₀ : H₀) = 1 ∧ ψ_s_phys β₀ (φA₀ : H₀) = 0 ∧
        ψA₀ (φS₀ : H₀) = 0 ∧ ψA₀ (φA₀ : H₀) = 1 ∧
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
          ψ_s_phys β₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS₀ : ℂ) * ψ_s_phys β₀ (U : H₀)) ∧
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
          ψA₀ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) ∧
        ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
        ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
        ContDiffOn ℝ 1 φ_s_dom (ball β₀ δ) ∧
        ContDiffOn ℝ 1 ψ_s_phys (ball β₀ δ) ∧
        ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
        ContDiffOn ℝ 1 ℓ_amp (ball β₀ δ) ∧
        (∀ t ∈ ball β₀ δ, ∃ hP : 0 < Pstar (mZero K K' t ν).2.2.2.1,
          ℓ t = R10.pinCLM a₀ ω (Pstar (mZero K K' t ν).2.2.2.1)
            (asmW' K K' t ν (mZero K K' t ν)) hP hω hωs ∧
          DifferentiableAt ℝ ℓ t) ∧
        DifferentiableAt ℝ ℓ β₀ ∧ ContinuousAt (deriv ℓ) β₀ ∧
        (∀ t ∈ ball β₀ δ,
          L_dom t (φ_s_dom t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
          L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
          (∀ g, dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t)) ∧
          (∀ g, dom0Incl ha₀ (Pi_amp_dom t g) = ℓ_amp t g • dom0Incl ha₀ (φ_amp_dom t))) ∧
        φ_s_dom β₀ = dom0OfDom ha₀ φS₀ ∧
        φ_amp_dom β₀ = dom0OfDom ha₀ φA₀ ∧
        ℓ_amp β₀ = ψA₀ ∧
        ‖ψ_s_phys β₀‖ + ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_row * (a₀ + 1) ^ D_row ∧
        ‖ψA₀‖ + ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ D_row ∧
        -- (1) Equation `(pinmodesv4:localderivative)` on `obsStrip Ps K_strip`
        (∀ x ∈ R10.obsStrip Ps K_strip,
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).1 x‖ +
            ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D) ∧
        (∀ x ∈ R10.obsStrip Ps K_strip,
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).1 x‖ +
            ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D) ∧
        R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)) ≤ C * (a₀ + 1) ^ D ∧
        R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)) ≤ C * (a₀ + 1) ^ D ∧
        -- (2) Equation `(pinmodesv4:c)` for BOTH `c_s` and `c_a`
        DifferentiableAt ℝ c_s β₀ ∧ ContinuousAt (deriv c_s) β₀ ∧ (c_s β₀).im = 0 ∧
        DifferentiableAt ℝ c_a β₀ ∧ ContinuousAt (deriv c_a) β₀ ∧ (c_a β₀).im = 0 ∧
        ‖c_s β₀‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ + ‖β₀ • deriv c_s β₀‖ ≤
          C * (a₀ + 1) ^ D / P_b ∧
        ‖c_a β₀‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ + ‖β₀ • deriv c_a β₀‖ ≤
          C * (a₀ + 1) ^ D / P_b ∧
        ‖c_s β₀‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ + ‖β₀ • deriv c_s β₀‖ ≤
          2 * C * (a₀ + 1) ^ D / Ps ∧
        ‖c_a β₀‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ + ‖β₀ • deriv c_a β₀‖ ≤
          2 * C * (a₀ + 1) ^ D / Ps := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let M_use : ℝ := max K_strip 1
  have hM1 : 1 ≤ M_use := le_max_right K_strip 1
  have hKM : K_strip ≤ M_use := le_max_left K_strip 1
  -- Gather ONLY 3 upstream bundles (instant kernel whnf!)
  obtain ⟨C_wg, _, C_row_w, C_col, Kw, KN, _, k_wg, _, k_row_w, k_col,
    hCwg0, _, hCrowW0, hCcol0, hKw0, hKN0, _, β_wg, hwg⟩ :=
    weakgaugev4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨C_pin, hCpin0, β_pin, hPin⟩ :=
    pinparamv4_row_C1_family hF hω hω' hωd hωs hd₀
  obtain ⟨C_loc_m, C_o1, C_o2, C_dr4, C_ord, C_mix, C_R, k_o1, k_o2, D_dr, D_ord, D_mix,
    hClocm0, hCo10, hCo20, hCdr40, hCord0, hCmix0, hCR0, β_res, hres⟩ :=
    pinmodesv4_resolved_data_family hF hν1 hν2 hN₀ hM1 hω hω' hωd hωs hd₀
  -- Opaque fixed polynomial constants
  obtain ⟨C_ld, hCld_def⟩ : ∃ x : ℝ, x =
      (C_wg + KN * C_col + C_o1 + C_o2) * C_loc_m + (21 / 10) * C_dr4 +
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) + 4 * C_mix * C_R := ⟨_, rfl⟩
  obtain ⟨D_ld, hDld_def⟩ : ∃ k : ℕ, k =
      max (max (max (k_wg + 22) (19 + k_col + 22)) (max (k_o1 + 22) (k_o2 + 22)))
        (max D_dr (max (D_ord + 11) (D_mix + 26))) := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = max C_ld (2 * C_pin * (C_loc_m + C_ld)) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ k : ℕ, k = max 22 D_ld := ⟨_, rfl⟩
  obtain ⟨C_row, hCrow_def⟩ : ∃ x : ℝ, x = max (Real.sqrt 2 * Kw + C_wg) (KN + C_row_w) := ⟨_, rfl⟩
  obtain ⟨D_row, hDrow_def⟩ : ∃ k : ℕ, k = max (max 18 k_wg) (max 19 k_row_w) := ⟨_, rfl⟩
  have hCld0 : 0 ≤ C_ld := by rw [hCld_def]; positivity
  have hC0 : 0 < C := by rw [hC_def]; positivity
  have hCrow0 : 0 ≤ C_row := by rw [hCrow_def]; exact le_trans (by positivity) (le_max_left _ _)
  let β_min : ℝ := max (max β_wg β_pin) β_res
  refine ⟨C, C_row, D, D_row, hC0, hCrow0, β_min, fun β₀ hβ₀ => ?_⟩
  have hβ_wg : β_wg ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_pin : β_pin ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_res : β_res ≤ β₀ := (le_max_right _ _).trans hβ₀
  obtain ⟨ha₀, Pr₀, δ_w, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, lamS₀, lamA₀, φS₀, φA₀, ψA₀,
    hδ_w, ha800, hPE₀, hPμ₀, hPF₀, _, _, hPμ₀_pos, _,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, _, _, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_n, hψA₀_n, hφA₀_n,
    hA_cd_w, hlamS_cd_w, hlamA_cd_w, hOp_d_w, hPs_cd_w, hPa_cd_w, hφs_cd_w, hψs_cd_w, hφa_cd_w, hℓa_cd_w,
    hpt_w, hφs_at, hφa_at, hℓa_at, _, _,
    hwg_final, _, _, hcol_bd, hderiv_ℓa, hψS₀_eig, hψA₀_eig⟩ := hwg β₀ hβ_wg
  obtain ⟨_, _, ℓ, _, ℓ', _, hℓ_ball, _, hℓ_hd, _, _, hℓ'_cont, _, _, _, _, _, hℓ_loc, _⟩ :=
    hPin β₀ hβ_pin ν hνI
  obtain ⟨R₀, Ps, BS, BA, hPs0, hPb0, hPb16, hPs_le_2Pb, hPb_le_2Ps, hPs_ex_out,
    hstrip_sub, hpin_sub, hμP_0, HR₀, hS0, hRc0, hP0_split, hd_as, hd_sa,
    hφS₀_loc, hφA₀_loc, hadot_bd, hmudot_bd, hBS_n, hBA_n, hLdS, hLdA,
    hDr_S, hDr_A, hOrd, hBurn⟩ :=
    hres β₀ hβ_res ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ (ψ_s_phys β₀) ψA₀
      ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_pos hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let L_dom := physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hφS₀_bd := prod_norm_bounds_of_hilb_unit hφS₀_hilb
  -- Shrink ball radius to `δ := min δ_w (1 / 4)` and invoke atomic-`a` engine `pinmodesv4_local_deriv_at`
  let δ : ℝ := min δ_w (1 / 4)
  have hδ : 0 < δ := lt_min hδ_w (by norm_num)
  have hsub_w : ball β₀ δ ⊆ ball β₀ δ_w := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_4 : ball β₀ δ ⊆ ball β₀ (1 / 4) := Metric.ball_subset_ball (min_le_right _ _)
  have hL_at_β₀ : ∀ w : dom0Submodule ha₀, L_dom β₀ w = L₀ (dom0ToDom ha₀ w) := fun w => by
    dsimp only [L_dom]; rw [physOpDom_apply_eq_driftFamily]
    simp only [driftFamily, ProfileC1.refA, sub_self, Complex.ofReal_zero, zero_smul, sub_zero,
      physMultPert_self, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, zero_apply, add_zero]
    rfl
  have hγS : ‖ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
    linarith only [hwg_final, norm_nonneg (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)),
      norm_nonneg (β₀ • deriv ψ_s_phys β₀)]
  obtain ⟨hlocS_M, hlocA_M, _, _, hd_cs, hd_ca, hcS_raw, hcA_raw⟩ :=
    pinmodesv4_local_deriv_at (M_use := M_use)
      ha₀ ha800 hδ rfl hν1 hν2 hν0 hPs0 hPb0 (by linarith only [hPb16]) hPs_le_2Pb
      hstrip_sub hpin_sub hClocm0 hCwg0 hCcol0 hCo10 hCo20 hCdr40 hCord0.le hCmix0 hCR0 hCpin0.le hKN0
      Pr₀ hPμ₀_pos hμP_0 hlamS₀_le1 hlamA₀_le1 hlam_ne
      (hOp_d_w β₀ (Metric.mem_ball_self hδ_w)) hL_at_β₀
      (hφs_cd_w.mono hsub_w) (hφa_cd_w.mono hsub_w) (hlamS_cd_w.mono hsub_w) (hlamA_cd_w.mono hsub_w)
      hφs_at hφa_at hactS₀ hactA₀
      (fun t ht => (hpt_w t (hsub_w ht)).2.1) (fun t ht => (hpt_w t (hsub_w ht)).2.2.2.2.2.2.2.1)
      HR₀ hS0 hRc0 hP0_split hφS₀_eig hφA₀_eig hψS₀_eig hψA₀_eig hψS₀_A hψA₀_S
      hφS₀_bd.2 hφA₀_n hψA₀_n hγS hcol_bd hd_as hd_sa hφS₀_loc hφA₀_loc
      hadot_bd hmudot_bd hBS_n hBA_n hLdS hLdA hDr_S hDr_A hOrd hBurn hℓ_hd hℓ_loc
  -- Transfer `C_ld, D_ld` into `(C, D)` and shrink `obsStrip Ps K_strip ⊆ obsStrip Ps M_use`
  have hCld_le : C_ld ≤ C := by rw [hC_def]; linarith only [le_max_left C_ld (2 * C_pin * (C_loc_m + C_ld))]
  have hCc_le : 2 * C_pin * (C_loc_m + C_ld) ≤ C := by
    rw [hC_def]; linarith only [le_max_right C_ld (2 * C_pin * (C_loc_m + C_ld))]
  have hp_Dld : (a₀ + 1) ^ D_ld ≤ (a₀ + 1) ^ D := by
    rw [hD_def]; exact pow_le_pow_right₀ ha1 (le_max_right 22 D_ld)
  have hlogPs_pos : 0 ≤ Real.log Ps := by
    have hPs8 : 8 ≤ Ps := by linarith only [hPb16, hPb_le_2Ps]
    exact Real.log_nonneg (by linarith only [hPs8])
  have hsub_KM : R10.obsStrip Ps K_strip ⊆ R10.obsStrip Ps M_use := fun x hx =>
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hKM hlogPs_pos)⟩
  have hlocS_K : ∀ x ∈ R10.obsStrip Ps K_strip,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).1 x‖ +
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D := fun x hx =>
    (hlocS_M x (hsub_KM hx)).trans (by
      rw [← hCld_def, ← hDld_def]
      exact mul_le_mul hCld_le hp_Dld (by positivity) hC0.le)
  have hlocA_K : ∀ x ∈ R10.obsStrip Ps K_strip,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).1 x‖ +
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D := fun x hx =>
    (hlocA_M x (hsub_KM hx)).trans (by
      rw [← hCld_def, ← hDld_def]
      exact mul_le_mul hCld_le hp_Dld (by positivity) hC0.le)
  have hsupS_K : R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)) ≤ C * (a₀ + 1) ^ D :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocS_K x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).2 x)],
       by linarith only [hlocS_K x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)).1 x)]⟩
  have hsupA_K : R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)) ≤ C * (a₀ + 1) ^ D :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocA_K x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).2 x)],
       by linarith only [hlocA_K x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)).1 x)]⟩
  have hcS_Pb : ‖ℓ β₀ (dom0Incl ha₀ (φ_s_dom β₀))‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀))‖ +
      ‖β₀ • deriv (fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t))) β₀‖ ≤ C * (a₀ + 1) ^ D / P_b :=
    hcS_raw.trans (by
      rw [← hCld_def, ← hDld_def, ← hD_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCc_le (by positivity)) hPb0.le)
  have hcA_Pb : ‖ℓ β₀ (dom0Incl ha₀ (φ_amp_dom β₀))‖ + ‖ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀))‖ +
      ‖β₀ • deriv (fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t))) β₀‖ ≤ C * (a₀ + 1) ^ D / P_b :=
    hcA_raw.trans (by
      rw [← hCld_def, ← hDld_def, ← hD_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCc_le (by positivity)) hPb0.le)
  have hdiv_Ps : C * (a₀ + 1) ^ D / P_b ≤ 2 * C * (a₀ + 1) ^ D / Ps := by
    rw [div_le_div_iff₀ hPb0 hPs0]
    have hnn : 0 ≤ C * (a₀ + 1) ^ D := by positivity
    calc C * (a₀ + 1) ^ D * Ps ≤ C * (a₀ + 1) ^ D * (2 * P_b) := mul_le_mul_of_nonneg_left hPs_le_2Pb hnn
      _ = 2 * C * (a₀ + 1) ^ D * P_b := by ring
  -- Continuity of `deriv c_s`, `deriv c_a` and real-valuedness at `β₀`
  have hℓ_d_ball : ∀ t ∈ ball β₀ δ, DifferentiableAt ℝ ℓ t := fun t ht => by
    obtain ⟨_, _, _, _, _, hd⟩ := hℓ_ball t (hsub_4 ht)
    exact hd.differentiableAt
  have hcs_dc : ContinuousAt (deriv (fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t)))) β₀ :=
    continuousAt_deriv_clm_apply hδ hℓ_d_ball hℓ'_cont
      (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn (hφs_cd_w.mono hsub_w))
  have hca_dc : ContinuousAt (deriv (fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t)))) β₀ :=
    continuousAt_deriv_clm_apply hδ hℓ_d_ball hℓ'_cont
      (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn (hφa_cd_w.mono hsub_w))
  have hcs_im : (ℓ β₀ (dom0Incl ha₀ (φ_s_dom β₀))).im = 0 := by
    obtain ⟨hP, _, hℓeq, _, _, _⟩ := hℓ_ball β₀ (Metric.mem_ball_self (by norm_num))
    rw [hℓeq, hφs_at, dom0Incl_dom0OfDom]
    exact pinCLM_im_eq_zero_of_star hP hω hωs hφS₀_star
  have hca_im : (ℓ β₀ (dom0Incl ha₀ (φ_amp_dom β₀))).im = 0 := by
    obtain ⟨hP, _, hℓeq, _, _, _⟩ := hℓ_ball β₀ (Metric.mem_ball_self (by norm_num))
    rw [hℓeq, hφa_at, dom0Incl_dom0OfDom]
    exact pinCLM_im_eq_zero_of_star hP hω hωs hφA₀_star
  -- Combined row bounds
  have hrow_s_bd : ‖ψ_s_phys β₀‖ + ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    have h1 : ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
      linarith only [hwg_final, norm_nonneg (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)),
        norm_nonneg (ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)))]
    have hp1 : (a₀ + 1) ^ 18 ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_left _ _).trans (le_max_left _ _))
    have hp2 : (a₀ + 1) ^ k_wg ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_right _ _).trans (le_max_left _ _))
    have hC1 : Real.sqrt 2 * Kw + C_wg ≤ C_row := by rw [hCrow_def]; exact le_max_left _ _
    calc ‖ψ_s_phys β₀‖ + ‖β₀ • deriv ψ_s_phys β₀‖
        ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 + C_wg * (a₀ + 1) ^ k_wg := add_le_add hψS₀_n h1
      _ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ D_row + C_wg * (a₀ + 1) ^ D_row :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity)) (mul_le_mul_of_nonneg_left hp2 hCwg0)
      _ = (Real.sqrt 2 * Kw + C_wg) * (a₀ + 1) ^ D_row := by ring
      _ ≤ C_row * (a₀ + 1) ^ D_row := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hrow_a_bd : ‖ψA₀‖ + ‖β₀ • deriv (fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)) β₀‖ ≤
      C_row * (a₀ + 1) ^ D_row := by
    have hp1 : (a₀ + 1) ^ 19 ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_left _ _).trans (le_max_right _ _))
    have hp2 : (a₀ + 1) ^ k_row_w ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_right _ _).trans (le_max_right _ _))
    have hC2 : KN + C_row_w ≤ C_row := by rw [hCrow_def]; exact le_max_right _ _
    calc ‖ψA₀‖ + ‖β₀ • deriv (fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)) β₀‖
        ≤ KN * (a₀ + 1) ^ 19 + C_row_w * (a₀ + 1) ^ k_row_w := add_le_add hψA₀_n hderiv_ℓa
      _ ≤ KN * (a₀ + 1) ^ D_row + C_row_w * (a₀ + 1) ^ D_row :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hKN0) (mul_le_mul_of_nonneg_left hp2 hCrowW0)
      _ = (KN + C_row_w) * (a₀ + 1) ^ D_row := by ring
      _ ≤ C_row * (a₀ + 1) ^ D_row := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hℓ_ball_out : ∀ t ∈ ball β₀ δ, ∃ hP : 0 < Pstar (mZero K K' t ν).2.2.2.1,
      ℓ t = R10.pinCLM a₀ ω (Pstar (mZero K K' t ν).2.2.2.1)
        (asmW' K K' t ν (mZero K K' t ν)) hP hω hωs ∧
      DifferentiableAt ℝ ℓ t := fun t ht => by
    obtain ⟨hP, _, hℓeq, _, _, hd⟩ := hℓ_ball t (hsub_4 ht)
    exact ⟨hP, hℓeq, hd.differentiableAt⟩
  have hpt_out : ∀ t ∈ ball β₀ δ,
      L_dom t (φ_s_dom t) = (actualLamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_dom t) ∧
      L_dom t (φ_amp_dom t) = (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_amp_dom t) ∧
      (∀ g, dom0Incl ha₀ (Pi_s_dom t g) = ψ_s_phys t g • dom0Incl ha₀ (φ_s_dom t)) ∧
      (∀ g, dom0Incl ha₀ (Pi_amp_dom t g) = ((dom0EvalU0 ha₀).comp (Pi_amp_dom t)) g • dom0Incl ha₀ (φ_amp_dom t)) :=
    fun t ht => by
      obtain ⟨_, h2, _, _, _, _, _, h8, _, h10, h11⟩ := hpt_w t (hsub_w ht)
      exact ⟨h2, h8, h10, h11⟩
  have hA_cd_out := hA_cd_w.mono hsub_w
  have hlamS_cd_out := hlamS_cd_w.mono hsub_w
  have hlamA_cd_out := hlamA_cd_w.mono hsub_w
  have hPs_cd_out := hPs_cd_w.mono hsub_w
  have hPa_cd_out := hPa_cd_w.mono hsub_w
  have hφs_cd_out := hφs_cd_w.mono hsub_w
  have hψs_cd_out := hψs_cd_w.mono hsub_w
  have hφa_cd_out := hφa_cd_w.mono hsub_w
  have hℓa_cd_out := hℓa_cd_w.mono hsub_w
  have hℓ_d_out := hℓ_hd.differentiableAt
  have hcs_d_out := hd_cs.differentiableAt
  have hca_d_out := hd_ca.differentiableAt
  have hcS_Ps_out := hcS_Pb.trans hdiv_Ps
  have hcA_Ps_out := hcA_Pb.trans hdiv_Ps
  exact ⟨ha₀, Pr₀, δ, Ps, lamS₀, lamA₀, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, ℓ,
    φS₀, φA₀, ψA₀,
    hδ, ha800, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps, hPs_ex_out,
    hPE₀, hPμ₀, hPF₀, hPμ₀_pos, hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne,
    hactS₀, hactA₀, hφS₀_eig, hφS₀_hilb, hφS₀_star, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig,
    hA_cd_out, hlamS_cd_out, hlamA_cd_out,
    hPs_cd_out, hPa_cd_out, hφs_cd_out, hψs_cd_out,
    hφa_cd_out, hℓa_cd_out,
    hℓ_ball_out, hℓ_d_out, hℓ'_cont, hpt_out,
    hφs_at, hφa_at, hℓa_at, hrow_s_bd, hrow_a_bd,
    hlocS_K, hlocA_K, hsupS_K, hsupA_K,
    hcs_d_out, hcs_dc, hcs_im,
    hca_d_out, hca_dc, hca_im,
    hcS_Pb, hcA_Pb, hcS_Ps_out, hcA_Ps_out⟩

end PinModesTheorem

/-! ### Section 3: Real-Valuedness, Adjoint Dilation Extensions, and Corollary `pinmodesv4:b` (`paper.txt` lines 16649–16690) -/

section PinModesB

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: conjugation-invariance and bounded adjoint dilation extensions `ψ_i D = ψ_{i,D}`
for ANY base central eigenpair data `(Pr₀, lamS₀, lamA₀, φS₀, φA₀, ψS₀, ψA₀)` matching
`weakgaugev4_theorem_family` / `pinmodesv4_theorem_family`. Uses `CentralSp.centralgraphv4_left_family`
and `BurnRows.burnlowv4_theorem_family` (with `tentBump`, requiring no external pin weight). -/
lemma central_rows_real_and_Dstar_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (K_adj : ℝ) (k_adj : ℕ), 0 ≤ K_adj ∧ ∃ β_adj : ℝ, ∀ β₀ ≥ β_adj,
      ∀ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (lamS₀ lamA₀ : ℝ)
        (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
        (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
        800 ≤ a₀ →
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
        Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
        Pr₀.μ ≤ 1 →
        lamS₀ < 0 → |lamS₀| ≤ 1 → 0 < lamA₀ → |lamA₀| ≤ 1 → lamS₀ ≠ lamA₀ →
        L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) →
        ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 → star (φS₀ : H₀) = φS₀ →
        L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) →
        ouRep ha₀ (φA₀ : H₀).1 0 = 1 → star (φA₀ : H₀) = φA₀ →
        ψS₀ (φS₀ : H₀) = 1 → ψS₀ (φA₀ : H₀) = 0 →
        ψA₀ (φS₀ : H₀) = 0 → ψA₀ (φA₀ : H₀) = 1 →
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) →
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) →
        (∀ g : H₀, ψS₀ (star g) = conj (ψS₀ g)) ∧
        (∀ g : H₀, ψA₀ (star g) = conj (ψA₀ g)) ∧
        ∃ ψS_D ψA_D : H₀ →L[ℂ] ℂ,
          ‖ψS_D‖ ≤ K_adj * (a₀ + 1) ^ k_adj ∧
          ‖ψA_D‖ ≤ K_adj * (a₀ + 1) ^ k_adj ∧
          (∀ U₁ U₂ : ouDomain ha₀, ψS₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = ψS_D (U₁, U₂)) ∧
          (∀ U₁ U₂ : ouDomain ha₀, ψA₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = ψA_D (U₁, U₂)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨_, C_left, k_left, _, hCleft0, β_lf, hlf⟩ :=
    CentralSp.centralgraphv4_left_family hF hν1 hν2 hN₀ (A := 1) one_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_bl, hbl⟩ :=
    BurnRows.burnlowv4_theorem_family hF hν1 hν2 hρ0 le_rfl (M := 0) le_rfl
      tentBump_continuous tentBump_support tentBump_integral_ne_zero
  refine ⟨Real.sqrt 2 * C_left, k_left, by positivity, max β_lf β_bl, fun β₀ hβ₀ => ?_⟩
  have hβ_lf : β_lf ≤ β₀ := (le_max_left _ _).trans hβ₀
  have hβ_bl : β_bl ≤ β₀ := (le_max_right _ _).trans hβ₀
  obtain ⟨_, Pr_lf, _, lamS_lf, lamA_lf, φS_lf, φA_lf, ψS_lf, ψA_lf, wuS, wvS, wuA, wvA,
    _, _, _, _, D_S, hlamS_lf_neg, hlamS_lf_le1, D_A, hlamA_lf_pos, hlamA_lf_3μ,
    _, _, _, _, _, _, _, _, hadjS, hadjA, _, _⟩ := hlf β₀ hβ_lf
  obtain ⟨_, Pr_bl, R_bl, _, _, projS_bl, projA_bl,
    hPE_bl, hPμ_bl, hPF_bl, HR_bl, hS0_bl, _, _, _, hprojC_bl, hfrS_bl, hfrA_bl,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hbl β₀ hβ_bl
  intro ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ ψS₀ ψA₀ a₀ H₀ L₀
    ha800 hPE₀ hPμ₀ hPF₀ hμ1 hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
    hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star
    hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  have hr₀ : 0 < r₀ := by positivity
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
        (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) U
  have hL_bl : coupledLin ha₀ hν1 hν2.le Pr_bl.Vm Pr_bl.Bm (Pr_bl.Cm hν0) (Pr_bl.Rm hν0) = L₀ :=
    hL_eq_of Pr_bl hPE_bl hPμ_bl hPF_bl
  have hL_lf : coupledLin ha₀ hν1 hν2.le Pr_lf.Vm Pr_lf.Bm (Pr_lf.Cm hν0) (Pr_lf.Rm hν0) = L₀ :=
    hL_eq_of Pr_lf D_S.hPE D_S.hPμ D_S.hPF
  obtain ⟨R₀, HR₀, hR₀d, _, _⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  have hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀ := by rw [← hL_bl]; exact hS0_bl
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := hR₀d.continuousOn.mono hS0
  have hriesz_bl_eq : rieszP R₀ 0 r₀ = rieszP R_bl 0 r₀ := by
    unfold rieszP cInt; congr 1
    refine circleIntegral.integral_congr hr₀.le fun ζ hζ => ?_
    simp only [one_smul]
    exact ((hL_bl ▸ HR_bl).eq_of_isResolventOn HR₀ (hS0 hζ)).symm
  have hdS0 : dist (lamS₀ : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS₀_le1, ha800]
  have hdA0 : dist (lamA₀ : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA₀_le1, ha800]
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀) :=
    rieszP_eq_rank_two (hriesz_bl_eq.trans hprojC_bl) hfrS_bl hfrA_bl
      (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φS₀ hφS₀_eig hdS0)
      (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φA₀ hφA₀_eig hdA0)
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
      (left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdS0 hψS₀_eig)
      (left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdA0 hψA₀_eig)
  -- Align `φS_lf = (s : ℂ) • φS₀` (`1 ≤ |s| ≤ √2`) and `ψS₀ = (s : ℂ) • ψS_lf`
  have hφS₀_bd := prod_norm_bounds_of_hilb_unit hφS₀_hilb
  have hφS₀_ne : (φS₀ : H₀) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS₀_bd; have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith only [hφS₀_bd.1, this]
  have hφS_lf_eig0 : L₀ φS_lf = (lamS_lf : ℂ) • (φS_lf : H₀) := by rw [← hL_lf]; exact D_S.hφe
  have hφA_lf_eig0 : L₀ φA_lf = (lamA_lf : ℂ) • (φA_lf : H₀) := by rw [← hL_lf]; exact D_A.hφe
  have hψS_lf_eig0 : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ψS_lf (L₀ U) = (lamS_lf : ℂ) * ψS_lf (U : H₀) := fun U => by rw [← hL_lf]; exact D_S.hψe U
  have hψA_lf_eig0 : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
      ψA_lf (L₀ U) = (lamA_lf : ℂ) * ψA_lf (U : H₀) := fun U => by rw [← hL_lf]; exact D_A.hψe U
  have hdSlf : dist (lamS_lf : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS_lf_le1, ha800]
  have hdAlf : dist (lamA_lf : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamA_lf_pos]
    have hμ_lf1 : Pr_lf.μ ≤ 1 := by rw [D_S.hPμ, ← hPμ₀]; exact hμ1
    dsimp only [r₀]; linarith only [hlamA_lf_3μ, hμ_lf1, ha800]
  have hφS_lf_vec : (φS_lf : H₀) = ψS₀ (φS_lf : H₀) • (φS₀ : H₀) := by
    have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φS_lf hφS_lf_eig0 hdSlf).symm.trans (hP0_split (φS_lf : H₀))
    have hA0 : ψA₀ (φS_lf : H₀) = 0 := by
      have h := hψA₀_eig φS_lf; rw [hφS_lf_eig0, map_smul, smul_eq_mul] at h
      have hsub : ((lamA₀ : ℂ) - (lamS_lf : ℂ)) * ψA₀ (φS_lf : H₀) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamA₀_pos, hlamS_lf_neg])))
    rwa [hA0, zero_smul, add_zero] at hU
  have hlamS_lf_eq : lamS_lf = lamS₀ := by
    have h1 := congrArg (fun p : H₀ => ψS₀ p) hφS_lf_eig0
    rw [hψS₀_eig φS_lf, map_smul, smul_eq_mul] at h1
    have hne : ψS₀ (φS_lf : H₀) ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hφS_lf_vec
      have := D_S.hφn; rw [hφS_lf_vec, norm_zero] at this; exact zero_ne_one this
    exact Complex.ofReal_injective (mul_right_cancel₀ hne h1.symm)
  have hstar_s : conj (ψS₀ (φS_lf : H₀)) = ψS₀ (φS_lf : H₀) := by
    have h := congrArg star hφS_lf_vec
    rw [D_S.hφr, Prod_Lp_star_smul, hφS₀_star] at h
    have hsub : (conj (ψS₀ (φS_lf : H₀)) - ψS₀ (φS_lf : H₀)) • (φS₀ : H₀) = 0 := by
      rw [sub_smul, ← h, ← hφS_lf_vec, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS₀_ne)
  have him_s : (ψS₀ (φS_lf : H₀)).im = 0 := by
    have := congrArg Complex.im hstar_s; simp only [Complex.conj_im] at this; linarith
  let s : ℝ := (ψS₀ (φS_lf : H₀)).re
  have hsC : ψS₀ (φS_lf : H₀) = (s : ℂ) := Complex.ext rfl (by simp [him_s])
  rw [hsC] at hφS_lf_vec
  have hs_hi : |s| ≤ Real.sqrt 2 := by
    have hnorm : |s| * ‖(φS₀ : H₀)‖ = 1 := by
      have := congrArg norm hφS_lf_vec
      rw [D_S.hφn, norm_smul, Complex.norm_real, Real.norm_eq_abs] at this; exact this.symm
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h1 : |s| * (1 / Real.sqrt 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hφS₀_bd.1 (abs_nonneg s)).trans hnorm.le
    rwa [mul_one_div, div_le_one hsq2] at h1
  have hψS_eq : ψS₀ = (s : ℂ) • ψS_lf := by
    have hψS_A0 : ψS_lf (φA₀ : H₀) = 0 := by
      have h := hψS_lf_eig0 φA₀; rw [hφA₀_eig, map_smul, smul_eq_mul, hlamS_lf_eq] at h
      have hsub : ((lamA₀ : ℂ) - (lamS₀ : ℂ)) * ψS_lf (φA₀ : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
    have hψS_S0 : (s : ℂ) * ψS_lf (φS₀ : H₀) = 1 := by
      have h := D_S.hψ1; rw [hφS_lf_vec, map_smul, smul_eq_mul] at h; exact h
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdSlf hψS_lf_eig0 g
    rw [hP0_split g, map_add, map_smul, map_smul, hψS_A0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hP
    change ψS₀ g = (s : ℂ) * ψS_lf g
    calc ψS₀ g = ψS₀ g * ((s : ℂ) * ψS_lf (φS₀ : H₀)) := by rw [hψS_S0, mul_one]
      _ = (s : ℂ) * (ψS₀ g * ψS_lf (φS₀ : H₀)) := by ring
      _ = (s : ℂ) * ψS_lf g := by rw [hP]
  -- Align `φA_lf = φA₀` and `ψA₀ = ψA_lf`
  have hφA_lf_eq : (φA_lf : H₀) = (φA₀ : H₀) := by
    have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φA_lf hφA_lf_eig0 hdAlf).symm.trans (hP0_split (φA_lf : H₀))
    have hS0' : ψS₀ (φA_lf : H₀) = 0 := by
      have h := hψS₀_eig φA_lf; rw [hφA_lf_eig0, map_smul, smul_eq_mul] at h
      have hsub : ((lamS₀ : ℂ) - (lamA_lf : ℂ)) * ψS₀ (φA_lf : H₀) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS₀_neg, hlamA_lf_pos])))
    rw [hS0', zero_smul, zero_add] at hU
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
    have hc : ψA₀ (φA_lf : H₀) = 1 := by
      have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hU
      rw [D_A.hφ0, Prod.smul_fst,
        ouRep_smul_of_mem ha₀ (ψA₀ (φA_lf : H₀)) hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA₀_0, mul_one] at h1
      exact h1.symm
    rwa [hc, one_smul] at hU
  have hψA_eq : ψA₀ = ψA_lf := by
    have hψA_S0 : ψA_lf (φS₀ : H₀) = 0 := by
      have h := hψA_lf_eig0 φS₀; rw [hφS₀_eig, map_smul, smul_eq_mul] at h
      have hsub : ((lamS₀ : ℂ) - (lamA_lf : ℂ)) * ψA_lf (φS₀ : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS₀_neg, hlamA_lf_pos])))
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdAlf hψA_lf_eig0 g
    rw [hP0_split g, map_add, map_smul, map_smul, hψA_S0, smul_eq_mul, mul_zero, zero_add,
      ← hφA_lf_eq, D_A.hψ1, smul_eq_mul, mul_one] at hP
    exact hP
  -- Real-valuedness and bounded `DstarOp` functionals
  have hrealS : ∀ g : H₀, ψS₀ (star g) = conj (ψS₀ g) := fun g => by
    rw [hψS_eq]
    change (s : ℂ) * ψS_lf (star g) = conj ((s : ℂ) * ψS_lf g)
    rw [D_S.hreal g, map_mul, Complex.conj_ofReal]
  have hrealA : ∀ g : H₀, ψA₀ (star g) = conj (ψA₀ g) := fun g => by
    rw [hψA_eq]; exact D_A.hreal g
  let mkDual : Lp ℂ 2 (ouMeasure a₀) → Lp ℂ 2 (ouMeasure a₀) → (H₀ →L[ℂ] ℂ) := fun d₁ d₂ =>
    (innerSL ℂ d₁).comp (ContinuousLinearMap.fst ℂ _ _) +
    (innerSL ℂ d₂).comp (ContinuousLinearMap.snd ℂ _ _)
  have hmkDual_norm : ∀ d₁ d₂, ‖mkDual d₁ d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := fun d₁ d₂ =>
    ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg d₁) (norm_nonneg d₂)) fun g => by
      change ‖inner ℂ d₁ g.1 + inner ℂ d₂ g.2‖ ≤ _
      calc ‖inner ℂ d₁ g.1 + inner ℂ d₂ g.2‖
          ≤ ‖inner ℂ d₁ g.1‖ + ‖inner ℂ d₂ g.2‖ := norm_add_le _ _
        _ ≤ ‖d₁‖ * ‖g.1‖ + ‖d₂‖ * ‖g.2‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ‖d₁‖ * ‖g‖ + ‖d₂‖ * ‖g‖ := add_le_add
            (mul_le_mul_of_nonneg_left (norm_fst_le g) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_snd_le g) (norm_nonneg _))
        _ = (‖d₁‖ + ‖d₂‖) * ‖g‖ := by ring
  let ψS_D : H₀ →L[ℂ] ℂ := (s : ℂ) • mkDual (DstarOp ha₀ wuS) (DstarOp ha₀ wvS)
  let ψA_D : H₀ →L[ℂ] ℂ := mkDual (DstarOp ha₀ wuA) (DstarOp ha₀ wvA)
  have hDS_bd : ‖ψS_D‖ ≤ Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left := by
    have hsum : ‖DstarOp ha₀ wuS‖ + ‖DstarOp ha₀ wvS‖ ≤ C_left * (a₀ + 1) ^ k_left := by
      linarith only [hadjS, norm_nonneg (ax2Op ha₀ wuS), norm_nonneg (ax2Op ha₀ wvS)]
    calc ‖ψS_D‖ = |s| * ‖mkDual (DstarOp ha₀ wuS) (DstarOp ha₀ wvS)‖ := by
          simp only [ψS_D, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.sqrt 2 * (C_left * (a₀ + 1) ^ k_left) :=
          mul_le_mul hs_hi ((hmkDual_norm _ _).trans hsum) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left := by ring
  have hDA_bd : ‖ψA_D‖ ≤ Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left := by
    have hsum : ‖DstarOp ha₀ wuA‖ + ‖DstarOp ha₀ wvA‖ ≤ C_left * (a₀ + 1) ^ k_left := by
      linarith only [hadjA, norm_nonneg (ax2Op ha₀ wuA), norm_nonneg (ax2Op ha₀ wvA)]
    have h1sq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    calc ‖ψA_D‖ ≤ 1 * (C_left * (a₀ + 1) ^ k_left) := by
          rw [one_mul]; exact (hmkDual_norm _ _).trans hsum
      _ ≤ Real.sqrt 2 * (C_left * (a₀ + 1) ^ k_left) := mul_le_mul_of_nonneg_right h1sq2 (by positivity)
      _ = Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left := by ring
  refine ⟨hrealS, hrealA, ψS_D, ψA_D, hDS_bd, hDA_bd, fun U₁ U₂ => ?_, fun U₁ U₂ => ?_⟩
  · rw [hψS_eq]
    change (s : ℂ) * ψS_lf (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      (s : ℂ) * (inner ℂ (DstarOp ha₀ wuS) (U₁ : Lp ℂ 2 (ouMeasure a₀)) +
        inner ℂ (DstarOp ha₀ wvS) (U₂ : Lp ℂ 2 (ouMeasure a₀)))
    rw [row_dil_pairing ha₀ ψS_lf wuS wvS D_S.hrep U₁ U₂]
  · rw [hψA_eq]
    change ψA_lf (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      inner ℂ (DstarOp ha₀ wuA) (U₁ : Lp ℂ 2 (ouMeasure a₀)) +
        inner ℂ (DstarOp ha₀ wvA) (U₂ : Lp ℂ 2 (ouMeasure a₀))
    exact row_dil_pairing ha₀ ψA_lf wuA wvA D_A.hrep U₁ U₂

set_option maxHeartbeats 1200000 in
/-- Atomic-`a` engine for **Corollary `pinmodesv4:b`** (`paper.txt` lines 16649–16690):
differentiates `b(t) = (2 μ(t) / (λ(t) - 2 a(t))) * ψ(t)(F₀(t))` on `ball β δ`, proving
`ContDiffOn ℝ 1`, the exact two-fraction derivative formula of `paper.txt` lines 16675–16683,
and the sharp bound `‖b β‖ + ‖β • deriv b β‖ ≤ C * (a + 1)^(D_row + D_lam + 1) * μ * P_b`. -/
private lemma pinmodesv4_b_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a β δ μ P_b lam C_lam C_row C_F0 : ℝ} {D_lam D_row : ℕ}
    (ha800 : 800 ≤ a) (hδ : 0 < δ) (hμ0 : 0 < μ) (hPb0 : 0 < P_b) (hlam_le1 : |lam| ≤ 1)
    (hClam0 : 0 ≤ C_lam) (hCrow0 : 0 ≤ C_row) (hCF0 : 0 ≤ C_F0)
    {a_fn μ_fn lam_fn : ℝ → ℝ} {ψ_fn : ℝ → E →L[ℂ] ℂ} {F₀_fn : ℝ → E}
    (ha_cd : ContDiffOn ℝ 1 a_fn (ball β δ))
    (hμ_cd : ContDiffOn ℝ 1 μ_fn (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β δ))
    (hψ_cd : ContDiffOn ℝ 1 ψ_fn (ball β δ))
    (hF0_cd : ContDiffOn ℝ 1 F₀_fn (ball β δ))
    (ha_at : a_fn β = a) (hμ_at : μ_fn β = μ) (hlam_at : lam_fn β = lam)
    (hden_ne : ∀ t ∈ ball β δ, lam_fn t - 2 * a_fn t ≠ 0)
    (hadot : |β * deriv a_fn β| ≤ 21 / 10)
    (hμdot : |β * deriv μ_fn β| ≤ 9 * μ)
    (hlamdot : |β * deriv lam_fn β| ≤ C_lam * (a + 1) ^ D_lam)
    (hψ_bd : ‖ψ_fn β‖ + ‖β • deriv ψ_fn β‖ ≤ C_row * (a + 1) ^ D_row)
    (hF0_bd : ‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖ ≤ C_F0 * (1 + a) * P_b) :
    let b : ℝ → ℂ := fun t => ((2 * μ_fn t / (lam_fn t - 2 * a_fn t) : ℝ) : ℂ) * ψ_fn t (F₀_fn t)
    ContDiffOn ℝ 1 b (ball β δ) ∧
    β • deriv b β =
      ((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ) +
      ((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
        ((lam - 2 * a : ℝ) : ℂ) -
      ((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
        ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2 ∧
    ‖b β‖ + ‖β • deriv b β‖ ≤
      ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by
  intro b
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  let q : ℝ → ℝ := fun t => 2 * μ_fn t / (lam_fn t - 2 * a_fn t)
  let p : ℝ → ℂ := fun t => ψ_fn t (F₀_fn t)
  have hq_cd : ContDiffOn ℝ 1 q (ball β δ) :=
    (contDiffOn_const.mul hμ_cd).div (hlam_cd.sub (contDiffOn_const.mul ha_cd)) hden_ne
  have hp_cd : ContDiffOn ℝ 1 p (ball β δ) := by
    have hbil : ContDiff ℝ 1 (fun z : (E →L[ℂ] ℂ) × E => z.1 z.2) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := ℂ)).contDiff.restrict_scalars ℝ).of_le le_top
    exact hbil.comp_contDiffOn (hψ_cd.prodMk hF0_cd)
  have hb_cd : ContDiffOn ℝ 1 b (ball β δ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hq_cd).mul hp_cd
  have hd_a : HasDerivAt a_fn (deriv a_fn β) β :=
    ((ha_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_μ : HasDerivAt μ_fn (deriv μ_fn β) β :=
    ((hμ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lam : HasDerivAt lam_fn (deriv lam_fn β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_ψ : HasDerivAt ψ_fn (deriv ψ_fn β) β :=
    ((hψ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_F0 : HasDerivAt F₀_fn (deriv F₀_fn β) β :=
    ((hF0_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hden_ge : a ≤ |lam - 2 * a| := by
    have h1 : lam - 2 * a ≤ -a := by linarith only [(abs_le.mp hlam_le1).2, ha800]
    rw [abs_of_neg (by linarith only [h1, ha800])]; linarith only [h1]
  have hden_ne0 : lam - 2 * a ≠ 0 := by intro h0; rw [h0, abs_zero] at hden_ge; linarith only [hden_ge, ha800]
  have hden_neC : ((lam - 2 * a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne0
  have hd_q : HasDerivAt q
      (2 * deriv μ_fn β / (lam - 2 * a) -
        2 * μ * (deriv lam_fn β - 2 * deriv a_fn β) / (lam - 2 * a) ^ 2) β := by
    have hnum : HasDerivAt (fun t => 2 * μ_fn t) (2 * deriv μ_fn β) β := hd_μ.const_mul 2
    have hden : HasDerivAt (fun t => lam_fn t - 2 * a_fn t) (deriv lam_fn β - 2 * deriv a_fn β) β :=
      hd_lam.sub (hd_a.const_mul 2)
    have h := hnum.div hden (by rwa [hlam_at, ha_at])
    rw [hμ_at, hlam_at, ha_at] at h
    exact h.congr_deriv (by field_simp [hden_ne0])
  have hd_p : HasDerivAt p ((deriv ψ_fn β) (F₀_fn β) + ψ_fn β (deriv F₀_fn β)) β :=
    hasDerivAt_clm_apply_clm hd_ψ hd_F0
  have hd_b : HasDerivAt b
      (((2 * deriv μ_fn β / (lam - 2 * a) -
          2 * μ * (deriv lam_fn β - 2 * deriv a_fn β) / (lam - 2 * a) ^ 2 : ℝ) : ℂ) * p β +
        ((2 * μ / (lam - 2 * a) : ℝ) : ℂ) * ((deriv ψ_fn β) (F₀_fn β) + ψ_fn β (deriv F₀_fn β))) β := by
    have h := hd_q.ofReal_comp.fun_mul hd_p
    simpa only [b, q, p, hμ_at, hlam_at, ha_at] using h
  have hformula : β • deriv b β =
      ((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ) +
      ((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
        ((lam - 2 * a : ℝ) : ℂ) -
      ((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
        ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2 := by
    rw [hd_b.deriv]
    have hsm1 : (β • deriv ψ_fn β) (F₀_fn β) = (β : ℂ) * (deriv ψ_fn β) (F₀_fn β) := by
      simp [Complex.real_smul]
    have hsm2 : ψ_fn β (β • deriv F₀_fn β) = (β : ℂ) * ψ_fn β (deriv F₀_fn β) := by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rw [hsm1, hsm2, Complex.real_smul]
    push_cast; field_simp [hden_neC]; ring
  -- Bound `‖b β‖ + ‖β • deriv b β‖`
  let R : ℝ := C_row * (a + 1) ^ D_row
  let F : ℝ := C_F0 * (a + 1) * P_b
  have hR0 : 0 ≤ R := by positivity
  have hF0' : 0 ≤ F := by positivity
  have hF0_bd' : ‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖ ≤ F := by
    simpa only [F, add_comm 1 a] using hF0_bd
  have hp_bd : ‖ψ_fn β (F₀_fn β)‖ ≤ R * F := by
    calc ‖ψ_fn β (F₀_fn β)‖ ≤ ‖ψ_fn β‖ * ‖F₀_fn β‖ := (ψ_fn β).le_opNorm _
      _ ≤ R * F := mul_le_mul (by linarith only [hψ_bd, norm_nonneg (β • deriv ψ_fn β)])
          (by linarith only [hF0_bd', norm_nonneg (β • deriv F₀_fn β)]) (norm_nonneg _) hR0
  have hdp_bd : ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖ ≤ R * F := by
    calc ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖
        ≤ ‖(β • deriv ψ_fn β) (F₀_fn β)‖ + ‖ψ_fn β (β • deriv F₀_fn β)‖ := norm_add_le _ _
      _ ≤ ‖β • deriv ψ_fn β‖ * ‖F₀_fn β‖ + ‖ψ_fn β‖ * ‖β • deriv F₀_fn β‖ :=
          add_le_add ((β • deriv ψ_fn β).le_opNorm _) ((ψ_fn β).le_opNorm _)
      _ ≤ (‖ψ_fn β‖ + ‖β • deriv ψ_fn β‖) * (‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖) := by
          nlinarith only [norm_nonneg (ψ_fn β), norm_nonneg (β • deriv ψ_fn β),
            norm_nonneg (F₀_fn β), norm_nonneg (β • deriv F₀_fn β)]
      _ ≤ R * F := mul_le_mul hψ_bd hF0_bd' (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR0
  have hinv_le1 : |lam - 2 * a|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hden_ge, ha800])
  have hinv2_le1 : (|lam - 2 * a| ^ 2)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ |lam - 2 * a| ^ 2 := one_le_pow₀ (by linarith only [hden_ge, ha800])
    exact inv_le_one_of_one_le₀ h1
  have hb0_bd : ‖b β‖ ≤ 2 * μ * (R * F) := by
    simp only [b, hμ_at, hlam_at, ha_at, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hμ0]
    rw [div_eq_mul_inv]
    calc 2 * μ * |lam - 2 * a|⁻¹ * ‖ψ_fn β (F₀_fn β)‖
        ≤ (2 * μ * 1) * (R * F) := mul_le_mul (mul_le_mul_of_nonneg_left hinv_le1 (by positivity))
          hp_bd (norm_nonneg _) (by positivity)
      _ = 2 * μ * (R * F) := by ring
  have hT1 : ‖((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ)‖ ≤
      18 * μ * (R * F) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), div_eq_mul_inv]
    calc 2 * |β * deriv μ_fn β| * ‖ψ_fn β (F₀_fn β)‖ * |lam - 2 * a|⁻¹
        ≤ (2 * (9 * μ) * (R * F)) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hμdot (by norm_num)) hp_bd
            (norm_nonneg _) (by positivity)) hinv_le1 (by positivity) (by positivity)
      _ = 18 * μ * (R * F) := by ring
  have hT2 : ‖((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
      ((lam - 2 * a : ℝ) : ℂ)‖ ≤ 2 * μ * (R * F) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * μ), div_eq_mul_inv]
    calc 2 * μ * ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖ * |lam - 2 * a|⁻¹
        ≤ (2 * μ * (R * F)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdp_bd (by positivity)) hinv_le1 (by positivity) (by positivity)
      _ = 2 * μ * (R * F) := by ring
  have hT3 : ‖((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
      ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2‖ ≤
      2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * μ),
      div_eq_mul_inv]
    have hdiff : |β * deriv lam_fn β - 2 * (β * deriv a_fn β)| ≤ (C_lam + 21 / 5) * (a + 1) ^ D_lam := by
      have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
      calc |β * deriv lam_fn β - 2 * (β * deriv a_fn β)|
          ≤ |β * deriv lam_fn β| + |2 * (β * deriv a_fn β)| := abs_sub _ _
        _ = |β * deriv lam_fn β| + 2 * |β * deriv a_fn β| := by
              rw [abs_mul (2 : ℝ), abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ C_lam * (a + 1) ^ D_lam + 2 * (21 / 10) := add_le_add hlamdot (by linarith only [hadot])
        _ ≤ C_lam * (a + 1) ^ D_lam + (21 / 5) * (a + 1) ^ D_lam := by linarith only [hp1]
        _ = (C_lam + 21 / 5) * (a + 1) ^ D_lam := by ring
    calc 2 * μ * ‖ψ_fn β (F₀_fn β)‖ * |β * deriv lam_fn β - 2 * (β * deriv a_fn β)| * (|lam - 2 * a| ^ 2)⁻¹
        ≤ (2 * μ * (R * F) * ((C_lam + 21 / 5) * (a + 1) ^ D_lam)) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp_bd (by positivity)) hdiff
            (abs_nonneg _) (by positivity)) hinv2_le1 (by positivity) (by positivity)
      _ = 2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by ring
  have hdb_bd : ‖β • deriv b β‖ ≤ (20 + 2 * (C_lam + 21 / 5)) * (a + 1) ^ D_lam * μ * (R * F) := by
    rw [hformula]
    let z1 : ℂ := ((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ)
    let z2 : ℂ := ((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
      ((lam - 2 * a : ℝ) : ℂ)
    let z3 : ℂ := ((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
      ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2
    have htri : ‖z1 + z2 - z3‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ :=
      (norm_sub_le (z1 + z2) z3).trans (add_le_add (norm_add_le z1 z2) le_rfl)
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
    have h20 : 20 * μ * (R * F) ≤ 20 * (a + 1) ^ D_lam * μ * (R * F) := by
      have : 0 ≤ 20 * μ * (R * F) := by positivity
      calc 20 * μ * (R * F) = 1 * (20 * μ * (R * F)) := (one_mul _).symm
        _ ≤ (a + 1) ^ D_lam * (20 * μ * (R * F)) := mul_le_mul_of_nonneg_right hp1 this
        _ = 20 * (a + 1) ^ D_lam * μ * (R * F) := by ring
    calc ‖z1 + z2 - z3‖
        ≤ 18 * μ * (R * F) + 2 * μ * (R * F) + 2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by
          linarith only [htri, hT1, hT2, hT3]
      _ = 20 * μ * (R * F) + 2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by ring
      _ ≤ 20 * (a + 1) ^ D_lam * μ * (R * F) + 2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by
          linarith only [h20]
      _ = (20 + 2 * (C_lam + 21 / 5)) * (a + 1) ^ D_lam * μ * (R * F) := by ring
  have htot : ‖b β‖ + ‖β • deriv b β‖ ≤
      ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
    have h2 : 2 * μ * (R * F) ≤ 2 * (a + 1) ^ D_lam * μ * (R * F) := by
      have : 0 ≤ 2 * μ * (R * F) := by positivity
      calc 2 * μ * (R * F) = 1 * (2 * μ * (R * F)) := (one_mul _).symm
        _ ≤ (a + 1) ^ D_lam * (2 * μ * (R * F)) := mul_le_mul_of_nonneg_right hp1 this
        _ = 2 * (a + 1) ^ D_lam * μ * (R * F) := by ring
    have hpow : (a + 1) ^ D_lam * ((a + 1) ^ D_row * (a + 1)) = (a + 1) ^ (D_row + D_lam + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc ‖b β‖ + ‖β • deriv b β‖
        ≤ (22 + 2 * (C_lam + 21 / 5)) * (a + 1) ^ D_lam * μ * (R * F) := by linarith only [hb0_bd, h2, hdb_bd]
      _ = ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) *
            ((a + 1) ^ D_lam * ((a + 1) ^ D_row * (a + 1))) * μ * P_b := by simp only [R, F]; ring
      _ = ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by
          rw [hpow]
  exact ⟨hb_cd, hformula, htot⟩

set_option maxHeartbeats 2800000 in
/-- **Corollary `pinmodesv4:b`** (`paper.txt` lines 16649–16690) for the constructed family
(`ColdFamily K K'`, NO pin weight required):
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist uniform polynomial constants
`(C_b, D_b)` and `β_min` such that for every `β₀ ≥ β_min`, setting
`b_s(t) := (2 μ(t) / (λ_s(t) - 2 a(t))) * ψ_s_phys(t)(F₀(t))` and
`b_amp(t) := (2 μ(t) / (λ_amp(t) - 2 a(t))) * ℓ_amp(t)(F₀(t))` on `ball β₀ δ`:
1. Exact frame identity at `β₀`: `b_s β₀ = ψ_s_phys β₀ (F_a : H₀)` and `b_amp β₀ = ψA₀ (F_a : H₀)`,
   both real (`(b_s β₀).im = 0`, `(b_amp β₀).im = 0`).
2. Both `b_s, b_amp` are `ContDiffOn ℝ 1` on `ball β₀ δ` and obey the exact physical derivative
   formula of `paper.txt` lines 16675–16683.
3. Equation `(pinmodesv4:bbound)`:
   `‖b_i β₀‖ + ‖β₀ • deriv b_i β₀‖ ≤ C_b * (a₀ + 1)^D_b * μ₀ * P_b` for both `i ∈ {s, amp}`. -/
theorem pinmodesv4_b_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_b : ℝ) (D_b : ℕ), 0 < C_b ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (δ lamS₀ lamA₀ : ℝ)
        (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
        (ψ_s_phys ℓ_amp : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
        (F₀_fn : ℝ → Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let P_b := Pstar a₀
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
          ⟨(hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀),
            Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha₀, hS.cnFaV.mem_ouDomain ha₀⟩⟩
        let b_s : ℝ → ℂ := fun t =>
          ((2 * ProfileC1.refMu K K' ν t /
            (actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ψ_s_phys t (F₀_fn t)
        let b_amp : ℝ → ℂ := fun t =>
          ((2 * ProfileC1.refMu K K' ν t /
            (actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ℓ_amp t (F₀_fn t)
        0 < δ ∧ 800 ≤ a₀ ∧ 0 < P_b ∧ 0 < Pr₀.μ ∧
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
        Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
        actualLamS K K' ν β₀ = lamS₀ ∧ actualLamA K K' ν N₀ β₀ = lamA₀ ∧
        F₀_fn β₀ = (hS.cnF.toH ha₀, 0) ∧
        b_s β₀ = ψ_s_phys β₀ (Fa₀ : H₀) ∧ (b_s β₀).im = 0 ∧
        b_amp β₀ = ℓ_amp β₀ (Fa₀ : H₀) ∧ (b_amp β₀).im = 0 ∧
        ContDiffOn ℝ 1 b_s (ball β₀ δ) ∧
        ContDiffOn ℝ 1 b_amp (ball β₀ δ) ∧
        β₀ • deriv b_s β₀ =
          ((2 * (β₀ * deriv (ProfileC1.refMu K K' ν) β₀) : ℝ) : ℂ) * ψ_s_phys β₀ (F₀_fn β₀) /
            ((lamS₀ - 2 * a₀ : ℝ) : ℂ) +
          ((2 * Pr₀.μ : ℝ) : ℂ) * ((β₀ • deriv ψ_s_phys β₀) (F₀_fn β₀) +
            ψ_s_phys β₀ (β₀ • deriv F₀_fn β₀)) / ((lamS₀ - 2 * a₀ : ℝ) : ℂ) -
          ((2 * Pr₀.μ : ℝ) : ℂ) * ψ_s_phys β₀ (F₀_fn β₀) *
            ((β₀ * deriv (actualLamS K K' ν) β₀ - 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) : ℝ) : ℂ) /
            ((lamS₀ - 2 * a₀ : ℝ) : ℂ) ^ 2 ∧
        β₀ • deriv b_amp β₀ =
          ((2 * (β₀ * deriv (ProfileC1.refMu K K' ν) β₀) : ℝ) : ℂ) * ℓ_amp β₀ (F₀_fn β₀) /
            ((lamA₀ - 2 * a₀ : ℝ) : ℂ) +
          ((2 * Pr₀.μ : ℝ) : ℂ) * ((β₀ • deriv ℓ_amp β₀) (F₀_fn β₀) +
            ℓ_amp β₀ (β₀ • deriv F₀_fn β₀)) / ((lamA₀ - 2 * a₀ : ℝ) : ℂ) -
          ((2 * Pr₀.μ : ℝ) : ℂ) * ℓ_amp β₀ (F₀_fn β₀) *
            ((β₀ * deriv (actualLamA K K' ν N₀) β₀ - 2 * (β₀ * deriv (ProfileC1.refA K K' ν) β₀) : ℝ) : ℂ) /
            ((lamA₀ - 2 * a₀ : ℝ) : ℂ) ^ 2 ∧
        ‖b_s β₀‖ + ‖β₀ • deriv b_s β₀‖ ≤ C_b * (a₀ + 1) ^ D_b * Pr₀.μ * P_b ∧
        ‖b_amp β₀‖ + ‖β₀ • deriv b_amp β₀‖ ≤ C_b * (a₀ + 1) ^ D_b * Pr₀.μ * P_b := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_wg, _, C_row_w, _, Kw, KN, _, k_wg, _, k_row_w, _,
    hCwg0, _, hCrowW0, _, hKw0, hKN0, _, β_wg, hwg⟩ :=
    weakgaugev4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨C_F0, hCF0, β_F0, hF0_fam⟩ := pinmodesv4_F0_C1_family hF
  obtain ⟨_, _, β_amp, hamp_st, _⟩ := ampv4_family_stated hF hν1 hν2
  obtain ⟨C_lamA, k_lamA, hClamA0, β_lamA, hlamA_fam⟩ := ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_lamS, k_lamS, hClamS0, β_lamS, hlamS_fam⟩ := ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, hMu_cd, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨_, _, _, β_adj, hadj⟩ := central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨C_row, hCrow_def⟩ : ∃ x : ℝ, x = max (Real.sqrt 2 * Kw + C_wg) (KN + C_row_w) := ⟨_, rfl⟩
  obtain ⟨D_row, hDrow_def⟩ : ∃ k : ℕ, k = max (max 18 k_wg) (max 19 k_row_w) := ⟨_, rfl⟩
  obtain ⟨C_lam, hClam_def⟩ : ∃ x : ℝ, x = max C_lamS C_lamA := ⟨_, rfl⟩
  obtain ⟨D_lam, hDlam_def⟩ : ∃ k : ℕ, k = max k_lamS k_lamA := ⟨_, rfl⟩
  obtain ⟨C_b, hCb_def⟩ : ∃ x : ℝ, x = (22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0 + 1 := ⟨_, rfl⟩
  obtain ⟨D_b, hDb_def⟩ : ∃ k : ℕ, k = D_row + D_lam + 1 := ⟨_, rfl⟩
  have hCrow0 : 0 ≤ C_row := by rw [hCrow_def]; exact le_trans (by positivity) (le_max_left _ _)
  have hClam0 : 0 ≤ C_lam := by rw [hClam_def]; exact le_trans hClamS0 (le_max_left _ _)
  have hCb0 : 0 < C_b := by rw [hCb_def]; positivity
  let β_min : ℝ :=
    max (max (max β_wg β_F0) (max β_amp β_lamA)) (max (max β_lamS (β_asm + 1)) β_adj)
  refine ⟨C_b, D_b, hCb0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_wg β_F0) (max β_amp β_lamA) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_lamS (β_asm + 1)) β_adj ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_wg : β_wg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_F0 : β_F0 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_amp : β_amp ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_lamA : β_lamA ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_lamS : β_lamS ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_asm_lt : β_asm < β₀ := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m; linarith only [this]
  have hβ_adj : β_adj ≤ β₀ := (le_max_right _ _).trans h2m
  obtain ⟨ha₀, Pr₀, δ_w, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, lamS₀, lamA₀, φS₀, φA₀, ψA₀,
    hδ_w, ha800, hPE₀, hPμ₀, hPF₀, _, _, hPμ₀_pos, hPμ₀_le1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, _, _, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_n, hψA₀_n, _,
    hA_cd_w, hlamS_cd_w, hlamA_cd_w, _, _, _, _, hψs_cd_w, _, hℓa_cd_w,
    _, _, _, hℓa_at, _, _,
    hwg_final, _, _, _, hderiv_ℓa, hψS₀_eig, hψA₀_eig⟩ := hwg β₀ hβ_wg
  obtain ⟨F₀_fn, F₀', hF0_rep, hF0_c1, hF0_cd, hF0_bd⟩ := hF0_fam β₀ hβ_F0 ν hνI
  obtain ⟨_, hS, _, _, _, hcol_st⟩ := hamp_st β₀ hβ_amp
  obtain ⟨_, Pr_lamA, _, _, _, _, _, _, hPμ_lamA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamA_dot⟩ :=
    hlamA_fam β₀ hβ_lamA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamS_dot⟩ :=
    hlamS_fam β₀ hβ_lamS
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨hrealS, hrealA, _⟩ := hadj β₀ hβ_adj ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ (ψ_s_phys β₀) ψA₀
    ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_le1 hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
    hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
    hψS₀_eig hψA₀_eig
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
  let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
    ⟨(hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha₀, hS.cnFaV.mem_ouDomain ha₀⟩⟩
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hPb_ge1 : 1 ≤ P_b := by
    have h1 := (Pstar_bounds (by linarith only [ha800])).1
    have hsq : (1 : ℝ) ≤ Real.sqrt a₀ := Real.one_le_sqrt.mpr (by linarith only [ha800])
    have he : (1 : ℝ) ≤ Real.exp (a₀ / 2) := Real.one_le_exp (by positivity)
    exact (one_le_mul_of_one_le_of_one_le hsq he).trans h1
  have hPb0 : 0 < P_b := by linarith only [hPb_ge1]
  -- Exact frame identity `b_i β₀ = ψ_i (Fa₀ : H₀)` and real-valuedness
  obtain ⟨_, _, _, hLFa, _, _, _, _, _⟩ := hcol_st Pr₀ hPE₀ hPF₀ hPμ₀
  have hF0_eq : F₀_fn β₀ = (hS.cnF.toH ha₀, 0) := by
    have h1 := (hF0_rep β₀ (Metric.mem_ball_self (by norm_num)))
    exact Prod.ext (Lp.ext (h1.1.trans (memLp_complex (hS.cnF.memLp0 ha₀)).coeFn_toLp.symm)) h1.2
  have hF0_star : star (F₀_fn β₀) = F₀_fn β₀ := by
    have h1 := hF0_rep β₀ (Metric.mem_ball_self (by norm_num))
    refine Prod.ext (Lp.ext ?_) (by
      change star (F₀_fn β₀).2 = (F₀_fn β₀).2; rw [h1.2]
      refine Lp.ext ((Lp_star_ae (0 : Lp ℂ 2 (ouMeasure a₀))).trans ?_)
      filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x hx
      change conj (((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x) = ((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
      rw [hx]; simp)
    filter_upwards [Lp_star_ae (F₀_fn β₀).1, h1.1] with x hs hx
    change ((star (F₀_fn β₀).1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
    rw [hs, hx, Complex.conj_ofReal]
  have hLFa' : coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) Fa₀ =
      (2 * a₀ : ℂ) • (Fa₀ : H₀) + (2 * Pr₀.μ : ℂ) • (hS.cnF.toH ha₀, 0) := by
    have hμ_eq : famMu K K' ν β₀ = Pr₀.μ := hPμ₀.symm
    dsimp only [Fa₀, a₀]; rw [← hμ_eq]; exact hLFa
  have hℓa_at' : ℓ_amp β₀ = ψA₀ := hℓa_at
  have hframe_id : ∀ {ψ : H₀ →L[ℂ] ℂ} {lam : ℝ},
      |lam| ≤ 1 →
      (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        ψ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) U) = (lam : ℂ) * ψ (U : H₀)) →
      ((2 * Pr₀.μ / (lam - 2 * a₀) : ℝ) : ℂ) * ψ (F₀_fn β₀) = ψ (Fa₀ : H₀) := by
    intro ψ lam hlam1 hψe
    have h1 := hψe Fa₀
    change ψ (coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) Fa₀) = (lam : ℂ) * ψ (Fa₀ : H₀) at h1
    rw [hLFa', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hF0_eq] at h1
    have hden_ne : ((lam - 2 * a₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith only [(abs_le.mp hlam1).2, ha800])
    push_cast at hden_ne ⊢
    field_simp [hden_ne]; linear_combination h1
  have hbs_eq : ((2 * ProfileC1.refMu K K' ν β₀ / (actualLamS K K' ν β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) *
      ψ_s_phys β₀ (F₀_fn β₀) = ψ_s_phys β₀ (Fa₀ : H₀) := by
    rw [hactS₀, show ProfileC1.refMu K K' ν β₀ = Pr₀.μ from hPμ₀.symm]
    exact hframe_id hlamS₀_le1 hψS₀_eig
  have hba_eq : ((2 * ProfileC1.refMu K K' ν β₀ / (actualLamA K K' ν N₀ β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) *
      ℓ_amp β₀ (F₀_fn β₀) = ℓ_amp β₀ (Fa₀ : H₀) := by
    rw [hactA₀, hℓa_at', show ProfileC1.refMu K K' ν β₀ = Pr₀.μ from hPμ₀.symm]
    exact hframe_id hlamA₀_le1 hψA₀_eig
  have hbs_im : (((2 * ProfileC1.refMu K K' ν β₀ / (actualLamS K K' ν β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) *
      ψ_s_phys β₀ (F₀_fn β₀)).im = 0 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      dual_im_eq_zero_of_real hrealS hF0_star, mul_zero]
  have hba_im : (((2 * ProfileC1.refMu K K' ν β₀ / (actualLamA K K' ν N₀ β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) *
      ℓ_amp β₀ (F₀_fn β₀)).im = 0 := by
    rw [hℓa_at']
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      dual_im_eq_zero_of_real hrealA hF0_star, mul_zero]
  -- Shrink ball so `lam_i(t) - 2 a(t) ≠ 0` and `ball β₀ δ ⊆ Ioi β_asm ∩ ball β₀ (min δ_w (1/4))`
  let δ₁ : ℝ := min (min δ_w (1 / 4)) (β₀ - β_asm)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ_w (by norm_num)) (by linarith only [hβ_asm_lt])
  have hsub₁_w : ball β₀ δ₁ ⊆ ball β₀ δ_w :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hden_ev : ∀ᶠ t in 𝓝 β₀,
      actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t < 0 ∧
      actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t < 0 := by
    have hnhds₁ : ball β₀ δ₁ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)
    have hcS : ContinuousAt (fun t => actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t) β₀ :=
      ((hlamS_cd_w.mono hsub₁_w).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((hA_cd_w.mono hsub₁_w).contDiffAt hnhds₁).continuousAt))
    have hcA : ContinuousAt (fun t => actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t) β₀ :=
      ((hlamA_cd_w.mono hsub₁_w).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((hA_cd_w.mono hsub₁_w).contDiffAt hnhds₁).continuousAt))
    exact (hcS.eventually (Iio_mem_nhds (by
        change actualLamS K K' ν β₀ - 2 * a₀ < 0; rw [hactS₀]; linarith only [(abs_le.mp hlamS₀_le1).2, ha800]))).and
      (hcA.eventually (Iio_mem_nhds (by
        change actualLamA K K' ν N₀ β₀ - 2 * a₀ < 0; rw [hactA₀]; linarith only [(abs_le.mp hlamA₀_le1).2, ha800])))
  obtain ⟨δ₂, hδ₂, hden₂⟩ := Metric.eventually_nhds_iff.mp hden_ev
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub_w : ball β₀ δ ⊆ ball β₀ δ_w := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁_w
  have hsub_4 : ball β₀ δ ⊆ ball β₀ (1 / 4) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsub_asm : ball β₀ δ ⊆ Ici β_asm := fun t ht => by
    have hlt : dist t β₀ < β₀ - β_asm := (mem_ball.mp ht).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Real.dist_eq] at hlt
    show β_asm ≤ t
    linarith only [(abs_lt.mp hlt).1]
  -- Verify inputs for `pinmodesv4_b_at`
  have hadot_bd : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hmudot_bd : |β₀ * deriv (ProfileC1.refMu K K' ν) β₀| ≤ 9 * Pr₀.μ := by
    rw [hPμ₀]; exact hvel.2.2.1
  have hlamS_dot_bd : |β₀ * deriv (actualLamS K K' ν) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam := by
    have h1 : |β₀ * deriv (actualLamS K K' ν) β₀| ≤ C_lamS * (a₀ + 1) ^ k_lamS :=
      hlamS_dot.trans (div_le_self (by positivity) hPb_ge1)
    exact h1.trans (mul_le_mul (by rw [hClam_def]; exact le_max_left _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_left _ _)) (by positivity) hClam0)
  have hlamA_dot_bd : |β₀ * deriv (actualLamA K K' ν N₀) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam := by
    have h1 : |β₀ * deriv (actualLamA K K' ν N₀) β₀| ≤ C_lamA * (a₀ + 1) ^ k_lamA :=
      hlamA_dot.trans (mul_le_of_le_one_right (by positivity) (by rw [hPμ_lamA, ← hPμ₀]; exact hPμ₀_le1))
    exact h1.trans (mul_le_mul (by rw [hClam_def]; exact le_max_right _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_right _ _)) (by positivity) hClam0)
  have hrow_s_bd : ‖ψ_s_phys β₀‖ + ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    have h1 : ‖β₀ • deriv ψ_s_phys β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
      linarith only [hwg_final, norm_nonneg (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)),
        norm_nonneg (ψ_s_phys β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)))]
    have hp1 : (a₀ + 1) ^ 18 ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_left _ _).trans (le_max_left _ _))
    have hp2 : (a₀ + 1) ^ k_wg ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_right _ _).trans (le_max_left _ _))
    have hC1 : Real.sqrt 2 * Kw + C_wg ≤ C_row := by rw [hCrow_def]; exact le_max_left _ _
    calc _ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 + C_wg * (a₀ + 1) ^ k_wg := add_le_add hψS₀_n h1
      _ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ D_row + C_wg * (a₀ + 1) ^ D_row :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity)) (mul_le_mul_of_nonneg_left hp2 hCwg0)
      _ = (Real.sqrt 2 * Kw + C_wg) * (a₀ + 1) ^ D_row := by ring
      _ ≤ C_row * (a₀ + 1) ^ D_row := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hrow_a_bd : ‖ℓ_amp β₀‖ + ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    rw [hℓa_at']
    have hp1 : (a₀ + 1) ^ 19 ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_left _ _).trans (le_max_right _ _))
    have hp2 : (a₀ + 1) ^ k_row_w ≤ (a₀ + 1) ^ D_row :=
      pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact (le_max_right _ _).trans (le_max_right _ _))
    have hC2 : KN + C_row_w ≤ C_row := by rw [hCrow_def]; exact le_max_right _ _
    calc _ ≤ KN * (a₀ + 1) ^ 19 + C_row_w * (a₀ + 1) ^ k_row_w := add_le_add hψA₀_n hderiv_ℓa
      _ ≤ KN * (a₀ + 1) ^ D_row + C_row_w * (a₀ + 1) ^ D_row :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hKN0) (mul_le_mul_of_nonneg_left hp2 hCrowW0)
      _ = (KN + C_row_w) * (a₀ + 1) ^ D_row := by ring
      _ ≤ C_row * (a₀ + 1) ^ D_row := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hF0_bd_d : ‖F₀_fn β₀‖ + ‖β₀ • deriv F₀_fn β₀‖ ≤ C_F0 * (1 + a₀) * P_b := by
    rwa [(hF0_c1 β₀ (Metric.mem_ball_self (by norm_num))).2.2.1.deriv]
  obtain ⟨hbs_cd, hbs_form, hbs_bd⟩ :=
    pinmodesv4_b_at ha800 hδ hPμ₀_pos hPb0 hlamS₀_le1 hClam0 hCrow0 hCF0
      (hA_cd_w.mono hsub_w) (hMu_cd.mono hsub_asm) (hlamS_cd_w.mono hsub_w)
      (hψs_cd_w.mono hsub_w) (hF0_cd.mono hsub_4) rfl hPμ₀.symm hactS₀
      (fun t ht => (hden₂ ((mem_ball.mp ht).trans_le (min_le_right _ _))).1.ne)
      hadot_bd hmudot_bd hlamS_dot_bd hrow_s_bd hF0_bd_d
  obtain ⟨hba_cd, hba_form, hba_bd⟩ :=
    pinmodesv4_b_at ha800 hδ hPμ₀_pos hPb0 hlamA₀_le1 hClam0 hCrow0 hCF0
      (hA_cd_w.mono hsub_w) (hMu_cd.mono hsub_asm) (hlamA_cd_w.mono hsub_w)
      (hℓa_cd_w.mono hsub_w) (hF0_cd.mono hsub_4) rfl hPμ₀.symm hactA₀
      (fun t ht => (hden₂ ((mem_ball.mp ht).trans_le (min_le_right _ _))).2.ne)
      hadot_bd hmudot_bd hlamA_dot_bd hrow_a_bd hF0_bd_d
  have hCb_ge : (22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0 ≤ C_b := by rw [hCb_def]; linarith
  have hbs_bd' : ‖((2 * ProfileC1.refMu K K' ν β₀ /
        (actualLamS K K' ν β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) * ψ_s_phys β₀ (F₀_fn β₀)‖ +
      ‖β₀ • deriv (fun t => ((2 * ProfileC1.refMu K K' ν t /
        (actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ψ_s_phys t (F₀_fn t)) β₀‖ ≤
      C_b * (a₀ + 1) ^ D_b * Pr₀.μ * P_b :=
    hbs_bd.trans (by rw [← hDb_def]; gcongr)
  have hba_bd' : ‖((2 * ProfileC1.refMu K K' ν β₀ /
        (actualLamA K K' ν N₀ β₀ - 2 * ProfileC1.refA K K' ν β₀) : ℝ) : ℂ) * ℓ_amp β₀ (F₀_fn β₀)‖ +
      ‖β₀ • deriv (fun t => ((2 * ProfileC1.refMu K K' ν t /
        (actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ℓ_amp t (F₀_fn t)) β₀‖ ≤
      C_b * (a₀ + 1) ^ D_b * Pr₀.μ * P_b :=
    hba_bd.trans (by rw [← hDb_def]; gcongr)
  exact ⟨ha₀, Pr₀, δ, lamS₀, lamA₀, hS, ψ_s_phys, ℓ_amp, F₀_fn,
    hδ, ha800, hPb0, hPμ₀_pos, hPE₀, hPμ₀, hPF₀, hactS₀, hactA₀,
    hF0_eq, hbs_eq, hbs_im, hba_eq, hba_im, hbs_cd, hba_cd, hbs_form, hba_form, hbs_bd', hba_bd'⟩

end PinModesB

/-! ### Section 4: Actual-Vector Corollary `pinmodesv4:gram` (`paper.txt` lines 16692–16731) -/

section PinModesGramActual

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: if `f : ℝ → ℂ` is differentiable at `β₀`, then `g t := (f t).re` has `HasDerivAt`
`(deriv f β₀).re` at `β₀`, and `g_log s := g (β₀ * Real.exp s)` has `HasDerivAt`
`β₀ * deriv g β₀ = (β₀ • deriv f β₀).re` at `0`. -/
private lemma hasDerivAt_re_and_log {β₀ : ℝ} {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f β₀) :
    HasDerivAt (fun t => (f t).re) (deriv f β₀).re β₀ ∧
    HasDerivAt (fun s => (f (β₀ * Real.exp s)).re) (β₀ * deriv (fun t => (f t).re) β₀) 0 ∧
    |β₀ * deriv (fun t => (f t).re) β₀| ≤ ‖β₀ • deriv f β₀‖ := by
  have hd_re : HasDerivAt (fun t => (f t).re) (deriv f β₀).re β₀ := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ hf.hasDerivAt
    simpa only [Function.comp_def, Complex.reCLM_apply] using h
  have hd_exp : HasDerivAt (fun s => β₀ * Real.exp s) (β₀ * 1) 0 :=
    (Real.hasDerivAt_exp 0).const_mul β₀ |>.congr_deriv (by rw [Real.exp_zero])
  have hd_log : HasDerivAt (fun s => (f (β₀ * Real.exp s)).re)
      (β₀ * deriv (fun t => (f t).re) β₀) 0 := by
    have h0 : β₀ * Real.exp 0 = β₀ := by rw [Real.exp_zero, mul_one]
    have h := (h0 ▸ hd_re).comp 0 hd_exp
    refine h.congr_deriv ?_
    rw [h0, hd_re.deriv]; ring
  have hbd : |β₀ * deriv (fun t => (f t).re) β₀| ≤ ‖β₀ • deriv f β₀‖ := by
    rw [hd_re.deriv]
    have hre : β₀ * (deriv f β₀).re = (β₀ • deriv f β₀).re := by simp [Complex.real_smul]
    rw [hre]; exact Complex.abs_re_le_norm _
  exact ⟨hd_re, hd_log, hbd⟩

set_option maxHeartbeats 3200000 in
/-- **Actual-vector Corollary `pinmodesv4:gram`** (`paper.txt` lines 16692–16731) for the
constructed family (`ColdFamily K K'`):
Instantiates the Gram matrix `G = I - b cᵀ` and determinant `δ = 1 - cᵀ b` on the ACTUAL
vectors `b = (b_s, b_amp)ᵀ` (`b_i = ψ_i(F_a)`) and `c = (c_s, c_amp)ᵀ` (`c_i = ℓ(φ_i)`) of
the constructed family, proving:
1. Exact complex pairing `ψ_i (φ_j - (c_j : ℂ) • F_a) = ((G β₀ i j : ℝ) : ℂ)` (`i, j : Fin 2`).
2. Decay `C_g * (a(β) + 1)^D_g * μ(β) → 0` as `β → ∞`, so unconditionally `|δ β₀| ≥ 1 / 2`.
3. Equation `(pinmodesv4:grambound)` with exact `β₀ ∂_β` dot derivatives:
   `|δ β₀ - 1| + |β₀ * deriv δ β₀| + ‖G β₀ - I‖ + ‖β₀ • G'‖ ≤ C_g (a₀ + 1)^D_g μ₀`,
   exact left & right inverse `G⁻¹ = I + δ⁻¹ b cᵀ`, differentiability of `δ, G, δ⁻¹, G⁻¹`, and
   `‖G⁻¹ β₀ - I‖ + ‖β₀ • (G⁻¹)'‖ + |β₀ * deriv (δ⁻¹) β₀| ≤ C_g (a₀ + 1)^D_g μ₀`.
4. Identical scalar conclusions for each diagonal entry `δ_i = 1 - b_i c_i` individually (`i : Fin 2`). -/
theorem pinmodesv4_gram_actual_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_g : ℝ) (D_g : ℕ), 0 < C_g ∧
      Tendsto (fun β => C_g * ((mZero K K' β ν).2.2.2.1 + 1) ^ D_g * famMu K K' ν β) atTop (𝓝 0) ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1)
          (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
            (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
            (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
          (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
          (ψS₀ ψA₀ ℓ₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
          (b c : ℝ → Fin 2 → ℝ),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
            ⟨(hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀),
              Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha₀, hS.cnFaV.mem_ouDomain ha₀⟩⟩
          let ψ_vec : Fin 2 → H₀ →L[ℂ] ℂ := ![ψS₀, ψA₀]
          let φ_vec : Fin 2 → H₀ := ![(φS₀ : H₀), (φA₀ : H₀)]
          let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => 1 - Matrix.vecMulVec (b t) (c t)
          let δ : ℝ → ℝ := fun t => 1 - c t ⬝ᵥ b t
          let Ginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
            fun t => 1 + (δ t)⁻¹ • Matrix.vecMulVec (b t) (c t)
          let b_dot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => b t i) β₀
          let c_dot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => c t i) β₀
          let G_dot : Matrix (Fin 2) (Fin 2) ℝ :=
            -(Matrix.vecMulVec b_dot (c β₀) + Matrix.vecMulVec (b β₀) c_dot)
          let δ_dot : ℝ := -(c_dot ⬝ᵥ b β₀ + c β₀ ⬝ᵥ b_dot)
          let Ginv_dot : Matrix (Fin 2) (Fin 2) ℝ :=
            (-(δ_dot / δ β₀ ^ 2)) • Matrix.vecMulVec (b β₀) (c β₀) +
              (δ β₀)⁻¹ • (Matrix.vecMulVec b_dot (c β₀) + Matrix.vecMulVec (b β₀) c_dot)
          let N : ℝ := C_g * (a₀ + 1) ^ D_g
          let μ₀ : ℝ := famMu K K' ν β₀
          -- Actual vector identifications & exact complex Gram pairing
          ((b β₀ 0 : ℝ) : ℂ) = ψS₀ (Fa₀ : H₀) ∧ ((b β₀ 1 : ℝ) : ℂ) = ψA₀ (Fa₀ : H₀) ∧
          ((c β₀ 0 : ℝ) : ℂ) = ℓ₀ (φS₀ : H₀) ∧ ((c β₀ 1 : ℝ) : ℂ) = ℓ₀ (φA₀ : H₀) ∧
          (∀ i j : Fin 2, ψ_vec i (φ_vec j - (c β₀ j : ℂ) • (Fa₀ : H₀)) = ((G β₀ i j : ℝ) : ℂ)) ∧
          -- Differentiability in `t` at `β₀` and exact `β₀ ∂_β` dot identities
          (∀ i : Fin 2, DifferentiableAt ℝ (fun t => b t i) β₀) ∧
          (∀ i : Fin 2, DifferentiableAt ℝ (fun t => c t i) β₀) ∧
          DifferentiableAt ℝ δ β₀ ∧ β₀ * deriv δ β₀ = δ_dot ∧
          (∀ i j : Fin 2, DifferentiableAt ℝ (fun t => G t i j) β₀ ∧
            β₀ * deriv (fun t => G t i j) β₀ = G_dot i j) ∧
          -- Equation `(pinmodesv4:grambound)` and unconditional invertibility `|δ| ≥ 1/2`
          |δ β₀ - 1| + |β₀ * deriv δ β₀| + fin2MatNorm (G β₀ - 1) + fin2MatNorm G_dot ≤ N * μ₀ ∧
          1 / 2 ≤ |δ β₀| ∧ δ β₀ ≠ 0 ∧
          G β₀ * Ginv β₀ = 1 ∧ Ginv β₀ * G β₀ = 1 ∧
          DifferentiableAt ℝ (fun t => (δ t)⁻¹) β₀ ∧
          β₀ * deriv (fun t => (δ t)⁻¹) β₀ = -(δ_dot / δ β₀ ^ 2) ∧
          (∀ i j : Fin 2, DifferentiableAt ℝ (fun t => Ginv t i j) β₀ ∧
            β₀ * deriv (fun t => Ginv t i j) β₀ = Ginv_dot i j) ∧
          fin2MatNorm (Ginv β₀ - 1) + fin2MatNorm Ginv_dot +
            |β₀ * deriv (fun t => (δ t)⁻¹) β₀| ≤ N * μ₀ ∧
          -- Individual scalar conclusions for `δ_i = 1 - b_i c_i` (`i : Fin 2`)
          ∀ i : Fin 2,
            let δi : ℝ → ℝ := fun t => 1 - b t i * c t i
            let δi_dot : ℝ := -(b_dot i * c β₀ i + b β₀ i * c_dot i)
            DifferentiableAt ℝ δi β₀ ∧ β₀ * deriv δi β₀ = δi_dot ∧
            |δi β₀ - 1| + |β₀ * deriv δi β₀| ≤ N * μ₀ ∧
            1 / 2 ≤ |δi β₀| ∧ δi β₀ ≠ 0 ∧
            DifferentiableAt ℝ (fun t => (δi t)⁻¹) β₀ ∧
            β₀ * deriv (fun t => (δi t)⁻¹) β₀ = -(δi_dot / δi β₀ ^ 2) ∧
            |(δi β₀)⁻¹ - 1| + |β₀ * deriv (fun t => (δi t)⁻¹) β₀| ≤ N * μ₀ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_c, C_row, D_c, D_row, hCc0, hCrow0, β_pm, hpm⟩ :=
    pinmodesv4_theorem_family hF hν1 hν2 hN₀ (K_strip := 0) le_rfl hω hω' hωd hωs hd₀
  obtain ⟨C_F0, hCF0, β_F0, hF0_fam⟩ := pinmodesv4_F0_C1_family hF
  obtain ⟨_, _, β_amp, hamp_st, _⟩ := ampv4_family_stated hF hν1 hν2
  obtain ⟨C_lamA, k_lamA, hClamA0, β_lamA, hlamA_fam⟩ := ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_lamS, k_lamS, hClamS0, β_lamS, hlamS_fam⟩ := ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, hMu_cd, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨_, _, _, β_adj, hadj⟩ := central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨C_lam, hClam_def⟩ : ∃ x : ℝ, x = max C_lamS C_lamA := ⟨_, rfl⟩
  obtain ⟨D_lam, hDlam_def⟩ : ∃ k : ℕ, k = max k_lamS k_lamA := ⟨_, rfl⟩
  obtain ⟨C_b, hCb_def⟩ : ∃ x : ℝ, x = 2 * ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) := ⟨_, rfl⟩
  obtain ⟨D_b, hDb_def⟩ : ∃ k : ℕ, k = D_row + D_lam + 1 := ⟨_, rfl⟩
  obtain ⟨C_c2, hCc2_def⟩ : ∃ x : ℝ, x = 2 * C_c := ⟨_, rfl⟩
  have hClam0 : 0 ≤ C_lam := by rw [hClam_def]; exact le_trans hClamS0 (le_max_left _ _)
  have hCb0 : 0 ≤ C_b := by rw [hCb_def]; positivity
  have hCc20 : 0 ≤ C_c2 := by rw [hCc2_def]; positivity
  let C_g : ℝ := 9 * (C_b + 1) * (C_c2 + 1)
  let D_g : ℕ := D_b + D_c
  have hCg0 : 0 < C_g := by dsimp only [C_g]; positivity
  have htend : Tendsto (fun β => C_g * ((mZero K K' β ν).2.2.2.1 + 1) ^ D_g * famMu K K' ν β) atTop (𝓝 0) :=
    famPoly_mul_mu_tendsto_zero hF hν1 hν2 hCg0.le D_g
  obtain ⟨β_small, hsmall_ev⟩ := Filter.eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
  let β_min : ℝ :=
    max (max (max β_pm β_F0) (max β_amp β_lamA)) (max (max β_lamS (β_asm + 1)) (max β_adj β_small))
  refine ⟨C_g, D_g, hCg0, htend, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_pm β_F0) (max β_amp β_lamA) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_lamS (β_asm + 1)) (max β_adj β_small) ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_pm : β_pm ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_F0 : β_F0 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_amp : β_amp ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_lamA : β_lamA ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_lamS : β_lamS ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_asm_lt : β_asm < β₀ := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m; linarith only [this]
  have hβ_adj : β_adj ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h2m
  have hβ_sm : β_small ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h2m
  -- Unpack `pinmodesv4_theorem_family` and companion data
  obtain ⟨ha₀, Pr₀, δ_p, _, lamS₀, lamA₀, _, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, ℓ,
    φS₀, φA₀, ψA₀,
    hδ_p, ha800, _, hPb0, _, _, _, hPE₀, hPμ₀, hPF₀, hPμ₀_pos,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig,
    hA_cd_p, hlamS_cd_p, hlamA_cd_p, _, _, _, hψs_cd_p, _, hℓa_cd_p,
    _, _, _, _, hφs_at, hφa_at, hℓa_at, hrow_s_bd, hrow_a_bd,
    _, _, _, _,
    hcs_d, _, hcs_im, hca_d, _, hca_im, hcS_Pb, hcA_Pb, _, _⟩ := hpm β₀ hβ_pm
  obtain ⟨F₀_fn, F₀', hF0_rep, hF0_c1, hF0_cd, hF0_bd⟩ := hF0_fam β₀ hβ_F0 ν hνI
  obtain ⟨_, hS, _, _, _, hcol_st⟩ := hamp_st β₀ hβ_amp
  obtain ⟨_, Pr_lamA, _, _, _, _, _, _, hPμ_lamA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamA_dot⟩ :=
    hlamA_fam β₀ hβ_lamA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamS_dot⟩ :=
    hlamS_fam β₀ hβ_lamS
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
  let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
    ⟨(hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha₀, hS.cnFaV.mem_ouDomain ha₀⟩⟩
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hPb_ge1 : 1 ≤ P_b := by
    have h1 := (Pstar_bounds (by linarith only [ha800])).1
    have hsq : (1 : ℝ) ≤ Real.sqrt a₀ := Real.one_le_sqrt.mpr (by linarith only [ha800])
    exact (one_le_mul_of_one_le_of_one_le hsq (Real.one_le_exp (by positivity))).trans h1
  have hμ_eq : famMu K K' ν β₀ = Pr₀.μ := hPμ₀.symm
  have hPμ₀_le1 : Pr₀.μ ≤ 1 := by
    have hball := hsmall_ev β₀ hβ_sm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [hμ_eq]; positivity)] at hball
    have hCg1 : (1 : ℝ) ≤ C_g := by dsimp only [C_g]; nlinarith only [hCb0, hCc20]
    have hpow1 : (1 : ℝ) ≤ (a₀ + 1) ^ D_g := one_le_pow₀ ha1
    have hprod1 : (1 : ℝ) ≤ C_g * (a₀ + 1) ^ D_g := one_le_mul_of_one_le_of_one_le hCg1 hpow1
    have hμle : Pr₀.μ ≤ C_g * (a₀ + 1) ^ D_g * famMu K K' ν β₀ := by
      rw [hμ_eq]; exact le_mul_of_one_le_left hPμ₀_pos.le hprod1
    linarith only [hμle, hball]
  obtain ⟨hrealS, hrealA, _⟩ := hadj β₀ hβ_adj ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ (ψ_s_phys β₀) ψA₀
    ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_le1 hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
    hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
    hψS₀_eig hψA₀_eig
  -- Construct `b_s, b_amp` and apply `pinmodesv4_b_at` on the SAME rows `ψ_s_phys, ℓ_amp`!
  obtain ⟨_, _, _, hLFa, _, _, _, _, _⟩ := hcol_st Pr₀ hPE₀ hPF₀ hPμ₀
  have hF0_eq : F₀_fn β₀ = (hS.cnF.toH ha₀, 0) := by
    have h1 := hF0_rep β₀ (Metric.mem_ball_self (by norm_num))
    exact Prod.ext (Lp.ext (h1.1.trans (memLp_complex (hS.cnF.memLp0 ha₀)).coeFn_toLp.symm)) h1.2
  have hF0_star : star (F₀_fn β₀) = F₀_fn β₀ := by
    have h1 := hF0_rep β₀ (Metric.mem_ball_self (by norm_num))
    refine Prod.ext (Lp.ext ?_) (by
      change star (F₀_fn β₀).2 = (F₀_fn β₀).2; rw [h1.2]
      refine Lp.ext ((Lp_star_ae (0 : Lp ℂ 2 (ouMeasure a₀))).trans ?_)
      filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x hx
      change conj (((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x) = ((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
      rw [hx]; simp)
    filter_upwards [Lp_star_ae (F₀_fn β₀).1, h1.1] with x hs hx
    change ((star (F₀_fn β₀).1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
    rw [hs, hx, Complex.conj_ofReal]
  have hLFa' : coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) Fa₀ =
      (2 * a₀ : ℂ) • (Fa₀ : H₀) + (2 * Pr₀.μ : ℂ) • (hS.cnF.toH ha₀, 0) := by
    dsimp only [Fa₀, a₀]; rw [← hμ_eq]; exact hLFa
  have hℓa_at' : ℓ_amp β₀ = ψA₀ := hℓa_at
  let b_sC : ℝ → ℂ := fun t =>
    ((2 * ProfileC1.refMu K K' ν t /
      (actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ψ_s_phys t (F₀_fn t)
  let b_aC : ℝ → ℂ := fun t =>
    ((2 * ProfileC1.refMu K K' ν t /
      (actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t) : ℝ) : ℂ) * ℓ_amp t (F₀_fn t)
  let c_sC : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t))
  let c_aC : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t))
  have hframe_id : ∀ {ψ : H₀ →L[ℂ] ℂ} {lam : ℝ}, |lam| ≤ 1 →
      (∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        ψ (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) U) = (lam : ℂ) * ψ (U : H₀)) →
      ((2 * Pr₀.μ / (lam - 2 * a₀) : ℝ) : ℂ) * ψ (F₀_fn β₀) = ψ (Fa₀ : H₀) := by
    intro ψ lam hlam1 hψe
    have h1 := hψe Fa₀
    change ψ (coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) Fa₀) = (lam : ℂ) * ψ (Fa₀ : H₀) at h1
    rw [hLFa', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hF0_eq] at h1
    have hden_ne : ((lam - 2 * a₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith only [(abs_le.mp hlam1).2, ha800])
    push_cast at hden_ne ⊢; field_simp [hden_ne]; linear_combination h1
  have hbs_eq : b_sC β₀ = ψ_s_phys β₀ (Fa₀ : H₀) := by
    simp only [b_sC, hactS₀, show ProfileC1.refMu K K' ν β₀ = Pr₀.μ from hPμ₀.symm]
    exact hframe_id hlamS₀_le1 hψS₀_eig
  have hba_eq : b_aC β₀ = ψA₀ (Fa₀ : H₀) := by
    simp only [b_aC, hactA₀, hℓa_at', show ProfileC1.refMu K K' ν β₀ = Pr₀.μ from hPμ₀.symm]
    exact hframe_id hlamA₀_le1 hψA₀_eig
  have hbs_im : (b_sC β₀).im = 0 := by
    simp only [b_sC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      dual_im_eq_zero_of_real hrealS hF0_star, mul_zero]
  have hba_im : (b_aC β₀).im = 0 := by
    simp only [b_aC, hℓa_at', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      dual_im_eq_zero_of_real hrealA hF0_star, mul_zero]
  -- Shrink ball for `pinmodesv4_b_at`
  let δ₁ : ℝ := min (min δ_p (1 / 4)) (β₀ - β_asm)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ_p (by norm_num)) (by linarith only [hβ_asm_lt])
  have hsub₁_p : ball β₀ δ₁ ⊆ ball β₀ δ_p := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hden_ev : ∀ᶠ t in 𝓝 β₀,
      actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t < 0 ∧
      actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t < 0 := by
    have hnhds₁ : ball β₀ δ₁ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)
    have hcS : ContinuousAt (fun t => actualLamS K K' ν t - 2 * ProfileC1.refA K K' ν t) β₀ :=
      ((hlamS_cd_p.mono hsub₁_p).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((hA_cd_p.mono hsub₁_p).contDiffAt hnhds₁).continuousAt))
    have hcA : ContinuousAt (fun t => actualLamA K K' ν N₀ t - 2 * ProfileC1.refA K K' ν t) β₀ :=
      ((hlamA_cd_p.mono hsub₁_p).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((hA_cd_p.mono hsub₁_p).contDiffAt hnhds₁).continuousAt))
    exact (hcS.eventually (Iio_mem_nhds (by
        change actualLamS K K' ν β₀ - 2 * a₀ < 0; rw [hactS₀]; linarith only [(abs_le.mp hlamS₀_le1).2, ha800]))).and
      (hcA.eventually (Iio_mem_nhds (by
        change actualLamA K K' ν N₀ β₀ - 2 * a₀ < 0; rw [hactA₀]; linarith only [(abs_le.mp hlamA₀_le1).2, ha800])))
  obtain ⟨δ₂, hδ₂, hden₂⟩ := Metric.eventually_nhds_iff.mp hden_ev
  let δ_b : ℝ := min δ₁ δ₂
  have hδ_b : 0 < δ_b := lt_min hδ₁ hδ₂
  have hsub_p : ball β₀ δ_b ⊆ ball β₀ δ_p := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁_p
  have hsub_4 : ball β₀ δ_b ⊆ ball β₀ (1 / 4) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsub_asm : ball β₀ δ_b ⊆ Ici β_asm := fun t ht => by
    have hlt : dist t β₀ < β₀ - β_asm := (mem_ball.mp ht).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Real.dist_eq] at hlt
    show β_asm ≤ t
    linarith only [(abs_lt.mp hlt).1]
  have hadot_bd : |β₀ * deriv (ProfileC1.refA K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hmudot_bd : |β₀ * deriv (ProfileC1.refMu K K' ν) β₀| ≤ 9 * Pr₀.μ := by rw [hPμ₀]; exact hvel.2.2.1
  have hlamS_dot_bd : |β₀ * deriv (actualLamS K K' ν) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam :=
    (hlamS_dot.trans (div_le_self (by positivity) hPb_ge1)).trans (mul_le_mul
      (by rw [hClam_def]; exact le_max_left _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_left _ _)) (by positivity) hClam0)
  have hlamA_dot_bd : |β₀ * deriv (actualLamA K K' ν N₀) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam :=
    (hlamA_dot.trans (mul_le_of_le_one_right (by positivity) (by rw [hPμ_lamA, ← hPμ₀]; exact hPμ₀_le1))).trans (mul_le_mul
      (by rw [hClam_def]; exact le_max_right _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_right _ _)) (by positivity) hClam0)
  have hF0_bd_d : ‖F₀_fn β₀‖ + ‖β₀ • deriv F₀_fn β₀‖ ≤ C_F0 * (1 + a₀) * P_b := by
    rwa [(hF0_c1 β₀ (Metric.mem_ball_self (by norm_num))).2.2.1.deriv]
  obtain ⟨hbs_cd, _, hbs_bd⟩ :=
    pinmodesv4_b_at ha800 hδ_b hPμ₀_pos hPb0 hlamS₀_le1 hClam0 hCrow0 hCF0
      (hA_cd_p.mono hsub_p) (hMu_cd.mono hsub_asm) (hlamS_cd_p.mono hsub_p)
      (hψs_cd_p.mono hsub_p) (hF0_cd.mono hsub_4) rfl hPμ₀.symm hactS₀
      (fun t ht => (hden₂ ((mem_ball.mp ht).trans_le (min_le_right _ _))).1.ne)
      hadot_bd hmudot_bd hlamS_dot_bd hrow_s_bd hF0_bd_d
  have hrow_a_bd' : ‖ℓ_amp β₀‖ + ‖β₀ • deriv ℓ_amp β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    rw [hℓa_at']; exact hrow_a_bd
  obtain ⟨hba_cd, _, hba_bd⟩ :=
    pinmodesv4_b_at ha800 hδ_b hPμ₀_pos hPb0 hlamA₀_le1 hClam0 hCrow0 hCF0
      (hA_cd_p.mono hsub_p) (hMu_cd.mono hsub_asm) (hlamA_cd_p.mono hsub_p)
      (hℓa_cd_p.mono hsub_p) (hF0_cd.mono hsub_4) rfl hPμ₀.symm hactA₀
      (fun t ht => (hden₂ ((mem_ball.mp ht).trans_le (min_le_right _ _))).2.ne)
      hadot_bd hmudot_bd hlamA_dot_bd hrow_a_bd' hF0_bd_d
  have hbs_d : DifferentiableAt ℝ b_sC β₀ :=
    (hbs_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_b))).differentiableAt one_ne_zero
  have hba_d : DifferentiableAt ℝ b_aC β₀ :=
    (hba_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_b))).differentiableAt one_ne_zero
  -- Define actual real vectors `b, c : ℝ → Fin 2 → ℝ` and apply `pinmodesv4_gram_abstract` on `β₀ * exp s` at `s = 0`!
  let b : ℝ → Fin 2 → ℝ := fun t => ![(b_sC t).re, (b_aC t).re]
  let c : ℝ → Fin 2 → ℝ := fun t => ![(c_sC t).re, (c_aC t).re]
  obtain ⟨hbs_re_d, hbs_log_d, hbs_re_bd⟩ := hasDerivAt_re_and_log hbs_d
  obtain ⟨hba_re_d, hba_log_d, hba_re_bd⟩ := hasDerivAt_re_and_log hba_d
  obtain ⟨hcs_re_d, hcs_log_d, hcs_re_bd⟩ := hasDerivAt_re_and_log hcs_d
  obtain ⟨hca_re_d, hca_log_d, hca_re_bd⟩ := hasDerivAt_re_and_log hca_d
  have hb_d : ∀ i : Fin 2, HasDerivAt (fun t => b t i) (deriv (fun t => b t i) β₀) β₀ := fun i => by
    fin_cases i
    · exact hbs_re_d.congr_deriv hbs_re_d.deriv.symm
    · exact hba_re_d.congr_deriv hba_re_d.deriv.symm
  have hc_d : ∀ i : Fin 2, HasDerivAt (fun t => c t i) (deriv (fun t => c t i) β₀) β₀ := fun i => by
    fin_cases i
    · exact hcs_re_d.congr_deriv hcs_re_d.deriv.symm
    · exact hca_re_d.congr_deriv hca_re_d.deriv.symm
  let b_dot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => b t i) β₀
  let c_dot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => c t i) β₀
  have hb_log_d : ∀ i : Fin 2, HasDerivAt (fun s => b (β₀ * Real.exp s) i) (b_dot i) 0 := fun i => by
    fin_cases i; exact hbs_log_d; exact hba_log_d
  have hc_log_d : ∀ i : Fin 2, HasDerivAt (fun s => c (β₀ * Real.exp s) i) (c_dot i) 0 := fun i => by
    fin_cases i; exact hcs_log_d; exact hca_log_d
  have hb_norm_bd : fin2VecNorm (b (β₀ * Real.exp 0)) + fin2VecNorm b_dot ≤
      (C_b * (a₀ + 1) ^ D_b) * famMu K K' ν β₀ * P_b := by
    rw [Real.exp_zero, mul_one]
    simp only [fin2VecNorm, Fin.sum_univ_two, b, b_dot, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Complex.abs_re_le_norm (b_sC β₀)
    have h2 := Complex.abs_re_le_norm (b_aC β₀)
    have hbs_bd' : ‖b_sC β₀‖ + ‖β₀ • deriv b_sC β₀‖ ≤
        ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a₀ + 1) ^ (D_row + D_lam + 1) * Pr₀.μ * P_b := hbs_bd
    have hba_bd' : ‖b_aC β₀‖ + ‖β₀ • deriv b_aC β₀‖ ≤
        ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a₀ + 1) ^ (D_row + D_lam + 1) * Pr₀.μ * P_b := hba_bd
    rw [hCb_def, hDb_def, hμ_eq]
    linarith only [h1, h2, hbs_re_bd, hba_re_bd, hbs_bd', hba_bd']
  have hc_norm_bd : fin2VecNorm (c (β₀ * Real.exp 0)) + fin2VecNorm c_dot ≤
      (C_c2 * (a₀ + 1) ^ D_c) / P_b := by
    rw [Real.exp_zero, mul_one]
    simp only [fin2VecNorm, Fin.sum_univ_two, c, c_dot, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Complex.abs_re_le_norm (c_sC β₀)
    have h2 := Complex.abs_re_le_norm (c_aC β₀)
    have hcs1 : ‖c_sC β₀‖ + ‖β₀ • deriv c_sC β₀‖ ≤ C_c * (a₀ + 1) ^ D_c / P_b := by
      linarith only [hcS_Pb, norm_nonneg (ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)))]
    have hca1 : ‖c_aC β₀‖ + ‖β₀ • deriv c_aC β₀‖ ≤ C_c * (a₀ + 1) ^ D_c / P_b := by
      linarith only [hcA_Pb, norm_nonneg (ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)))]
    rw [hCc2_def]
    linarith only [h1, h2, hcs_re_bd, hca_re_bd, hcs1, hca1,
      show 2 * C_c * (a₀ + 1) ^ D_c / P_b = C_c * (a₀ + 1) ^ D_c / P_b + C_c * (a₀ + 1) ^ D_c / P_b by ring]
  let Nb : ℝ := C_b * (a₀ + 1) ^ D_b
  let Nc : ℝ := C_c2 * (a₀ + 1) ^ D_c
  let μ₀ : ℝ := famMu K K' ν β₀
  have hμ₀_nn : 0 ≤ μ₀ := by dsimp only [μ₀]; rw [hμ_eq]; exact hPμ₀_pos.le
  have h9le : 9 * Nb * Nc * μ₀ ≤ C_g * (a₀ + 1) ^ D_g * μ₀ := by
    have hprod : Nb * Nc ≤ (C_b + 1) * (C_c2 + 1) * (a₀ + 1) ^ D_g := by
      have he : Nb * Nc = C_b * C_c2 * (a₀ + 1) ^ D_g := by simp only [Nb, Nc, D_g, pow_add]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hCb0, hCc20]) (by positivity)
    have h9 : 9 * (Nb * Nc) ≤ C_g * (a₀ + 1) ^ D_g := by
      calc 9 * (Nb * Nc) ≤ 9 * ((C_b + 1) * (C_c2 + 1) * (a₀ + 1) ^ D_g) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = C_g * (a₀ + 1) ^ D_g := by dsimp only [C_g]; ring
    calc 9 * Nb * Nc * μ₀ = 9 * (Nb * Nc) * μ₀ := by ring
      _ ≤ C_g * (a₀ + 1) ^ D_g * μ₀ := mul_le_mul_of_nonneg_right h9 hμ₀_nn
  have hsmall_full : C_g * (a₀ + 1) ^ D_g * μ₀ < 1 / 4 := by
    have h := hsmall_ev β₀ hβ_sm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hsmall : Nb * Nc * μ₀ ≤ 1 / 4 := by
    have h0 : 0 ≤ Nb * Nc * μ₀ := by positivity
    linarith only [h9le, hsmall_full, h0]
  obtain ⟨_, _, hbd1, hrest⟩ := pinmodesv4_gram_abstract hb_log_d hc_log_d hPb0 hμ₀_nn
    (by positivity) (by positivity) hb_norm_bd hc_norm_bd
  obtain ⟨hδ_lo, hδ_ne, hGinv_r, hGinv_l, _, _, hbd2, hscalar⟩ := hrest hsmall
  simp only [Real.exp_zero, mul_one] at hbd1 hδ_lo hδ_ne hGinv_r hGinv_l hbd2 hscalar
  -- Direct `t`-differentiability at `β₀` and `β₀ * deriv` identities
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => 1 - Matrix.vecMulVec (b t) (c t)
  let δ : ℝ → ℝ := fun t => 1 - c t ⬝ᵥ b t
  let Ginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => 1 + (δ t)⁻¹ • Matrix.vecMulVec (b t) (c t)
  let G_dot : Matrix (Fin 2) (Fin 2) ℝ := -(Matrix.vecMulVec b_dot (c β₀) + Matrix.vecMulVec (b β₀) c_dot)
  let δ_dot : ℝ := -(c_dot ⬝ᵥ b β₀ + c β₀ ⬝ᵥ b_dot)
  let Ginv_dot : Matrix (Fin 2) (Fin 2) ℝ :=
    (-(δ_dot / δ β₀ ^ 2)) • Matrix.vecMulVec (b β₀) (c β₀) +
      (δ β₀)⁻¹ • (Matrix.vecMulVec b_dot (c β₀) + Matrix.vecMulVec (b β₀) c_dot)
  have hδ_hd : HasDerivAt δ (-(∑ i : Fin 2, (deriv (fun t => c t i) β₀ * b β₀ i +
      c β₀ i * deriv (fun t => b t i) β₀))) β₀ := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin 2, c t i * b t i)
        (∑ i : Fin 2, (deriv (fun t => c t i) β₀ * b β₀ i + c β₀ i * deriv (fun t => b t i) β₀)) β₀ :=
      HasDerivAt.fun_sum fun i _ => (hc_d i).mul (hb_d i)
    exact (hasDerivAt_const β₀ (1 : ℝ)).sub hsum |>.congr_deriv (by ring)
  have hβ_δ : β₀ * deriv δ β₀ = δ_dot := by
    rw [hδ_hd.deriv]; simp only [δ_dot, dotProduct, b_dot, c_dot, Fin.sum_univ_two]; ring
  have hG_hd : ∀ i j : Fin 2, DifferentiableAt ℝ (fun t => G t i j) β₀ ∧
      β₀ * deriv (fun t => G t i j) β₀ = G_dot i j := fun i j => by
    have h : HasDerivAt (fun t => G t i j)
        (-(deriv (fun t => b t i) β₀ * c β₀ j + b β₀ i * deriv (fun t => c t j) β₀)) β₀ := by
      have hm := (hb_d i).fun_mul (hc_d j)
      simpa only [G, Matrix.sub_apply, Matrix.vecMulVec_apply] using
        ((hasDerivAt_const β₀ ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).fun_sub hm).congr_deriv (by ring)
    exact ⟨h.differentiableAt, by
      rw [h.deriv]; simp only [G_dot, b_dot, c_dot, Matrix.neg_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply]; ring⟩
  have hδinv_hd : HasDerivAt (fun t => (δ t)⁻¹) (-(deriv δ β₀ / δ β₀ ^ 2)) β₀ :=
    (hδ_hd.congr_deriv hδ_hd.deriv.symm |>.inv hδ_ne).congr_deriv (by ring)
  have hβ_δinv : β₀ * deriv (fun t => (δ t)⁻¹) β₀ = -(δ_dot / δ β₀ ^ 2) := by
    rw [hδinv_hd.deriv, ← hβ_δ]; ring
  have hGinv_hd : ∀ i j : Fin 2, DifferentiableAt ℝ (fun t => Ginv t i j) β₀ ∧
      β₀ * deriv (fun t => Ginv t i j) β₀ = Ginv_dot i j := fun i j => by
    have hbc : HasDerivAt (fun t => b t i * c t j)
        (deriv (fun t => b t i) β₀ * c β₀ j + b β₀ i * deriv (fun t => c t j) β₀) β₀ :=
      (hb_d i).fun_mul (hc_d j)
    have hm := hδinv_hd.fun_mul hbc
    have h : HasDerivAt (fun t => Ginv t i j)
        (-(deriv δ β₀ / δ β₀ ^ 2) * (b β₀ i * c β₀ j) +
          (δ β₀)⁻¹ * (deriv (fun t => b t i) β₀ * c β₀ j + b β₀ i * deriv (fun t => c t j) β₀)) β₀ := by
      simpa only [Ginv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply] using
        ((hasDerivAt_const β₀ ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).fun_add hm).congr_deriv (by ring)
    exact ⟨h.differentiableAt, by
      rw [h.deriv]; simp only [Ginv_dot, b_dot, c_dot, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, ← hβ_δ]; ring⟩
  -- Complex pairing & identifications at `β₀`
  have hb0_eq : ((b β₀ 0 : ℝ) : ℂ) = ψ_s_phys β₀ (Fa₀ : H₀) := by
    rw [← hbs_eq]; exact Complex.ext rfl (by simp [b, hbs_im])
  have hb1_eq : ((b β₀ 1 : ℝ) : ℂ) = ψA₀ (Fa₀ : H₀) := by
    rw [← hba_eq]; exact Complex.ext rfl (by simp [b, hba_im])
  have hc0_eq : ((c β₀ 0 : ℝ) : ℂ) = ℓ β₀ (φS₀ : H₀) := by
    have h : c_sC β₀ = ℓ β₀ (φS₀ : H₀) := by simp only [c_sC, hφs_at, dom0Incl_dom0OfDom]
    rw [← h]; exact Complex.ext rfl (by simp [c, c_sC, hcs_im])
  have hc1_eq : ((c β₀ 1 : ℝ) : ℂ) = ℓ β₀ (φA₀ : H₀) := by
    have h : c_aC β₀ = ℓ β₀ (φA₀ : H₀) := by simp only [c_aC, hφa_at, dom0Incl_dom0OfDom]
    rw [← h]; exact Complex.ext rfl (by simp [c, c_aC, hca_im])
  have hpair : ∀ i j : Fin 2,
      (![ψ_s_phys β₀, ψA₀] i) ((![(φS₀ : H₀), (φA₀ : H₀)] j) - (c β₀ j : ℂ) • (Fa₀ : H₀)) =
        ((G β₀ i j : ℝ) : ℂ) :=
    gram_pairing_fin2_complex ![ψ_s_phys β₀, ψA₀] ![(φS₀ : H₀), (φA₀ : H₀)] (Fa₀ : H₀) (b β₀) (c β₀)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1])
      (fun i => by fin_cases i; exact hb0_eq.symm; exact hb1_eq.symm)
  have hnn0 : 0 ≤ Nb * Nc * μ₀ := by positivity
  refine ⟨ha₀, hS, φS₀, φA₀, ψ_s_phys β₀, ψA₀, ℓ β₀, b, c,
    hb0_eq, hb1_eq, hc0_eq, hc1_eq, hpair,
    fun i => (hb_d i).differentiableAt, fun i => (hc_d i).differentiableAt,
    hδ_hd.differentiableAt, hβ_δ, hG_hd,
    by rw [hβ_δ]; exact hbd1.trans (by linarith only [h9le, hnn0]),
    hδ_lo, hδ_ne, hGinv_r, hGinv_l,
    hδinv_hd.differentiableAt, hβ_δinv, hGinv_hd,
    by rw [hβ_δinv]; exact hbd2.trans h9le, fun i => ?_⟩
  obtain ⟨_, hs_bd1, hs_lo, hs_ne, _, hs_bd2⟩ := hscalar i
  have hδi_hd : HasDerivAt (fun t => 1 - b t i * c t i)
      (-(deriv (fun t => b t i) β₀ * c β₀ i + b β₀ i * deriv (fun t => c t i) β₀)) β₀ :=
    ((hasDerivAt_const β₀ (1 : ℝ)).sub ((hb_d i).mul (hc_d i))).congr_deriv (by ring)
  have hβ_δi : β₀ * deriv (fun t => 1 - b t i * c t i) β₀ = -(b_dot i * c β₀ i + b β₀ i * c_dot i) := by
    rw [hδi_hd.deriv]; simp only [b_dot, c_dot]; ring
  have hδi_inv_hd : HasDerivAt (fun t => (1 - b t i * c t i)⁻¹)
      (-(deriv (fun t => 1 - b t i * c t i) β₀ / (1 - b β₀ i * c β₀ i) ^ 2)) β₀ :=
    ((hδi_hd.congr_deriv hδi_hd.deriv.symm).inv hs_ne).congr_deriv (by ring)
  have hβ_δi_inv : β₀ * deriv (fun t => (1 - b t i * c t i)⁻¹) β₀ =
      -(-(b_dot i * c β₀ i + b β₀ i * c_dot i) / (1 - b β₀ i * c β₀ i) ^ 2) := by
    rw [hδi_inv_hd.deriv, ← hβ_δi]; ring
  exact ⟨hδi_hd.differentiableAt, hβ_δi,
    by rw [hβ_δi]; exact hs_bd1.trans (by linarith only [h9le, hnn0]),
    hs_lo, hs_ne, hδi_inv_hd.differentiableAt, hβ_δi_inv,
    by rw [hβ_δi_inv]; exact hs_bd2.trans (by linarith only [h9le, hnn0])⟩

end PinModesGramActual

/-! ### Section 5: Corollary `pinmodesv4:sigma` (`paper.txt` lines 16733–16764) -/

section PinModesSigma

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2400000 in
/-- **Corollary `pinmodesv4:sigma`** (`paper.txt` lines 16733–16764) for the constructed family
(`ColdFamily K K'`):
Setting `σ(t) := ℓ(t) ∘ (Π_s(t) + Π_amp(t))` on `ball β₀ δ`:
1. Exact rank-two decomposition on ALL of `ball β₀ δ`:
   `σ(t) = c_s(t) • ψ_s_phys(t) + c_amp(t) • ℓ_amp(t)`.
2. `σ` is differentiable at `β₀` (with continuous derivative at `β₀`) and satisfies the exact
   rank-two physical derivative formula:
   `β₀ • deriv σ β₀ = (β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀) + (β₀ • deriv c_amp β₀) • ℓ_amp β₀ + c_amp β₀ • (β₀ • deriv ℓ_amp β₀)`.
3. There exists a bounded extension `σD : H₀ →L[ℂ] ℂ` on the common Gaussian space agreeing with
   `σ β₀ ∘ D` on all of `ouDomain ha₀ × ouDomain ha₀`:
   `∀ U₁ U₂ : ouDomain ha₀, σ β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = σD (U₁, U₂)`.
4. Equation `(pinmodesv4:sigmabound)`:
   `‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1)^D_σ / P_b` (and `≤ 2 * C_σ * (a₀ + 1)^D_σ / Ps`). -/
theorem pinmodesv4_sigma_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_σ : ℝ) (D_σ : ℕ), 0 < C_σ ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (δ Ps : ℝ)
        (Pi_s_dom Pi_amp_dom : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀)
        (φ_s_dom φ_amp_dom : ℝ → dom0Submodule ha₀)
        (ψ_s_phys ℓ : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
        (σD : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let P_b := Pstar a₀
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
        let c_s : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t))
        let c_a : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t))
        let σ : ℝ → H₀ →L[ℂ] ℂ := fun t =>
          (ℓ t).comp ((dom0Incl ha₀).comp (Pi_s_dom t + Pi_amp_dom t))
        0 < δ ∧ 0 < Ps ∧ 0 < P_b ∧
        (∀ t ∈ ball β₀ δ, σ t = c_s t • ψ_s_phys t + c_a t • ℓ_amp t) ∧
        DifferentiableAt ℝ σ β₀ ∧ ContinuousAt (deriv σ) β₀ ∧
        β₀ • deriv σ β₀ =
          (β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀) +
          (β₀ • deriv c_a β₀) • ℓ_amp β₀ + c_a β₀ • (β₀ • deriv ℓ_amp β₀) ∧
        (∀ U₁ U₂ : ouDomain ha₀, σ β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = σD (U₁, U₂)) ∧
        ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b ∧
        ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ 2 * C_σ * (a₀ + 1) ^ D_σ / Ps := by
  obtain ⟨C_c, C_row, D_c, D_row, hCc0, hCrow0, β_pm, hpm⟩ :=
    pinmodesv4_theorem_family hF hν1 hν2 hN₀ (K_strip := 0) le_rfl hω hω' hωd hωs hd₀
  obtain ⟨K_adj, k_adj, hKadj0, β_adj, hadj⟩ :=
    central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨β_mu1, hβ_mu1⟩ := Filter.eventually_atTop.1
    ((famPoly_mul_mu_tendsto_zero hF hν1 hν2 zero_le_one 0).eventually
      (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨C_σ, hCσ_def⟩ : ∃ x : ℝ, x = 2 * C_c * (2 * C_row + K_adj) + 1 := ⟨_, rfl⟩
  obtain ⟨D_σ, hDσ_def⟩ : ∃ k : ℕ, k = D_c + max D_row k_adj := ⟨_, rfl⟩
  have hCσ0 : 0 < C_σ := by rw [hCσ_def]; positivity
  refine ⟨C_σ, D_σ, hCσ0, max (max β_pm β_adj) β_mu1, fun β₀ hβ₀ => ?_⟩
  have hβ_pm : β_pm ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_adj : β_adj ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_mu1' : β_mu1 ≤ β₀ := (le_max_right _ _).trans hβ₀
  obtain ⟨ha₀, Pr₀, δ, Ps, lamS₀, lamA₀, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, ℓ,
    φS₀, φA₀, ψA₀,
    hδ, ha800, hPs0, hPb0, hPs_le_2Pb, _, _, hPE₀, hPμ₀, hPF₀, hPμ₀_pos,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, _, _,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig,
    _, _, _, _, _, hφs_cd, hψs_cd, hφa_cd, hℓa_cd,
    hℓ_ball, _, hℓ'_cont, hpt_ball, _, _, hℓa_at, hrow_s_bd, hrow_a_bd,
    _, _, _, _,
    hcs_d, hcs_dc, _, hca_d, hca_dc, _, hcS_Pb, hcA_Pb, _, _⟩ := hpm β₀ hβ_pm
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let ℓ_amp : ℝ → H₀ →L[ℂ] ℂ := fun t => (dom0EvalU0 ha₀).comp (Pi_amp_dom t)
  let c_s : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_s_dom t))
  let c_a : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_amp_dom t))
  let σ : ℝ → H₀ →L[ℂ] ℂ := fun t => (ℓ t).comp ((dom0Incl ha₀).comp (Pi_s_dom t + Pi_amp_dom t))
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hμ1 : Pr₀.μ ≤ 1 := by
    have h := hβ_mu1 β₀ hβ_mu1'
    have hμ_eq : famMu K K' ν β₀ = Pr₀.μ := hPμ₀.symm
    rw [one_mul, pow_zero, one_mul, Real.dist_eq, sub_zero, hμ_eq, abs_of_pos hPμ₀_pos] at h
    exact h.le
  obtain ⟨_, _, ψS_D, ψA_D, hDS_bd, hDA_bd, hDS_eq, hDA_eq⟩ :=
    hadj β₀ hβ_adj ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ (ψ_s_phys β₀) ψA₀
      ha800 hPE₀ hPμ₀ hPF₀ hμ1 hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star hψS₀_1 hψS₀_A hψA₀_S hψA₀_1
      hψS₀_eig hψA₀_eig
  -- 1. Exact rank-two decomposition on `ball β₀ δ`
  have hσ_decomp : ∀ t ∈ ball β₀ δ, σ t = c_s t • ψ_s_phys t + c_a t • ℓ_amp t := fun t ht => by
    obtain ⟨_, _, hPs_rk1, hPa_rk1⟩ := hpt_ball t ht
    refine ContinuousLinearMap.ext fun g => ?_
    change ℓ t (dom0Incl ha₀ (Pi_s_dom t g + Pi_amp_dom t g)) = c_s t * ψ_s_phys t g + c_a t * ℓ_amp t g
    rw [map_add, map_add, hPs_rk1 g, hPa_rk1 g, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [c_s, c_a, ℓ_amp]; ring
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  -- 2. Differentiability, exact derivative formula, and continuity of `deriv σ` at `β₀`
  have hd_ψs : HasDerivAt ψ_s_phys (deriv ψ_s_phys β₀) β₀ :=
    ((hψs_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_ℓa : HasDerivAt ℓ_amp (deriv ℓ_amp β₀) β₀ :=
    ((hℓa_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_sum : HasDerivAt (fun t => c_s t • ψ_s_phys t + c_a t • ℓ_amp t)
      ((deriv c_s β₀ • ψ_s_phys β₀ + c_s β₀ • deriv ψ_s_phys β₀) +
        (deriv c_a β₀ • ℓ_amp β₀ + c_a β₀ • deriv ℓ_amp β₀)) β₀ :=
    ((hcs_d.hasDerivAt.fun_smul hd_ψs).fun_add (hca_d.hasDerivAt.fun_smul hd_ℓa)).congr_deriv (by abel)
  have hσ_ev : σ =ᶠ[𝓝 β₀] fun t => c_s t • ψ_s_phys t + c_a t • ℓ_amp t :=
    Filter.mem_of_superset hnhds hσ_decomp
  have hd_σ : HasDerivAt σ
      ((deriv c_s β₀ • ψ_s_phys β₀ + c_s β₀ • deriv ψ_s_phys β₀) +
        (deriv c_a β₀ • ℓ_amp β₀ + c_a β₀ • deriv ℓ_amp β₀)) β₀ :=
    hd_sum.congr_of_eventuallyEq hσ_ev
  have hσ_form : β₀ • deriv σ β₀ =
      (β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀) +
      (β₀ • deriv c_a β₀) • ℓ_amp β₀ + c_a β₀ • (β₀ • deriv ℓ_amp β₀) := by
    rw [hd_σ.deriv, smul_add, smul_add, smul_add, smul_assoc, smul_comm β₀ (c_s β₀),
      smul_assoc, smul_comm β₀ (c_a β₀)]
    abel
  have hσ_dc : ContinuousAt (deriv σ) β₀ := by
    have hd_ev : deriv σ =ᶠ[𝓝 β₀] fun t =>
        (deriv c_s t • ψ_s_phys t + c_s t • deriv ψ_s_phys t) +
        (deriv c_a t • ℓ_amp t + c_a t • deriv ℓ_amp t) := by
      filter_upwards [hnhds] with t ht
      have hℓ_d_t : DifferentiableAt ℝ ℓ t := (hℓ_ball t ht).2.2
      have hφs_d_t : DifferentiableAt ℝ (fun s => dom0Incl ha₀ (φ_s_dom s)) t :=
        (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn hφs_cd).contDiffAt
          (isOpen_ball.mem_nhds ht) |>.differentiableAt one_ne_zero
      have hφa_d_t : DifferentiableAt ℝ (fun s => dom0Incl ha₀ (φ_amp_dom s)) t :=
        (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn hφa_cd).contDiffAt
          (isOpen_ball.mem_nhds ht) |>.differentiableAt one_ne_zero
      have hcs_t : DifferentiableAt ℝ c_s t :=
        (hasDerivAt_clm_apply_clm hℓ_d_t.hasDerivAt hφs_d_t.hasDerivAt).differentiableAt
      have hca_t : DifferentiableAt ℝ c_a t :=
        (hasDerivAt_clm_apply_clm hℓ_d_t.hasDerivAt hφa_d_t.hasDerivAt).differentiableAt
      have hψs_t : DifferentiableAt ℝ ψ_s_phys t :=
        (hψs_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
      have hℓa_t : DifferentiableAt ℝ ℓ_amp t :=
        (hℓa_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
      have hsub_t : σ =ᶠ[𝓝 t] fun s => c_s s • ψ_s_phys s + c_a s • ℓ_amp s :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds ht) hσ_decomp
      exact ((((hcs_t.hasDerivAt.fun_smul hψs_t.hasDerivAt).fun_add
        (hca_t.hasDerivAt.fun_smul hℓa_t.hasDerivAt)).congr_deriv (by abel)).congr_of_eventuallyEq hsub_t).deriv
    have hψs_dc : ContinuousAt (deriv ψ_s_phys) β₀ :=
      continuousAt_deriv_of_contDiffOn_one isOpen_ball hψs_cd (Metric.mem_ball_self hδ)
    have hℓa_dc : ContinuousAt (deriv ℓ_amp) β₀ :=
      continuousAt_deriv_of_contDiffOn_one isOpen_ball hℓa_cd (Metric.mem_ball_self hδ)
    exact (((hcs_dc.smul hd_ψs.continuousAt).add (hcs_d.continuousAt.smul hψs_dc)).add
      ((hca_dc.smul hd_ℓa.continuousAt).add (hca_d.continuousAt.smul hℓa_dc))).congr hd_ev.symm
  -- 3. Bounded dilation extension `σD`
  have hℓa_at' : ℓ_amp β₀ = ψA₀ := hℓa_at
  let σD : H₀ →L[ℂ] ℂ := c_s β₀ • ψS_D + c_a β₀ • ψA_D
  have hσD_eq : ∀ U₁ U₂ : ouDomain ha₀, σ β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = σD (U₁, U₂) := by
    intro U₁ U₂
    rw [hσ_decomp β₀ (Metric.mem_ball_self hδ)]
    change c_s β₀ * ψ_s_phys β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) +
        c_a β₀ * ℓ_amp β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      c_s β₀ * ψS_D (U₁, U₂) + c_a β₀ * ψA_D (U₁, U₂)
    rw [hℓa_at', hDS_eq U₁ U₂, hDA_eq U₁ U₂]
  -- 4. Equation `(pinmodesv4:sigmabound)`
  let A_c : ℝ := C_c * (a₀ + 1) ^ D_c / P_b
  let R : ℝ := C_row * (a₀ + 1) ^ D_row
  let K : ℝ := K_adj * (a₀ + 1) ^ k_adj
  have hAc0 : 0 ≤ A_c := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hcs_tot : ‖c_s β₀‖ + ‖β₀ • deriv c_s β₀‖ ≤ A_c := by
    linarith only [hcS_Pb, norm_nonneg (ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_s_dom β₀)))]
  have hca_tot : ‖c_a β₀‖ + ‖β₀ • deriv c_a β₀‖ ≤ A_c := by
    linarith only [hcA_Pb, norm_nonneg (ℓ β₀ (dom0Incl ha₀ (β₀ • deriv φ_amp_dom β₀)))]
  have hrow_a_bd' : ‖ℓ_amp β₀‖ + ‖β₀ • deriv ℓ_amp β₀‖ ≤ R := by rwa [hℓa_at']
  have hσ_n : ‖σ β₀‖ ≤ 2 * A_c * R := by
    rw [hσ_decomp β₀ (Metric.mem_ball_self hδ)]
    calc ‖c_s β₀ • ψ_s_phys β₀ + c_a β₀ • ℓ_amp β₀‖
        ≤ ‖c_s β₀‖ * ‖ψ_s_phys β₀‖ + ‖c_a β₀‖ * ‖ℓ_amp β₀‖ := by
          simpa only [norm_smul] using norm_add_le (c_s β₀ • ψ_s_phys β₀) (c_a β₀ • ℓ_amp β₀)
      _ ≤ A_c * R + A_c * R := add_le_add
          (mul_le_mul (by linarith only [hcs_tot, norm_nonneg (β₀ • deriv c_s β₀)])
            (by linarith only [hrow_s_bd, norm_nonneg (β₀ • deriv ψ_s_phys β₀)]) (norm_nonneg _) hAc0)
          (mul_le_mul (by linarith only [hca_tot, norm_nonneg (β₀ • deriv c_a β₀)])
            (by linarith only [hrow_a_bd', norm_nonneg (β₀ • deriv ℓ_amp β₀)]) (norm_nonneg _) hAc0)
      _ = 2 * A_c * R := by ring
  have hσD_n : ‖σD‖ ≤ 2 * A_c * K := by
    calc ‖c_s β₀ • ψS_D + c_a β₀ • ψA_D‖
        ≤ ‖c_s β₀‖ * ‖ψS_D‖ + ‖c_a β₀‖ * ‖ψA_D‖ := by
          simpa only [norm_smul] using norm_add_le (c_s β₀ • ψS_D) (c_a β₀ • ψA_D)
      _ ≤ A_c * K + A_c * K := add_le_add
          (mul_le_mul (by linarith only [hcs_tot, norm_nonneg (β₀ • deriv c_s β₀)]) hDS_bd (norm_nonneg _) hAc0)
          (mul_le_mul (by linarith only [hca_tot, norm_nonneg (β₀ • deriv c_a β₀)]) hDA_bd (norm_nonneg _) hAc0)
      _ = 2 * A_c * K := by ring
  have hσdot_n : ‖β₀ • deriv σ β₀‖ ≤ 2 * A_c * R := by
    rw [hσ_form]
    have htri : ‖(β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀) +
        (β₀ • deriv c_a β₀) • ℓ_amp β₀ + c_a β₀ • (β₀ • deriv ℓ_amp β₀)‖ ≤
        ‖β₀ • deriv c_s β₀‖ * ‖ψ_s_phys β₀‖ + ‖c_s β₀‖ * ‖β₀ • deriv ψ_s_phys β₀‖ +
        ‖β₀ • deriv c_a β₀‖ * ‖ℓ_amp β₀‖ + ‖c_a β₀‖ * ‖β₀ • deriv ℓ_amp β₀‖ := by
      have h1 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀) +
        (β₀ • deriv c_a β₀) • ℓ_amp β₀) (c_a β₀ • (β₀ • deriv ℓ_amp β₀))
      have h2 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s_phys β₀ + c_s β₀ • (β₀ • deriv ψ_s_phys β₀))
        ((β₀ • deriv c_a β₀) • ℓ_amp β₀)
      have h3 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s_phys β₀) (c_s β₀ • (β₀ • deriv ψ_s_phys β₀))
      rw [norm_smul (c_a β₀)] at h1
      rw [norm_smul (β₀ • deriv c_a β₀)] at h2
      rw [norm_smul (β₀ • deriv c_s β₀), norm_smul (c_s β₀)] at h3
      linarith only [h1, h2, h3]
    have hs_part : ‖β₀ • deriv c_s β₀‖ * ‖ψ_s_phys β₀‖ + ‖c_s β₀‖ * ‖β₀ • deriv ψ_s_phys β₀‖ ≤ A_c * R :=
      calc _ ≤ (‖c_s β₀‖ + ‖β₀ • deriv c_s β₀‖) * (‖ψ_s_phys β₀‖ + ‖β₀ • deriv ψ_s_phys β₀‖) := by
              nlinarith only [norm_nonneg (c_s β₀), norm_nonneg (β₀ • deriv c_s β₀),
                norm_nonneg (ψ_s_phys β₀), norm_nonneg (β₀ • deriv ψ_s_phys β₀)]
        _ ≤ A_c * R := mul_le_mul hcs_tot hrow_s_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAc0
    have ha_part : ‖β₀ • deriv c_a β₀‖ * ‖ℓ_amp β₀‖ + ‖c_a β₀‖ * ‖β₀ • deriv ℓ_amp β₀‖ ≤ A_c * R :=
      calc _ ≤ (‖c_a β₀‖ + ‖β₀ • deriv c_a β₀‖) * (‖ℓ_amp β₀‖ + ‖β₀ • deriv ℓ_amp β₀‖) := by
              nlinarith only [norm_nonneg (c_a β₀), norm_nonneg (β₀ • deriv c_a β₀),
                norm_nonneg (ℓ_amp β₀), norm_nonneg (β₀ • deriv ℓ_amp β₀)]
        _ ≤ A_c * R := mul_le_mul hca_tot hrow_a_bd' (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAc0
    linarith only [htri, hs_part, ha_part]
  have hbd_Pb : ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b := by
    have hp1 : (a₀ + 1) ^ D_row ≤ (a₀ + 1) ^ (max D_row k_adj) := pow_le_pow_right₀ ha1 (le_max_left _ _)
    have hp2 : (a₀ + 1) ^ k_adj ≤ (a₀ + 1) ^ (max D_row k_adj) := pow_le_pow_right₀ ha1 (le_max_right _ _)
    have hRK : 2 * R + K ≤ (2 * C_row + K_adj) * (a₀ + 1) ^ (max D_row k_adj) := by
      calc 2 * R + K = 2 * C_row * (a₀ + 1) ^ D_row + K_adj * (a₀ + 1) ^ k_adj := by simp only [R, K]; ring
        _ ≤ 2 * C_row * (a₀ + 1) ^ (max D_row k_adj) + K_adj * (a₀ + 1) ^ (max D_row k_adj) :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity)) (mul_le_mul_of_nonneg_left hp2 hKadj0)
        _ = (2 * C_row + K_adj) * (a₀ + 1) ^ (max D_row k_adj) := by ring
    have hCσ_ge : 2 * C_c * (2 * C_row + K_adj) ≤ C_σ := by rw [hCσ_def]; linarith
    calc ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖
        ≤ 2 * A_c * (2 * R + K) := by linarith only [hσ_n, hσD_n, hσdot_n]
      _ ≤ 2 * A_c * ((2 * C_row + K_adj) * (a₀ + 1) ^ (max D_row k_adj)) :=
          mul_le_mul_of_nonneg_left hRK (by positivity)
      _ = 2 * C_c * (2 * C_row + K_adj) * ((a₀ + 1) ^ D_c * (a₀ + 1) ^ (max D_row k_adj)) / P_b := by
          simp only [A_c]; ring
      _ = 2 * C_c * (2 * C_row + K_adj) * (a₀ + 1) ^ D_σ / P_b := by rw [← pow_add, ← hDσ_def]
      _ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCσ_ge (by positivity)) hPb0.le
  have hdiv_Ps : C_σ * (a₀ + 1) ^ D_σ / P_b ≤ 2 * C_σ * (a₀ + 1) ^ D_σ / Ps := by
    rw [div_le_div_iff₀ hPb0 hPs0]
    calc C_σ * (a₀ + 1) ^ D_σ * Ps ≤ C_σ * (a₀ + 1) ^ D_σ * (2 * P_b) :=
          mul_le_mul_of_nonneg_left hPs_le_2Pb (by positivity)
      _ = 2 * C_σ * (a₀ + 1) ^ D_σ * P_b := by ring
  exact ⟨ha₀, δ, Ps, Pi_s_dom, Pi_amp_dom, φ_s_dom, φ_amp_dom, ψ_s_phys, ℓ, σD,
    hδ, hPs0, hPb0, hσ_decomp, hd_σ.differentiableAt, hσ_dc, hσ_form, hσD_eq,
    hbd_Pb, hbd_Pb.trans hdiv_Ps⟩

end PinModesSigma

end ThermoBlowup.Wave2
