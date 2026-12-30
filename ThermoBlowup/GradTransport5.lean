/-
Copyright (c) 2026. All rights reserved.

# Track G, File 5: Duality identity, boundary-barrier bound, test functions, and smooth-coefficient bounds

This file proves the smooth-coefficient versions of Theorem `coldgradv5:theorem`
(paper lines 21285–21470):

1. **`continuousOn_moving_integral` & `smooth_pde_partials`**:
   Continuity of moving-endpoint integrals and 2D Schwarz symmetry (`z_tx = z_xt`) plus partial
   derivative regularity for `ContDiffOn ℝ 3 (Function.uncurry z) U` on an open set `U`.
2. **`duality_identity`**:
   Exact duality identity for `w = z_x` paired against `BackwardAdjoint d s₀ s ζ A ε ψ`,
   using `moving_integral_change_var` (`GradTransport3.lean`) and `integral_eq_sub_of_hasDerivAt_of_le`.
3. **`duality_boundary_bound`**:
   Bounds `|d ∫_{s₀}^s φ_x(t, ζ(t)) w(t, ζ(t)) dt| ≤ H(s) ∫_0^{ζ(s)} ψ(x) barrierJ(s, x) dx`
   via the supersolution `B = H · barrierJ` (`GradTransport1.lean`), `moving_integral_change_var`,
   and the Mean Value Theorem on `E_B(t) + d ∫_{s₀}^t φ_x(r, ζ(r)) H(r) dr`.
4. **Elementary `C¹` polynomial cutoffs (`c1Bump`, `c1Ramp`)**:
   Compactly supported `C¹` Dirac-approximating bump `(1 - t²)²` on `(-1, 1)` (integral `16/15`)
   and `C¹` unit ramp `3 t² - 2 t³` on `[0, 1]`.
5. **`coldgradv5_sup_smooth` & `coldgradv5_L1_smooth`**:
   Smooth-coefficient weighted `L^∞` and `L¹` gradient transport bounds with explicit constants
   `smoothSupConst d k`, `smoothL1Const d k`, linear factor `a s` (`D = 1`), and decay rate
   `c = d / (4 * k)`.
-/
import ThermoBlowup.GradTransport4

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.GradTransport

/-! ### 1. Moving-integral continuity and 2D smooth partial derivatives (Schwarz symmetry) -/

/-- Continuity of the moving-endpoint integral `t ↦ ∫ x in 0..ζ t, f t x` on `[a, b]`. -/
lemma continuousOn_moving_integral {f : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hζc : ContinuousOn ζ (Icc a b))
    (hfc : ContinuousOn (fun p : ℝ × ℝ => f p.1 (ζ p.1 * p.2)) (Icc a b ×ˢ Icc 0 1)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..ζ t, f t x) (Icc a b) := by
  have hrew : EqOn (fun t => ∫ x in (0 : ℝ)..ζ t, f t x)
      (fun t => ζ t * ∫ y in (0 : ℝ)..1, f t (ζ t * y)) (Icc a b) := fun t _ => by
    have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := f t) (c := ζ t)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    exact hcv.symm
  refine ContinuousOn.congr (hζc.mul ?_) hrew
  have hcomp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f p.1 (ζ p.1 * p.2)) (Icc a b ×ˢ Icc 0 1) :=
    hcomp.uniformContinuousOn_of_continuous hfc
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  have hct : ContinuousOn (fun y => f t (ζ t * y)) (Icc 0 1) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => f p.1 (ζ p.1 * p.2)) (f := fun y : ℝ => (t, y))
      hfc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht, hy⟩)
  have hct₀ : ContinuousOn (fun y => f t₀ (ζ t₀ * y)) (Icc 0 1) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => f p.1 (ζ p.1 * p.2)) (f := fun y : ℝ => (t₀, y))
      hfc (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht₀, hy⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (hct.intervalIntegrable_of_Icc zero_le_one) (hct₀.intervalIntegrable_of_Icc zero_le_one)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ε / 2) (f := fun y => f t (ζ t * y) - f t₀ (ζ t₀ * y)) fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      have hyI : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
      have hd : dist (t, y) (t₀, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist
      have h1 := hδu (t, y) ⟨ht, hyI⟩ (t₀, y) ⟨ht₀, hyI⟩ hd
      rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs]
      exact h1.le
  rw [Real.norm_eq_abs] at hbd
  simp only [sub_zero, abs_one, mul_one] at hbd
  linarith [hbd, hε]

/-- Partial derivatives and Schwarz symmetry `z_xt = z_tx` for a `C³` function on an open set `U ⊆ ℝ²`. -/
lemma smooth_pde_partials {z : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U) :
    let zt := fun t x => deriv (fun r => z r x) t
    let zx := fun t x => deriv (z t) x
    let zxx := fun t x => deriv (zx t) x
    let zxxx := fun t x => deriv (zxx t) x
    let zxt := fun t x => deriv (fun r => zx r x) t
    let ztx := fun t x => deriv (zt t) x
    ContinuousOn (Function.uncurry zt) U ∧
    ContinuousOn (Function.uncurry zx) U ∧
    ContinuousOn (Function.uncurry zxx) U ∧
    ContinuousOn (Function.uncurry zxxx) U ∧
    ContinuousOn (Function.uncurry zxt) U ∧
    (∀ p ∈ U, HasDerivAt (fun r => z r p.2) (zt p.1 p.2) p.1) ∧
    (∀ p ∈ U, HasDerivAt (z p.1) (zx p.1 p.2) p.2) ∧
    (∀ p ∈ U, HasDerivAt (zx p.1) (zxx p.1 p.2) p.2) ∧
    (∀ p ∈ U, HasDerivAt (zxx p.1) (zxxx p.1 p.2) p.2) ∧
    (∀ p ∈ U, HasDerivAt (fun r => zx r p.2) (zxt p.1 p.2) p.1) ∧
    (∀ p ∈ U, HasDerivAt (zt p.1) (ztx p.1 p.2) p.2) ∧
    (∀ p ∈ U, zxt p.1 p.2 = ztx p.1 p.2) ∧
    (∀ {ζ : ℝ → ℝ} {t ζ' y : ℝ}, HasDerivAt ζ ζ' t → (t, ζ t * y) ∈ U →
      HasDerivAt (fun r => zx r (ζ r * y)) (zxt t (ζ t * y) + ζ' * y * zxx t (ζ t * y)) t) := by
  intro zt zx zxx zxxx zxt ztx
  set f := Function.uncurry z
  have hf_cd : ∀ p ∈ U, ContDiffAt ℝ 3 f p := fun p hp => hz.contDiffAt (hU.mem_nhds hp)
  have hdt_of : ∀ {g : ℝ → ℝ → ℝ} {p : ℝ × ℝ}, DifferentiableAt ℝ (Function.uncurry g) p →
      HasDerivAt (fun r => g r p.2) (fderiv ℝ (Function.uncurry g) p (1, 0)) p.1 := fun {g} {p} hdiff => by
    have h1 : HasDerivAt (fun r : ℝ => (r, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact hdiff.hasFDerivAt.comp_hasDerivAt p.1 h1
  have hdx_of : ∀ {g : ℝ → ℝ → ℝ} {p : ℝ × ℝ}, DifferentiableAt ℝ (Function.uncurry g) p →
      HasDerivAt (g p.1) (fderiv ℝ (Function.uncurry g) p (0, 1)) p.2 := fun {g} {p} hdiff => by
    have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact hdiff.hasFDerivAt.comp_hasDerivAt p.2 h1
  have hzt_eq : ∀ p ∈ U, zt p.1 p.2 = fderiv ℝ f p (1, 0) := fun p hp =>
    (hdt_of ((hf_cd p hp).differentiableAt (by simp))).deriv
  have hzx_eq : ∀ p ∈ U, zx p.1 p.2 = fderiv ℝ f p (0, 1) := fun p hp =>
    (hdx_of ((hf_cd p hp).differentiableAt (by simp))).deriv
  have hzt_cd : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry zt) p := fun p hp => by
    have h1 : ContDiffAt ℝ 2 (fun q => fderiv ℝ f q (1, 0)) p :=
      ((hf_cd p hp).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzt_eq q hq)
  have hzx_cd : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry zx) p := fun p hp => by
    have h1 : ContDiffAt ℝ 2 (fun q => fderiv ℝ f q (0, 1)) p :=
      ((hf_cd p hp).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzx_eq q hq)
  have hzxx_eq : ∀ p ∈ U, zxx p.1 p.2 = fderiv ℝ (Function.uncurry zx) p (0, 1) := fun p hp =>
    (hdx_of ((hzx_cd p hp).differentiableAt (by simp))).deriv
  have hzxx_cd : ∀ p ∈ U, ContDiffAt ℝ 1 (Function.uncurry zxx) p := fun p hp => by
    have h1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ (Function.uncurry zx) q (0, 1)) p :=
      ((hzx_cd p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzxx_eq q hq)
  have hzxxx_eq : ∀ p ∈ U, zxxx p.1 p.2 = fderiv ℝ (Function.uncurry zxx) p (0, 1) := fun p hp =>
    (hdx_of ((hzxx_cd p hp).differentiableAt (by simp))).deriv
  have hzxxx_c : ∀ p ∈ U, ContinuousAt (Function.uncurry zxxx) p := fun p hp => by
    have h1 : ContDiffAt ℝ 0 (fun q => fderiv ℝ (Function.uncurry zxx) q (0, 1)) p :=
      ((hzxx_cd p hp).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
    exact h1.continuousAt.congr (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => (hzxxx_eq q hq).symm)
  have hzxt_eq : ∀ p ∈ U, zxt p.1 p.2 = fderiv ℝ (Function.uncurry zx) p (1, 0) := fun p hp =>
    (hdt_of ((hzx_cd p hp).differentiableAt (by simp))).deriv
  have hzxt_c : ∀ p ∈ U, ContinuousAt (Function.uncurry zxt) p := fun p hp => by
    have h1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ (Function.uncurry zx) q (1, 0)) p :=
      ((hzx_cd p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.continuousAt.congr (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => (hzxt_eq q hq).symm)
  have hsymm : ∀ p ∈ U, zxt p.1 p.2 = ztx p.1 p.2 := fun p hp => by
    have h2f : DifferentiableAt ℝ (fderiv ℝ f) p :=
      ((hf_cd p hp).fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)
    have hzx_fderiv : HasFDerivAt (Function.uncurry zx)
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ f) p)) p := by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p h2f.hasFDerivAt
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzx_eq q hq)
    have hzt_fderiv : HasFDerivAt (Function.uncurry zt)
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ f) p)) p := by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p h2f.hasFDerivAt
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzt_eq q hq)
    have h1 := (hdt_of ((hzx_cd p hp).differentiableAt (by simp))).deriv
    have h2 := (hdx_of ((hzt_cd p hp).differentiableAt (by simp))).deriv
    rw [show zxt p.1 p.2 = fderiv ℝ (Function.uncurry zx) p (1, 0) from h1,
      show ztx p.1 p.2 = fderiv ℝ (Function.uncurry zt) p (0, 1) from h2,
      hzx_fderiv.fderiv, hzt_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hf_cd p hp).isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  have hstraight : ∀ {ζ : ℝ → ℝ} {t ζ' y : ℝ}, HasDerivAt ζ ζ' t → (t, ζ t * y) ∈ U →
      HasDerivAt (fun r => zx r (ζ r * y)) (zxt t (ζ t * y) + ζ' * y * zxx t (ζ t * y)) t := by
    intro ζ t ζ' y hζd hmem
    have hdiff : DifferentiableAt ℝ (Function.uncurry zx) (t, ζ t * y) :=
      (hzx_cd (t, ζ t * y) hmem).differentiableAt (by simp)
    have hpath : HasDerivAt (fun r : ℝ => (r, ζ r * y)) (1, ζ' * y) t :=
      (hasDerivAt_id' t).prodMk (hζd.mul_const y)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hpath
    refine hcomp.congr_deriv ?_
    have hvec : ((1 : ℝ), ζ' * y) = ((1 : ℝ), (0 : ℝ)) + (ζ' * y) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul, ← hzxt_eq _ hmem, ← hzxx_eq _ hmem]
  refine ⟨fun p hp => (hzt_cd p hp).continuousAt.continuousWithinAt,
    fun p hp => (hzx_cd p hp).continuousAt.continuousWithinAt,
    fun p hp => (hzxx_cd p hp).continuousAt.continuousWithinAt,
    fun p hp => (hzxxx_c p hp).continuousWithinAt,
    fun p hp => (hzxt_c p hp).continuousWithinAt,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    hsymm, hstraight⟩
  · rw [hzt_eq p hp]; exact hdt_of ((hf_cd p hp).differentiableAt (by simp))
  · rw [hzx_eq p hp]; exact hdx_of ((hf_cd p hp).differentiableAt (by simp))
  · rw [hzxx_eq p hp]; exact hdx_of ((hzx_cd p hp).differentiableAt (by simp))
  · rw [hzxxx_eq p hp]; exact hdx_of ((hzxx_cd p hp).differentiableAt (by simp))
  · rw [hzxt_eq p hp]; exact hdt_of ((hzx_cd p hp).differentiableAt (by simp))
  · have h := hdx_of ((hzt_cd p hp).differentiableAt (by simp))
    rwa [← h.deriv] at h

/-! ### 2. Exact duality identity for `w = z_x` -/

/-- **Exact duality identity**: pairing `w = z_x` against a classical backward adjoint `φ`
on `[s₀, s] × [0, ζ(t)]` transfers the spatial derivative onto `φ_x`, eliminating `∂_x G`. -/
theorem duality_identity {d s₀ s : ℝ} {ζ A ε ψ : ℝ → ℝ} {z G : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hζ : ContDiff ℝ 1 ζ) (hA : Continuous A) (hε : Continuous ε)
    (hζlo : ∀ t ∈ Icc s₀ s, 0 < ζ t)
    (hU : IsOpen U) (hsub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U)
    (hw0 : ∀ t ∈ Icc s₀ s, deriv (z t) 0 = 0)
    (hG : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x) :
    (∫ x in (0 : ℝ)..ζ s, ψ x * deriv (z s) x) =
      (∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * deriv (z s₀) x) -
      d * (∫ t in s₀..s, adj.φx t (ζ t) * deriv (z t) (ζ t)) -
      (∫ t in s₀..s, ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) ∧
    IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) volume s₀ s := by
  have hs_lt : s₀ < s := adj.hs_lt
  obtain ⟨hzt_c, hzx_c, hzxx_c, hzxxx_c, hzxt_c, hzt_d, hzx_d, hzxx_d, hzxxx_d, hzxt_d, hzt_dx,
    hsymm, hstraight_w⟩ := smooth_pde_partials hU hz
  set zt : ℝ → ℝ → ℝ := fun t x => deriv (fun r => z r x) t
  set w : ℝ → ℝ → ℝ := fun t x => deriv (z t) x
  set wx : ℝ → ℝ → ℝ := fun t x => deriv (w t) x
  set wxx : ℝ → ℝ → ℝ := fun t x => deriv (wx t) x
  set wt : ℝ → ℝ → ℝ := fun t x => deriv (fun r => w r x) t
  set Geq : ℝ → ℝ → ℝ := fun t x => zt t x - d * wx t x + A t * x * w t x - ε t * z t x
  have hG_eq : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t), G t x = Geq t x := hG
  have hreg_map : ∀ {S : Set ℝ}, S ⊆ Icc s₀ s →
      MapsTo (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) (S ×ˢ Icc 0 1)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s ∧ q.2 ∈ Icc 0 (ζ q.1)} := fun hS p hp => by
    have hζp : 0 < ζ p.1 := hζlo p.1 (hS hp.1)
    exact ⟨hS hp.1, mul_nonneg hζp.le hp.2.1, by nlinarith [hp.2.2]⟩
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) :=
    continuous_fst.prodMk ((hζ.continuous.comp continuous_fst).mul continuous_snd)
  -- Continuity of `E(t) = ∫_0^{ζ t} φ(t, x) w(t, x) dx` on `[s₀, s]`
  have hφw_c : ContinuousOn (fun p : ℝ × ℝ => adj.φ p.1 (ζ p.1 * p.2) * w p.1 (ζ p.1 * p.2))
      (Icc s₀ s ×ˢ Icc 0 1) := by
    have h1 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
      adj.hφ_cont hmap_cont.continuousOn (hreg_map Subset.rfl)
    have h2 := ContinuousOn.comp (g := Function.uncurry w) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
      hzx_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map Subset.rfl hp))
    exact h1.mul h2
  have hE_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φ t x * w t x) (Icc s₀ s) :=
    continuousOn_moving_integral hs_lt.le hζ.continuous.continuousOn hφw_c
  -- Continuity of the forcing integral `t ↦ ∫_0^{ζ t} φx(t, x) G(t, x) dx` on `[s₀, s]`
  have hGeq_c : ContinuousOn (Function.uncurry Geq) U := by
    have hzc : ContinuousOn (Function.uncurry z) U := hz.continuousOn
    have hAc : ContinuousOn (fun p : ℝ × ℝ => A p.1) U := (hA.comp continuous_fst).continuousOn
    have hεc : ContinuousOn (fun p : ℝ × ℝ => ε p.1) U := (hε.comp continuous_fst).continuousOn
    exact (((hzt_c.sub (continuousOn_const.mul hzxx_c)).add
      ((hAc.mul continuousOn_snd).mul hzx_c)).sub (hεc.mul hzc))
  have hφxG_c : ContinuousOn (fun p : ℝ × ℝ => adj.φx p.1 (ζ p.1 * p.2) * Geq p.1 (ζ p.1 * p.2))
      (Icc s₀ s ×ˢ Icc 0 1) := by
    have h1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
      adj.hφx_cont hmap_cont.continuousOn (hreg_map Subset.rfl)
    have h2 := ContinuousOn.comp (g := Function.uncurry Geq) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
      hGeq_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map Subset.rfl hp))
    exact h1.mul h2
  have hForce_eq : EqOn (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x)
      (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φx t x * Geq t x) (Icc s₀ s) := fun t ht => by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (hζlo t ht).le] at hx
    rw [hG_eq t ht x hx]
  have hForce_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) (Icc s₀ s) :=
    (continuousOn_moving_integral hs_lt.le hζ.continuous.continuousOn hφxG_c).congr hForce_eq
  have hForce_int : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) volume s₀ s :=
    hForce_cont.intervalIntegrable_of_Icc hs_lt.le
  -- Continuity of the boundary term `t ↦ -d * φx(t, ζ t) * w(t, ζ t)` on `[s₀, s]`
  have hBdry_cont : ContinuousOn (fun t => -d * adj.φx t (ζ t) * w t (ζ t)) (Icc s₀ s) := by
    have hmapζ : ContinuousOn (fun t => (t, ζ t)) (Icc s₀ s) :=
      continuousOn_id.prodMk hζ.continuous.continuousOn
    have h1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun t => (t, ζ t))
      adj.hφx_cont hmapζ (fun t ht => ⟨ht, (hζlo t ht).le, le_rfl⟩)
    have h2 := ContinuousOn.comp (g := Function.uncurry w) (f := fun t => (t, ζ t))
      hzx_c hmapζ (fun t ht => hsub ⟨ht, (hζlo t ht).le, le_rfl⟩)
    exact (continuousOn_const.mul h1).mul h2
  -- Pointwise derivative of `E(t)` for every `t ∈ (s₀, s)`
  have hE_deriv : ∀ t ∈ Ioo s₀ s,
      HasDerivAt (fun r => ∫ x in (0 : ℝ)..ζ r, adj.φ r x * w r x)
        (-d * adj.φx t (ζ t) * w t (ζ t) - ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) t := by
    intro t ht
    have htI : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
    have htco : t ∈ Ico s₀ s := ⟨ht.1.le, ht.2⟩
    have hζt : 0 < ζ t := hζlo t htI
    have hsub_oo : Ioo s₀ s ⊆ Icc s₀ s := Ioo_subset_Icc_self
    have hreg_co : MapsTo (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1)
        {q : ℝ × ℝ | q.1 ∈ Ico s₀ s ∧ q.2 ∈ Icc 0 (ζ q.1)} := fun p hp => by
      have hζp : 0 < ζ p.1 := hζlo p.1 (hsub_oo hp.1)
      exact ⟨⟨hp.1.1.le, hp.1.2⟩, mul_nonneg hζp.le hp.2.1, by nlinarith [hp.2.2]⟩
    have hgt_c : ContinuousOn
        (fun p : ℝ × ℝ => adj.φt p.1 (ζ p.1 * p.2) * w p.1 (ζ p.1 * p.2) +
          adj.φ p.1 (ζ p.1 * p.2) * wt p.1 (ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1) := by
      have h1 := ContinuousOn.comp (g := Function.uncurry adj.φt) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφt_cont hmap_cont.continuousOn hreg_co
      have h2 := ContinuousOn.comp (g := Function.uncurry w) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        hzx_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map hsub_oo hp))
      have h3 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφ_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      have h4 := ContinuousOn.comp (g := Function.uncurry wt) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        hzxt_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map hsub_oo hp))
      exact (h1.mul h2).add (h3.mul h4)
    have hgx_c : ContinuousOn
        (fun p : ℝ × ℝ => adj.φx p.1 (ζ p.1 * p.2) * w p.1 (ζ p.1 * p.2) +
          adj.φ p.1 (ζ p.1 * p.2) * wx p.1 (ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1) := by
      have h1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφx_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      have h2 := ContinuousOn.comp (g := Function.uncurry w) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        hzx_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map hsub_oo hp))
      have h3 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφ_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      have h4 := ContinuousOn.comp (g := Function.uncurry wx) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        hzxx_c hmap_cont.continuousOn (fun p hp => hsub (hreg_map hsub_oo hp))
      exact (h1.mul h2).add (h3.mul h4)
    have hleib := moving_integral_change_var
      (g := fun r x => adj.φ r x * w r x)
      (gt := fun r x => adj.φt r x * w r x + adj.φ r x * wt r x)
      (gx := fun r x => adj.φx r x * w r x + adj.φ r x * wx r x)
      (ζ := ζ) (ζs := deriv ζ) ht (fun r hr => hζlo r (hsub_oo hr))
      (fun r _ => (hζ.differentiable one_ne_zero r).hasDerivAt)
      (hζ.continuous_deriv le_rfl).continuousOn
      (hφw_c.mono (prod_mono hsub_oo Subset.rfl)) hgt_c hgx_c
      (fun y hy => (adj.hφ_dx t htI (ζ t * y)).mul
        (hzxx_d (t, ζ t * y) (hsub ⟨htI, mul_nonneg hζt.le hy.1, by nlinarith [hy.2]⟩)))
      (fun r hr y hy => by
        have h1 := adj.hφ_dt_straight r hr y hy
        have hmem : (r, ζ r * y) ∈ U := hsub ⟨hsub_oo hr, mul_nonneg (hζlo r (hsub_oo hr)).le hy.1,
          by nlinarith [hζlo r (hsub_oo hr), hy.2]⟩
        have h2 := hstraight_w ((hζ.differentiable one_ne_zero r).hasDerivAt) hmem
        refine (h1.mul h2).congr_deriv ?_; ring)
    refine hleib.congr_deriv ?_
    rw [(adj.hφ_bdry t htI).2, zero_mul, mul_zero, add_zero]
    -- Evaluate spatial integral via FTC on the exact flux
    set Flux : ℝ → ℝ := fun x =>
      d * adj.φ t x * wx t x - d * adj.φx t x * w t x - A t * x * adj.φ t x * w t x +
        adj.φ t x * Geq t x
    have hFlux_d : ∀ x ∈ uIcc (0 : ℝ) (ζ t),
        HasDerivAt Flux (adj.φt t x * w t x + adj.φ t x * wt t x + adj.φx t x * Geq t x) x := by
      intro x hx
      rw [uIcc_of_le hζt.le] at hx
      have hp : (t, x) ∈ U := hsub ⟨htI, hx⟩
      have hφ1 := adj.hφ_dx t htI x
      have hφ2 := adj.hφ_dxx t htco x
      have hpde := (adj.hφ_dt t htco x hx).2
      have hG_dx : HasDerivAt (Geq t)
          (wt t x - d * wxx t x + A t * (w t x + x * wx t x) - ε t * w t x) x := by
        have h1 := hzt_dx (t, x) hp
        rw [← hsymm (t, x) hp] at h1
        have h2 := (hzxxx_d (t, x) hp).const_mul d
        have h3 := (((hasDerivAt_id' x).const_mul (A t)).fun_mul (hzxx_d (t, x) hp))
        have h4 := (hzx_d (t, x) hp).const_mul (ε t)
        refine (((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_deriv ?_; ring
      have hT1 := (hφ1.const_mul d).fun_mul (hzxxx_d (t, x) hp)
      have hT2 := (hφ2.const_mul d).fun_mul (hzxx_d (t, x) hp)
      have hT3 := (((hasDerivAt_id' x).const_mul (A t)).fun_mul hφ1).fun_mul (hzxx_d (t, x) hp)
      have hT4 := hφ1.fun_mul hG_dx
      refine (((hT1.fun_sub hT2).fun_sub hT3).fun_add hT4).congr_deriv ?_
      linear_combination -(w t x) * hpde
    have hline_c : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζ t)) :=
      continuousOn_const.prodMk continuousOn_id
    have hc1 : ContinuousOn (fun x => adj.φt t x * w t x + adj.φ t x * wt t x) (Icc 0 (ζ t)) := by
      have ha1 := ContinuousOn.comp (g := Function.uncurry adj.φt) (f := fun x : ℝ => (t, x))
        adj.hφt_cont hline_c (fun x hx => ⟨htco, hx⟩)
      have ha2 := ContinuousOn.comp (g := Function.uncurry w) (f := fun x : ℝ => (t, x))
        hzx_c hline_c (fun x hx => hsub ⟨htI, hx⟩)
      have ha3 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun x : ℝ => (t, x))
        adj.hφ_cont hline_c (fun x hx => ⟨htI, hx⟩)
      have ha4 := ContinuousOn.comp (g := Function.uncurry wt) (f := fun x : ℝ => (t, x))
        hzxt_c hline_c (fun x hx => hsub ⟨htI, hx⟩)
      exact (ha1.mul ha2).add (ha3.mul ha4)
    have hc2 : ContinuousOn (fun x => adj.φx t x * Geq t x) (Icc 0 (ζ t)) := by
      have hb1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun x : ℝ => (t, x))
        adj.hφx_cont hline_c (fun x hx => ⟨htI, hx⟩)
      have hb2 := ContinuousOn.comp (g := Function.uncurry Geq) (f := fun x : ℝ => (t, x))
        hGeq_c hline_c (fun x hx => hsub ⟨htI, hx⟩)
      exact hb1.mul hb2
    have hInt1 : IntervalIntegrable (fun x => adj.φt t x * w t x + adj.φ t x * wt t x) volume 0 (ζ t) :=
      hc1.intervalIntegrable_of_Icc hζt.le
    have hIntGeq : IntervalIntegrable (fun x => adj.φx t x * Geq t x) volume 0 (ζ t) :=
      hc2.intervalIntegrable_of_Icc hζt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFlux_d (hInt1.add hIntGeq)
    have hFlux0 : Flux 0 = 0 := by
      have hwt0 : w t 0 = 0 := hw0 t htI
      simp only [Flux, (adj.hφ_bdry t htI).1, hwt0, mul_zero, zero_mul, sub_zero, add_zero]
    have hFlux1 : Flux (ζ t) = -d * adj.φx t (ζ t) * w t (ζ t) := by
      simp only [Flux, (adj.hφ_bdry t htI).2, mul_zero, zero_mul, zero_sub, sub_zero, add_zero]
      ring
    rw [intervalIntegral.integral_add hInt1 hIntGeq, hFlux1, hFlux0, sub_zero] at hftc
    have hGcongr : (∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x) =
        ∫ x in (0 : ℝ)..ζ t, adj.φx t x * Geq t x :=
      hForce_eq htI
    rw [hGcongr]
    linarith [hftc]
  -- Integrate `E'` from `s₀` to `s` via `integral_eq_sub_of_hasDerivAt_of_le`
  have hFTC_t := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_lt.le hE_cont hE_deriv
    ((hBdry_cont.intervalIntegrable_of_Icc hs_lt.le).sub hForce_int)
  rw [intervalIntegral.integral_sub (hBdry_cont.intervalIntegrable_of_Icc hs_lt.le) hForce_int] at hFTC_t
  have hBdry_mul : (∫ t in s₀..s, -d * adj.φx t (ζ t) * w t (ζ t)) =
      -d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hBdry_mul] at hFTC_t
  have hEs : (∫ x in (0 : ℝ)..ζ s, adj.φ s x * w s x) = ∫ x in (0 : ℝ)..ζ s, ψ x * w s x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (hζlo s ⟨hs_lt.le, le_rfl⟩).le] at hx
    rw [adj.hφ_term x hx]
  rw [hEs] at hFTC_t
  exact ⟨by linarith [hFTC_t], hForce_int⟩

/-! ### 3. Boundary-trace bound via the barrier `H · barrierJ` -/

/-- Auxiliary integral `K(α, x) = ∫_0^x (y²/(2d)) exp(-α y²/(2d)) dy` appearing in `∂_t barrierI`. -/
noncomputable def barrierK (d α x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))

/-- Joint continuity of `barrierK d` on `ℝ × ℝ`. -/
lemma barrierK_continuous (d : ℝ) : Continuous (Function.uncurry (barrierK d)) := by
  have hrew : Function.uncurry (barrierK d) = fun p : ℝ × ℝ =>
      p.2 * ∫ u in (0 : ℝ)..1, ((p.2 * u) ^ 2 / (2 * d)) * Real.exp (-(p.1 * (p.2 * u) ^ 2 / (2 * d))) := by
    ext ⟨α, x⟩
    unfold Function.uncurry barrierK
    have hcv := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun y => (y ^ 2 / (2 * d)) * Real.exp (-(α * y ^ 2 / (2 * d)))) (c := x)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcv
    exact hcv.symm
  rw [hrew]
  refine continuous_snd.mul (continuous_iff_continuousAt.mpr fun p₀ => ?_)
  set K : Set ((ℝ × ℝ) × ℝ) := (Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)) ×ˢ Icc 0 1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  set H : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    ((q.1.2 * q.2) ^ 2 / (2 * d)) * Real.exp (-(q.1.1 * (q.1.2 * q.2) ^ 2 / (2 * d)))
  have hHc : Continuous H := by unfold H; fun_prop
  have huc : UniformContinuousOn H K := hK.uniformContinuousOn_of_continuous hHc.continuousOn
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ one_pos, fun p hp => ?_⟩
  have hp1 : dist p p₀ < δ := lt_of_lt_of_le hp (min_le_left _ _)
  have hp2 : dist p p₀ < 1 := lt_of_lt_of_le hp (min_le_right _ _)
  have hpK : p ∈ Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1) := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp2
    exact ⟨⟨by linarith [(abs_lt.mp hp2.1).1], by linarith [(abs_lt.mp hp2.1).2]⟩,
      ⟨by linarith [(abs_lt.mp hp2.2).1], by linarith [(abs_lt.mp hp2.2).2]⟩⟩
  have hp0K : p₀ ∈ Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hct : Continuous (fun u => H (p, u)) := hHc.comp (continuous_const.prodMk continuous_id)
  have hct₀ : Continuous (fun u => H (p₀, u)) := hHc.comp (continuous_const.prodMk continuous_id)
  rw [Real.dist_eq]
  change |(∫ u in (0 : ℝ)..1, H (p, u)) - ∫ u in (0 : ℝ)..1, H (p₀, u)| < ε
  rw [← intervalIntegral.integral_sub (hct.intervalIntegrable 0 1) (hct₀.intervalIntegrable 0 1)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ε / 2) (f := fun u => H (p, u) - H (p₀, u)) fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have huI : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
      have hd : dist (p, u) (p₀, u) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp1
      have h1 := hδu (p, u) ⟨hpK, huI⟩ (p₀, u) ⟨hp0K, huI⟩ hd
      rw [Real.dist_eq] at h1; rw [Real.norm_eq_abs]; exact h1.le
  rw [Real.norm_eq_abs] at hbd
  simp only [sub_zero, abs_one, mul_one] at hbd
  linarith [hbd, hε]

/-- At the right boundary `x = ζ t`, a nonnegative adjoint vanishing at `ζ t` has `φ_x(t, ζ t) ≤ 0`. -/
lemma adj_φx_right_nonpos {d s₀ s : ℝ} {ζ A ε ψ : ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    {t : ℝ} (ht : t ∈ Icc s₀ s) (hζpos : 0 < ζ t) :
    adj.φx t (ζ t) ≤ 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (adj.hφ_dx t ht (ζ t))
  have hleft : Tendsto (slope (adj.φ t) (ζ t)) (𝓝[<] (ζ t)) (𝓝 (adj.φx t (ζ t))) :=
    hslope.mono_left (nhdsWithin_mono (ζ t) fun x hx => ne_of_lt hx)
  refine le_of_tendsto hleft ?_
  have hmem : Ioo 0 (ζ t) ∈ 𝓝[<] (ζ t) := Ioo_mem_nhdsLT hζpos
  filter_upwards [hmem] with x hx
  rw [slope_def_field, (adj.hφ_bdry t ht).2, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (adj.hφ_nonneg t ht x ⟨hx.1.le, hx.2.le⟩) (sub_neg.mpr hx.2).le

/-- Explicit partial derivatives `barrierJx`, `barrierJt`, `barrierJxx` of `barrierJ d a ζ`. -/
private noncomputable def barrierId (d αv αv' x x' : ℝ) : ℝ :=
  (αv' * x ^ 2 / (2 * d) + αv * x * x' / d) * barrierI d αv x -
    αv' * Real.exp (αv * x ^ 2 / (2 * d)) * barrierK d αv x + x'

private noncomputable def barrierJx (d : ℝ) (a ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (barrierAlpha a t * x / d * barrierI d (barrierAlpha a t) x + 1) /
    barrierI d (barrierAlpha a t) (ζ t)

private noncomputable def barrierJt (d : ℝ) (a ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  let αv := barrierAlpha a t
  let αv' := (1 + (a t)⁻¹ ^ 2) * deriv a t
  (barrierId d αv αv' x 0 * barrierI d αv (ζ t) -
    barrierI d αv x * barrierId d αv αv' (ζ t) (deriv ζ t)) /
    (barrierI d αv (ζ t)) ^ 2

private noncomputable def barrierJxx (d : ℝ) (a ζ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (barrierAlpha a t * x * barrierJx d a ζ t x + barrierAlpha a t * barrierJ d a ζ t x) / d

/-- Continuity of `barrierJ`, `barrierJx`, `barrierJt`, `barrierJxx` on straightened coordinates. -/
private lemma barrierJ_straight_cont {d s₀ s : ℝ} {a ζ : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ)
    (hapos : ∀ t ∈ Icc s₀ s, 0 < a t) (hζpos : ∀ t ∈ Icc s₀ s, 0 < ζ t) :
    ContinuousOn (fun p : ℝ × ℝ => barrierJ d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => barrierJx d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => barrierJt d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc s₀ s, Continuous (barrierJt d a ζ t) ∧ Continuous (barrierJx d a ζ t) ∧
      Continuous (barrierJ d a ζ t) ∧ Continuous (barrierJxx d a ζ t)) := by
  have hIζ_pos : ∀ t ∈ Icc s₀ s, 0 < barrierI d (barrierAlpha a t) (ζ t) := fun t ht =>
    barrierI_pos (hζpos t ht)
  have hαc : ContinuousOn (barrierAlpha a) (Icc s₀ s) :=
    ha.continuous.continuousOn.sub (ha.continuous.continuousOn.inv₀ fun t ht => (hapos t ht).ne')
  have hα'c : ContinuousOn (fun t => (1 + (a t)⁻¹ ^ 2) * deriv a t) (Icc s₀ s) :=
    (continuousOn_const.add ((ha.continuous.continuousOn.inv₀ fun t ht => (hapos t ht).ne').pow 2)).mul
      (ha.continuous_deriv le_rfl).continuousOn
  have hαp : ContinuousOn (fun p : ℝ × ℝ => barrierAlpha a p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    hαc.comp continuousOn_fst (fun _ hp => hp.1)
  have hα'p : ContinuousOn (fun p : ℝ × ℝ => (1 + (a p.1)⁻¹ ^ 2) * deriv a p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    hα'c.comp continuousOn_fst (fun _ hp => hp.1)
  have hζp : ContinuousOn (fun p : ℝ × ℝ => ζ p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    (hζ.continuous.comp continuous_fst).continuousOn
  have hζ'p : ContinuousOn (fun p : ℝ × ℝ => deriv ζ p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    ((hζ.continuous_deriv le_rfl).comp continuous_fst).continuousOn
  have hxp : ContinuousOn (fun p : ℝ × ℝ => ζ p.1 * p.2) (Icc s₀ s ×ˢ Icc 0 1) :=
    hζp.mul continuousOn_snd
  have hInum : ContinuousOn (fun p : ℝ × ℝ => barrierI d (barrierAlpha a p.1) (ζ p.1 * p.2))
      (Icc s₀ s ×ˢ Icc 0 1) :=
    Continuous.comp_continuousOn (g := Function.uncurry (barrierI d))
      (f := fun p : ℝ × ℝ => (barrierAlpha a p.1, ζ p.1 * p.2))
      (barrierI_continuous d) (hαp.prodMk hxp)
  have hIden : ContinuousOn (fun p : ℝ × ℝ => barrierI d (barrierAlpha a p.1) (ζ p.1))
      (Icc s₀ s ×ˢ Icc 0 1) :=
    Continuous.comp_continuousOn (g := Function.uncurry (barrierI d))
      (f := fun p : ℝ × ℝ => (barrierAlpha a p.1, ζ p.1))
      (barrierI_continuous d) (hαp.prodMk hζp)
  have hKnum : ContinuousOn (fun p : ℝ × ℝ => barrierK d (barrierAlpha a p.1) (ζ p.1 * p.2))
      (Icc s₀ s ×ˢ Icc 0 1) :=
    Continuous.comp_continuousOn (g := Function.uncurry (barrierK d))
      (f := fun p : ℝ × ℝ => (barrierAlpha a p.1, ζ p.1 * p.2))
      (barrierK_continuous d) (hαp.prodMk hxp)
  have hKden : ContinuousOn (fun p : ℝ × ℝ => barrierK d (barrierAlpha a p.1) (ζ p.1))
      (Icc s₀ s ×ˢ Icc 0 1) :=
    Continuous.comp_continuousOn (g := Function.uncurry (barrierK d))
      (f := fun p : ℝ × ℝ => (barrierAlpha a p.1, ζ p.1))
      (barrierK_continuous d) (hαp.prodMk hζp)
  have hJc : ContinuousOn (fun p : ℝ × ℝ => barrierJ d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) := by
    unfold barrierJ
    exact hInum.div hIden fun p hp => (hIζ_pos p.1 hp.1).ne'
  have hJxc : ContinuousOn (fun p : ℝ × ℝ => barrierJx d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) := by
    unfold barrierJx
    exact ((((hαp.mul hxp).div_const d).mul hInum).add continuousOn_const).div
      hIden fun p hp => (hIζ_pos p.1 hp.1).ne'
  have hJtc : ContinuousOn (fun p : ℝ × ℝ => barrierJt d a ζ p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) := by
    have hId1 : ContinuousOn (fun p : ℝ × ℝ =>
        barrierId d (barrierAlpha a p.1) ((1 + (a p.1)⁻¹ ^ 2) * deriv a p.1) (ζ p.1 * p.2) 0)
        (Icc s₀ s ×ˢ Icc 0 1) := by
      unfold barrierId
      have hE : ContinuousOn (fun p : ℝ × ℝ => Real.exp (barrierAlpha a p.1 * (ζ p.1 * p.2) ^ 2 / (2 * d)))
          (Icc s₀ s ×ˢ Icc 0 1) :=
        Real.continuous_exp.comp_continuousOn ((hαp.mul (hxp.pow 2)).div_const (2 * d))
      have hA1 : ContinuousOn (fun p : ℝ × ℝ =>
          ((1 + (a p.1)⁻¹ ^ 2) * deriv a p.1 * (ζ p.1 * p.2) ^ 2 / (2 * d) +
            barrierAlpha a p.1 * (ζ p.1 * p.2) * 0 / d) *
          barrierI d (barrierAlpha a p.1) (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) :=
        (((hα'p.mul (hxp.pow 2)).div_const (2 * d)).add
          (((hαp.mul hxp).mul (continuousOn_const (c := (0 : ℝ)))).div_const d)).mul hInum
      have hA2 : ContinuousOn (fun p : ℝ × ℝ =>
          (1 + (a p.1)⁻¹ ^ 2) * deriv a p.1 *
            Real.exp (barrierAlpha a p.1 * (ζ p.1 * p.2) ^ 2 / (2 * d)) *
            barrierK d (barrierAlpha a p.1) (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) :=
        (hα'p.mul hE).mul hKnum
      exact (hA1.sub hA2).add (continuousOn_const (c := (0 : ℝ)))
    have hId2 : ContinuousOn (fun p : ℝ × ℝ =>
        barrierId d (barrierAlpha a p.1) ((1 + (a p.1)⁻¹ ^ 2) * deriv a p.1) (ζ p.1) (deriv ζ p.1))
        (Icc s₀ s ×ˢ Icc 0 1) := by
      unfold barrierId
      have hE : ContinuousOn (fun p : ℝ × ℝ => Real.exp (barrierAlpha a p.1 * (ζ p.1) ^ 2 / (2 * d)))
          (Icc s₀ s ×ˢ Icc 0 1) :=
        Real.continuous_exp.comp_continuousOn ((hαp.mul (hζp.pow 2)).div_const (2 * d))
      have hB1 : ContinuousOn (fun p : ℝ × ℝ =>
          ((1 + (a p.1)⁻¹ ^ 2) * deriv a p.1 * (ζ p.1) ^ 2 / (2 * d) +
            barrierAlpha a p.1 * ζ p.1 * deriv ζ p.1 / d) *
          barrierI d (barrierAlpha a p.1) (ζ p.1)) (Icc s₀ s ×ˢ Icc 0 1) :=
        (((hα'p.mul (hζp.pow 2)).div_const (2 * d)).add
          (((hαp.mul hζp).mul hζ'p).div_const d)).mul hIden
      have hB2 : ContinuousOn (fun p : ℝ × ℝ =>
          (1 + (a p.1)⁻¹ ^ 2) * deriv a p.1 *
            Real.exp (barrierAlpha a p.1 * (ζ p.1) ^ 2 / (2 * d)) *
            barrierK d (barrierAlpha a p.1) (ζ p.1)) (Icc s₀ s ×ˢ Icc 0 1) :=
        (hα'p.mul hE).mul hKden
      exact (hB1.sub hB2).add hζ'p
    unfold barrierJt
    dsimp only
    exact ((hId1.mul hIden).sub (hInum.mul hId2)).div (hIden.pow 2)
      fun p hp => pow_ne_zero 2 (hIζ_pos p.1 hp.1).ne'
  have hslice_c : ∀ t ∈ Icc s₀ s, Continuous (barrierJt d a ζ t) ∧ Continuous (barrierJx d a ζ t) ∧
      Continuous (barrierJ d a ζ t) ∧ Continuous (barrierJxx d a ζ t) := by
    intro t _
    have hIc : Continuous (barrierI d (barrierAlpha a t)) :=
      Continuous.comp (g := Function.uncurry (barrierI d))
        (f := fun x : ℝ => (barrierAlpha a t, x)) (barrierI_continuous d)
        (continuous_const.prodMk continuous_id)
    have hKc : Continuous (barrierK d (barrierAlpha a t)) :=
      Continuous.comp (g := Function.uncurry (barrierK d))
        (f := fun x : ℝ => (barrierAlpha a t, x)) (barrierK_continuous d)
        (continuous_const.prodMk continuous_id)
    have hJc1 : Continuous (barrierJ d a ζ t) := by
      unfold barrierJ; exact hIc.div_const _
    have hJxc1 : Continuous (barrierJx d a ζ t) := by
      unfold barrierJx
      exact ((((continuous_const.mul continuous_id).div_const d).mul hIc).add continuous_const).div_const _
    have hJxxc1 : Continuous (barrierJxx d a ζ t) := by
      unfold barrierJxx
      exact (((continuous_const.mul continuous_id).mul hJxc1).add (continuous_const.mul hJc1)).div_const d
    have hJtc1 : Continuous (barrierJt d a ζ t) := by
      unfold barrierJt
      dsimp only
      set αv := barrierAlpha a t
      set αv' := (1 + (a t)⁻¹ ^ 2) * deriv a t
      have h1 : Continuous fun x : ℝ =>
          (αv' * x ^ 2 / (2 * d) + αv * x * 0 / d) * barrierI d αv x :=
        (by fun_prop : Continuous fun x : ℝ => αv' * x ^ 2 / (2 * d) + αv * x * 0 / d).mul hIc
      have h2 : Continuous fun x : ℝ => αv' * Real.exp (αv * x ^ 2 / (2 * d)) * barrierK d αv x :=
        (by fun_prop : Continuous fun x : ℝ => αv' * Real.exp (αv * x ^ 2 / (2 * d))).mul hKc
      have h3 : Continuous fun x : ℝ => barrierId d αv αv' x 0 := by
        unfold barrierId
        exact (h1.sub h2).add (continuous_const (y := (0 : ℝ)))
      exact ((h3.mul_const (barrierI d αv (ζ t))).sub
        (hIc.mul_const (barrierId d αv αv' (ζ t) (deriv ζ t)))).div_const _
    exact ⟨hJtc1, hJxc1, hJc1, hJxxc1⟩
  exact ⟨hJc, hJxc, hJtc, hslice_c⟩

/-- Exact partial and straightened derivatives of `barrierJ`. -/
private lemma barrierJ_straight_deriv {d s₀ s : ℝ} {a ζ : ℝ → ℝ}
    (hd : 0 < d) (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ)
    (hapos : ∀ t ∈ Icc s₀ s, 0 < a t) (hζpos : ∀ t ∈ Icc s₀ s, 0 < ζ t) :
    (∀ t x, HasDerivAt (barrierJ d a ζ t) (barrierJx d a ζ t x) x) ∧
    (∀ t x, HasDerivAt (barrierJx d a ζ t) (barrierJxx d a ζ t x) x) ∧
    (∀ t ∈ Icc s₀ s, ∀ x, HasDerivAt (fun r => barrierJ d a ζ r x) (barrierJt d a ζ t x) t) ∧
    (∀ t ∈ Icc s₀ s, ∀ y,
      HasDerivAt (fun r => barrierJ d a ζ r (ζ r * y))
        (barrierJt d a ζ t (ζ t * y) + deriv ζ t * y * barrierJx d a ζ t (ζ t * y)) t) := by
  have hIζ_pos : ∀ t ∈ Icc s₀ s, 0 < barrierI d (barrierAlpha a t) (ζ t) := fun t ht =>
    barrierI_pos (hζpos t ht)
  have hJx_d : ∀ t x, HasDerivAt (barrierJ d a ζ t) (barrierJx d a ζ t x) x :=
    fun t x => barrierJ_hasDerivAt_x hd.ne' a ζ t x
  have hJxx_d : ∀ t x, HasDerivAt (barrierJx d a ζ t) (barrierJxx d a ζ t x) x := by
    intro t x
    have h1 := barrierJ_hasDerivAt_xx hd.ne' a ζ t x
    refine h1.congr_deriv ?_
    unfold barrierJxx barrierJx barrierJ
    set Ix := barrierI d (barrierAlpha a t) x
    set Iζ := barrierI d (barrierAlpha a t) (ζ t)
    set αv := barrierAlpha a t
    have hdne : d ≠ 0 := hd.ne'
    ring
  have hJt_d : ∀ t ∈ Icc s₀ s, ∀ x, HasDerivAt (fun r => barrierJ d a ζ r x) (barrierJt d a ζ t x) t := by
    intro t ht x
    have hαd := barrierAlpha_hasDerivAt ((ha.differentiable one_ne_zero t).hasDerivAt) (hapos t ht).ne'
    have hζd := (hζ.differentiable one_ne_zero t).hasDerivAt
    have hnum := barrierI_comp_hasDerivAt (d := d) hd.ne' hαd (hasDerivAt_const t x)
    have hden := barrierI_comp_hasDerivAt (d := d) hd.ne' hαd hζd
    exact (hnum.div hden (hIζ_pos t ht).ne').congr_deriv (by simp only [barrierJt, barrierId, barrierK])
  have hJstr_d : ∀ t ∈ Icc s₀ s, ∀ y,
      HasDerivAt (fun r => barrierJ d a ζ r (ζ r * y))
        (barrierJt d a ζ t (ζ t * y) + deriv ζ t * y * barrierJx d a ζ t (ζ t * y)) t := by
    intro t ht y
    have hαd := barrierAlpha_hasDerivAt ((ha.differentiable one_ne_zero t).hasDerivAt) (hapos t ht).ne'
    have hζd := (hζ.differentiable one_ne_zero t).hasDerivAt
    have hnum := barrierI_comp_hasDerivAt (d := d) hd.ne' hαd (hζd.mul_const y)
    have hden := barrierI_comp_hasDerivAt (d := d) hd.ne' hαd hζd
    refine (hnum.div hden (hIζ_pos t ht).ne').congr_deriv ?_
    simp only [barrierJt, barrierJx, barrierId, barrierK]
    set Inum := barrierI d (barrierAlpha a t) (ζ t * y)
    set Iden := barrierI d (barrierAlpha a t) (ζ t)
    set Knum := ∫ u in (0 : ℝ)..(ζ t * y), (u ^ 2 / (2 * d)) * Real.exp (-(barrierAlpha a t * u ^ 2 / (2 * d)))
    set Kden := ∫ u in (0 : ℝ)..ζ t, (u ^ 2 / (2 * d)) * Real.exp (-(barrierAlpha a t * u ^ 2 / (2 * d)))
    have hIne : Iden ≠ 0 := (hIζ_pos t ht).ne'
    have hdne : d ≠ 0 := hd.ne'
    field_simp; ring
  exact ⟨hJx_d, hJxx_d, hJt_d, hJstr_d⟩

/-- **Boundary-trace bound via `B = H · barrierJ`**:
bounds `|d ∫_{s₀}^s φ_x(t, ζ t) w(t, ζ t) dt| ≤ H(s) ∫_0^{ζ s} ψ(x) barrierJ(s, x) dx`. -/
theorem duality_boundary_bound {d s₀ s : ℝ} {a ζ A ε H ψ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (adj : BackwardAdjoint d s₀ s ζ A ε ψ)
    (hd : 0 < d) (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (hH : ContDiff ℝ 1 H)
    (_hA : Continuous A) (_hε : Continuous ε)
    (ha2 : ∀ t ∈ Icc s₀ s, 2 ≤ a t)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hHpos : ∀ t ∈ Icc s₀ s, 0 < H t)
    (hAα : ∀ t ∈ Icc s₀ s, 1 / (2 * a t) ≤ A t - barrierAlpha a t)
    (herr : ∀ t ∈ Icc s₀ s,
      |deriv H t / H t| + |ε t| + (12 / d) * |deriv a t| +
        (2 * a t / d + 4) * |deriv ζ t| ≤ 1 / (2 * a t))
    (_hw_cont : ContinuousOn (fun t => w t (ζ t)) (Icc s₀ s))
    (hw_bdry : ∀ t ∈ Icc s₀ s, |w t (ζ t)| ≤ H t) :
    |d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t)| ≤
      H s * ∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x := by
  have hs_lt : s₀ < s := adj.hs_lt
  have hζpos : ∀ t ∈ Icc s₀ s, 0 < ζ t := fun t ht => by linarith [hζlo t ht]
  have hapos : ∀ t ∈ Icc s₀ s, 0 < a t := fun t ht => by linarith [ha2 t ht]
  obtain ⟨hJc, hJxc, hJtc, hslice_c⟩ := barrierJ_straight_cont (d := d) ha hζ hapos hζpos
  obtain ⟨hJx_d, hJxx_d, hJt_d, hJstr_d⟩ := barrierJ_straight_deriv hd ha hζ hapos hζpos
  set B : ℝ → ℝ → ℝ := fun t x => H t * barrierJ d a ζ t x
  set Bx : ℝ → ℝ → ℝ := fun t x => H t * barrierJx d a ζ t x
  set Bxx : ℝ → ℝ → ℝ := fun t x => H t * barrierJxx d a ζ t x
  set Bt : ℝ → ℝ → ℝ := fun t x => deriv H t * barrierJ d a ζ t x + H t * barrierJt d a ζ t x
  have hHp_c : ContinuousOn (fun p : ℝ × ℝ => H p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    (hH.continuous.comp continuous_fst).continuousOn
  have hH'p_c : ContinuousOn (fun p : ℝ × ℝ => deriv H p.1) (Icc s₀ s ×ˢ Icc 0 1) :=
    ((hH.continuous_deriv le_rfl).comp continuous_fst).continuousOn
  have hBc : ContinuousOn (fun p : ℝ × ℝ => B p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) := hHp_c.mul hJc
  have hBxc : ContinuousOn (fun p : ℝ × ℝ => Bx p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) := hHp_c.mul hJxc
  have hBtc : ContinuousOn (fun p : ℝ × ℝ => Bt p.1 (ζ p.1 * p.2)) (Icc s₀ s ×ˢ Icc 0 1) :=
    (hH'p_c.mul hJc).add (hHp_c.mul hJtc)
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) :=
    continuous_fst.prodMk ((hζ.continuous.comp continuous_fst).mul continuous_snd)
  have hreg_map : ∀ {S : Set ℝ}, S ⊆ Icc s₀ s →
      MapsTo (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) (S ×ˢ Icc 0 1)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s ∧ q.2 ∈ Icc 0 (ζ q.1)} := fun hS p hp => by
    have hζp : 0 < ζ p.1 := hζpos p.1 (hS hp.1)
    exact ⟨hS hp.1, mul_nonneg hζp.le hp.2.1, by nlinarith [hp.2.2]⟩
  have hφB_c : ContinuousOn (fun p : ℝ × ℝ => adj.φ p.1 (ζ p.1 * p.2) * B p.1 (ζ p.1 * p.2))
      (Icc s₀ s ×ˢ Icc 0 1) :=
    (ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
      adj.hφ_cont hmap_cont.continuousOn (hreg_map Subset.rfl)).mul hBc
  have hEB_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..ζ t, adj.φ t x * B t x) (Icc s₀ s) :=
    continuousOn_moving_integral hs_lt.le hζ.continuous.continuousOn hφB_c
  have hφxH_c : ContinuousOn (fun t => adj.φx t (ζ t) * H t) (Icc s₀ s) := by
    have hmapζ : ContinuousOn (fun t => (t, ζ t)) (Icc s₀ s) :=
      continuousOn_id.prodMk hζ.continuous.continuousOn
    exact (ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun t => (t, ζ t))
      adj.hφx_cont hmapζ (fun t ht => ⟨ht, (hζpos t ht).le, le_rfl⟩)).mul hH.continuous.continuousOn
  set Φ : ℝ → ℝ := fun t =>
    (∫ x in (0 : ℝ)..ζ t, adj.φ t x * B t x) + d * ∫ r in s₀..t, adj.φx r (ζ r) * H r
  have hΦ_cont : ContinuousOn Φ (Icc s₀ s) :=
    hEB_cont.add (continuousOn_const.mul (continuousOn_primitive_Icc hs_lt.le hφxH_c))
  -- Show `HasDerivAt Φ (Φ' t) t` with `Φ' t ≥ 0` on `(s₀, s)`
  have hΦ_deriv : ∀ t ∈ Ioo s₀ s, ∃ v : ℝ, HasDerivAt Φ v t ∧ 0 ≤ v := by
    intro t ht
    have htI : t ∈ Icc s₀ s := Ioo_subset_Icc_self ht
    have htco : t ∈ Ico s₀ s := ⟨ht.1.le, ht.2⟩
    have hζt : 0 < ζ t := hζpos t htI
    have hsub_oo : Ioo s₀ s ⊆ Icc s₀ s := Ioo_subset_Icc_self
    have hreg_co : MapsTo (fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1)
        {q : ℝ × ℝ | q.1 ∈ Ico s₀ s ∧ q.2 ∈ Icc 0 (ζ q.1)} := fun p hp => by
      have hζp : 0 < ζ p.1 := hζpos p.1 (hsub_oo hp.1)
      exact ⟨⟨hp.1.1.le, hp.1.2⟩, mul_nonneg hζp.le hp.2.1, by nlinarith [hp.2.2]⟩
    have hgt_c : ContinuousOn
        (fun p : ℝ × ℝ => adj.φt p.1 (ζ p.1 * p.2) * B p.1 (ζ p.1 * p.2) +
          adj.φ p.1 (ζ p.1 * p.2) * Bt p.1 (ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1) := by
      have h1 := ContinuousOn.comp (g := Function.uncurry adj.φt) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφt_cont hmap_cont.continuousOn hreg_co
      have h2 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφ_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      exact (h1.mul (hBc.mono (prod_mono hsub_oo Subset.rfl))).add
        (h2.mul (hBtc.mono (prod_mono hsub_oo Subset.rfl)))
    have hgx_c : ContinuousOn
        (fun p : ℝ × ℝ => adj.φx p.1 (ζ p.1 * p.2) * B p.1 (ζ p.1 * p.2) +
          adj.φ p.1 (ζ p.1 * p.2) * Bx p.1 (ζ p.1 * p.2)) (Ioo s₀ s ×ˢ Icc 0 1) := by
      have h1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφx_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      have h2 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun p : ℝ × ℝ => (p.1, ζ p.1 * p.2))
        adj.hφ_cont hmap_cont.continuousOn (hreg_map hsub_oo)
      exact (h1.mul (hBc.mono (prod_mono hsub_oo Subset.rfl))).add
        (h2.mul (hBxc.mono (prod_mono hsub_oo Subset.rfl)))
    have hleib := moving_integral_change_var
      (g := fun r x => adj.φ r x * B r x)
      (gt := fun r x => adj.φt r x * B r x + adj.φ r x * Bt r x)
      (gx := fun r x => adj.φx r x * B r x + adj.φ r x * Bx r x)
      (ζ := ζ) (ζs := deriv ζ) ht (fun r hr => hζpos r (hsub_oo hr))
      (fun r _ => (hζ.differentiable one_ne_zero r).hasDerivAt)
      (hζ.continuous_deriv le_rfl).continuousOn
      (hφB_c.mono (prod_mono hsub_oo Subset.rfl)) hgt_c hgx_c
      (fun y _ => (adj.hφ_dx t htI (ζ t * y)).mul ((hJx_d t (ζ t * y)).const_mul (H t)))
      (fun r hr y hy => by
        have hBstr : HasDerivAt (fun u => B u (ζ u * y)) (Bt r (ζ r * y) + deriv ζ r * y * Bx r (ζ r * y)) r := by
          refine (((hH.differentiable one_ne_zero r).hasDerivAt).mul (hJstr_d r (hsub_oo hr) y)).congr_deriv ?_
          simp only [Bt, Bx]; ring
        refine ((adj.hφ_dt_straight r hr y hy).mul hBstr).congr_deriv ?_; ring)
    have hprim_d : HasDerivAt (fun r => d * ∫ u in s₀..r, adj.φx u (ζ u) * H u)
        (d * (adj.φx t (ζ t) * H t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        ((hφxH_c.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hφxH_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hφxH_c.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact h1.const_mul d
    set RB : ℝ → ℝ := fun x =>
      Bt t x - d * Bxx t x + A t * x * Bx t x + (A t - ε t) * B t x
    have hRB_nn : ∀ x ∈ Icc 0 (ζ t), 0 ≤ RB x := by
      intro x hx
      obtain ⟨Bs, hBs, hBs_nn⟩ := barrier_supersolution hd (ha2 t htI) (hζlo t htI) (hζhi t htI)
        hx.1 hx.2 (hHpos t htI) ((ha.differentiable one_ne_zero t).hasDerivAt)
        ((hζ.differentiable one_ne_zero t).hasDerivAt)
        ((hH.differentiable one_ne_zero t).hasDerivAt) (hAα t htI) (herr t htI)
      have hBt_d : HasDerivAt (fun r => H r * barrierJ d a ζ r x) (Bt t x) t :=
        ((hH.differentiable one_ne_zero t).hasDerivAt).mul (hJt_d t htI x)
      have hBs_eq : Bs = Bt t x := hBs.unique hBt_d
      have hBx_eq : deriv (fun y => H t * barrierJ d a ζ t y) = Bx t :=
        funext fun y => ((hJx_d t y).const_mul (H t)).deriv
      have hBxx_eq : deriv (deriv (fun y => H t * barrierJ d a ζ t y)) x = Bxx t x := by
        rw [hBx_eq]; exact ((hJxx_d t x).const_mul (H t)).deriv
      rw [hBs_eq, hBxx_eq, hBx_eq] at hBs_nn
      exact hBs_nn
    set FluxB : ℝ → ℝ := fun x =>
      d * adj.φ t x * Bx t x - d * adj.φx t x * B t x - A t * x * adj.φ t x * B t x
    have hFluxB_d : ∀ x ∈ uIcc (0 : ℝ) (ζ t),
        HasDerivAt FluxB (adj.φt t x * B t x + adj.φ t x * Bt t x - adj.φ t x * RB x) x := by
      intro x hx
      rw [uIcc_of_le hζt.le] at hx
      have hφ1 := adj.hφ_dx t htI x
      have hφ2 := adj.hφ_dxx t htco x
      have hpde := (adj.hφ_dt t htco x hx).2
      have hT1 := (hφ1.const_mul d).fun_mul ((hJxx_d t x).const_mul (H t))
      have hT2 := (hφ2.const_mul d).fun_mul ((hJx_d t x).const_mul (H t))
      have hT3 := (((hasDerivAt_id' x).const_mul (A t)).fun_mul hφ1).fun_mul ((hJx_d t x).const_mul (H t))
      refine ((hT1.fun_sub hT2).fun_sub hT3).congr_deriv ?_
      simp only [RB]
      linear_combination -(B t x) * hpde
    have hline_c : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζ t)) :=
      continuousOn_const.prodMk continuousOn_id
    obtain ⟨hJtc1, hJxc1, hJc1, hJxxc1⟩ := hslice_c t htI
    have hφRB_c : ContinuousOn (fun x => adj.φ t x * RB x) (Icc 0 (ζ t)) := by
      have hφc := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun x : ℝ => (t, x))
        adj.hφ_cont hline_c (fun x hx => ⟨htI, hx⟩)
      have hBt1 : Continuous (Bt t) := (continuous_const.mul hJc1).add (continuous_const.mul hJtc1)
      have hBx1 : Continuous (Bx t) := continuous_const.mul hJxc1
      have hBxx1 : Continuous (Bxx t) := continuous_const.mul hJxxc1
      have hB1 : Continuous (B t) := continuous_const.mul hJc1
      have hRBc : Continuous RB :=
        ((hBt1.sub (continuous_const.mul hBxx1)).add ((continuous_const.mul continuous_id).mul hBx1)).add
          (continuous_const.mul hB1)
      exact hφc.mul hRBc.continuousOn
    have hInt_gt : IntervalIntegrable (fun x => adj.φt t x * B t x + adj.φ t x * Bt t x) volume 0 (ζ t) := by
      have hφtc := ContinuousOn.comp (g := Function.uncurry adj.φt) (f := fun x : ℝ => (t, x))
        adj.hφt_cont hline_c (fun x hx => ⟨htco, hx⟩)
      have hφc := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun x : ℝ => (t, x))
        adj.hφ_cont hline_c (fun x hx => ⟨htI, hx⟩)
      have hBt1 : Continuous (Bt t) := (continuous_const.mul hJc1).add (continuous_const.mul hJtc1)
      have hB1 : Continuous (B t) := continuous_const.mul hJc1
      exact ((hφtc.mul hB1.continuousOn).add (hφc.mul hBt1.continuousOn)).intervalIntegrable_of_Icc hζt.le
    have hInt_RB : IntervalIntegrable (fun x => adj.φ t x * RB x) volume 0 (ζ t) :=
      hφRB_c.intervalIntegrable_of_Icc hζt.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFluxB_d (hInt_gt.sub hInt_RB)
    rw [intervalIntegral.integral_sub hInt_gt hInt_RB] at hftc
    have hFluxB0 : FluxB 0 = 0 := by
      simp only [FluxB, (adj.hφ_bdry t htI).1, B, barrierJ_zero, mul_zero, zero_mul, sub_zero]
    have hFluxB1 : FluxB (ζ t) = -d * adj.φx t (ζ t) * H t := by
      simp only [FluxB, (adj.hφ_bdry t htI).2, B, barrierJ_right hζt, mul_one, mul_zero,
        zero_mul, zero_sub, sub_zero]
      ring
    rw [hFluxB1, hFluxB0, sub_zero] at hftc
    refine ⟨∫ x in (0 : ℝ)..ζ t, adj.φ t x * RB x, ?_, ?_⟩
    · refine (hleib.add hprim_d).congr_deriv ?_
      rw [(adj.hφ_bdry t htI).2, zero_mul, mul_zero, add_zero]
      linarith [hftc]
    · exact intervalIntegral.integral_nonneg hζt.le fun x hx =>
        mul_nonneg (adj.hφ_nonneg t htI x hx) (hRB_nn x hx)
  -- MVT gives `Φ s₀ ≤ Φ s`
  have hΦ_le : Φ s₀ ≤ Φ s := by
    choose Φ' hΦ'_d hΦ'_nn using fun t (ht : t ∈ Ioo s₀ s) => hΦ_deriv t ht
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun t => if h : t ∈ Ioo s₀ s then Φ' t h else 0)
      hs_lt hΦ_cont (fun t ht => by
        have h := hΦ'_d t ht; simp only [ht, ↓reduceDIte]; exact h)
    simp only [hc, ↓reduceDIte] at hslope
    have hnn : 0 ≤ (Φ s - Φ s₀) / (s - s₀) := hslope ▸ hΦ'_nn c hc
    have hsub_nn : 0 ≤ Φ s - Φ s₀ := (div_nonneg_iff.mp hnn).resolve_right
      (fun h => not_lt.mpr h.2 (sub_pos.mpr hs_lt)) |>.1
    linarith
  have hEB0_nn : 0 ≤ ∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * B s₀ x :=
    intervalIntegral.integral_nonneg (hζpos s₀ ⟨le_rfl, hs_lt.le⟩).le fun x hx =>
      mul_nonneg (adj.hφ_nonneg s₀ ⟨le_rfl, hs_lt.le⟩ x hx)
        (mul_nonneg (hHpos s₀ ⟨le_rfl, hs_lt.le⟩).le (barrierJ_nonneg hx.1 (hζpos s₀ ⟨le_rfl, hs_lt.le⟩)))
  have hEBs_eq : (∫ x in (0 : ℝ)..ζ s, adj.φ s x * B s x) =
      H s * ∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (hζpos s ⟨hs_lt.le, le_rfl⟩).le] at hx
    rw [adj.hφ_term x hx]; simp only [B]; ring
  have hdom : d * (∫ t in s₀..s, (-adj.φx t (ζ t)) * H t) ≤
      H s * ∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x := by
    have hneg : (∫ t in s₀..s, (-adj.φx t (ζ t)) * H t) = -(∫ t in s₀..s, adj.φx t (ζ t) * H t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by ring
    simp only [Φ, intervalIntegral.integral_same, mul_zero, add_zero, hEBs_eq] at hΦ_le
    rw [hneg]
    linarith [hΦ_le, hEB0_nn]
  have hmaj_int : IntervalIntegrable (fun t => (-adj.φx t (ζ t)) * H t) volume s₀ s := by
    have h := hφxH_c.neg.intervalIntegrable_of_Icc (μ := volume) hs_lt.le
    exact h.congr fun t _ => by simp only [Pi.neg_apply]; ring
  have habs_int : |∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t)| ≤
      ∫ t in s₀..s, (-adj.φx t (ζ t)) * H t := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hs_lt.le ?_ hmaj_int
    refine Eventually.of_forall fun t ht => ?_
    have htI : t ∈ Icc s₀ s := Ioc_subset_Icc_self ht
    have hnp := adj_φx_right_nonpos adj htI (hζpos t htI)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hnp]
    exact mul_le_mul_of_nonneg_left (hw_bdry t htI) (neg_nonneg.mpr hnp)
  rw [abs_mul, abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left habs_int hd.le).trans hdom

/-! ### 4. Elementary `C¹` polynomial bump and ramp test functions -/

/-- Compactly supported `C¹` bump `(1 - t²)²` on `(-1, 1)`, zero outside, with integral `16 / 15`. -/
noncomputable def c1Bump (t : ℝ) : ℝ := if |t| < 1 then (1 - t ^ 2) ^ 2 else 0

/-- Derivative of `c1Bump`. -/
noncomputable def c1BumpDeriv (t : ℝ) : ℝ := if |t| < 1 then -4 * t * (1 - t ^ 2) else 0

lemma c1Bump_nonneg (t : ℝ) : 0 ≤ c1Bump t := by
  unfold c1Bump; split_ifs <;> positivity

lemma c1Bump_eq_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : c1Bump t = 0 := by
  have hnot : ¬(|t| < 1) := not_lt.mpr ht
  simp only [c1Bump, hnot, ↓reduceIte]

lemma c1BumpDeriv_continuous : Continuous c1BumpDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
    exact (by fun_prop : Continuous fun x : ℝ => -4 * x * (1 - x ^ 2)).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun x hx => by
        have hx' : |x| < 1 := hx
        show -4 * x * (1 - x ^ 2) = c1BumpDeriv x
        simp only [c1BumpDeriv, hx', ↓reduceIte])
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hpoly : Continuous fun x : ℝ => -4 * x * (1 - x ^ 2) := by fun_prop
    have hval0 : -4 * t * (1 - t ^ 2) = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      rw [ht2]; ring
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp (hpoly.continuousAt (x := t)) ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hnot : ¬(|t| < 1) := by linarith
    simp only [c1BumpDeriv, hnot, ↓reduceIte]
    split_ifs with h1
    · have h' := hδc hx; rwa [hval0] at h'
    · simpa [Real.dist_eq] using hε
  · have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
    exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx => by
        have hnot : ¬(|x| < 1) := not_lt.mpr hx.le
        show (0 : ℝ) = c1BumpDeriv x
        simp only [c1BumpDeriv, hnot, ↓reduceIte])

lemma c1Bump_hasDerivAt (t : ℝ) : HasDerivAt c1Bump (c1BumpDeriv t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
    have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).pow 2
      refine h1.congr_deriv ?_; ring
    simp only [c1BumpDeriv, hlt, ↓reduceIte]
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hlt) fun x hx => by
      have hx' : |x| < 1 := hx
      show c1Bump x = (1 - x ^ 2) ^ 2
      simp only [c1Bump, hx', ↓reduceIte])
  · have hnot : ¬(|t| < 1) := by linarith
    simp only [c1BumpDeriv, hnot, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : c1Bump t = 0 := c1Bump_eq_zero_of_abs_ge heq.ge
    refine squeeze_zero_norm' (a := fun x => 4 * |x - t| * (|x - t| + 2) ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, h0, sub_zero, Real.norm_eq_abs, abs_div]
      unfold c1Bump
      split_ifs with h1
      · have hx1 : |x| < 1 := h1
        have hdiff : |1 - x ^ 2| ≤ 2 * |x - t| := by
          have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
          have hfac : 1 - x ^ 2 = -(x - t) * (x + t) := by linear_combination -ht2
          rw [hfac, abs_mul, abs_neg]
          have hsum : |x + t| ≤ 2 := by
            calc |x + t| ≤ |x| + |t| := abs_add_le x t
              _ ≤ 1 + 1 := add_le_add hx1.le heq.le
              _ = 2 := by norm_num
          nlinarith [abs_nonneg (x - t)]
        rw [abs_pow]
        have hsq : |1 - x ^ 2| ^ 2 ≤ (2 * |x - t|) ^ 2 := by nlinarith [abs_nonneg (1 - x ^ 2)]
        have hdiv : |1 - x ^ 2| ^ 2 / |x - t| ≤ 4 * |x - t| := by
          rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx))]
          nlinarith
        have hge1 : 1 ≤ (|x - t| + 2) ^ 2 := by nlinarith [abs_nonneg (x - t)]
        nlinarith [abs_nonneg (x - t)]
      · rw [abs_zero, zero_div]; positivity
    · have hc : Continuous fun x : ℝ => 4 * |x - t| * (|x - t| + 2) ^ 2 := by fun_prop
      have h : Tendsto (fun x : ℝ => 4 * |x - t| * (|x - t| + 2) ^ 2) (𝓝 t) (𝓝 0) := by
        have := hc.continuousAt (x := t).tendsto
        simpa only [sub_self, abs_zero, mul_zero, zero_mul] using this
      exact h.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
    have hnot : ¬(|t| < 1) := not_lt.mpr hgt.le
    simp only [c1BumpDeriv, hnot, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx => by
        have hxnot : ¬(|x| < 1) := not_lt.mpr hx.le
        show c1Bump x = 0
        simp only [c1Bump, hxnot, ↓reduceIte])

lemma c1Bump_continuous : Continuous c1Bump :=
  continuous_iff_continuousAt.mpr fun t => (c1Bump_hasDerivAt t).continuousAt

lemma integral_c1Bump : (∫ t in (-1 : ℝ)..1, c1Bump t) = 16 / 15 := by
  have heq : (∫ t in (-1 : ℝ)..1, c1Bump t) = ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
    filter_upwards [hne] with t ht hIoc
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hIoc
    have h2 : t ≠ 1 := fun h => ht (Or.inr h)
    have habs : |t| < 1 := abs_lt.mpr ⟨hIoc.1, lt_of_le_of_ne hIoc.2 h2⟩
    simp only [c1Bump, habs, ↓reduceIte]
  rw [heq]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - (2 / 3) * x ^ 3 + (1 / 5) * x ^ 5) ((1 - t ^ 2) ^ 2) t := fun t _ => by
    have h1 := ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).const_mul (2 / 3))).add
      (((hasDerivAt_id' t).pow 5).const_mul (1 / 5))
    refine h1.congr_deriv ?_; ring
  have hc : Continuous fun x : ℝ => (1 - x ^ 2) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (-1) 1)]
  norm_num

/-- Scaled `C¹` Dirac-approximating bump centered at `x₀ ∈ (0, L)` with radius `δ` and unit mass. -/
private lemma c1Bump_scaled_props {L x₀ δ : ℝ} (hδ : 0 < δ) (hl : 0 < x₀ - δ) (hr : x₀ + δ < L) :
    let ψ : ℝ → ℝ := fun x => (15 / (16 * δ)) * c1Bump ((x - x₀) / δ)
    let ψ' : ℝ → ℝ := fun x => (15 / (16 * δ)) * (c1BumpDeriv ((x - x₀) / δ) / δ)
    Continuous ψ ∧ Continuous ψ' ∧ (∀ x, HasDerivAt ψ (ψ' x) x) ∧
    ψ 0 = 0 ∧ ψ L = 0 ∧ (∀ x, 0 ≤ ψ x) ∧
    (∀ x, ψ x ≠ 0 → |x - x₀| < δ) ∧
    (∫ x in (0 : ℝ)..L, ψ x) = 1 := by
  intro ψ ψ'
  have hψd : ∀ x, HasDerivAt ψ (ψ' x) x := fun x => by
    have hlin : HasDerivAt (fun y : ℝ => (y - x₀) / δ) (1 / δ) x :=
      ((hasDerivAt_id' x).sub_const x₀).div_const δ
    have hc := (c1Bump_hasDerivAt ((x - x₀) / δ)).comp x hlin
    refine (hc.const_mul (15 / (16 * δ))).congr_deriv ?_; simp only [ψ']; ring
  have hψc : Continuous ψ :=
    continuous_const.mul (c1Bump_continuous.comp ((continuous_id.sub continuous_const).div_const δ))
  have hψ'c : Continuous ψ' :=
    continuous_const.mul ((c1BumpDeriv_continuous.comp ((continuous_id.sub continuous_const).div_const δ)).div_const δ)
  have hψ0 : ψ 0 = 0 := by
    have hge : 1 ≤ |(0 - x₀) / δ| := by
      rw [zero_sub, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hδ, one_le_div hδ]; linarith
    simp only [ψ, c1Bump_eq_zero_of_abs_ge hge, mul_zero]
  have hψL : ψ L = 0 := by
    have hge : 1 ≤ |(L - x₀) / δ| := by
      rw [abs_div, abs_of_pos (by linarith), abs_of_pos hδ, one_le_div hδ]; linarith
    simp only [ψ, c1Bump_eq_zero_of_abs_ge hge, mul_zero]
  have hψnn : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (by positivity) (c1Bump_nonneg _)
  have hsupp : ∀ x, ψ x ≠ 0 → |x - x₀| < δ := fun x hne => by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ |(x - x₀) / δ| := by rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hge
    exact hne (by simp only [ψ, c1Bump_eq_zero_of_abs_ge h1, mul_zero])
  have hmass : (∫ x in (0 : ℝ)..L, ψ x) = 1 := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hψc.intervalIntegrable (μ := volume) 0 (x₀ - δ))
      (hψc.intervalIntegrable (μ := volume) (x₀ - δ) L)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hψc.intervalIntegrable (μ := volume) (x₀ - δ) (x₀ + δ))
      (hψc.intervalIntegrable (μ := volume) (x₀ + δ) L)
    have hzeroL : (∫ x in (0 : ℝ)..(x₀ - δ), ψ x) = 0 := by
      rw [show (∫ x in (0 : ℝ)..(x₀ - δ), ψ x) = ∫ _ in (0 : ℝ)..(x₀ - δ), (0 : ℝ) from
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hl.le] at hx
          have hge : 1 ≤ |(x - x₀) / δ| := by
            rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
          simp only [ψ, c1Bump_eq_zero_of_abs_ge hge, mul_zero],
        intervalIntegral.integral_zero]
    have hzeroR : (∫ x in (x₀ + δ)..L, ψ x) = 0 := by
      rw [show (∫ x in (x₀ + δ)..L, ψ x) = ∫ _ in (x₀ + δ)..L, (0 : ℝ) from
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hr.le] at hx
          have hge : 1 ≤ |(x - x₀) / δ| := by
            rw [abs_div, abs_of_pos hδ, one_le_div hδ, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
          simp only [ψ, c1Bump_eq_zero_of_abs_ge hge, mul_zero],
        intervalIntegral.integral_zero]
    have hmid : (∫ x in (x₀ - δ)..(x₀ + δ), ψ x) = 1 := by
      simp only [ψ, intervalIntegral.integral_const_mul]
      have hcv := intervalIntegral.integral_comp_sub_right (fun y => c1Bump (y / δ)) x₀
        (a := x₀ - δ) (b := x₀ + δ)
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at hcv
      have hcv2 := intervalIntegral.integral_comp_div (f := c1Bump) (a := -δ) (b := δ) hδ.ne'
      rw [neg_div, div_self hδ.ne', smul_eq_mul, integral_c1Bump] at hcv2
      rw [hcv, hcv2]; field_simp
    linarith
  exact ⟨hψc, hψ'c, hψd, hψ0, hψL, hψnn, hsupp, hmass⟩

/-- Elementary `C¹` ramp from `0` (on `(-∞, 0]`) to `1` (on `[1, ∞)`): `3 t² - 2 t³` on `[0, 1]`. -/
noncomputable def c1Ramp (t : ℝ) : ℝ := if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Derivative of `c1Ramp`. -/
noncomputable def c1RampDeriv (t : ℝ) : ℝ := if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

lemma c1Ramp_nonneg (t : ℝ) : 0 ≤ c1Ramp t := by
  unfold c1Ramp; split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1
    have : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [this]; nlinarith [sq_nonneg t]

lemma c1Ramp_le_one (t : ℝ) : c1Ramp t ≤ 1 := by
  unfold c1Ramp; split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · push Not at h0 h1
    have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    nlinarith [sq_nonneg (1 - t)]

lemma c1Ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : c1Ramp t = 0 := by
  simp only [c1Ramp, ht, ↓reduceIte]

lemma c1Ramp_of_one_le {t : ℝ} (ht : 1 ≤ t) : c1Ramp t = 1 := by
  have hnot : ¬(t ≤ 0) := by linarith
  simp only [c1Ramp, hnot, ht, ↓reduceIte]

lemma c1RampDeriv_continuous : Continuous c1RampDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun x hx => by
        have hx' : x ≤ 0 := le_of_lt hx
        show (0 : ℝ) = c1RampDeriv x
        simp only [c1RampDeriv, hx', ↓reduceIte])
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hp : Continuous fun x : ℝ => 6 * x * (1 - x) := by fun_prop
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    simp only [c1RampDeriv, le_refl, ↓reduceIte]
    split_ifs with h0 h1
    · simpa [Real.dist_eq] using hε
    · simpa [Real.dist_eq] using hε
    · simpa using hδc hx
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · exact (by fun_prop : Continuous fun x : ℝ => 6 * x * (1 - x)).continuousAt.congr
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun x hx => by
          have h1 : ¬(x ≤ 0) := not_le.mpr hx.1
          have h2 : ¬(1 ≤ x) := not_le.mpr hx.2
          show 6 * x * (1 - x) = c1RampDeriv x
          simp only [c1RampDeriv, h1, h2, ↓reduceIte])
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hp : Continuous fun x : ℝ => 6 * x * (1 - x) := by fun_prop
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := 1)) ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      simp only [c1RampDeriv, show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      split_ifs with h0 h1
      · simpa [Real.dist_eq] using hε
      · simpa [Real.dist_eq] using hε
      · simpa using hδc hx
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun x hx => by
          have hx' : 1 ≤ x := le_of_lt hx
          have h1 : ¬(x ≤ 0) := by linarith
          show (0 : ℝ) = c1RampDeriv x
          simp only [c1RampDeriv, h1, hx', ↓reduceIte])

lemma c1Ramp_hasDerivAt (t : ℝ) : HasDerivAt c1Ramp (c1RampDeriv t) t := by
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · simp only [c1RampDeriv, hlt0.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun x hx => by
        have hx' : x ≤ 0 := le_of_lt hx
        show c1Ramp x = 0
        simp only [c1Ramp, hx', ↓reduceIte])
  · simp only [c1RampDeriv, le_refl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun x => 5 * |x|) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos),
        self_mem_nhdsWithin] with x hx _
      rw [slope_def_field, c1Ramp_of_nonpos le_rfl, sub_zero, sub_zero, Real.norm_eq_abs, abs_div]
      unfold c1Ramp
      split_ifs with h0 h1
      · rw [abs_zero, zero_div]; positivity
      · linarith [hx.2]
      · push Not at h0 h1
        have hpos : 0 < x := h0
        have heq : 3 * x ^ 2 - 2 * x ^ 3 = x * (3 * x - 2 * x ^ 2) := by ring
        rw [heq, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hpos.ne')]
        have hnn : 0 ≤ 3 * x - 2 * x ^ 2 := by nlinarith
        rw [abs_of_nonneg hnn, abs_of_pos hpos]
        nlinarith
    · have hc : Continuous fun x : ℝ => 5 * |x| := by fun_prop
      have h : Tendsto (fun x : ℝ => 5 * |x|) (𝓝 0) (𝓝 0) := by
        simpa only [abs_zero, mul_zero] using hc.continuousAt (x := 0).tendsto
      exact h.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have h1 : ¬(t ≤ 0) := not_le.mpr hgt0
      have h2 : ¬(1 ≤ t) := not_le.mpr hlt1
      simp only [c1RampDeriv, h1, h2, ↓reduceIte]
      have hd : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
        have h := (((hasDerivAt_id' t).pow 2).const_mul 3).sub (((hasDerivAt_id' t).pow 3).const_mul 2)
        refine h.congr_deriv ?_; ring
      exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hgt0 hlt1) fun x hx => by
        have hx1 : ¬(x ≤ 0) := not_le.mpr hx.1
        have hx2 : ¬(1 ≤ x) := not_le.mpr hx.2
        show c1Ramp x = 3 * x ^ 2 - 2 * x ^ 3
        simp only [c1Ramp, hx1, hx2, ↓reduceIte])
    · simp only [c1RampDeriv, show ¬((1 : ℝ) ≤ 0) by norm_num, le_refl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm' (a := fun x => 5 * |x - 1|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with x hx hne
        rw [slope_def_field, c1Ramp_of_one_le le_rfl, Real.norm_eq_abs, abs_div]
        unfold c1Ramp
        split_ifs with h0 h1
        · linarith [hx.1]
        · rw [sub_self, abs_zero, zero_div]; positivity
        · push Not at h0 h1
          have hfac : 3 * x ^ 2 - 2 * x ^ 3 - 1 = -(x - 1) ^ 2 * (1 + 2 * x) := by ring
          rw [hfac, abs_mul, abs_neg, abs_pow, sq, mul_assoc,
            mul_div_cancel_left₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]
          have hnn : 0 ≤ 1 + 2 * x := by linarith
          rw [abs_of_nonneg hnn]
          nlinarith [abs_nonneg (x - 1)]
      · have hc : Continuous fun x : ℝ => 5 * |x - 1| := by fun_prop
        have h : Tendsto (fun x : ℝ => 5 * |x - 1|) (𝓝 1) (𝓝 0) := by
          simpa only [sub_self, abs_zero, mul_zero] using hc.continuousAt (x := 1).tendsto
        exact h.mono_left nhdsWithin_le_nhds
    · have h1 : ¬(t ≤ 0) := by linarith
      simp only [c1RampDeriv, h1, hgt1.le, ↓reduceIte]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun x hx => by
          have hx' : 1 ≤ x := le_of_lt hx
          have hx1 : ¬(x ≤ 0) := by linarith
          show c1Ramp x = 1
          simp only [c1Ramp, hx1, hx', ↓reduceIte])

lemma c1Ramp_continuous : Continuous c1Ramp :=
  continuous_iff_continuousAt.mpr fun t => (c1Ramp_hasDerivAt t).continuousAt

/-- Two-sided `C¹` interior cutoff on `[0, L]` vanishing at `0, L` and equal to `1` on `[δ, L - δ]`. -/
private lemma c1Ramp_cutoff_props {L δ : ℝ} (hδ : 0 < δ) :
    let χ : ℝ → ℝ := fun x => c1Ramp (x / δ) * c1Ramp ((L - x) / δ)
    let χ' : ℝ → ℝ := fun x =>
      (c1RampDeriv (x / δ) / δ) * c1Ramp ((L - x) / δ) +
      c1Ramp (x / δ) * (c1RampDeriv ((L - x) / δ) * (-(1 / δ)))
    Continuous χ ∧ Continuous χ' ∧ (∀ x, HasDerivAt χ (χ' x) x) ∧
    χ 0 = 0 ∧ χ L = 0 ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    (∀ x ∈ Icc δ (L - δ), χ x = 1) := by
  intro χ χ'
  have hχd : ∀ x, HasDerivAt χ (χ' x) x := fun x => by
    have h1 := (c1Ramp_hasDerivAt (x / δ)).comp x ((hasDerivAt_id' x).div_const δ)
    have h2 := (c1Ramp_hasDerivAt ((L - x) / δ)).comp x
      (((hasDerivAt_const x L).fun_sub (hasDerivAt_id' x)).div_const δ)
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [χ', Function.comp_apply]; ring
  have hχc : Continuous χ :=
    (c1Ramp_continuous.comp (continuous_id.div_const δ)).mul
      (c1Ramp_continuous.comp ((continuous_const.sub continuous_id).div_const δ))
  have hχ'c : Continuous χ' :=
    (((c1RampDeriv_continuous.comp (continuous_id.div_const δ)).div_const δ).mul
      (c1Ramp_continuous.comp ((continuous_const.sub continuous_id).div_const δ))).add
    ((c1Ramp_continuous.comp (continuous_id.div_const δ)).mul
      ((c1RampDeriv_continuous.comp ((continuous_const.sub continuous_id).div_const δ)).mul continuous_const))
  have h0 : χ 0 = 0 := by simp only [χ, zero_div, c1Ramp_of_nonpos le_rfl, zero_mul]
  have hL : χ L = 0 := by simp only [χ, sub_self, zero_div, c1Ramp_of_nonpos le_rfl, mul_zero]
  have hnn : ∀ x, 0 ≤ χ x := fun x => mul_nonneg (c1Ramp_nonneg _) (c1Ramp_nonneg _)
  have hle1 : ∀ x, χ x ≤ 1 := fun x =>
    (mul_le_of_le_one_left (c1Ramp_nonneg _) (c1Ramp_le_one _)).trans (c1Ramp_le_one _)
  have hmid : ∀ x ∈ Icc δ (L - δ), χ x = 1 := fun x hx => by
    have h1 : 1 ≤ x / δ := (one_le_div hδ).mpr hx.1
    have h2 : 1 ≤ (L - x) / δ := (one_le_div hδ).mpr (by linarith [hx.2])
    simp only [χ, c1Ramp_of_one_le h1, c1Ramp_of_one_le h2, mul_one]
  exact ⟨hχc, hχ'c, hχd, h0, hL, hnn, hle1, hmid⟩

/-! ### 5. Smooth-coefficient weighted `L^∞` and `L¹` gradient transport theorems -/

/-- Explicit constant `C_sup(d, k) ≥ 1` for the smooth weighted `L^∞` gradient transport bound. -/
noncomputable def smoothSupConst (d k : ℝ) : ℝ :=
  let CL1 := max (Real.exp 4) (Real.exp 4 / √(π * d))
  let C1 := 192 * Real.exp 2 / √d
  let C2 := 384 * Real.exp 3 * CL1 / √(d * shortScale d k)
  max (max 1 (Real.exp (2 / d))) (max CL1 (2 * Real.exp 1 * C1 + (4 * k / d) * C2))

/-- Explicit constant `C_L1(d, k) ≥ 2` for the smooth weighted `L¹` gradient transport bound. -/
noncomputable def smoothL1Const (d k : ℝ) : ℝ :=
  let C1 := 96 * Real.exp 2 / √d
  let C2 := 192 * Real.exp 3 / √(d * shortScale d k)
  2 * max (max 1 (2 * Real.exp (2 / d))) (2 * Real.exp 1 * C1 + (4 * k / d) * C2)

lemma smoothSupConst_ge_one (d k : ℝ) : 1 ≤ smoothSupConst d k :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma smoothL1Const_ge_one (d k : ℝ) : 1 ≤ smoothL1Const d k := by
  unfold smoothL1Const
  have h1 : (1 : ℝ) ≤ max (max (1 : ℝ) (2 * Real.exp (2 / d)))
      (2 * Real.exp 1 * (96 * Real.exp 2 / √d) +
        (4 * k / d) * (192 * Real.exp 3 / √(d * shortScale d k))) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  linarith

/-- **Smooth-coefficient weighted `L^∞` gradient transport bound** (`coldgradv5:theorem`, `r = ∞`).
Assumes `ContDiff ℝ 2 ζ`, `ContDiff ℝ 1 A`, `ContDiff ℝ 1 ε`, `1/4 ≤ ζ ≤ 2`, and concrete
slow-parameter bounds on `[s₀, s]`. -/
theorem coldgradv5_sup_smooth {d k s₀ s S₀ : ℝ} {a ζ A ε H F : ℝ → ℝ} {z G : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hd : 0 < d) (hdk : d ≤ k) (hs : s₀ < s)
    (hU : IsOpen U) (hsub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U)
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 2 ζ) (hA : ContDiff ℝ 1 A) (hε : ContDiff ℝ 1 ε)
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    (ha2 : ∀ t ∈ Icc s₀ s, 2 ≤ a t)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hHpos : ∀ t ∈ Icc s₀ s, 0 < H t) (hFpos : ∀ t ∈ Icc s₀ s, 0 < F t)
    (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2)
    (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    (halog : ∀ t ∈ Icc s₀ s, |deriv a t / a t| ≤ (d / (2 * k)) * a t)
    (hFlog : ∀ t ∈ Icc s₀ s, |deriv F t / F t| ≤ (d / (4 * k)) * a t)
    (hAα : ∀ t ∈ Icc s₀ s, 1 / (2 * a t) ≤ A t - barrierAlpha a t)
    (herr : ∀ t ∈ Icc s₀ s,
      |deriv H t / H t| + |ε t| + (12 / d) * |deriv a t| +
        (2 * a t / d + 4) * |deriv ζ t| ≤ 1 / (2 * a t))
    (hG : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x)
    (hw0 : ∀ t ∈ Icc s₀ s, deriv (z t) 0 = 0)
    (hwζ : ∀ t ∈ Icc s₀ s, |deriv (z t) (ζ t)| ≤ H t)
    (hGbd : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t), coldWeight a k t x * |G t x| ≤ F t)
    (hS₀ : ∀ x ∈ Icc 0 (ζ s₀), coldWeight a k s₀ x * |deriv (z s₀) x| ≤ S₀) :
    ∀ x ∈ Icc 0 (ζ s),
      coldWeight a k s x * |deriv (z s) x| ≤
        smoothSupConst d k * a s * (F s + H s * coldWeight a k s (ζ s)) +
        smoothSupConst d k * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t := fun t ht => by linarith [ha2 t ht]
  have has1 : 1 ≤ a s := ha1 s ⟨hs.le, le_rfl⟩
  have has01 : 1 ≤ a s₀ := ha1 s₀ ⟨le_rfl, hs.le⟩
  have hζs_pos : 0 < ζ s := by linarith [hζlo s ⟨hs.le, le_rfl⟩]
  have hζ0_pos : 0 < ζ s₀ := by linarith [hζlo s₀ ⟨le_rfl, hs.le⟩]
  have hS₀nn : 0 ≤ S₀ := by
    have h0 := hS₀ 0 ⟨le_rfl, hζ0_pos.le⟩
    exact le_trans (mul_nonneg (coldWeight_pos a k s₀ 0).le (abs_nonneg _)) h0
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  obtain ⟨_, hzx_c, _, _, _, _, _, _, _, _, _, _, _⟩ := smooth_pde_partials hU hz
  set w : ℝ → ℝ → ℝ := fun t x => deriv (z t) x
  have hw_cont_s : ContinuousOn (w s) (Icc 0 (ζ s)) :=
    ContinuousOn.comp (g := Function.uncurry w) (f := fun x : ℝ => (s, x))
      hzx_c (continuousOn_const.prodMk continuousOn_id) (fun x hx => hsub ⟨⟨hs.le, le_rfl⟩, hx⟩)
  have hw_cont_bdry : ContinuousOn (fun t => w t (ζ t)) (Icc s₀ s) :=
    ContinuousOn.comp (g := Function.uncurry w) (f := fun t => (t, ζ t))
      hzx_c (continuousOn_id.prodMk hζ.continuous.continuousOn)
      (fun t ht => hsub ⟨ht, by linarith [hζlo t ht], le_rfl⟩)
  have hsqrt_transfer : √(a s) * Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) ≤
      a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) := by
    have htr := (pos_log_deriv_transfer hs.le ha.continuous.continuousOn
      (fun r hr => by linarith [ha2 r hr]) (fun r _ => ha.differentiable one_ne_zero r) halog).2
    have hsq := Real.sqrt_le_sqrt htr
    rw [Real.sqrt_mul (by linarith [has01] : 0 ≤ a s₀),
      show Real.exp (d / (2 * k) * ∫ r in s₀..s, a r) =
        Real.exp (d / (4 * k) * ∫ r in s₀..s, a r) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at hsq
    have hcomb : Real.exp (d / (4 * k) * ∫ r in s₀..s, a r) *
        Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) =
        Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq0 : √(a s₀) ≤ a s₀ := by
      have h1 : √(a s₀) ≤ √((a s₀) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [has01])
      rwa [Real.sqrt_sq (by linarith [has01])] at h1
    calc √(a s) * Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r)
        ≤ √(a s₀) * Real.exp (d / (4 * k) * ∫ r in s₀..s, a r) *
            Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = √(a s₀) * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) := by
          rw [mul_assoc, hcomb]
      _ ≤ a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) :=
          mul_le_mul_of_nonneg_right hsq0 (Real.exp_pos _).le
  set CL1 := max (Real.exp 4) (Real.exp 4 / √(π * d))
  set C1 := 192 * Real.exp 2 / √d
  set C2 := 384 * Real.exp 3 * CL1 / √(d * shortScale d k)
  set C := smoothSupConst d k
  have hduality_ψ : ∀ (ψ ψ' : ℝ → ℝ),
      ContinuousOn ψ (Icc 0 (ζ s)) → ContinuousOn ψ' (Icc 0 (ζ s)) →
      (∀ x ∈ Icc 0 (ζ s), HasDerivAt ψ (ψ' x) x) →
      ψ 0 = 0 → ψ (ζ s) = 0 → (∀ x ∈ Icc 0 (ζ s), 0 ≤ ψ x) →
      |∫ x in (0 : ℝ)..ζ s, ψ x * w s x| ≤
        (C * a s * F s + C * a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) * S₀) *
          (∫ x in (0 : ℝ)..ζ s, Real.exp (a s * x ^ 2 / (2 * k)) * ψ x) +
        H s * ∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x := by
    intro ψ ψ' hψc hψ'c hψd hψ0 hψ1 hψnn
    obtain ⟨adj⟩ := backward_adjoint_exists hd hs hζ hA hε hζlo hψc hψ'c hψd hψ0 hψ1 hψnn
    obtain ⟨hid, hForce_int⟩ := duality_identity adj hζ1 hA.continuous hε.continuous
      (fun t ht => by linarith [hζlo t ht]) hU hsub hz hw0 hG
    have hbdry := duality_boundary_bound adj hd ha hζ1 hH hA.continuous hε.continuous
      ha2 hζlo hζhi hHpos hAα herr hw_cont_bdry hwζ
    set I₀ := ∫ x in (0 : ℝ)..ζ s, weightedAdj a k s adj.φ 0 x
    have hI₀_eq : I₀ = ∫ x in (0 : ℝ)..ζ s, Real.exp (a s * x ^ 2 / (2 * k)) * ψ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hζs_pos.le] at hx
      simp only [weightedAdj, sub_zero, adj.hφ_term x hx]
    have hI₀_nn : 0 ≤ I₀ := by
      rw [hI₀_eq]
      exact intervalIntegral.integral_nonneg hζs_pos.le fun x hx =>
        mul_nonneg (Real.exp_pos _).le (hψnn x hx)
    have hinit : |∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x| ≤
        C * a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) * S₀ * I₀ := by
      have hL1 := adjoint_L1_decay adj hd hdk ha hζ.continuous hA.continuous ha1
        (fun t ht => by linarith [ha' t ht]) (fun t ht => by linarith [hAa t ht, ha1 t ht])
        (fun t ht => by linarith [hζlo t ht]) hζhi hslow (s - s₀) ⟨by linarith, le_rfl⟩
      simp only [sub_sub_cancel] at hL1
      have hmaj_c : ContinuousOn (fun x => weightedAdj a k s adj.φ (s - s₀) x * S₀) (Icc 0 (ζ s₀)) := by
        have hline : ContinuousOn (fun x : ℝ => (s₀, x)) (Icc 0 (ζ s₀)) :=
          continuousOn_const.prodMk continuousOn_id
        have h1 := ContinuousOn.comp (g := Function.uncurry adj.φ) (f := fun x : ℝ => (s₀, x))
          adj.hφ_cont hline (fun x hx => ⟨⟨le_rfl, hs.le⟩, hx⟩)
        have h2 : Continuous fun x => Real.exp (a s₀ * x ^ 2 / (2 * k)) := by fun_prop
        have heq : EqOn (fun x => weightedAdj a k s adj.φ (s - s₀) x * S₀)
            (fun x => Real.exp (a s₀ * x ^ 2 / (2 * k)) * adj.φ s₀ x * S₀) (Icc 0 (ζ s₀)) := fun x _ => by
          simp only [weightedAdj, sub_sub_cancel]
        exact ((h2.continuousOn.mul h1).mul continuousOn_const).congr heq
      have hbd := intervalIntegral.norm_integral_le_of_norm_le hζ0_pos.le
        (f := fun x => adj.φ s₀ x * w s₀ x)
        (g := fun x => weightedAdj a k s adj.φ (s - s₀) x * S₀)
        (Eventually.of_forall fun x hx => by
          have hxI : x ∈ Icc 0 (ζ s₀) := Ioc_subset_Icc_self hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (adj.hφ_nonneg s₀ ⟨le_rfl, hs.le⟩ x hxI)]
          have he : Real.exp (a s₀ * x ^ 2 / (2 * k)) * coldWeight a k s₀ x = 1 := by
            unfold coldWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : adj.φ s₀ x * |w s₀ x| =
              weightedAdj a k s adj.φ (s - s₀) x * (coldWeight a k s₀ x * |w s₀ x|) := by
            simp only [weightedAdj, sub_sub_cancel]
            linear_combination (adj.φ s₀ x * |w s₀ x|) * he.symm
          have hwnn : 0 ≤ weightedAdj a k s adj.φ (s - s₀) x := by
            simp only [weightedAdj, sub_sub_cancel]
            exact mul_nonneg (Real.exp_pos _).le (adj.hφ_nonneg s₀ ⟨le_rfl, hs.le⟩ x hxI)
          rw [h1]
          exact mul_le_mul_of_nonneg_left (hS₀ x hxI) hwnn)
        (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hζ0_pos.le)
      rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at hbd
      have hCL1_le : CL1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      have hCL1_nn : 0 ≤ CL1 := le_trans (Real.exp_pos 4).le (le_max_left _ _)
      calc |∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x|
          ≤ (∫ x in (0 : ℝ)..ζ s₀, weightedAdj a k s adj.φ (s - s₀) x) * S₀ := hbd
        _ ≤ (CL1 * √(a s) * Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) * I₀) * S₀ :=
            mul_le_mul_of_nonneg_right hL1 hS₀nn
        _ = CL1 * (√(a s) * Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r)) * S₀ * I₀ := by ring
        _ ≤ CL1 * (a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r))) * S₀ * I₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_transfer hCL1_nn) hS₀nn) hI₀_nn
        _ ≤ C * (a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r))) * S₀ * I₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCL1_le (by positivity)) hS₀nn) hI₀_nn
        _ = C * a s₀ * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) * S₀ * I₀ := by ring
    have hforce : |∫ t in s₀..s, ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x| ≤
        C * a s * F s * I₀ := by
      have hgrad := adjoint_grad_L1_pointwise adj hd hdk ha hζ1 hA.continuous hε.continuous
        ha1 ha' hζlo hζhi hζ' hAa hεb hslow
      have hsq_ge1 : 1 ≤ √(a s) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt has1
      have hsq_le : √(a s) ≤ a s := by
        have h1 : √(a s) ≤ √((a s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [has1])
        rwa [Real.sqrt_sq (by linarith [has1])] at h1
      have hCL1_nn : 0 ≤ CL1 := le_trans (Real.exp_pos 4).le (le_max_left _ _)
      have hC1_nn : 0 ≤ C1 := by positivity
      have hC2_nn : 0 ≤ C2 := by positivity
      have hpt : ∀ t ∈ Ico s₀ s,
          |∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x| ≤
            F t * (if s - t ≤ shortScale d k / (a s) ^ 2 then
              (C1 * √(a s) * I₀) * (√(s - t))⁻¹
            else
              (C2 * √(a s) * I₀) * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r)) := by
        intro t ht
        have htI : t ∈ Icc s₀ s := ⟨ht.1, ht.2.le⟩
        have hζt : 0 < ζ t := by linarith [hζlo t htI]
        have hmaj_c : ContinuousOn (fun x => Real.exp (a t * x ^ 2 / (2 * k)) * |adj.φx t x| * F t)
            (Icc 0 (ζ t)) := by
          have hline : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζ t)) :=
            continuousOn_const.prodMk continuousOn_id
          have h1 := ContinuousOn.comp (g := Function.uncurry adj.φx) (f := fun x : ℝ => (t, x))
            adj.hφx_cont hline (fun x hx => ⟨htI, hx⟩)
          have h2 : Continuous fun x => Real.exp (a t * x ^ 2 / (2 * k)) := by fun_prop
          exact (h2.continuousOn.mul h1.abs).mul continuousOn_const
        have hbd := intervalIntegral.norm_integral_le_of_norm_le hζt.le
          (f := fun x => adj.φx t x * G t x)
          (g := fun x => Real.exp (a t * x ^ 2 / (2 * k)) * |adj.φx t x| * F t)
          (Eventually.of_forall fun x hx => by
            have hxI : x ∈ Icc 0 (ζ t) := Ioc_subset_Icc_self hx
            rw [Real.norm_eq_abs, abs_mul]
            have he : Real.exp (a t * x ^ 2 / (2 * k)) * coldWeight a k t x = 1 := by
              unfold coldWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have h1 : |adj.φx t x| * |G t x| =
                Real.exp (a t * x ^ 2 / (2 * k)) * |adj.φx t x| * (coldWeight a k t x * |G t x|) := by
              linear_combination (|adj.φx t x| * |G t x|) * he.symm
            rw [h1]
            exact mul_le_mul_of_nonneg_left (hGbd t htI x hxI) (by positivity))
          (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hζt.le)
        rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at hbd
        have hτ : s - t ∈ Ioc 0 (s - s₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hg := hgrad (s - t) hτ
        simp only [sub_sub_cancel] at hg
        refine hbd.trans ?_
        have hFt_nn : 0 ≤ F t := (hFpos t htI).le
        have h1 := mul_le_mul_of_nonneg_right hg hFt_nn
        refine h1.trans ?_
        split_ifs with hshort
        · have hle := mul_le_mul_of_nonneg_left hsq_ge1 hC1_nn
          have hpos_rest : 0 ≤ (√(s - t))⁻¹ * I₀ * F t := by positivity
          have := mul_le_mul_of_nonneg_right hle hpos_rest
          linarith only [this]
        · exact le_of_eq (by ring)
      have hconv := forcing_convolution_integral_le hd hdk hs (by positivity) (by positivity)
        ha hF ha1 ha' hFpos hFlog hForce_int hpt
      refine hconv.trans ?_
      have hC_ge : 2 * Real.exp 1 * C1 + (4 * k / d) * C2 ≤ C :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc (2 * Real.exp 1 * (C1 * √(a s) * I₀) + (4 * k / d) * (C2 * √(a s) * I₀)) * F s
          = (2 * Real.exp 1 * C1 + (4 * k / d) * C2) * √(a s) * F s * I₀ := by ring
        _ ≤ C * a s * F s * I₀ := by
            have h1 := mul_le_mul hC_ge hsq_le (Real.sqrt_nonneg _) (le_trans zero_le_one (smoothSupConst_ge_one d k))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hFpos s ⟨hs.le, le_rfl⟩).le) hI₀_nn
    rw [hid, ← hI₀_eq]
    have htri1 := abs_sub ((∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x) -
      d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t))
      (∫ t in s₀..s, ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x)
    have htri2 := abs_sub (∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x)
      (d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t))
    linarith [htri1, htri2, hinit, hbdry, hforce]
  -- Extract pointwise bound at every interior `x₀ ∈ (0, ζ s)` via `c1Bump_scaled_props`
  have hinterior : ∀ x₀ ∈ Ioo 0 (ζ s),
      coldWeight a k s x₀ * |w s x₀| ≤
        C * a s * (F s + H s * coldWeight a k s (ζ s)) +
        C * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
    intro x₀ hx₀
    set Kcoef : ℝ := C * a s * F s + C * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀
    have hK_nn : 0 ≤ Kcoef := by
      have := smoothSupConst_ge_one d k
      have := (hFpos s ⟨hs.le, le_rfl⟩).le
      positivity
    have hHs_pos : 0 < H s := hHpos s ⟨hs.le, le_rfl⟩
    have hraw : |w s x₀| ≤ Kcoef * Real.exp (a s * x₀ ^ 2 / (2 * k)) + H s * barrierJ d a ζ s x₀ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η : ℝ := ε / (1 + Kcoef + H s)
      have hη : 0 < η := by positivity
      have hw_at : ContinuousAt (w s) x₀ := hw_cont_s.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
      have hE_at : ContinuousAt (fun x => Real.exp (a s * x ^ 2 / (2 * k))) x₀ :=
        (by fun_prop : Continuous fun x => Real.exp (a s * x ^ 2 / (2 * k))).continuousAt
      have hJ_at : ContinuousAt (barrierJ d a ζ s) x₀ :=
        (((barrierI_continuous d).comp (continuous_const.prodMk continuous_id)).div_const _).continuousAt
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hw_at η hη
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hE_at η hη
      obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousAt_iff.mp hJ_at η hη
      set δ : ℝ := min (min δ₁ δ₂) (min δ₃ (min (x₀ / 2) ((ζ s - x₀) / 2)))
      have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (lt_min (half_pos hx₀.1) (half_pos (sub_pos.mpr hx₀.2))))
      have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_le3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_l : 0 < x₀ - δ := by
        have : δ ≤ x₀ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith [hx₀.1]
      have hδ_r : x₀ + δ < ζ s := by
        have : δ ≤ (ζ s - x₀) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith [hx₀.2]
      obtain ⟨hψc, hψ'c, hψd, hψ0, hψ1, hψnn, hsupp, hψ_mass⟩ :=
        c1Bump_scaled_props hδ hδ_l hδ_r
      set ψ : ℝ → ℝ := fun x => (15 / (16 * δ)) * c1Bump ((x - x₀) / δ)
      set ψ' : ℝ → ℝ := fun x => (15 / (16 * δ)) * (c1BumpDeriv ((x - x₀) / δ) / δ)
      have hdu := hduality_ψ ψ ψ' hψc.continuousOn hψ'c.continuousOn (fun x _ => hψd x) hψ0 hψ1 (fun x _ => hψnn x)
      have hLHS : |w s x₀| - η ≤ |∫ x in (0 : ℝ)..ζ s, ψ x * w s x| := by
        have hdiff : (∫ x in (0 : ℝ)..ζ s, ψ x * w s x) - w s x₀ =
            ∫ x in (0 : ℝ)..ζ s, ψ x * (w s x - w s x₀) := by
          have hconst : w s x₀ = ∫ x in (0 : ℝ)..ζ s, ψ x * w s x₀ := by
            rw [intervalIntegral.integral_mul_const, hψ_mass, one_mul]
          conv_lhs => rw [hconst]
          have hint1 : IntervalIntegrable (fun x => ψ x * w s x) volume 0 (ζ s) :=
            (hψc.continuousOn.mul hw_cont_s).intervalIntegrable_of_Icc (μ := volume) hζs_pos.le
          have hint2 : IntervalIntegrable (fun x => ψ x * w s x₀) volume 0 (ζ s) :=
            (hψc.mul_const (w s x₀)).intervalIntegrable (μ := volume) 0 (ζ s)
          rw [← intervalIntegral.integral_sub hint1 hint2]
          exact intervalIntegral.integral_congr fun x _ => by ring
        have herr_w : |∫ x in (0 : ℝ)..ζ s, ψ x * (w s x - w s x₀)| ≤ η := by
          rw [← Real.norm_eq_abs]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le hζs_pos.le
            (f := fun x => ψ x * (w s x - w s x₀)) (g := fun x => ψ x * η)
            (Eventually.of_forall fun x _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψnn x)]
              by_cases h0 : ψ x = 0
              · rw [h0, zero_mul, zero_mul]
              · have hlt := hsupp x h0
                have hlt1 : dist x x₀ < δ₁ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hlt hδ_le1
                have hw' := h1 hlt1; rw [Real.dist_eq] at hw'
                exact mul_le_mul_of_nonneg_left hw'.le (hψnn x))
            ((hψc.mul_const η).intervalIntegrable (μ := volume) 0 (ζ s))
          rw [intervalIntegral.integral_mul_const, hψ_mass, one_mul] at hbd
          exact hbd
        have htri := abs_sub_abs_le_abs_sub (w s x₀) (∫ x in (0 : ℝ)..ζ s, ψ x * w s x)
        rw [abs_sub_comm, hdiff] at htri
        linarith
      have hI0_ub : (∫ x in (0 : ℝ)..ζ s, Real.exp (a s * x ^ 2 / (2 * k)) * ψ x) ≤
          Real.exp (a s * x₀ ^ 2 / (2 * k)) + η := by
        have hEc : Continuous fun x => Real.exp (a s * x ^ 2 / (2 * k)) := by fun_prop
        set cE : ℝ := Real.exp (a s * x₀ ^ 2 / (2 * k)) + η
        have hint1 : IntervalIntegrable (fun x => Real.exp (a s * x ^ 2 / (2 * k)) * ψ x) volume 0 (ζ s) :=
          (hEc.mul hψc).intervalIntegrable (μ := volume) 0 (ζ s)
        have hint2 : IntervalIntegrable (fun x => cE * ψ x) volume 0 (ζ s) :=
          (hψc.const_mul cE).intervalIntegrable (μ := volume) 0 (ζ s)
        have hm := intervalIntegral.integral_mono_on hζs_pos.le hint1 hint2
          fun x _ => by
            by_cases h0 : ψ x = 0
            · rw [h0, mul_zero, mul_zero]
            · have hlt := hsupp x h0
              have hlt2 : dist x x₀ < δ₂ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hlt hδ_le2
              have he' := h2 hlt2; rw [Real.dist_eq] at he'
              have hle : Real.exp (a s * x ^ 2 / (2 * k)) ≤ cE := by
                simp only [cE]; linarith [(abs_lt.mp he').2]
              exact mul_le_mul_of_nonneg_right hle (hψnn x)
        rwa [intervalIntegral.integral_const_mul, hψ_mass, mul_one] at hm
      have hJ_ub : (∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x) ≤ barrierJ d a ζ s x₀ + η := by
        have hJc : Continuous (barrierJ d a ζ s) :=
          ((barrierI_continuous d).comp (continuous_const.prodMk continuous_id)).div_const _
        set cJ : ℝ := barrierJ d a ζ s x₀ + η
        have hint1 : IntervalIntegrable (fun x => ψ x * barrierJ d a ζ s x) volume 0 (ζ s) :=
          (hψc.mul hJc).intervalIntegrable (μ := volume) 0 (ζ s)
        have hint2 : IntervalIntegrable (fun x => ψ x * cJ) volume 0 (ζ s) :=
          (hψc.mul_const cJ).intervalIntegrable (μ := volume) 0 (ζ s)
        have hm := intervalIntegral.integral_mono_on hζs_pos.le hint1 hint2
          fun x _ => by
            by_cases h0 : ψ x = 0
            · rw [h0, zero_mul, zero_mul]
            · have hlt := hsupp x h0
              have hlt3 : dist x x₀ < δ₃ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hlt hδ_le3
              have hj' := h3 hlt3; rw [Real.dist_eq] at hj'
              have hle : barrierJ d a ζ s x ≤ cJ := by
                simp only [cJ]; linarith [(abs_lt.mp hj').2]
              exact mul_le_mul_of_nonneg_left hle (hψnn x)
        rwa [intervalIntegral.integral_mul_const, hψ_mass, one_mul] at hm
      have hη_eq : η * (1 + Kcoef + H s) = ε := div_mul_cancel₀ ε (by positivity)
      have hcomb : |w s x₀| - η ≤ Kcoef * (Real.exp (a s * x₀ ^ 2 / (2 * k)) + η) +
          H s * (barrierJ d a ζ s x₀ + η) :=
        hLHS.trans (hdu.trans (add_le_add (mul_le_mul_of_nonneg_left hI0_ub hK_nn)
          (mul_le_mul_of_nonneg_left hJ_ub hHs_pos.le)))
      linarith [hcomb, hη_eq]
    have hW_pos := coldWeight_pos a k s x₀
    have hmul := mul_le_mul_of_nonneg_left hraw hW_pos.le
    have hWe : coldWeight a k s x₀ * Real.exp (a s * x₀ ^ 2 / (2 * k)) = 1 := by
      unfold coldWeight; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hJbd := barrierJ_weighted_le hd hdk has1 (hζhi s ⟨hs.le, le_rfl⟩) hx₀.1.le hx₀.2.le hζs_pos
    have hExp_le : Real.exp (2 / d) ≤ C * a s := by
      have h1 : Real.exp (2 / d) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 := le_mul_of_one_le_right (le_trans zero_le_one (smoothSupConst_ge_one d k)) has1
      linarith
    calc coldWeight a k s x₀ * |w s x₀|
        ≤ coldWeight a k s x₀ * (Kcoef * Real.exp (a s * x₀ ^ 2 / (2 * k)) + H s * barrierJ d a ζ s x₀) := hmul
      _ = Kcoef * (coldWeight a k s x₀ * Real.exp (a s * x₀ ^ 2 / (2 * k))) +
            H s * (coldWeight a k s x₀ * barrierJ d a ζ s x₀) := by ring
      _ = Kcoef + H s * (coldWeight a k s x₀ * barrierJ d a ζ s x₀) := by rw [hWe, mul_one]
      _ ≤ Kcoef + H s * (Real.exp (2 / d) * coldWeight a k s (ζ s)) :=
          add_le_add (le_refl Kcoef) (mul_le_mul_of_nonneg_left hJbd hHs_pos.le)
      _ ≤ Kcoef + H s * ((C * a s) * coldWeight a k s (ζ s)) :=
          add_le_add (le_refl Kcoef) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hExp_le (coldWeight_pos a k s _).le) hHs_pos.le)
      _ = C * a s * (F s + H s * coldWeight a k s (ζ s)) +
            C * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ := by
          simp only [Kcoef]; ring
  intro x hx
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, show deriv (z s) 0 = 0 from hw0 s ⟨hs.le, le_rfl⟩, abs_zero, mul_zero]
    have := smoothSupConst_ge_one d k
    have := (hFpos s ⟨hs.le, le_rfl⟩).le
    have := (hHpos s ⟨hs.le, le_rfl⟩).le
    have := (coldWeight_pos a k s (ζ s)).le
    positivity
  · rcases hx.2.eq_or_lt with h1 | h1
    · have hcont : ContinuousOn (fun y => coldWeight a k s y * |w s y|) (Icc 0 (ζ s)) :=
        (coldWeight_continuous_x a k s).continuousOn.mul hw_cont_s.abs
      have htend : Tendsto (fun y => coldWeight a k s y * |w s y|) (𝓝[<] (ζ s))
          (𝓝 (coldWeight a k s (ζ s) * |w s (ζ s)|)) :=
        (hcont (ζ s) ⟨hζs_pos.le, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hζs_pos) Ioo_subset_Icc_self))
      rw [h1]
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hζs_pos) hinterior)
    · exact hinterior x ⟨h0, h1⟩

/-- Helper: extract weighted `L¹` norm from a uniform bound on all `C¹` test functions `0 ≤ ψ ≤ W`. -/
private lemma L1_extract_from_duality {L RHS : ℝ} {W W' w wx : ℝ → ℝ}
    (hL : 0 < L)
    (hWc : Continuous W) (hW'c : Continuous W') (hWd : ∀ x, HasDerivAt W (W' x) x)
    (hWnn : ∀ x, 0 ≤ W x) (hWle1 : ∀ x, W x ≤ 1)
    (hwc : ContinuousOn w (Icc 0 L)) (hwxc : ContinuousOn wx (Icc 0 L))
    (hwd : ∀ x ∈ Icc 0 L, HasDerivAt w (wx x) x)
    (hdual : ∀ (ψ ψ' : ℝ → ℝ),
      ContinuousOn ψ (Icc 0 L) → ContinuousOn ψ' (Icc 0 L) →
      (∀ x ∈ Icc 0 L, HasDerivAt ψ (ψ' x) x) →
      ψ 0 = 0 → ψ L = 0 →
      (∀ x ∈ Icc 0 L, 0 ≤ ψ x) → (∀ x ∈ Icc 0 L, ψ x ≤ W x) →
      |∫ x in (0 : ℝ)..L, ψ x * w x| ≤ RHS) :
    (∫ x in (0 : ℝ)..L, W x * |w x|) ≤ 2 * RHS := by
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (hWc.continuousOn.mul hwc.abs)
  set M := max Mw 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := min (L / 4) (ε / (4 * M))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le1 : δ ≤ L / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (4 * M) := min_le_right _ _
  set η : ℝ := ε / (2 * L)
  have hη_pos : 0 < η := by positivity
  obtain ⟨hχc, hχ'c, hχd, hχ_0, hχ_L, hχ_nn, hχ_le1, hχ_mid⟩ := c1Ramp_cutoff_props (L := L) hδ_pos
  set χ : ℝ → ℝ := fun x => c1Ramp (x / δ) * c1Ramp ((L - x) / δ)
  set χ' : ℝ → ℝ := fun x =>
    (c1RampDeriv (x / δ) / δ) * c1Ramp ((L - x) / δ) +
    c1Ramp (x / δ) * (c1RampDeriv ((L - x) / δ) * (-(1 / δ)))
  set denom : ℝ → ℝ := fun x => √((w x) ^ 2 + η ^ 2)
  have hden_pos : ∀ x, 0 < denom x := fun x => Real.sqrt_pos.mpr (by positivity)
  set sgn : ℝ → ℝ := fun x => w x / denom x
  set sgn' : ℝ → ℝ := fun x => η ^ 2 * wx x / (denom x) ^ 3
  have hsgn_abs : ∀ x, |sgn x| ≤ 1 := fun x => by
    rw [abs_div, abs_of_pos (hden_pos x), div_le_one (hden_pos x), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have hsgn_d : ∀ x ∈ Icc 0 L, HasDerivAt sgn (sgn' x) x := by
    intro x hx
    have hden_d : HasDerivAt denom (w x * wx x / denom x) x := by
      have h1 : HasDerivAt (fun y => (w y) ^ 2 + η ^ 2) (2 * w x * wx x) x :=
        (((hwd x hx).pow 2).add_const (η ^ 2)).congr_deriv (by ring)
      refine (h1.sqrt (by positivity : (w x) ^ 2 + η ^ 2 ≠ 0)).congr_deriv ?_; unfold denom; ring
    refine ((hwd x hx).div hden_d (hden_pos x).ne').congr_deriv ?_
    have hsq : (denom x) ^ 2 = (w x) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
    have hne : denom x ≠ 0 := (hden_pos x).ne'
    simp only [sgn']; field_simp; linear_combination (wx x) * hsq
  have hden_c : ContinuousOn denom (Icc 0 L) := ((hwc.pow 2).add continuousOn_const).sqrt
  have hsgn_c : ContinuousOn sgn (Icc 0 L) := hwc.div hden_c fun x _ => (hden_pos x).ne'
  have hsgn'_c : ContinuousOn sgn' (Icc 0 L) :=
    (continuousOn_const.mul hwxc).div (hden_c.pow 3) fun x _ => pow_ne_zero 3 (hden_pos x).ne'
  set ψp : ℝ → ℝ := fun x => χ x * W x * ((1 + sgn x) / 2)
  set ψm : ℝ → ℝ := fun x => χ x * W x * ((1 - sgn x) / 2)
  have hbd_p : |∫ x in (0 : ℝ)..L, ψp x * w x| ≤ RHS := by
    set ψp' : ℝ → ℝ := fun x =>
      (χ' x * W x + χ x * W' x) * ((1 + sgn x) / 2) + (χ x * W x) * (sgn' x / 2)
    refine hdual ψp ψp'
      ((hχc.continuousOn.mul hWc.continuousOn).mul ((continuousOn_const.add hsgn_c).div_const 2))
      ((((hχ'c.continuousOn.mul hWc.continuousOn).add (hχc.continuousOn.mul hW'c.continuousOn)).mul
        ((continuousOn_const.add hsgn_c).div_const 2)).add
        ((hχc.continuousOn.mul hWc.continuousOn).mul (hsgn'_c.div_const 2)))
      (fun x hx => by
        have h1 := ((hχd x).fun_mul (hWd x)).fun_mul
          (((hasDerivAt_const x (1 : ℝ)).fun_add (hsgn_d x hx)).div_const 2)
        refine h1.congr_deriv ?_; simp only [ψp']; ring)
      (by simp only [ψp, hχ_0, zero_mul]) (by simp only [ψp, hχ_L, zero_mul])
      (fun x _ => mul_nonneg (mul_nonneg (hχ_nn x) (hWnn x)) (by linarith [(abs_le.mp (hsgn_abs x)).1]))
      (fun x _ => by
        have h1 : (1 + sgn x) / 2 ≤ 1 := by linarith [(abs_le.mp (hsgn_abs x)).2]
        have h2 : χ x * W x ≤ W x := mul_le_of_le_one_left (hWnn x) (hχ_le1 x)
        exact le_trans (mul_le_of_le_one_right (mul_nonneg (hχ_nn x) (hWnn x)) h1) h2)
  have hbd_m : |∫ x in (0 : ℝ)..L, ψm x * w x| ≤ RHS := by
    set ψm' : ℝ → ℝ := fun x =>
      (χ' x * W x + χ x * W' x) * ((1 - sgn x) / 2) + (χ x * W x) * (-(sgn' x) / 2)
    refine hdual ψm ψm'
      ((hχc.continuousOn.mul hWc.continuousOn).mul ((continuousOn_const.sub hsgn_c).div_const 2))
      ((((hχ'c.continuousOn.mul hWc.continuousOn).add (hχc.continuousOn.mul hW'c.continuousOn)).mul
        ((continuousOn_const.sub hsgn_c).div_const 2)).add
        ((hχc.continuousOn.mul hWc.continuousOn).mul (hsgn'_c.neg.div_const 2)))
      (fun x hx => by
        have h1 := ((hχd x).fun_mul (hWd x)).fun_mul
          (((hasDerivAt_const x (1 : ℝ)).fun_sub (hsgn_d x hx)).div_const 2)
        refine h1.congr_deriv ?_; simp only [ψm']; ring)
      (by simp only [ψm, hχ_0, zero_mul]) (by simp only [ψm, hχ_L, zero_mul])
      (fun x _ => mul_nonneg (mul_nonneg (hχ_nn x) (hWnn x)) (by linarith [(abs_le.mp (hsgn_abs x)).2]))
      (fun x _ => by
        have h1 : (1 - sgn x) / 2 ≤ 1 := by linarith [(abs_le.mp (hsgn_abs x)).1]
        have h2 : χ x * W x ≤ W x := mul_le_of_le_one_left (hWnn x) (hχ_le1 x)
        exact le_trans (mul_le_of_le_one_right (mul_nonneg (hχ_nn x) (hWnn x)) h1) h2)
  have hpm_diff : (∫ x in (0 : ℝ)..L, χ x * W x * (sgn x * w x)) ≤ 2 * RHS := by
    have hp_int : IntervalIntegrable (fun x => ψp x * w x) volume 0 L :=
      (((hχc.continuousOn.mul hWc.continuousOn).mul ((continuousOn_const.add hsgn_c).div_const 2)).mul
        hwc).intervalIntegrable_of_Icc (μ := volume) hL.le
    have hm_int : IntervalIntegrable (fun x => ψm x * w x) volume 0 L :=
      (((hχc.continuousOn.mul hWc.continuousOn).mul ((continuousOn_const.sub hsgn_c).div_const 2)).mul
        hwc).intervalIntegrable_of_Icc (μ := volume) hL.le
    have heq : (∫ x in (0 : ℝ)..L, χ x * W x * (sgn x * w x)) =
        (∫ x in (0 : ℝ)..L, ψp x * w x) - (∫ x in (0 : ℝ)..L, ψm x * w x) := by
      rw [← intervalIntegral.integral_sub hp_int hm_int]
      exact intervalIntegral.integral_congr fun x _ => by simp only [ψp, ψm]; ring
    rw [heq]
    linarith [(abs_le.mp hbd_p).2, (abs_le.mp hbd_m).1]
  have hsmooth_err : ∀ x, |w x| - sgn x * w x ≤ η := fun x => by
    have hden_le : denom x ≤ |w x| + η := by
      rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) hη_pos.le)]
      apply Real.sqrt_le_sqrt
      have hsq : |w x| ^ 2 = (w x) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (w x), hη_pos]
    have h1 : |w x| - sgn x * w x = |w x| * (denom x - |w x|) / denom x := by
      have hsq : |w x| * |w x| = w x * w x := by rw [← sq, ← sq, sq_abs]
      have hne : denom x ≠ 0 := (hden_pos x).ne'
      simp only [sgn]; field_simp; linear_combination hsq
    rw [h1]
    have hrat : |w x| / denom x ≤ 1 := by
      rw [div_le_one (hden_pos x), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have hnn : 0 ≤ denom x - |w x| := by
      have : |w x| ≤ denom x := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      linarith
    calc |w x| * (denom x - |w x|) / denom x = (|w x| / denom x) * (denom x - |w x|) := by ring
      _ ≤ 1 * η := mul_le_mul hrat (by linarith) hnn zero_le_one
      _ = η := one_mul η
  have hcut_c : ContinuousOn (fun x => (1 - χ x) * (W x * |w x|)) (Icc 0 L) :=
    (continuousOn_const.sub hχc.continuousOn).mul (hWc.continuousOn.mul hwc.abs)
  have hcut_err : (∫ x in (0 : ℝ)..L, (1 - χ x) * (W x * |w x|)) ≤ ε / 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := δ) (c := L)
      ((hcut_c.mono (Icc_subset_Icc le_rfl (by linarith [hδ_le1, hL]))).intervalIntegrable_of_Icc (μ := volume) hδ_pos.le)
      ((hcut_c.mono (Icc_subset_Icc hδ_pos.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith [hδ_le1, hL]))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (a := δ) (b := L - δ) (c := L)
      ((hcut_c.mono (Icc_subset_Icc hδ_pos.le (by linarith [hδ_pos]))).intervalIntegrable_of_Icc (μ := volume) (by linarith [hδ_le1, hL]))
      ((hcut_c.mono (Icc_subset_Icc (by linarith [hδ_le1, hL]) le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith [hδ_pos]))
    have hmid0 : (∫ x in δ..(L - δ), (1 - χ x) * (W x * |w x|)) = 0 := by
      rw [show (∫ x in δ..(L - δ), (1 - χ x) * (W x * |w x|)) = ∫ _ in δ..(L - δ), (0 : ℝ) from
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx
          rw [hχ_mid x hx, sub_self, zero_mul],
        intervalIntegral.integral_zero]
    have hbound_pt : ∀ x ∈ Icc 0 L, (1 - χ x) * (W x * |w x|) ≤ M := fun x hx => by
      have h1' : 1 - χ x ≤ 1 := by linarith [hχ_nn x]
      have h2' : W x * |w x| ≤ M := by
        have hb : ‖W x * |w x|‖ ≤ Mw := hMw x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hWnn x) (abs_nonneg _))] at hb
        exact le_trans hb (le_max_left _ _)
      exact le_trans (mul_le_of_le_one_left (mul_nonneg (hWnn x) (abs_nonneg _)) h1') h2'
    have hL1 : (∫ x in (0 : ℝ)..δ, (1 - χ x) * (W x * |w x|)) ≤ δ * M := by
      have hm := intervalIntegral.integral_mono_on hδ_pos.le
        ((hcut_c.mono (Icc_subset_Icc le_rfl (by linarith [hδ_le1, hL]))).intervalIntegrable_of_Icc (μ := volume) hδ_pos.le)
        (intervalIntegrable_const (μ := volume) (c := M))
        fun x hx => hbound_pt x ⟨hx.1, by linarith [hx.2, hδ_le1, hL]⟩
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have hR1 : (∫ x in (L - δ)..L, (1 - χ x) * (W x * |w x|)) ≤ δ * M := by
      have hm := intervalIntegral.integral_mono_on (a := L - δ) (b := L) (by linarith [hδ_pos])
        ((hcut_c.mono (Icc_subset_Icc (by linarith [hδ_le1, hL]) le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith [hδ_pos]))
        (intervalIntegrable_const (μ := volume) (c := M))
        fun x hx => hbound_pt x ⟨by linarith [hx.1, hδ_le1, hL], hx.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, show L - (L - δ) = δ by ring] at hm
      exact hm
    have h2δM : 2 * δ * M ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right hδ_le2 (by positivity : 0 ≤ 2 * M)
      have e : ε / (4 * M) * (2 * M) = ε / 2 := by field_simp; ring
      linarith
    linarith
  have hsm_c : ContinuousOn (fun x => χ x * W x * (|w x| - sgn x * w x)) (Icc 0 L) :=
    (hχc.continuousOn.mul hWc.continuousOn).mul (hwc.abs.sub (hsgn_c.mul hwc))
  have hsm_err : (∫ x in (0 : ℝ)..L, χ x * W x * (|w x| - sgn x * w x)) ≤ ε / 2 := by
    have hm := intervalIntegral.integral_mono_on hL.le
      (hsm_c.intervalIntegrable_of_Icc (μ := volume) hL.le)
      (intervalIntegrable_const (μ := volume) (c := η))
      fun x _ => by
        have hχW_le1 : χ x * W x ≤ 1 := (mul_le_of_le_one_left (hWnn x) (hχ_le1 x)).trans (hWle1 x)
        have hχW_nn : 0 ≤ χ x * W x := mul_nonneg (hχ_nn x) (hWnn x)
        exact le_trans (mul_le_mul_of_nonneg_left (hsmooth_err x) hχW_nn)
          (mul_le_of_le_one_left hη_pos.le hχW_le1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have e : L * η = ε / 2 := by simp only [η]; field_simp
    linarith
  have hmain_int : IntervalIntegrable (fun x => χ x * W x * (sgn x * w x)) volume 0 L :=
    ((hχc.continuousOn.mul hWc.continuousOn).mul (hsgn_c.mul hwc)).intervalIntegrable_of_Icc (μ := volume) hL.le
  have hdecomp : (∫ x in (0 : ℝ)..L, W x * |w x|) =
      (∫ x in (0 : ℝ)..L, χ x * W x * (sgn x * w x)) +
      (∫ x in (0 : ℝ)..L, (1 - χ x) * (W x * |w x|)) +
      (∫ x in (0 : ℝ)..L, χ x * W x * (|w x| - sgn x * w x)) := by
    rw [← intervalIntegral.integral_add hmain_int (hcut_c.intervalIntegrable_of_Icc (μ := volume) hL.le),
      ← intervalIntegral.integral_add (hmain_int.add (hcut_c.intervalIntegrable_of_Icc (μ := volume) hL.le))
        (hsm_c.intervalIntegrable_of_Icc (μ := volume) hL.le)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hdecomp]
  linarith [hpm_diff, hcut_err, hsm_err]

/-- **Smooth-coefficient weighted `L¹` gradient transport bound** (`coldgradv5:theorem`, `r = 1`).
Assumes `ContDiff ℝ 2 ζ`, `ContDiff ℝ 1 A`, `ContDiff ℝ 1 ε`, `1/4 ≤ ζ ≤ 2`, and concrete
slow-parameter bounds on `[s₀, s]`. -/
theorem coldgradv5_L1_smooth {d k s₀ s : ℝ} {a ζ A ε H F : ℝ → ℝ} {z G : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hd : 0 < d) (hdk : d ≤ k) (hs : s₀ < s)
    (hU : IsOpen U) (hsub : {p : ℝ × ℝ | p.1 ∈ Icc s₀ s ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U)
    (hz : ContDiffOn ℝ 3 (Function.uncurry z) U)
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 2 ζ) (hA : ContDiff ℝ 1 A) (hε : ContDiff ℝ 1 ε)
    (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    (ha2 : ∀ t ∈ Icc s₀ s, 2 ≤ a t)
    (hζlo : ∀ t ∈ Icc s₀ s, 1 / 4 ≤ ζ t) (hζhi : ∀ t ∈ Icc s₀ s, ζ t ≤ 2)
    (hHpos : ∀ t ∈ Icc s₀ s, 0 < H t) (hFpos : ∀ t ∈ Icc s₀ s, 0 < F t)
    (ha' : ∀ t ∈ Icc s₀ s, |deriv a t| ≤ 1 / 4)
    (hζ' : ∀ t ∈ Icc s₀ s, |deriv ζ t| ≤ 1 / 4)
    (hAa : ∀ t ∈ Icc s₀ s, |A t - a t| ≤ 1 / 2)
    (hεb : ∀ t ∈ Icc s₀ s, |ε t| ≤ 1 / 2)
    (hslow : ∀ t ∈ Icc s₀ s,
      (|A t - a t| + |ε t| + |deriv a t|) * (4 * a t / k + 2 / k + 1) ≤ d * a t / (2 * k))
    (hFlog : ∀ t ∈ Icc s₀ s, |deriv F t / F t| ≤ (d / (4 * k)) * a t)
    (hAα : ∀ t ∈ Icc s₀ s, 1 / (2 * a t) ≤ A t - barrierAlpha a t)
    (herr : ∀ t ∈ Icc s₀ s,
      |deriv H t / H t| + |ε t| + (12 / d) * |deriv a t| +
        (2 * a t / d + 4) * |deriv ζ t| ≤ 1 / (2 * a t))
    (hG : ∀ t ∈ Icc s₀ s, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x)
    (hw0 : ∀ t ∈ Icc s₀ s, deriv (z t) 0 = 0)
    (hwζ : ∀ t ∈ Icc s₀ s, |deriv (z t) (ζ t)| ≤ H t)
    (hGbd : ∀ t ∈ Icc s₀ s, (∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |G t x|) ≤ F t) :
    (∫ x in (0 : ℝ)..ζ s, coldWeight a k s x * |deriv (z s) x|) ≤
      smoothL1Const d k * a s * (F s + H s * coldWeight a k s (ζ s)) +
      smoothL1Const d k * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) *
        (∫ x in (0 : ℝ)..ζ s₀, coldWeight a k s₀ x * |deriv (z s₀) x|) := by
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  have ha1 : ∀ t ∈ Icc s₀ s, 1 ≤ a t := fun t ht => by linarith [ha2 t ht]
  have has1 : 1 ≤ a s := ha1 s ⟨hs.le, le_rfl⟩
  have has01 : 1 ≤ a s₀ := ha1 s₀ ⟨le_rfl, hs.le⟩
  have hζs_pos : 0 < ζ s := by linarith [hζlo s ⟨hs.le, le_rfl⟩]
  have hζ0_pos : 0 < ζ s₀ := by linarith [hζlo s₀ ⟨le_rfl, hs.le⟩]
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  obtain ⟨hzt_c, hzx_c, hzxx_c, _, _, _, _, hzxx_d, _, _, _, _, _⟩ := smooth_pde_partials hU hz
  set w : ℝ → ℝ → ℝ := fun t x => deriv (z t) x
  set wx : ℝ → ℝ → ℝ := fun t x => deriv (w t) x
  have hline_s : ContinuousOn (fun x : ℝ => (s, x)) (Icc 0 (ζ s)) :=
    continuousOn_const.prodMk continuousOn_id
  have hline_0 : ContinuousOn (fun x : ℝ => (s₀, x)) (Icc 0 (ζ s₀)) :=
    continuousOn_const.prodMk continuousOn_id
  have hw_cont_s : ContinuousOn (w s) (Icc 0 (ζ s)) :=
    ContinuousOn.comp (g := Function.uncurry w) (f := fun x : ℝ => (s, x))
      hzx_c hline_s (fun x hx => hsub ⟨⟨hs.le, le_rfl⟩, hx⟩)
  have hwx_cont_s : ContinuousOn (wx s) (Icc 0 (ζ s)) :=
    ContinuousOn.comp (g := Function.uncurry wx) (f := fun x : ℝ => (s, x))
      hzxx_c hline_s (fun x hx => hsub ⟨⟨hs.le, le_rfl⟩, hx⟩)
  have hw_cont_0 : ContinuousOn (w s₀) (Icc 0 (ζ s₀)) :=
    ContinuousOn.comp (g := Function.uncurry w) (f := fun x : ℝ => (s₀, x))
      hzx_c hline_0 (fun x hx => hsub ⟨⟨le_rfl, hs.le⟩, hx⟩)
  have hw_cont_bdry : ContinuousOn (fun t => w t (ζ t)) (Icc s₀ s) :=
    ContinuousOn.comp (g := Function.uncurry w) (f := fun t => (t, ζ t))
      hzx_c (continuousOn_id.prodMk hζ.continuous.continuousOn)
      (fun t ht => hsub ⟨ht, by linarith [hζlo t ht], le_rfl⟩)
  set I_init : ℝ := ∫ x in (0 : ℝ)..ζ s₀, coldWeight a k s₀ x * |w s₀ x|
  have hIinit_nn : 0 ≤ I_init :=
    intervalIntegral.integral_nonneg hζ0_pos.le fun x _ =>
      mul_nonneg (coldWeight_pos a k s₀ x).le (abs_nonneg _)
  set C1 := 96 * Real.exp 2 / √d
  set C2 := 192 * Real.exp 3 / √(d * shortScale d k)
  set Chalf : ℝ := max (max 1 (2 * Real.exp (2 / d))) (2 * Real.exp 1 * C1 + (4 * k / d) * C2)
  have hChalf_ge1 : 1 ≤ Chalf := le_trans (le_max_left _ _) (le_max_left _ _)
  set RHS : ℝ := Chalf * a s * (F s + H s * coldWeight a k s (ζ s)) +
    Chalf * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * I_init
  have hduality_ψ : ∀ (ψ ψ' : ℝ → ℝ),
      ContinuousOn ψ (Icc 0 (ζ s)) → ContinuousOn ψ' (Icc 0 (ζ s)) →
      (∀ x ∈ Icc 0 (ζ s), HasDerivAt ψ (ψ' x) x) →
      ψ 0 = 0 → ψ (ζ s) = 0 →
      (∀ x ∈ Icc 0 (ζ s), 0 ≤ ψ x) → (∀ x ∈ Icc 0 (ζ s), ψ x ≤ coldWeight a k s x) →
      |∫ x in (0 : ℝ)..ζ s, ψ x * w s x| ≤ RHS := by
    intro ψ ψ' hψc hψ'c hψd hψ0 hψ1 hψnn hψub
    obtain ⟨adj⟩ := backward_adjoint_exists hd hs hζ hA hε hζlo hψc hψ'c hψd hψ0 hψ1 hψnn
    obtain ⟨hid, hForce_int⟩ := duality_identity adj hζ1 hA.continuous hε.continuous
      (fun t ht => by linarith [hζlo t ht]) hU hsub hz hw0 hG
    have hbdry := duality_boundary_bound adj hd ha hζ1 hH hA.continuous hε.continuous
      ha2 hζlo hζhi hHpos hAα herr hw_cont_bdry hwζ
    have hS0_one : ∀ x ∈ Icc 0 (ζ s), weightedAdj a k s adj.φ 0 x ≤ 1 := by
      intro x hx
      simp only [weightedAdj, sub_zero, adj.hφ_term x hx]
      have he : Real.exp (a s * x ^ 2 / (2 * k)) * coldWeight a k s x = 1 := by
        unfold coldWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact (mul_le_mul_of_nonneg_left (hψub x hx) (Real.exp_pos _).le).trans_eq he
    have hinit : |∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x| ≤
        Chalf * a s₀ * Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * I_init := by
      have hinf := adjoint_Linf_decay adj hd hdk ha hζ.continuous hA.continuous
        (fun t ht => by linarith [ha2 t ht]) (fun t ht => by linarith [hζlo t ht]) hζhi hslow hS0_one
        (s - s₀) ⟨by linarith, le_rfl⟩
      simp only [sub_sub_cancel, one_mul] at hinf
      have hmaj_c : ContinuousOn
          (fun x => Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) * (coldWeight a k s₀ x * |w s₀ x|))
          (Icc 0 (ζ s₀)) :=
        continuousOn_const.mul ((coldWeight_continuous_x a k s₀).continuousOn.mul hw_cont_0.abs)
      have hbd := intervalIntegral.norm_integral_le_of_norm_le hζ0_pos.le
        (f := fun x => adj.φ s₀ x * w s₀ x)
        (g := fun x => Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) * (coldWeight a k s₀ x * |w s₀ x|))
        (Eventually.of_forall fun x hx => by
          have hxI : x ∈ Icc 0 (ζ s₀) := Ioc_subset_Icc_self hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (adj.hφ_nonneg s₀ ⟨le_rfl, hs.le⟩ x hxI)]
          have he : Real.exp (a s₀ * x ^ 2 / (2 * k)) * coldWeight a k s₀ x = 1 := by
            unfold coldWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : adj.φ s₀ x * |w s₀ x| =
              weightedAdj a k s adj.φ (s - s₀) x * (coldWeight a k s₀ x * |w s₀ x|) := by
            simp only [weightedAdj, sub_sub_cancel]
            linear_combination (adj.φ s₀ x * |w s₀ x|) * he.symm
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by simpa [weightedAdj, sub_sub_cancel] using hinf x hxI)
            (mul_nonneg (coldWeight_pos a k s₀ x).le (abs_nonneg _)))
        (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hζ0_pos.le)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hbd
      have hint_nn : 0 ≤ ∫ r in s₀..s, a r :=
        intervalIntegral.integral_nonneg hs.le fun r hr => by linarith [ha2 r hr]
      have hexp_le : Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) ≤
          Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) := by
        apply Real.exp_le_exp.mpr
        have hfrac : d / (2 * k) = 2 * (d / (4 * k)) := by ring
        rw [hfrac]
        nlinarith [div_pos hd (by positivity : 0 < 4 * k), hint_nn]
      have h1le : 1 ≤ Chalf * a s₀ := one_le_mul_of_one_le_of_one_le hChalf_ge1 has01
      calc |∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x|
          ≤ Real.exp (-(d / (2 * k)) * ∫ r in s₀..s, a r) * I_init := hbd
        _ ≤ Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) * I_init :=
            mul_le_mul_of_nonneg_right hexp_le hIinit_nn
        _ ≤ (Chalf * a s₀) * Real.exp (-(d / (4 * k) * ∫ r in s₀..s, a r)) * I_init := by
            have hEpos := Real.exp_pos (-(d / (4 * k) * ∫ r in s₀..s, a r))
            have h := mul_le_mul_of_nonneg_right h1le (mul_nonneg hEpos.le hIinit_nn)
            rw [one_mul, ← mul_assoc] at h
            exact h
    have hbdry_ub : |d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t)| ≤
        Chalf * a s * (H s * coldWeight a k s (ζ s)) := by
      have hJc : Continuous (barrierJ d a ζ s) :=
        ((barrierI_continuous d).comp (continuous_const.prodMk continuous_id)).div_const _
      have hmono := intervalIntegral.integral_mono_on hζs_pos.le
        ((hψc.mul hJc.continuousOn).intervalIntegrable_of_Icc (μ := volume) hζs_pos.le)
        (((coldWeight_continuous_x a k s).mul hJc).intervalIntegrable (μ := volume) 0 (ζ s))
        fun x hx => mul_le_mul_of_nonneg_right (hψub x hx) (barrierJ_nonneg hx.1 hζs_pos)
      have hJL1 := barrierJ_L1_le hd hdk has1 hζs_pos (hζhi s ⟨hs.le, le_rfl⟩)
      have hC_ge : 2 * Real.exp (2 / d) ≤ Chalf * a s := by
        have h1 : 2 * Real.exp (2 / d) ≤ Chalf := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 := le_mul_of_one_le_right (le_trans zero_le_one hChalf_ge1) has1
        linarith
      calc |d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t)|
          ≤ H s * ∫ x in (0 : ℝ)..ζ s, ψ x * barrierJ d a ζ s x := hbdry
        _ ≤ H s * (2 * Real.exp (2 / d) * coldWeight a k s (ζ s)) :=
            mul_le_mul_of_nonneg_left (hmono.trans hJL1) (hHpos s ⟨hs.le, le_rfl⟩).le
        _ = (2 * Real.exp (2 / d)) * (H s * coldWeight a k s (ζ s)) := by ring
        _ ≤ (Chalf * a s) * (H s * coldWeight a k s (ζ s)) :=
            mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (hHpos s ⟨hs.le, le_rfl⟩).le (coldWeight_pos a k s _).le)
    have hforce : |∫ t in s₀..s, ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x| ≤
        Chalf * a s * F s := by
      have hgrad := adjoint_grad_sup_pointwise adj hd hdk ha hζ1 hA.continuous hε.continuous
        ha1 ha' hζlo hζhi hζ' hAa hεb hslow hS0_one
      have hGeq_c : ContinuousOn (fun p : ℝ × ℝ =>
          deriv (fun r => z r p.2) p.1 - d * deriv (deriv (z p.1)) p.2 +
            A p.1 * p.2 * deriv (z p.1) p.2 - ε p.1 * z p.1 p.2) U :=
        (((hzt_c.sub (continuousOn_const.mul hzxx_c)).add
          (((hA.continuous.comp continuous_fst).continuousOn.mul continuousOn_snd).mul hzx_c)).sub
          ((hε.continuous.comp continuous_fst).continuousOn.mul hz.continuousOn))
      have hpt : ∀ t ∈ Ico s₀ s,
          |∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x| ≤
            F t * (if s - t ≤ shortScale d k / (a s) ^ 2 then
              C1 * (√(s - t))⁻¹
            else
              C2 * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r)) := by
        intro t ht
        have htI : t ∈ Icc s₀ s := ⟨ht.1, ht.2.le⟩
        have hζt : 0 < ζ t := by linarith [hζlo t htI]
        set K_t : ℝ := if s - t ≤ shortScale d k / (a s) ^ 2 then C1 * (√(s - t))⁻¹
          else C2 * a t * Real.exp (-(d / (2 * k)) * ∫ r in t..s, a r)
        have hKt_nn : 0 ≤ K_t := by
          unfold K_t; split_ifs <;> have : 0 ≤ a t := by linarith [ha2 t htI]
          · positivity
          · positivity
        have hGt_c : ContinuousOn (G t) (Icc 0 (ζ t)) := by
          have hline : ContinuousOn (fun x : ℝ => (t, x)) (Icc 0 (ζ t)) :=
            continuousOn_const.prodMk continuousOn_id
          have h1 := ContinuousOn.comp (g := fun p : ℝ × ℝ =>
              deriv (fun r => z r p.2) p.1 - d * deriv (deriv (z p.1)) p.2 +
                A p.1 * p.2 * deriv (z p.1) p.2 - ε p.1 * z p.1 p.2)
            (f := fun x : ℝ => (t, x)) hGeq_c hline (fun x hx => hsub ⟨htI, hx⟩)
          exact h1.congr fun x hx => hG t htI x hx
        have hmaj_c : ContinuousOn (fun x => K_t * (coldWeight a k t x * |G t x|)) (Icc 0 (ζ t)) :=
          continuousOn_const.mul ((coldWeight_continuous_x a k t).continuousOn.mul hGt_c.abs)
        have hbd := intervalIntegral.norm_integral_le_of_norm_le hζt.le
          (f := fun x => adj.φx t x * G t x)
          (g := fun x => K_t * (coldWeight a k t x * |G t x|))
          (Eventually.of_forall fun x hx => by
            have hxI : x ∈ Icc 0 (ζ t) := Ioc_subset_Icc_self hx
            rw [Real.norm_eq_abs, abs_mul]
            have he : Real.exp (a t * x ^ 2 / (2 * k)) * coldWeight a k t x = 1 := by
              unfold coldWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have h1 : |adj.φx t x| * |G t x| =
                (Real.exp (a t * x ^ 2 / (2 * k)) * |adj.φx t x|) * (coldWeight a k t x * |G t x|) := by
              linear_combination (|adj.φx t x| * |G t x|) * he.symm
            rw [h1]
            have hτ : s - t ∈ Ioc 0 (s - s₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
            have hg := hgrad (s - t) hτ x (by simpa [sub_sub_cancel] using hxI)
            simp only [sub_sub_cancel, mul_one] at hg
            exact mul_le_mul_of_nonneg_right hg (mul_nonneg (coldWeight_pos a k t x).le (abs_nonneg _)))
          (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hζt.le)
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hbd
        calc |∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x|
            ≤ K_t * ∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |G t x| := hbd
          _ ≤ K_t * F t := mul_le_mul_of_nonneg_left (hGbd t htI) hKt_nn
          _ = F t * K_t := mul_comm _ _
      have hconv := forcing_convolution_integral_le hd hdk hs (by positivity) (by positivity)
        ha hF ha1 ha' hFpos hFlog hForce_int hpt
      refine hconv.trans ?_
      have hC_ge : 2 * Real.exp 1 * C1 + (4 * k / d) * C2 ≤ Chalf * a s := by
        have h1 : 2 * Real.exp 1 * C1 + (4 * k / d) * C2 ≤ Chalf := le_max_right _ _
        have h2 := le_mul_of_one_le_right (le_trans zero_le_one hChalf_ge1) has1
        linarith
      exact mul_le_mul_of_nonneg_right hC_ge (hFpos s ⟨hs.le, le_rfl⟩).le
    rw [hid]
    have htri1 := abs_sub ((∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x) -
      d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t))
      (∫ t in s₀..s, ∫ x in (0 : ℝ)..ζ t, adj.φx t x * G t x)
    have htri2 := abs_sub (∫ x in (0 : ℝ)..ζ s₀, adj.φ s₀ x * w s₀ x)
      (d * ∫ t in s₀..s, adj.φx t (ζ t) * w t (ζ t))
    simp only [RHS]
    linarith [htri1, htri2, hinit, hbdry_ub, hforce]
  have hWd : ∀ x, HasDerivAt (coldWeight a k s) (-(a s * x / k) * coldWeight a k s x) x := fun x => by
    have h1 : HasDerivAt (fun y => -(a s * y ^ 2 / (2 * k))) (-(a s * x / k)) x :=
      (((((hasDerivAt_id' x).pow 2).const_mul (a s)).div_const (2 * k)).neg).congr_deriv (by ring)
    refine (h1.exp).congr_deriv ?_; simp only [coldWeight]; ring
  have hW'c : Continuous (fun x => -(a s * x / k) * coldWeight a k s x) :=
    ((continuous_const.mul continuous_id).div_const k).neg.mul (coldWeight_continuous_x a k s)
  have hWle1 : ∀ x, coldWeight a k s x ≤ 1 := fun x => by
    unfold coldWeight
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (by linarith [has1]) (sq_nonneg x)) (by positivity)))
  have hL1_le := L1_extract_from_duality (L := ζ s) (RHS := RHS)
    (W := coldWeight a k s) (W' := fun x => -(a s * x / k) * coldWeight a k s x)
    (w := w s) (wx := wx s) hζs_pos (coldWeight_continuous_x a k s) hW'c hWd
    (fun x => (coldWeight_pos a k s x).le) hWle1 hw_cont_s hwx_cont_s
    (fun x hx => hzxx_d (s, x) (hsub ⟨⟨hs.le, le_rfl⟩, hx⟩)) hduality_ψ
  refine hL1_le.trans_eq ?_
  simp only [smoothL1Const, RHS, Chalf, C1, C2, I_init, w]
  ring

end ThermoBlowup.GradTransport
