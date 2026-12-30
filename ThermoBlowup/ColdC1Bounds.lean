/-
# Differentiating the cold representations (Theorem `coldregv3:theorem`, Step 4)

Along a curve of parameters `t ↦ c(t)` the pulled-back cold solutions (`PBSol`) are assumed to
be uniformly differentiable at `t₀` in the sense of `UDeriv` (this is what smooth dependence of
the initial-value problem gives, `ColdShoot.lean`). This file differentiates the integral
representations of `ColdPB.lean`, exactly as the paper does in Step 4:
* `PBHyp.psi`: the derivative of `Ψ = u'/u - u_K'/u_K` is
  `(Dc₀/ν)∫₀^x e^B + (c₀/ν)∫₀^x e^B DB` with `B(s, x)` the exponent of `coldregv3:psi-exact`;
* `PBHyp.chi`: `D log u - D log u_K = ∫₀^x DΨ`;
* `PBHyp.phi`: the derivative of the class correction `φ = w - w(1) + D_c` is
  `Dc₃∫_x^1∫₀^σ e^E + c₃∫_x^1∫₀^σ e^E DE`.
-/
import ThermoBlowup.ColdPB
import ThermoBlowup.ColdEdgeDeriv

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- The exponent of `coldregv3:psi-exact` (pulled back), at `p = (s, x)`. -/
noncomputable def pbB (ν c₁ : ℝ) (uK u w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ * (p.2 ^ 2 - p.1 ^ 2) / (2 * ν) + w p.1 + log (uK p.1) + log (u p.1) - log (uK p.2) -
    log (u p.2)

/-- The exponent of the temperature correction, at `p = (s, σ)`. -/
noncomputable def pbE (c₁ : ℝ) (u w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ * (p.2 ^ 2 - p.1 ^ 2) / 2 + w p.1 + log (u p.1)

/-! ### The pulled-back depth and its `c₁`-derivative -/

lemma pbW_eq_Wd (c σ : ℝ) : pbW c σ = Wd c σ := by
  rw [pbW_eq, Wd, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext s; ring

lemma pbD_eq_depth (c x : ℝ) : pbD c x = depth c 1 x := by
  unfold pbD depth Wint
  have i : ∀ a b : ℝ, IntervalIntegrable (Wd c) MeasureTheory.volume a b :=
    fun a b => (continuous_Wd c).intervalIntegrable a b
  rw [intervalIntegral.integral_interval_sub_left (i 0 1) (i 0 x)]
  congr 1; funext σ; exact pbW_eq_Wd c σ

/-- **Scaling of the depth**: `depth(a, ℓ, ℓx) = depth(aℓ², 1, x)`. -/
lemma depth_scale {a ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) : depth a ℓ (ℓ * x) = depth (a * ℓ ^ 2) 1 x := by
  have hW : ∀ σ, ℓ * Wd a (ℓ * σ) = Wd (a * ℓ ^ 2) σ := by
    intro σ
    rw [Wd_eq_jPow, Wd_eq_jPow, show a * (ℓ * σ) ^ 2 = a * ℓ ^ 2 * σ ^ 2 by ring]
    ring
  have i : ∀ (c : ℝ) (a' b : ℝ), IntervalIntegrable (Wd c) MeasureTheory.volume a' b :=
    fun c a' b => (continuous_Wd c).intervalIntegrable a' b
  have e1 : depth a ℓ (ℓ * x) = ∫ ξ in (ℓ * x)..ℓ, Wd a ξ := by
    unfold depth Wint; rw [intervalIntegral.integral_interval_sub_left (i a 0 ℓ) (i a 0 (ℓ * x))]
  have e2 : depth (a * ℓ ^ 2) 1 x = ∫ σ in x..1, Wd (a * ℓ ^ 2) σ := by
    unfold depth Wint; rw [intervalIntegral.integral_interval_sub_left (i _ 0 1) (i _ 0 x)]
  rw [e1, e2]
  have e3 : ∫ σ in x..1, Wd (a * ℓ ^ 2) σ = ℓ * ∫ σ in x..1, Wd a (ℓ * σ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext σ; exact (hW σ).symm
  rw [e3, intervalIntegral.integral_comp_mul_left (fun ξ => Wd a ξ) hℓ.ne', smul_eq_mul, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]

/-- The `c`-derivative of `W_c(σ) = 2cσ J₀(cσ²)`. -/
noncomputable def WdC (c σ : ℝ) : ℝ := 2 * σ * jPow 0 (c * σ ^ 2) + 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2)

lemma hasDerivAt_Wd_param (c σ : ℝ) : HasDerivAt (fun c => Wd c σ) (WdC c σ) c := by
  have e : (fun c => Wd c σ) = fun c => 2 * c * σ * jPow 0 (c * σ ^ 2) := funext fun c => Wd_eq_jPow c σ
  rw [e]
  have h1 : HasDerivAt (fun c => jPow 0 (c * σ ^ 2)) (jPow 1 (c * σ ^ 2) * (1 * σ ^ 2)) c :=
    HasDerivAt.comp (h := fun x => x * σ ^ 2) c (hasDerivAt_jPow 0 (c * σ ^ 2))
      ((hasDerivAt_id' c).mul_const (σ ^ 2))
  have h0 : HasDerivAt (fun c : ℝ => 2 * c * σ) (2 * 1 * σ) c :=
    ((hasDerivAt_id' c).const_mul 2).mul_const σ
  have h2 := h0.mul h1
  refine h2.congr_deriv ?_
  unfold WdC
  ring

lemma jPow_le_exp_abs (k : ℕ) (c : ℝ) : jPow k c ≤ exp |c| := by
  unfold jPow
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖((1 - t ^ 2) / 2) ^ k * exp (c * ((1 - t ^ 2) / 2))‖ ≤
      exp |c| := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2) / 2 ≤ 1 := by nlinarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _), abs_of_pos (exp_pos _)]
    have he : exp (c * ((1 - t ^ 2) / 2)) ≤ exp |c| := by
      apply exp_le_exp.mpr
      calc c * ((1 - t ^ 2) / 2) ≤ |c| * ((1 - t ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) h0
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        _ = |c| := mul_one _
    calc ((1 - t ^ 2) / 2) ^ k * exp (c * ((1 - t ^ 2) / 2)) ≤ 1 * exp |c| :=
          mul_le_mul (pow_le_one₀ h0 h1) he (exp_pos _).le zero_le_one
      _ = exp |c| := one_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans this

lemma continuous_jPow (k : ℕ) : Continuous (jPow k) :=
  continuous_iff_continuousAt.mpr fun c => (hasDerivAt_jPow k c).continuousAt

lemma continuous_WdC (c : ℝ) : Continuous (WdC c) := by
  unfold WdC
  have h0 := continuous_jPow 0
  have h1 := continuous_jPow 1
  fun_prop

/-- **The `c`-derivative of the depth**:
`∂_c depth(c, 1, x) = ∫_x^1 ∂_c W_c(σ) dσ`. -/
lemma hasDerivAt_depth_param (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun c => depth c 1 x) (∫ σ in x..1, WdC c σ) c := by
  have i : ∀ (c : ℝ) (a' b : ℝ), IntervalIntegrable (Wd c) MeasureTheory.volume a' b :=
    fun c a' b => (continuous_Wd c).intervalIntegrable a' b
  have e : (fun c => depth c 1 x) = fun c => ∫ σ in x..1, Wd c σ := by
    funext c; unfold depth Wint; rw [intervalIntegral.integral_interval_sub_left (i c 0 1) (i c 0 x)]
  rw [e]
  have hbd : ∀ σ ∈ Set.uIoc x 1, ∀ c' ∈ Metric.ball c 1,
      ‖WdC c' σ‖ ≤ (2 + 2 * (|c| + 1)) * exp (|c| + 1) := by
    intro σ hσ c' hc'
    rw [uIoc_of_le hx.2] at hσ
    have hσ0 : 0 ≤ σ := hx.1.trans hσ.1.le
    have hσ1 : σ ≤ 1 := hσ.2
    have hc'' : |c'| ≤ |c| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hc'
      have := abs_sub_abs_le_abs_sub c' c; linarith
    have hJ : ∀ k : ℕ, |jPow k (c' * σ ^ 2)| ≤ exp (|c| + 1) := by
      intro k
      rw [abs_of_nonneg (jPow_nonneg k _)]
      refine (jPow_le_exp_abs k _).trans (exp_le_exp.mpr ?_)
      have hs2 : σ ^ 2 ≤ 1 := by nlinarith
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      calc |c'| * σ ^ 2 ≤ |c'| * 1 := mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
        _ ≤ |c| + 1 := by linarith
    rw [Real.norm_eq_abs]
    unfold WdC
    have h1 : |2 * σ * jPow 0 (c' * σ ^ 2)| ≤ 2 * exp (|c| + 1) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hσ0]
      have := hJ 0
      have : 2 * σ ≤ 2 := by linarith
      nlinarith [abs_nonneg (jPow 0 (c' * σ ^ 2)), exp_pos (|c| + 1)]
    have h2 : |2 * c' * σ ^ 3 * jPow 1 (c' * σ ^ 2)| ≤ 2 * (|c| + 1) * exp (|c| + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (pow_nonneg hσ0 3)]
      have hs3 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ0 hσ1
      have := hJ 1
      calc 2 * |c'| * σ ^ 3 * |jPow 1 (c' * σ ^ 2)| ≤ 2 * (|c| + 1) * 1 * exp (|c| + 1) := by
            gcongr
        _ = 2 * (|c| + 1) * exp (|c| + 1) := by ring
    have := abs_add_le (2 * σ * jPow 0 (c' * σ ^ 2)) (2 * c' * σ ^ 3 * jPow 1 (c' * σ ^ 2))
    nlinarith
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := x) (b := 1) (F := fun c σ => Wd c σ)
    (F' := fun c σ => WdC c σ) (x₀ := c) (bound := fun _ => (2 + 2 * (|c| + 1)) * exp (|c| + 1))
    (Metric.ball_mem_nhds c one_pos)
    (Eventually.of_forall fun c' => (continuous_Wd c').aestronglyMeasurable)
    (i c x 1) (continuous_WdC c).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun σ hσ c' hc' => hbd σ hσ c' hc')
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun σ _ c' _ => hasDerivAt_Wd_param c' σ)
  exact this.2

/-- `0 ≤ ∂_cW_c(σ) ≤ (1/c + 1/2) W_c(σ)` for `c > 0`, `σ ∈ [0, 1]`. -/
lemma WdC_bounds {c σ : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    0 ≤ WdC c σ ∧ WdC c σ ≤ (1 / c + 1 / 2) * Wd c σ := by
  rw [Wd_eq_jPow]
  unfold WdC
  have h0 := jPow_pos 0 (c * σ ^ 2)
  have h1 := jPow_nonneg 1 (c * σ ^ 2)
  have h2 := jPow_succ_le 0 (c * σ ^ 2)
  have hs2 : σ ^ 2 ≤ 1 := by nlinarith
  constructor
  · positivity
  · have e : (1 / c + 1 / 2) * (2 * c * σ * jPow 0 (c * σ ^ 2)) =
        2 * σ * jPow 0 (c * σ ^ 2) + c * σ * jPow 0 (c * σ ^ 2) := by field_simp
    rw [e]
    have h3 : 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2) ≤ c * σ * jPow 0 (c * σ ^ 2) := by
      have h4 : 2 * c * σ ^ 3 * jPow 1 (c * σ ^ 2) ≤ 2 * c * σ ^ 3 * (jPow 0 (c * σ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 2 * c * σ ^ 3 * (jPow 0 (c * σ ^ 2) / 2) = c * σ * jPow 0 (c * σ ^ 2) * σ ^ 2 := by
        ring
      have h6 : c * σ * jPow 0 (c * σ ^ 2) * σ ^ 2 ≤ c * σ * jPow 0 (c * σ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
      linarith
    linarith

/-- `0 ≤ ∂_c depth(c, 1, x) ≤ (1/c + 1/2) depth(c, 1, x)` for `c > 0`, `x ∈ [0, 1]`. -/
lemma depthC_bounds {c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∫ σ in x..1, WdC c σ ∧ ∫ σ in x..1, WdC c σ ≤ (1 / c + 1 / 2) * depth c 1 x := by
  have i : ∀ (a' b : ℝ), IntervalIntegrable (Wd c) MeasureTheory.volume a' b :=
    fun a' b => (continuous_Wd c).intervalIntegrable a' b
  have hd : depth c 1 x = ∫ σ in x..1, Wd c σ := by
    unfold depth Wint; rw [intervalIntegral.integral_interval_sub_left (i 0 1) (i 0 x)]
  constructor
  · apply intervalIntegral.integral_nonneg hx.2
    intro σ hσ; exact (WdC_bounds hc (hx.1.trans hσ.1) hσ.2).1
  · rw [hd, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx.2 ((continuous_WdC c).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_Wd c)).intervalIntegrable _ _)
    intro σ hσ; exact (WdC_bounds hc (hx.1.trans hσ.1) hσ.2).2

/-- Hypotheses for differentiating the pulled-back cold system along a curve at `t₀`. -/
structure PBHyp (ν t₀ : ℝ) (c₀ c₁ c₂ c₃ : ℝ → ℝ) (uK uK1 u u1 w w1 : ℝ → ℝ → ℝ)
    (Dc₀ Dc₁ Dc₃ : ℝ) (DL Dl Dw : ℝ → ℝ) : Prop where
  hν : 0 < ν
  sol : ∀ᶠ t in 𝓝 t₀, PBSol ν (c₀ t) (c₁ t) (c₂ t) (c₃ t) (fun x => uK x t) (fun x => uK1 x t)
    (fun x => u x t) (fun x => u1 x t) (fun x => w x t) (fun x => w1 x t)
  pos : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Icc (0 : ℝ) 1, 0 < uK x t ∧ 0 < u x t
  hc₀ : HasDerivAt c₀ Dc₀ t₀
  hc₁ : HasDerivAt c₁ Dc₁ t₀
  hc₃ : HasDerivAt c₃ Dc₃ t₀
  hL : UDeriv (Icc 0 1) (fun x t => log (uK x t)) DL t₀
  hl : UDeriv (Icc 0 1) (fun x t => log (u x t)) Dl t₀
  hw : UDeriv (Icc 0 1) w Dw t₀

namespace PBHyp

variable {ν t₀ : ℝ} {c₀ c₁ c₂ c₃ : ℝ → ℝ} {uK uK1 u u1 w w1 : ℝ → ℝ → ℝ} {Dc₀ Dc₁ Dc₃ : ℝ}
  {DL Dl Dw : ℝ → ℝ}

lemma contL (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => log (uK x t)) (Icc 0 1) := by
  filter_upwards [H.sol, H.pos] with t h1 h2
  exact h1.cuK.log fun x hx => (h2 x hx).1.ne'

lemma contl (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => log (u x t)) (Icc 0 1) := by
  filter_upwards [H.sol, H.pos] with t h1 h2
  exact h1.cu.log fun x hx => (h2 x hx).2.ne'

lemma contw (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => w x t) (Icc 0 1) := by
  filter_upwards [H.sol] with t h1
  exact h1.cw

lemma cDL (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ContinuousOn DL (Icc 0 1) := H.hL.continuousOn H.contL

lemma cDl (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ContinuousOn Dl (Icc 0 1) := H.hl.continuousOn H.contl

lemma cDw (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ContinuousOn Dw (Icc 0 1) := H.hw.continuousOn H.contw

/-- The square `[0, 1]²` and its two projections. -/
lemma mapsTo_fst : MapsTo (fun p : ℝ × ℝ => p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
  fun _ hp => hp.1

lemma mapsTo_snd : MapsTo (fun p : ℝ × ℝ => p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
  fun _ hp => hp.2

lemma abs_sq_sub_sq_le {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    |p.2 ^ 2 - p.1 ^ 2| ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  rw [abs_le]; constructor <;> nlinarith

/-- **The exponent `B` is uniformly differentiable.** -/
lemma udB (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    UDeriv (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun p t => pbB ν (c₁ t) (fun x => uK x t) (fun x => u x t) (fun x => w x t) p)
      (fun p => Dc₁ * (p.2 ^ 2 - p.1 ^ 2) / (2 * ν) + Dw p.1 + DL p.1 + Dl p.1 - DL p.2 -
        Dl p.2) t₀ := by
  have hν := H.hν
  have h1 := UDeriv.mul_left (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) H.hc₁
    (g := fun p : ℝ × ℝ => (p.2 ^ 2 - p.1 ^ 2) / (2 * ν)) (A := 1 / (2 * ν)) (fun p hp => by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ν)]
      exact div_le_div_of_nonneg_right (abs_sq_sub_sq_le hp) (by positivity))
  have h2 := H.hw.comp_index mapsTo_fst
  have h3 := H.hL.comp_index mapsTo_fst
  have h4 := H.hl.comp_index mapsTo_fst
  have h5 := H.hL.comp_index mapsTo_snd
  have h6 := H.hl.comp_index mapsTo_snd
  have := ((((h1.add h2).add h3).add h4).sub h5).sub h6
  refine (this.congr ?_).congr_deriv ?_
  · exact Eventually.of_forall fun t p _ => by simp only [pbB]; ring
  · intro p _; ring

lemma contB (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn
      (fun p => pbB ν (c₁ t) (fun x => uK x t) (fun x => u x t) (fun x => w x t) p)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  filter_upwards [H.contL, H.contl, H.contw] with t hL hl hw
  have hf := mapsTo_fst
  have hs := mapsTo_snd
  simp only [pbB]
  exact (((((by fun_prop : Continuous fun p : ℝ × ℝ => c₁ t * (p.2 ^ 2 - p.1 ^ 2) / (2 * ν)
    ).continuousOn.add (hw.comp continuousOn_fst hf)).add (hL.comp continuousOn_fst hf)).add
    (hl.comp continuousOn_fst hf)).sub (hL.comp continuousOn_snd hs)).sub
    (hl.comp continuousOn_snd hs)

/-- A bound for `∫₀^x F(s, x) ds` on `[0, 1]` when `F` is continuous on the square. -/
lemma bound_int₂ {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, |∫ s in (0 : ℝ)..x, F (s, x)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine ⟨|M|, fun x hx => ?_⟩
  have hb : ∀ s ∈ Set.uIoc 0 x, ‖F (s, x)‖ ≤ |M| := by
    intro s hs
    rw [uIoc_of_le hx.1] at hs
    exact (hM (s, x) ⟨⟨hs.1.le, hs.2.trans hx.2⟩, hx⟩).trans (le_abs_self M)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
  calc _ ≤ |M| * x := this
    _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
    _ = |M| := mul_one _

/-- **The derivative of `Ψ = u'/u - u_K'/u_K`** (differentiating `coldregv3:psi-exact`). -/
lemma psi (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    UDeriv (Icc (0 : ℝ) 1) (fun x t => u1 x t / u x t - uK1 x t / uK x t)
      (fun x => Dc₀ / ν * (∫ s in (0 : ℝ)..x,
          exp (pbB ν (c₁ t₀) (fun x => uK x t₀) (fun x => u x t₀) (fun x => w x t₀) (s, x))) +
        c₀ t₀ / ν * ∫ s in (0 : ℝ)..x,
          exp (pbB ν (c₁ t₀) (fun x => uK x t₀) (fun x => u x t₀) (fun x => w x t₀) (s, x)) *
          (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x)) t₀ := by
  have hν := H.hν
  have hI := UDeriv.integral_exp₂ H.udB H.contB
  have hB0 := H.contB.self_of_nhds
  have hDB := H.udB.continuousOn H.contB
  obtain ⟨M₁, hM₁⟩ := bound_int₂ hB0.rexp
  obtain ⟨M₂, hM₂⟩ := bound_int₂ (hB0.rexp.mul hDB)
  set A := |c₀ t₀ / ν| + |Dc₀ / ν| + |M₁| + |M₂| with hA
  have hA0 : 0 ≤ A := by positivity
  have b1 : |Dc₀ / ν| ≤ A := by
    have := abs_nonneg (c₀ t₀ / ν); have := abs_nonneg M₁; have := abs_nonneg M₂; linarith
  have b2 : |c₀ t₀ / ν| ≤ A := by
    have := abs_nonneg (Dc₀ / ν); have := abs_nonneg M₁; have := abs_nonneg M₂; linarith
  have b3 : M₁ ≤ A := by
    have := abs_nonneg (Dc₀ / ν); have := abs_nonneg (c₀ t₀ / ν); have := le_abs_self M₁
    have := abs_nonneg M₂; linarith
  have b4 : M₂ ≤ A := by
    have := abs_nonneg (Dc₀ / ν); have := abs_nonneg (c₀ t₀ / ν); have := le_abs_self M₂
    have := abs_nonneg M₁; linarith
  have hprod := UDeriv.mul (f := fun _ t => c₀ t / ν) (s := Icc (0 : ℝ) 1)
    (UDeriv.of_hasDerivAt (H.hc₀.div_const ν)) hI hA0 (fun _ _ => b2) (fun _ _ => b1)
    (fun x hx => (hM₁ x hx).trans b3) (fun x hx => (hM₂ x hx).trans b4)
  refine (hprod.congr ?_).congr_deriv ?_
  · filter_upwards [H.sol, H.pos] with t h1 h2 x hx
    have := h1.psi_eq hν.ne' (fun x hx => (h2 x hx).1) (fun x hx => (h2 x hx).2) hx
    simp only [pbB]
    rw [this]
  · intro x _
    simp only [pbB]

/-- The family `Ψ` is continuous in `x` for parameters near `t₀`. -/
lemma contPsi (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => u1 x t / u x t - uK1 x t / uK x t) (Icc 0 1) := by
  filter_upwards [H.sol, H.pos] with t h1 h2
  exact (h1.cu1.div h1.cu fun x hx => (h2 x hx).2.ne').sub
    (h1.cuK1.div h1.cuK fun x hx => (h2 x hx).1.ne')

/-- **`D log u - D log u_K = ∫₀^x DΨ`** (differentiating `χ = ∫₀^x Ψ`). -/
lemma chi (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) {DΨ : ℝ → ℝ}
    (hΨ : UDeriv (Icc (0 : ℝ) 1) (fun x t => u1 x t / u x t - uK1 x t / uK x t) DΨ t₀)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Dl x - DL x = ∫ s in (0 : ℝ)..x, DΨ s := by
  have h1 := H.hl.sub H.hL
  have h2 := UDeriv.integral zero_le_one hΨ H.contPsi (hΨ.continuousOn H.contPsi)
  have h3 := h2.congr (g := fun x t => log (u x t) - log (uK x t)) (by
    filter_upwards [H.sol, H.pos] with t h1 h2 x hx
    exact (h1.chi_eq (fun x hx => (h2 x hx).1) (fun x hx => (h2 x hx).2) hx).symm)
  exact (h1.hasDerivAt hx).unique (h3.hasDerivAt hx)

/-- **The temperature exponent `E` is uniformly differentiable.** -/
lemma udE (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    UDeriv (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (fun p t => pbE (c₁ t) (fun x => u x t) (fun x => w x t) p)
      (fun p => Dc₁ * (p.2 ^ 2 - p.1 ^ 2) / 2 + Dw p.1 + Dl p.1) t₀ := by
  have h1 := UDeriv.mul_left (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) H.hc₁
    (g := fun p : ℝ × ℝ => (p.2 ^ 2 - p.1 ^ 2) / 2) (A := 1) (fun p hp => by
      rw [abs_div, abs_two]; linarith [abs_sq_sub_sq_le hp])
  have := (h1.add (H.hw.comp_index mapsTo_fst)).add (H.hl.comp_index mapsTo_fst)
  refine (this.congr ?_).congr_deriv ?_
  · exact Eventually.of_forall fun t p _ => by simp only [pbE]; ring
  · intro p _; ring

lemma contE (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun p => pbE (c₁ t) (fun x => u x t) (fun x => w x t) p)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  filter_upwards [H.contl, H.contw] with t hl hw
  simp only [pbE]
  exact (((by fun_prop : Continuous fun p : ℝ × ℝ => c₁ t * (p.2 ^ 2 - p.1 ^ 2) / 2
    ).continuousOn.add (hw.comp continuousOn_fst mapsTo_fst)).add
    (hl.comp continuousOn_fst mapsTo_fst))

lemma contG (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ContinuousOn
      (fun σ => ∫ s in (0 : ℝ)..σ, exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t) (s, σ)))
      (Icc 0 1) := by
  filter_upwards [H.contl, H.contw] with t hl hw
  have hF : ContinuousOn (fun s => w s t + log (u s t)) (Icc 0 1) := hw.add hl
  have e : (fun σ => ∫ s in (0 : ℝ)..σ, exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t)
      (s, σ))) = fun σ => ∫ s in (0 : ℝ)..σ,
        exp (c₁ t * (σ ^ 2 - s ^ 2) / 2 + (fun s => w s t + log (u s t)) s) := by
    funext σ; congr 1; funext s; simp only [pbE, add_assoc]
  rw [e]
  exact continuousOn_pb_inner (c₁ t) hF

/-- **The derivative of the class correction** `Φ = c₃∫_x^1∫₀^σ e^E`: with
`φ = w - w(1) + D_c`, `Dw(x) - Dw(1) + D(D_c)(x) = Dc₃∫_x^1 G + c₃∫_x^1 DG`. -/
lemma phi (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    UDeriv (Icc (0 : ℝ) 1) (fun x t => c₃ t * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
        exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t) (s, σ)))
      (fun x => Dc₃ * (∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
          exp (pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, σ))) +
        c₃ t₀ * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
          exp (pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, σ)) *
            (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)) t₀ := by
  have hG := UDeriv.integral_exp₂ H.udE H.contE
  have hO := UDeriv.integral_outer hG H.contG
  have hG0 := H.contG.self_of_nhds
  have hDG := hG.continuousOn H.contG
  -- bounds
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hG0
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hDG
  have hb : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ σ ∈ Icc (0 : ℝ) 1, ‖g σ‖ ≤ M) →
      ∀ x ∈ Icc (0 : ℝ) 1, |∫ σ in x..1, g σ| ≤ |M| := by
    intro g M hg x hx
    have hb' : ∀ σ ∈ Set.uIoc x 1, ‖g σ‖ ≤ |M| := by
      intro σ hσ
      rw [uIoc_of_le hx.2] at hσ
      exact (hg σ ⟨hx.1.trans hσ.1.le, hσ.2⟩).trans (le_abs_self M)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb'
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)] at this
    calc _ ≤ |M| * (1 - x) := this
      _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (abs_nonneg _)
      _ = |M| := mul_one _
  set A := |c₃ t₀| + |Dc₃| + |M₁| + |M₂| with hA
  have hA0 : 0 ≤ A := by positivity
  have b1 : |Dc₃| ≤ A := by
    have := abs_nonneg (c₃ t₀); have := abs_nonneg M₁; have := abs_nonneg M₂; linarith
  have b2 : |c₃ t₀| ≤ A := by
    have := abs_nonneg Dc₃; have := abs_nonneg M₁; have := abs_nonneg M₂; linarith
  have b3 : |M₁| ≤ A := by
    have := abs_nonneg Dc₃; have := abs_nonneg (c₃ t₀); have := abs_nonneg M₂; linarith
  have b4 : |M₂| ≤ A := by
    have := abs_nonneg Dc₃; have := abs_nonneg (c₃ t₀); have := abs_nonneg M₁; linarith
  have hprod := UDeriv.mul (f := fun _ t => c₃ t) (UDeriv.of_hasDerivAt H.hc₃) hO hA0
    (fun _ _ => b2) (fun _ _ => b1) (fun x hx => (hb hM₁ x hx).trans b3)
    (fun x hx => (hb hM₂ x hx).trans b4)
  exact (hprod.congr (Eventually.of_forall fun _ _ _ => rfl)).congr_deriv fun _ _ => rfl

/-- The class identity `w(x) - w(1) + D_c(x) = c₃∫_x^1∫₀^σ e^E`, for parameters near `t₀`. -/
lemma phi_identity (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Icc (0 : ℝ) 1, w x t - w 1 t + pbD (c₁ t) x =
      c₃ t * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
        exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t) (s, σ)) := by
  filter_upwards [H.sol, H.pos] with t h1 h2 x hx
  have := h1.phi_eq (fun x hx => (h2 x hx).2) hx
  simp only [pbE]
  linarith

end PBHyp

/-! ### The pointwise derivative bounds of Step 4 -/

lemma one_add_mul_exp_neg_le_half {d : ℝ} (hd : 0 ≤ d) : (1 + d) * exp (-d) ≤ 2 * exp (-d / 2) := by
  have h1 : exp (-d) = exp (-d / 2) * exp (-d / 2) := by rw [← exp_add]; ring_nf
  have h2 : 1 + d ≤ 2 * exp (d / 2) := by have := add_one_le_exp (d / 2); linarith
  have h3 : exp (d / 2) * exp (-d / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [h1]
  calc (1 + d) * (exp (-d / 2) * exp (-d / 2)) ≤ 2 * exp (d / 2) * (exp (-d / 2) * exp (-d / 2)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * exp (-d / 2) * (exp (d / 2) * exp (-d / 2)) := by ring
    _ = 2 * exp (-d / 2) := by rw [h3, mul_one]

/-- `|∫₀^x f| ≤ ∫₀^x g` from `|f| ≤ g` on `[0, x]`. -/
lemma abs_integral_le_of_abs_le {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ContinuousOn f (Icc 0 x)) (hg : ContinuousOn g (Icc 0 x))
    (h : ∀ s ∈ Icc 0 x, |f s| ≤ g s) : |∫ s in (0 : ℝ)..x, f s| ≤ ∫ s in (0 : ℝ)..x, g s := by
  have i1 : IntervalIntegrable f MeasureTheory.volume 0 x :=
    (hf.mono (by rw [uIcc_of_le hx])).intervalIntegrable
  have i2 : IntervalIntegrable g MeasureTheory.volume 0 x :=
    (hg.mono (by rw [uIcc_of_le hx])).intervalIntegrable
  calc |∫ s in (0 : ℝ)..x, f s| ≤ ∫ s in (0 : ℝ)..x, |f s| :=
        intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ s in (0 : ℝ)..x, g s := intervalIntegral.integral_mono_on hx i1.abs i2 h

/-- **The pointwise bound for `DΨ`** (the differentiated `coldregv3:psi-exact`):
`|DΨ(x)| ≤ e^{θ+1}B(x)(|Dc₀|/c₀ + 2G)`, `G = |Dc₁|/(2ν) + G_w + 4K_L + 2M_χ + H`. -/
lemma dpsi_bound {ν c₀ c₁ θ Dc₀ Dc₁ KL Mχ Gw H Bk x : ℝ} {uK u w d DL Dl Dw : ℝ → ℝ}
    (hν : 0 < ν) (hc₀ : 0 < c₀) (hx : x ∈ Icc (0 : ℝ) 1)
    (huK : ∀ s ∈ Icc (0 : ℝ) 1, 0 < uK s) (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 < u s)
    (cuK : ContinuousOn uK (Icc 0 1)) (cu : ContinuousOn u (Icc 0 1))
    (cw : ContinuousOn w (Icc 0 1)) (cd : ContinuousOn d (Icc 0 1))
    (cDL : ContinuousOn DL (Icc 0 1)) (cDl : ContinuousOn Dl (Icc 0 1))
    (cDw : ContinuousOn Dw (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ d s) (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ θ + 1 - d s)
    (hmono : MonotoneOn (fun s => u s / uK s) (Icc 0 1))
    (hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ KL) (hMχ : ∀ s ∈ Icc (0 : ℝ) 1, |Dl s - DL s| ≤ Mχ)
    (hDw : ∀ s ∈ Icc (0 : ℝ) 1, |Dw s| ≤ Gw + H * d s) (hH : 0 ≤ H) (hGw : 0 ≤ Gw)
    (hK2 : c₀ / ν * ∫ s in (0 : ℝ)..x, (uK s / uK x) ^ 2 * exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) *
      exp (-d s / 2) ≤ Bk) :
    |Dc₀ / ν * (∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x))) +
      c₀ / ν * ∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)) *
        (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x)| ≤
      exp (θ + 1) * Bk * (|Dc₀| / c₀ + 2 * (|Dc₁| / (2 * ν) + Gw + 4 * KL + 2 * Mχ + H)) := by
  set G := |Dc₁| / (2 * ν) + Gw + 4 * KL + 2 * Mχ + H with hG
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans (hKL 0 ⟨le_rfl, zero_le_one⟩)
  have hMχ0 : 0 ≤ Mχ := (abs_nonneg _).trans (hMχ 0 ⟨le_rfl, zero_le_one⟩)
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hHG : H ≤ G := by
    rw [hG]; have : 0 ≤ |Dc₁| / (2 * ν) := by positivity
    linarith
  have hsub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hKx := huK x hx
  have hux := hu x hx
  set k := fun s => (uK s / uK x) ^ 2 * exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-d s / 2)
    with hk
  have hkc : ContinuousOn k (Icc 0 x) := by
    have hq : Continuous fun s : ℝ => exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) := by fun_prop
    exact ((((cuK.mono hsub).div_const _).pow 2).mul hq.continuousOn).mul
      ((cd.mono hsub).neg.div_const 2).rexp
  have hk0 : ∀ s ∈ Icc 0 x, 0 ≤ k s := fun s _ => by simp only [hk]; positivity
  -- the exponential factor
  have hBc : ContinuousOn (fun s => pbB ν c₁ uK u w (s, x)) (Icc 0 x) := by
    simp only [pbB]
    have hq : Continuous fun s : ℝ => c₁ * (x ^ 2 - s ^ 2) / (2 * ν) := by fun_prop
    exact ((((hq.continuousOn.add (cw.mono hsub)).add
      ((cuK.mono hsub).log fun s hs => (huK s (hsub hs)).ne')).add
      ((cu.mono hsub).log fun s hs => (hu s (hsub hs)).ne')).sub continuousOn_const).sub
      continuousOn_const
  have heB : ∀ s ∈ Icc 0 x, exp (pbB ν c₁ uK u w (s, x)) ≤ exp (θ + 1) * (k s * exp (-d s / 2)) := by
    intro s hs
    have hs' := hsub hs
    have hKs := huK s hs'
    have hus := hu s hs'
    have e : exp (pbB ν c₁ uK u w (s, x)) = exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (w s) *
        (uK s / uK x) * (u s / u x) := by
      simp only [pbB]
      rw [exp_sub, exp_sub, exp_add, exp_add, exp_add, exp_log hKs, exp_log hus, exp_log hKx,
        exp_log hux]
      field_simp
    rw [e]
    have hr : u s / u x ≤ uK s / uK x := by
      have := hmono hs' hx hs.2
      simp only at this
      rw [div_le_div_iff₀ hux hKx]
      rw [div_le_div_iff₀ hKs hKx] at this
      nlinarith
    have hws : exp (w s) ≤ exp (θ + 1) * exp (-d s) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hw s hs'])
    have hdd : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by rw [← exp_add]; ring_nf
    simp only [hk]
    calc exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (w s) * (uK s / uK x) * (u s / u x) ≤
        exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) * (exp (θ + 1) * exp (-d s)) * (uK s / uK x) *
          (uK s / uK x) := by gcongr
      _ = exp (θ + 1) * ((uK s / uK x) ^ 2 * exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) *
          exp (-d s / 2) * exp (-d s / 2)) := by rw [hdd]; ring
  -- the derivative factor
  have hDB : ∀ s ∈ Icc 0 x, |Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x| ≤
      G * (1 + d s) := by
    intro s hs
    have hs' := hsub hs
    have h1 : |Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν)| ≤ |Dc₁| / (2 * ν) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ν)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : |x ^ 2 - s ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
      nlinarith [abs_nonneg Dc₁]
    have e : Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x =
        Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + 2 * DL s + (Dl s - DL s) - 2 * DL x -
          (Dl x - DL x) := by ring
    rw [e]
    have h2 := hDw s hs'
    have h3 := hKL s hs'
    have h4 := hKL x hx
    have h5 := hMχ s hs'
    have h6 := hMχ x hx
    have hds := hd s hs'
    have t1 := abs_add_le (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν)) (Dw s)
    have t2 := abs_add_le (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s) (2 * DL s)
    have t3 := abs_add_le (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + 2 * DL s) (Dl s - DL s)
    have t4 := abs_sub (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + 2 * DL s + (Dl s - DL s))
      (2 * DL x)
    have t5 := abs_sub (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + 2 * DL s + (Dl s - DL s) -
      2 * DL x) (Dl x - DL x)
    have e2 : |2 * DL s| = 2 * |DL s| := by rw [abs_mul, abs_two]
    have e3 : |2 * DL x| = 2 * |DL x| := by rw [abs_mul, abs_two]
    have h8 : G * (1 + d s) = G + G * d s := by ring
    have h9 : H * d s ≤ G * d s := mul_le_mul_of_nonneg_right hHG hds
    have h10 : |Dc₁| / (2 * ν) + Gw + 4 * KL + 2 * Mχ + H = G := hG.symm
    nlinarith
  -- the two integrals
  have hI1 : |∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x))| ≤
      exp (θ + 1) * ∫ s in (0 : ℝ)..x, k s := by
    rw [← intervalIntegral.integral_const_mul]
    apply abs_integral_le_of_abs_le hx.1 hBc.rexp (continuousOn_const.mul hkc)
    intro s hs
    rw [abs_of_pos (exp_pos _)]
    refine (heB s hs).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have := hk0 s hs
    have h1 : exp (-d s / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith [hd s (hsub hs)])
    nlinarith
  have hI2 : |∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)) *
      (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x)| ≤
      2 * G * exp (θ + 1) * ∫ s in (0 : ℝ)..x, k s := by
    rw [← intervalIntegral.integral_const_mul]
    have hq : Continuous fun s : ℝ => Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) := by fun_prop
    have hDBc : ContinuousOn (fun s => Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s -
        DL x - Dl x) (Icc 0 x) :=
      ((((hq.continuousOn.add (cDw.mono hsub)).add (cDL.mono hsub)).add (cDl.mono hsub)).sub
        continuousOn_const).sub continuousOn_const
    apply abs_integral_le_of_abs_le hx.1 (hBc.rexp.mul hDBc) (continuousOn_const.mul hkc)
    intro s hs
    have hs' := hsub hs
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h1 := heB s hs
    have h2 := hDB s hs
    have h3 := one_add_mul_exp_neg_le_half (hd s hs')
    have hks := hk0 s hs
    calc exp (pbB ν c₁ uK u w (s, x)) *
          |Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x| ≤
        exp (θ + 1) * (k s * exp (-d s / 2)) * (G * (1 + d s)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = exp (θ + 1) * G * k s * ((1 + d s) * exp (-d s / 2)) := by ring
      _ ≤ exp (θ + 1) * G * k s * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h4 : (1 + d s) * exp (-d s / 2) ≤ 2 := by
            have h5 : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by
              rw [← exp_add]; ring_nf
            have h6 := exp_pos (-d s / 2)
            rw [h5] at h3
            have : (1 + d s) * exp (-d s / 2) * exp (-d s / 2) ≤ 2 * exp (-d s / 2) := by
              linarith
            nlinarith
          exact h4
      _ = 2 * G * exp (θ + 1) * k s := by ring
  -- combine
  have hBk : c₀ / ν * ∫ s in (0 : ℝ)..x, k s ≤ Bk := hK2
  have hint0 : 0 ≤ ∫ s in (0 : ℝ)..x, k s := intervalIntegral.integral_nonneg hx.1 hk0
  have t1 := abs_add_le (Dc₀ / ν * (∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x))))
    (c₀ / ν * ∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)) *
        (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x))
  have t2 : |Dc₀ / ν * (∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)))| ≤
      exp (θ + 1) * Bk * (|Dc₀| / c₀) := by
    rw [abs_mul, abs_div, abs_of_pos hν]
    have e : exp (θ + 1) * Bk * (|Dc₀| / c₀) = |Dc₀| / c₀ * exp (θ + 1) * Bk := by ring
    rw [e]
    have h1 : |Dc₀| / ν * (exp (θ + 1) * ∫ s in (0 : ℝ)..x, k s) =
        |Dc₀| / c₀ * exp (θ + 1) * (c₀ / ν * ∫ s in (0 : ℝ)..x, k s) := by field_simp
    calc |Dc₀| / ν * |∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x))| ≤
        |Dc₀| / ν * (exp (θ + 1) * ∫ s in (0 : ℝ)..x, k s) :=
          mul_le_mul_of_nonneg_left hI1 (by positivity)
      _ ≤ |Dc₀| / c₀ * exp (θ + 1) * Bk := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hBk (by positivity)
  have t3 : |c₀ / ν * ∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)) *
      (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x)| ≤
      exp (θ + 1) * Bk * (2 * G) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < c₀ / ν)]
    calc c₀ / ν * |∫ s in (0 : ℝ)..x, exp (pbB ν c₁ uK u w (s, x)) *
          (Dc₁ * (x ^ 2 - s ^ 2) / (2 * ν) + Dw s + DL s + Dl s - DL x - Dl x)| ≤
        c₀ / ν * (2 * G * exp (θ + 1) * ∫ s in (0 : ℝ)..x, k s) :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
      _ = 2 * G * exp (θ + 1) * (c₀ / ν * ∫ s in (0 : ℝ)..x, k s) := by ring
      _ ≤ 2 * G * exp (θ + 1) * Bk := mul_le_mul_of_nonneg_left hBk (by positivity)
      _ = exp (θ + 1) * Bk * (2 * G) := by ring
  calc _ ≤ _ := t1
    _ ≤ exp (θ + 1) * Bk * (|Dc₀| / c₀) + exp (θ + 1) * Bk * (2 * G) := add_le_add t2 t3
    _ = _ := by ring

/-- `∫_x^1 g ≤ ∫₀^1 g` for `g ≥ 0`. -/
lemma integral_Icc_le_of_nonneg {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc 0 1)) (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) :
    ∫ s in x..1, g s ≤ ∫ s in (0 : ℝ)..1, g s := by
  have i1 : IntervalIntegrable g MeasureTheory.volume 0 x :=
    (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  have i2 : IntervalIntegrable g MeasureTheory.volume x 1 :=
    (hg.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have : 0 ≤ ∫ s in (0 : ℝ)..x, g s :=
    intervalIntegral.integral_nonneg hx.1 fun s hs => hg0 s ⟨hs.1, hs.2.trans hx.2⟩
  linarith

/-- **The pointwise bound for `Dφ`** (the differentiated pulled-back `T`-formula):
`|Dφ(x)| ≤ 2e^{θ+1}c₃β₀(|Dc₃|/c₃ + 2G')`, `G' = |Dc₁|/2 + G_w + K_L + M_χ + H`. -/
lemma dphi_bound {c₁ c₃ θ Dc₁ Dc₃ KL Mχ Gw H β₀ x : ℝ} {u w d DL Dl Dw Bk₀ : ℝ → ℝ}
    (hc₃ : 0 < c₃) (hx : x ∈ Icc (0 : ℝ) 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 < u s) (hu2 : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ 2)
    (cd : ContinuousOn d (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ d s) (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ θ + 1 - d s)
    (hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ KL) (hMχ : ∀ s ∈ Icc (0 : ℝ) 1, |Dl s - DL s| ≤ Mχ)
    (hDw : ∀ s ∈ Icc (0 : ℝ) 1, |Dw s| ≤ Gw + H * d s) (hH : 0 ≤ H) (hGw : 0 ≤ Gw)
    (cG : ContinuousOn (fun σ => ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))) (Icc 0 1))
    (cDG : ContinuousOn (fun σ => ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) *
      (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)) (Icc 0 1))
    (cE : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => pbE c₁ u w (s, σ)) (Icc 0 σ))
    (cDE : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)
      (Icc 0 σ))
    (hK0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ,
      exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) ≤ Bk₀ σ)
    (cBk₀ : ContinuousOn Bk₀ (Icc 0 1)) (hBk₀ : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ Bk₀ σ)
    (hβ₀ : ∫ σ in (0 : ℝ)..1, Bk₀ σ ≤ β₀) :
    |Dc₃ * (∫ σ in x..1, ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))) +
      c₃ * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) *
        (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)| ≤
      2 * exp (θ + 1) * c₃ * β₀ * (|Dc₃| / c₃ + 2 * (|Dc₁| / 2 + Gw + KL + Mχ + H)) := by
  set G' := |Dc₁| / 2 + Gw + KL + Mχ + H with hG'
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans (hKL 0 ⟨le_rfl, zero_le_one⟩)
  have hMχ0 : 0 ≤ Mχ := (abs_nonneg _).trans (hMχ 0 ⟨le_rfl, zero_le_one⟩)
  have hG'0 : 0 ≤ G' := by rw [hG']; positivity
  have hHG : H ≤ G' := by rw [hG']; have : 0 ≤ |Dc₁| / 2 := by positivity
                          linarith
  have hΘ := exp_pos (θ + 1)
  -- the inner bounds
  have hin : ∀ σ ∈ Icc (0 : ℝ) 1,
      |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))| ≤ 2 * exp (θ + 1) * Bk₀ σ ∧
      |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) * (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)| ≤
        2 * exp (θ + 1) * (2 * G') * Bk₀ σ := by
    intro σ hσ
    have hsub : Icc 0 σ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
    set k := fun s => exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) with hk
    have hq : Continuous fun s : ℝ => exp (c₁ * (σ ^ 2 - s ^ 2) / 2) := by fun_prop
    have hkc : ContinuousOn k (Icc 0 σ) :=
      hq.continuousOn.mul ((cd.mono hsub).neg.div_const 2).rexp
    have hk0 : ∀ s ∈ Icc 0 σ, 0 ≤ k s := fun s _ => by simp only [hk]; positivity
    have hint := hK0 σ hσ
    have heE : ∀ s ∈ Icc 0 σ, exp (pbE c₁ u w (s, σ)) ≤ 2 * exp (θ + 1) * (k s * exp (-d s / 2)) := by
      intro s hs
      have hs' := hsub hs
      have e : exp (pbE c₁ u w (s, σ)) = exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (w s) * u s := by
        simp only [pbE]; rw [exp_add, exp_add, exp_log (hu s hs')]
      rw [e]
      have hws : exp (w s) ≤ exp (θ + 1) * exp (-d s) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hw s hs'])
      have hdd : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by rw [← exp_add]; ring_nf
      simp only [hk]
      calc exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (w s) * u s ≤
          exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * (exp (θ + 1) * exp (-d s)) * 2 := by
            gcongr
            · exact (hu s hs').le
            · exact hu2 s hs'
        _ = 2 * exp (θ + 1) * (exp (c₁ * (σ ^ 2 - s ^ 2) / 2) * exp (-d s / 2) *
            exp (-d s / 2)) := by rw [hdd]; ring
    have hDE : ∀ s ∈ Icc 0 σ, |Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s| ≤ G' * (1 + d s) := by
      intro s hs
      have hs' := hsub hs
      have h1 : |Dc₁ * (σ ^ 2 - s ^ 2) / 2| ≤ |Dc₁| / 2 := by
        rw [abs_div, abs_mul, abs_two]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have : |σ ^ 2 - s ^ 2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hσ.1, hσ.2]
        nlinarith [abs_nonneg Dc₁]
      have e : Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s =
          Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + DL s + (Dl s - DL s) := by ring
      rw [e]
      have t1 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2) (Dw s)
      have t2 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s) (DL s)
      have t3 := abs_add_le (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + DL s) (Dl s - DL s)
      have h9 : H * d s ≤ G' * d s := mul_le_mul_of_nonneg_right hHG (hd s hs')
      have h10 : |Dc₁| / 2 + Gw + KL + Mχ + H = G' := hG'.symm
      nlinarith [hDw s hs', hKL s hs', hMχ s hs']
    constructor
    · calc |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))| ≤
          ∫ s in (0 : ℝ)..σ, 2 * exp (θ + 1) * k s := by
            apply abs_integral_le_of_abs_le hσ.1 (cE σ hσ).rexp (continuousOn_const.mul hkc)
            intro s hs
            rw [abs_of_pos (exp_pos _)]
            refine (heE s hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have := hk0 s hs
            have h1 : exp (-d s / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith [hd s (hsub hs)])
            nlinarith
        _ = 2 * exp (θ + 1) * ∫ s in (0 : ℝ)..σ, k s := intervalIntegral.integral_const_mul _ _
        _ ≤ 2 * exp (θ + 1) * Bk₀ σ := mul_le_mul_of_nonneg_left hint (by positivity)
    · calc |∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) *
            (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s)| ≤
          ∫ s in (0 : ℝ)..σ, 2 * exp (θ + 1) * (2 * G') * k s := by
            apply abs_integral_le_of_abs_le hσ.1 ((cE σ hσ).rexp.mul (cDE σ hσ))
              (continuousOn_const.mul hkc)
            intro s hs
            have hs' := hsub hs
            simp only [Pi.mul_apply]
            rw [abs_mul, abs_of_pos (exp_pos _)]
            have h3 := one_add_mul_exp_neg_le_half (hd s hs')
            have h5 : exp (-d s) = exp (-d s / 2) * exp (-d s / 2) := by rw [← exp_add]; ring_nf
            have h6 := exp_pos (-d s / 2)
            have h4 : (1 + d s) * exp (-d s / 2) ≤ 2 := by
              rw [h5] at h3
              have : (1 + d s) * exp (-d s / 2) * exp (-d s / 2) ≤ 2 * exp (-d s / 2) := by
                linarith
              nlinarith
            have hks := hk0 s hs
            calc exp (pbE c₁ u w (s, σ)) * |Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s| ≤
                2 * exp (θ + 1) * (k s * exp (-d s / 2)) * (G' * (1 + d s)) :=
                  mul_le_mul (heE s hs) (hDE s hs) (abs_nonneg _) (by positivity)
              _ = 2 * exp (θ + 1) * G' * k s * ((1 + d s) * exp (-d s / 2)) := by ring
              _ ≤ 2 * exp (θ + 1) * G' * k s * 2 :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = 2 * exp (θ + 1) * (2 * G') * k s := by ring
        _ = 2 * exp (θ + 1) * (2 * G') * ∫ s in (0 : ℝ)..σ, k s :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ 2 * exp (θ + 1) * (2 * G') * Bk₀ σ :=
            mul_le_mul_of_nonneg_left hint (by positivity)
  -- the outer integrals
  have hxsub : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hout : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → ContinuousOn f (Icc 0 1) →
      (∀ σ ∈ Icc (0 : ℝ) 1, |f σ| ≤ C * Bk₀ σ) → |∫ σ in x..1, f σ| ≤ C * β₀ := by
    intro f C hC hf hfb
    have i1 : IntervalIntegrable f MeasureTheory.volume x 1 :=
      (hf.mono (by rw [uIcc_of_le hx.2]; exact hxsub)).intervalIntegrable
    have i2 : IntervalIntegrable (fun σ => C * Bk₀ σ) MeasureTheory.volume x 1 :=
      ((continuousOn_const.mul cBk₀).mono (by rw [uIcc_of_le hx.2]; exact hxsub)).intervalIntegrable
    calc |∫ σ in x..1, f σ| ≤ ∫ σ in x..1, |f σ| := intervalIntegral.abs_integral_le_integral_abs hx.2
      _ ≤ ∫ σ in x..1, C * Bk₀ σ :=
          intervalIntegral.integral_mono_on hx.2 i1.abs i2 fun σ hσ => hfb σ (hxsub hσ)
      _ ≤ ∫ σ in (0 : ℝ)..1, C * Bk₀ σ :=
          integral_Icc_le_of_nonneg hx (continuousOn_const.mul cBk₀)
            fun σ hσ => mul_nonneg hC (hBk₀ σ hσ)
      _ = C * ∫ σ in (0 : ℝ)..1, Bk₀ σ := intervalIntegral.integral_const_mul _ _
      _ ≤ C * β₀ := mul_le_mul_of_nonneg_left hβ₀ hC
  have o1 := hout (by positivity) cG fun σ hσ => (hin σ hσ).1
  have o2 := hout (by positivity) cDG fun σ hσ => (hin σ hσ).2
  have t1 := abs_add_le (Dc₃ * (∫ σ in x..1, ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ))))
    (c₃ * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ, exp (pbE c₁ u w (s, σ)) *
        (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s))
  rw [abs_mul, abs_mul, abs_of_pos hc₃] at t1
  have t2 := mul_le_mul_of_nonneg_left o1 (abs_nonneg Dc₃)
  have t3 := mul_le_mul_of_nonneg_left o2 hc₃.le
  have e : 2 * exp (θ + 1) * c₃ * β₀ * (|Dc₃| / c₃ + 2 * G') =
      |Dc₃| * (2 * exp (θ + 1) * β₀) + c₃ * (2 * exp (θ + 1) * (2 * G') * β₀) := by
    field_simp
  rw [e]
  linarith

/-- The algebra of the Step 4 bootstrap. -/
lemma bootstrap2 {ε₁ ε₂ T₁ T₂ M₁ M₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h1s : ε₁ ≤ 1 / 16)
    (h2s : ε₂ ≤ 1 / 16) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (e1 : M₁ ≤ ε₁ * (T₁ + 4 * M₁ + 2 * M₂)) (e2 : M₂ ≤ ε₂ * (T₂ + 2 * M₂ + 2 * M₁)) :
    M₁ ≤ 3 * ε₁ * (T₁ + T₂) ∧ M₂ ≤ 3 * ε₂ * (T₁ + T₂) := by
  have a1 : ε₁ * M₁ ≤ M₁ / 16 := by nlinarith
  have a2 : ε₁ * M₂ ≤ M₂ / 16 := by nlinarith
  have a3 : ε₂ * M₁ ≤ M₁ / 16 := by nlinarith
  have a4 : ε₂ * M₂ ≤ M₂ / 16 := by nlinarith
  have a5 : ε₁ * T₁ ≤ T₁ / 16 := by nlinarith
  have a6 : ε₂ * T₂ ≤ T₂ / 16 := by nlinarith
  have c1 : M₁ ≤ (T₁ + T₂) / 5 := by nlinarith
  have c2 : M₂ ≤ (T₁ + T₂) / 5 := by nlinarith
  have b1 : ε₁ * M₁ ≤ ε₁ * ((T₁ + T₂) / 5) := mul_le_mul_of_nonneg_left c1 h1
  have b2 : ε₁ * M₂ ≤ ε₁ * ((T₁ + T₂) / 5) := mul_le_mul_of_nonneg_left c2 h1
  have b3 : ε₂ * M₁ ≤ ε₂ * ((T₁ + T₂) / 5) := mul_le_mul_of_nonneg_left c1 h2
  have b4 : ε₂ * M₂ ≤ ε₂ * ((T₁ + T₂) / 5) := mul_le_mul_of_nonneg_left c2 h2
  have b5 : ε₁ * T₁ ≤ ε₁ * (T₁ + T₂) := mul_le_mul_of_nonneg_left (by linarith) h1
  have b6 : ε₂ * T₂ ≤ ε₂ * (T₁ + T₂) := mul_le_mul_of_nonneg_left (by linarith) h2
  constructor <;> nlinarith

namespace PBHyp

variable {ν t₀ : ℝ} {c₀ c₁ c₂ c₃ : ℝ → ℝ} {uK uK1 u u1 w w1 : ℝ → ℝ → ℝ} {Dc₀ Dc₁ Dc₃ : ℝ}
  {DL Dl Dw : ℝ → ℝ}

lemma continuousOn_integral_Icc_one {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun x => ∫ σ in x..1, f σ) (Icc 0 1) := by
  have e : (fun x => ∫ σ in x..1, f σ) = fun x => (∫ σ in (0 : ℝ)..1, f σ) - ∫ σ in (0 : ℝ)..x, f σ :=
    funext fun x => (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  rw [e]
  exact (continuous_const.sub (continuous_primitive (fun a b => hf.intervalIntegrable a b) 0)).continuousOn

/-- The derivative of the class correction `φ = w - w(1) + D_c` equals the derivative of the
`T`-formula. -/
lemma dphi_eq (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Dw x - Dw 1 + Dc₁ * ∫ σ in x..1, WdC (c₁ t₀) σ =
      Dc₃ * (∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
          exp (pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, σ))) +
        c₃ t₀ * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
          exp (pbE (c₁ t₀) (fun x => u x t₀) (fun x => w x t₀) (s, σ)) *
            (Dc₁ * (σ ^ 2 - s ^ 2) / 2 + Dw s + Dl s) := by
  have h1 := (H.hw.hasDerivAt hx).sub (H.hw.hasDerivAt ⟨zero_le_one, le_rfl⟩)
  have h2 : HasDerivAt (fun t => depth (c₁ t) 1 x) ((∫ σ in x..1, WdC (c₁ t₀) σ) * Dc₁) t₀ :=
    HasDerivAt.comp (h := c₁) (h₂ := fun c => depth c 1 x) t₀ (hasDerivAt_depth_param (c₁ t₀) hx)
      H.hc₁
  have h3 := h1.add h2
  have h4 := H.phi.hasDerivAt hx
  have h5 : (fun t => c₃ t * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
      exp (pbE (c₁ t) (fun x => u x t) (fun x => w x t) (s, σ))) =ᶠ[𝓝 t₀]
      fun t => w x t - w 1 t + depth (c₁ t) 1 x := by
    filter_upwards [H.phi_identity] with t ht
    rw [← pbD_eq_depth]; exact (ht x hx).symm
  have h6 := h4.congr_of_eventuallyEq h5.symm
  have := h3.unique h6
  rw [← this]; ring

end PBHyp

namespace PBHyp

variable {ν t₀ : ℝ} {c₀ c₁ c₂ c₃ : ℝ → ℝ} {uK uK1 u u1 w w1 : ℝ → ℝ → ℝ} {Dc₀ Dc₁ Dc₃ : ℝ}
  {DL Dl Dw : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Step 4 of Theorem `coldregv3:theorem`: the uniform differentiated estimates.**
Along a curve of parameters, with the class bounds, the pulled-back kernel estimates
`coldregv3:local-kernel` (weights `e^{-d/2}`, majorants `B`, `B₀`), the Kummer bound
`|D log u_K| ≤ K_L` (`coldregv3:Kparameter`) and the smallness `ε₁ = e^{θ+1}∫B ≤ 1/16`,
`ε₂ = 2e^{θ+1}c₃∫B₀ ≤ 1/16`:
`|Dχ| ≤ 3ε₁T` and `|Dφ| ≤ 3ε₂T` on `[0, 1]`, where `T` collects the explicit parameter
derivatives: `T = |Dc₀|/c₀ + |Dc₃|/c₃ + 2(|Dc₁|/(2ν) + |Dθ| + 4K_L + H) +
2(|Dc₁|/2 + |Dθ| + K_L + H)`, `H = |Dc₁|(1/c₁ + 1/2)`, `Dθ = Dw(1)`. -/
theorem step4 (H : PBHyp ν t₀ c₀ c₁ c₂ c₃ uK uK1 u u1 w w1 Dc₀ Dc₁ Dc₃ DL Dl Dw)
    {KL β₀ β₁ Hd T : ℝ} {Bk Bk₀ : ℝ → ℝ}
    (hc₀ : 0 < c₀ t₀) (hc₁ : 0 < c₁ t₀) (hc₃ : 0 < c₃ t₀)
    (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, w s t₀ ≤ w 1 t₀ + 1 - pbD (c₁ t₀) s)
    (hu2 : ∀ s ∈ Icc (0 : ℝ) 1, u s t₀ ≤ 2)
    (hmono : MonotoneOn (fun s => u s t₀ / uK s t₀) (Icc 0 1))
    (hKL : ∀ s ∈ Icc (0 : ℝ) 1, |DL s| ≤ KL)
    (hK2 : ∀ x ∈ Icc (0 : ℝ) 1, c₀ t₀ / ν * ∫ s in (0 : ℝ)..x, (uK s t₀ / uK x t₀) ^ 2 *
      exp (c₁ t₀ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-pbD (c₁ t₀) s / 2) ≤ Bk x)
    (cBk : ContinuousOn Bk (Icc 0 1)) (hBk : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Bk x)
    (hβ₁ : ∫ x in (0 : ℝ)..1, Bk x ≤ β₁)
    (hK0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ, exp (c₁ t₀ * (σ ^ 2 - s ^ 2) / 2) *
      exp (-pbD (c₁ t₀) s / 2) ≤ Bk₀ σ)
    (cBk₀ : ContinuousOn Bk₀ (Icc 0 1)) (hBk₀ : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ Bk₀ σ)
    (hβ₀ : ∫ σ in (0 : ℝ)..1, Bk₀ σ ≤ β₀)
    (hε₁ : exp (w 1 t₀ + 1) * β₁ ≤ 1 / 16) (hε₂ : 2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀ ≤ 1 / 16)
    (hHd : Hd = |Dc₁| * (1 / c₁ t₀ + 1 / 2))
    (hT : T = |Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + |Dw 1| + 4 * KL + Hd) +
      (|Dc₃| / c₃ t₀ + 2 * (|Dc₁| / 2 + |Dw 1| + KL + Hd))) :
    ∀ x ∈ Icc (0 : ℝ) 1, |Dl x - DL x| ≤ 3 * (exp (w 1 t₀ + 1) * β₁) * T ∧
      |Dw x - Dw 1 + Dc₁ * ∫ σ in x..1, WdC (c₁ t₀) σ| ≤
        3 * (2 * exp (w 1 t₀ + 1) * c₃ t₀ * β₀) * T := by
  have hν := H.hν
  have hsol := H.sol.self_of_nhds
  have hpos := H.pos.self_of_nhds
  have cDL := H.cDL
  have cDl := H.cDl
  have cDw := H.cDw
  have hI1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hKL0 : 0 ≤ KL := (abs_nonneg _).trans (hKL 0 hI1)
  have hHd0 : 0 ≤ Hd := by rw [hHd]; positivity
  -- the depth
  have cd : ContinuousOn (fun s => pbD (c₁ t₀) s) (Icc 0 1) := by
    have : (fun s => pbD (c₁ t₀) s) = depth (c₁ t₀) 1 := funext (pbD_eq_depth (c₁ t₀))
    rw [this]; exact (continuous_depth _ _).continuousOn
  have hd0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ pbD (c₁ t₀) s := fun s hs => by
    rw [pbD_eq_depth]; exact depth_nonneg hc₁.le hs
  have hWdC : ∀ s ∈ Icc (0 : ℝ) 1, |Dc₁ * ∫ σ in s..1, WdC (c₁ t₀) σ| ≤ Hd * pbD (c₁ t₀) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := depthC_bounds hc₁ hs
    rw [abs_mul, abs_of_nonneg h1, hHd, pbD_eq_depth, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  -- the two unknown functions and their maxima
  set Dχ := fun x => Dl x - DL x with hDχ
  set DΦ := fun x => Dw x - Dw 1 + Dc₁ * ∫ σ in x..1, WdC (c₁ t₀) σ with hDΦ
  have cDχ : ContinuousOn Dχ (Icc 0 1) := cDl.sub cDL
  have cDΦ : ContinuousOn DΦ (Icc 0 1) :=
    (cDw.sub continuousOn_const).add (continuousOn_const.mul
      (continuousOn_integral_Icc_one (continuous_WdC _)))
  obtain ⟨x₁, hx₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hI1⟩ cDχ.abs
  obtain ⟨x₂, hx₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hI1⟩ cDΦ.abs
  set Mχ := |Dχ x₁| with hMχdef
  set MΦ := |DΦ x₂| with hMΦdef
  have hMχ : ∀ s ∈ Icc (0 : ℝ) 1, |Dl s - DL s| ≤ Mχ := fun s hs => hmax₁ hs
  have hMΦ : ∀ s ∈ Icc (0 : ℝ) 1, |DΦ s| ≤ MΦ := fun s hs => hmax₂ hs
  have hMχ0 : 0 ≤ Mχ := abs_nonneg _
  have hMΦ0 : 0 ≤ MΦ := abs_nonneg _
  -- `|Dw s| ≤ (|Dw 1| + MΦ) + H d(s)`
  have hDw : ∀ s ∈ Icc (0 : ℝ) 1, |Dw s| ≤ (|Dw 1| + MΦ) + Hd * pbD (c₁ t₀) s := by
    intro s hs
    have e : Dw s = Dw 1 - Dc₁ * (∫ σ in s..1, WdC (c₁ t₀) σ) + DΦ s := by
      simp only [hDΦ]; ring
    rw [e]
    have := abs_add_le (Dw 1 - Dc₁ * ∫ σ in s..1, WdC (c₁ t₀) σ) (DΦ s)
    have := abs_sub (Dw 1) (Dc₁ * ∫ σ in s..1, WdC (c₁ t₀) σ)
    linarith [hWdC s hs, hMΦ s hs]
  have hGw : 0 ≤ |Dw 1| + MΦ := by positivity
  set Θ := exp (w 1 t₀ + 1) with hΘ
  have hΘ0 : 0 < Θ := exp_pos _
  have hw0' : ∀ s ∈ Icc (0 : ℝ) 1, w s t₀ ≤ w 1 t₀ + 1 - pbD (c₁ t₀) s := hw0
  -- the `χ` inequality
  have hpsi := H.psi
  have cDΨ := hpsi.continuousOn H.contPsi
  have hχ : Mχ ≤ Θ * β₁ * (|Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + (|Dw 1| + MΦ) + 4 * KL +
      2 * Mχ + Hd)) := by
    have hc := H.chi hpsi hx₁
    set C := |Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + (|Dw 1| + MΦ) + 4 * KL + 2 * Mχ + Hd) with hC
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    have hpt : ∀ s ∈ Icc 0 x₁, |Dc₀ / ν * (∫ r in (0 : ℝ)..s,
        exp (pbB ν (c₁ t₀) (fun x => uK x t₀) (fun x => u x t₀) (fun x => w x t₀) (r, s))) +
        c₀ t₀ / ν * ∫ r in (0 : ℝ)..s,
          exp (pbB ν (c₁ t₀) (fun x => uK x t₀) (fun x => u x t₀) (fun x => w x t₀) (r, s)) *
          (Dc₁ * (s ^ 2 - r ^ 2) / (2 * ν) + Dw r + DL r + Dl r - DL s - Dl s)| ≤
        Θ * Bk s * C := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx₁.2⟩
      exact dpsi_bound hν hc₀ hs' (fun s hs => (hpos s hs).1) (fun s hs => (hpos s hs).2)
        hsol.cuK hsol.cu hsol.cw cd cDL cDl cDw hd0 hw0' hmono hKL hMχ hDw hHd0 hGw (hK2 s hs')
    have hsub : Icc 0 x₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx₁.2
    show |Dl x₁ - DL x₁| ≤ Θ * β₁ * C
    rw [hc]
    calc |∫ s in (0 : ℝ)..x₁, _| ≤ ∫ s in (0 : ℝ)..x₁, Θ * Bk s * C :=
          abs_integral_le_of_abs_le hx₁.1 (cDΨ.mono hsub)
            ((continuousOn_const.mul (cBk.mono hsub)).mul continuousOn_const) hpt
      _ = Θ * C * ∫ s in (0 : ℝ)..x₁, Bk s := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
      _ ≤ Θ * C * ∫ s in (0 : ℝ)..1, Bk s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := integral_Icc_le_of_nonneg (x := 0) hI1 cBk hBk
          have i1 : IntervalIntegrable Bk MeasureTheory.volume 0 x₁ :=
            (cBk.mono (by rw [uIcc_of_le hx₁.1]; exact hsub)).intervalIntegrable
          have i2 : IntervalIntegrable Bk MeasureTheory.volume x₁ 1 :=
            (cBk.mono (by rw [uIcc_of_le hx₁.2]; exact Icc_subset_Icc hx₁.1 le_rfl)
              ).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
          have : 0 ≤ ∫ s in x₁..1, Bk s :=
            intervalIntegral.integral_nonneg hx₁.2 fun s hs => hBk s ⟨hx₁.1.trans hs.1, hs.2⟩
          linarith
      _ ≤ Θ * C * β₁ := mul_le_mul_of_nonneg_left hβ₁ (by positivity)
      _ = Θ * β₁ * C := by ring
  -- the `φ` inequality
  have hφ : MΦ ≤ 2 * Θ * c₃ t₀ * β₀ * (|Dc₃| / c₃ t₀ + 2 * (|Dc₁| / 2 + (|Dw 1| + MΦ) + KL +
      Mχ + Hd)) := by
    show |Dw x₂ - Dw 1 + Dc₁ * ∫ σ in x₂..1, WdC (c₁ t₀) σ| ≤ _
    rw [H.dphi_eq hx₂]
    have hG := UDeriv.integral_exp₂ H.udE H.contE
    have cG := H.contG.self_of_nhds
    have cDG := hG.continuousOn H.contG
    exact dphi_bound hc₃ hx₂ (fun s hs => (hpos s hs).2) hu2 cd hd0 hw0' hKL hMχ hDw hHd0 hGw cG
      cDG (fun σ hσ => (H.contE.self_of_nhds).comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨⟨hs.1, hs.2.trans hσ.2⟩, hσ⟩)
      (fun σ hσ => by
        have hq : Continuous fun s : ℝ => Dc₁ * (σ ^ 2 - s ^ 2) / 2 := by fun_prop
        exact (hq.continuousOn.add (cDw.mono (Icc_subset_Icc le_rfl hσ.2))).add
          (cDl.mono (Icc_subset_Icc le_rfl hσ.2)))
      hK0 cBk₀ hBk₀ hβ₀
  -- the bootstrap
  have hε₁0 : 0 ≤ Θ * β₁ := by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, Bk x := intervalIntegral.integral_nonneg zero_le_one hBk
    nlinarith
  have hε₂0 : 0 ≤ 2 * Θ * c₃ t₀ * β₀ := by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, Bk₀ x := intervalIntegral.integral_nonneg zero_le_one hBk₀
    have : 0 ≤ β₀ := by linarith
    positivity
  set T₁ := |Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + |Dw 1| + 4 * KL + Hd) with hT₁
  set T₂ := |Dc₃| / c₃ t₀ + 2 * (|Dc₁| / 2 + |Dw 1| + KL + Hd) with hT₂
  have hT₁0 : 0 ≤ T₁ := by rw [hT₁]; positivity
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have e1 : Mχ ≤ Θ * β₁ * (T₁ + 4 * Mχ + 2 * MΦ) := by
    have : |Dc₀| / c₀ t₀ + 2 * (|Dc₁| / (2 * ν) + (|Dw 1| + MΦ) + 4 * KL + 2 * Mχ + Hd) =
        T₁ + 4 * Mχ + 2 * MΦ := by rw [hT₁]; ring
    rw [← this]; exact hχ
  have e2 : MΦ ≤ 2 * Θ * c₃ t₀ * β₀ * (T₂ + 2 * MΦ + 2 * Mχ) := by
    have : |Dc₃| / c₃ t₀ + 2 * (|Dc₁| / 2 + (|Dw 1| + MΦ) + KL + Mχ + Hd) =
        T₂ + 2 * MΦ + 2 * Mχ := by rw [hT₂]; ring
    rw [← this]; exact hφ
  obtain ⟨b1, b2⟩ := bootstrap2 hε₁0 hε₂0 hε₁ hε₂ hT₁0 hT₂0 hMχ0 hMΦ0 e1 e2
  have hTe : T = T₁ + T₂ := by rw [hT, hT₁, hT₂]
  intro x hx
  rw [hTe]
  exact ⟨(hMχ x hx).trans b1, (hMΦ x hx).trans b2⟩

end PBHyp

end ThermoBlowup
