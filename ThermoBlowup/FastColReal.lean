/-
Copyright (c) 2026. All rights reserved.

# The fast column: real-variable analysis (Lemmas `uc8:fastcol` and `rc9:fastloc`)

Let `(u, v)` be a real `C²` solution of `𝓛(u, v) = λ(u, v)`,
`νu'' = axu' + (λ − μ + E)u + Fv`, `v'' = axv' + λv − ν⁻¹Eu − ν⁻¹Fv` (`F = Ef`), even, bounded, with
the flux formulas at infinity (`ColODE`), where `λ ≍ P²`, `E, F ≤ C_MP²`, `F ≤ ε` for `x ≥ x_Z` and
`E, F ≤ ε` for `x ≤ x_c` (`FastHyp`). From a bound `|u|, |v| ≤ B` on `[0, x_Z]`:

* `global_values`: `|u|, |v| ≤ 33(C_M/c_L)B(1 + x)` on the half-line (Lemma `uc8:hotmax`);
* `deriv_near`: `|u'|, |v'| ≤ 64C_MPG` on `[0, 3]` (interpolation on intervals of length `1/P`);
* `deriv_global`: `|u'|, |v'| ≤ C_MP²G(1 + x)` on the half-line (flux formula);
* `cold_localization`: `|φ| + P⁻¹|φ'| ≲ Be^{−κ(x_c−x)} + εB` on `[0, x_c]`, `κ = c_LP/4`;
* `hot_localization_values`, `hot_localization_deriv`: `|φ| + P⁻¹|φ'| ≲ Be^{−κ(x−x_Z)/2} + …`
  on `[x_Z, ∞)`, with the fuel component and its derivative decaying at the full rate.
-/
import ThermoBlowup.FastLocHot
import ThermoBlowup.ElementaryTools
import ThermoBlowup.ColdRawFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.FastCol

/-! ### The even extension of a column known on the half-line -/

/-- The even extension of a `C¹` function on `[0, ∞)` with `g'(0) = 0`. -/
lemma evenExt_hasDerivAt' {g g' : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (hc : ContinuousOn g (Ici 0)) (hc' : ContinuousOn g' (Ici 0)) (h0 : g' 0 = 0) (y : ℝ) :
    HasDerivAt (evenExt g) (oddExt g' y) y := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := evenExt g) (g := oddExt g') ?_ ?_ ?_ y
  · intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 : HasDerivAt (fun t => g (-t)) (g' (-z) * (-1)) z :=
        (hd (-z) (by linarith)).comp z (hasDerivAt_neg z)
      have heq : evenExt g =ᶠ[𝓝 z] fun t => g (-t) := by
        filter_upwards [eventually_lt_nhds h] with t ht
        simp only [evenExt, abs_of_neg ht]
      rw [oddExt_of_neg h]
      exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)
    · have heq : evenExt g =ᶠ[𝓝 z] g := by
        filter_upwards [eventually_gt_nhds h] with t ht
        simp only [evenExt, abs_of_pos ht]
      rw [oddExt_of_nonneg h.le]
      exact (hd z h).congr_of_eventuallyEq heq
  · have h1 : ContinuousWithinAt g (Ici 0) |0| := by rw [abs_zero]; exact hc 0 self_mem_Ici
    exact (h1.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_abs.tendsto 0), Eventually.of_forall fun t => abs_nonneg t⟩))
  · have h1 : Tendsto (fun t : ℝ => g' |t|) (𝓝 0) (𝓝 0) := by
      have h2 : ContinuousWithinAt g' (Ici 0) |0| := by rw [abs_zero]; exact hc' 0 self_mem_Ici
      have h3 := h2.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_abs.tendsto 0), Eventually.of_forall fun t => abs_nonneg t⟩)
      rw [abs_zero, h0] at h3
      exact h3
    show Tendsto (oddExt g') (𝓝 0) (𝓝 (oddExt g' 0))
    rw [oddExt_of_nonneg le_rfl, h0]
    refine squeeze_zero_norm (fun t => ?_) (by simpa using h1.norm)
    rcases le_or_gt 0 t with h | h
    · rw [oddExt_of_nonneg h, abs_of_nonneg h]
      exact (Real.norm_eq_abs _).le
    · rw [oddExt_of_neg h, abs_of_neg h, norm_neg]
      exact (Real.norm_eq_abs _).le

/-- The odd extension of `g'` when `g'' ` is continuous on `[0, ∞)`. -/
lemma oddExt_hasDerivAt' {g' g'' : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt g' (g'' t) t)
    (hc' : ContinuousOn g' (Ici 0)) (hc'' : ContinuousOn g'' (Ici 0)) (h0 : g' 0 = 0) (y : ℝ) :
    HasDerivAt (oddExt g') (evenExt g'' y) y := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (f := oddExt g') (g := evenExt g'') ?_ ?_ ?_ y
  · intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 : HasDerivAt (fun t => -g' (-t)) (-(g'' (-z) * (-1))) z :=
        ((hd (-z) (by linarith)).comp z (hasDerivAt_neg z)).neg
      have heq : oddExt g' =ᶠ[𝓝 z] fun t => -g' (-t) := by
        filter_upwards [eventually_lt_nhds h] with t ht
        exact oddExt_of_neg ht
      refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
      simp only [evenExt, abs_of_neg h]
      ring
    · have heq : oddExt g' =ᶠ[𝓝 z] g' := by
        filter_upwards [eventually_gt_nhds h] with t ht
        exact oddExt_of_nonneg ht.le
      refine (hd z h).congr_of_eventuallyEq heq |>.congr_deriv ?_
      simp only [evenExt, abs_of_pos h]
  · have h1 : Tendsto (fun t : ℝ => g' |t|) (𝓝 0) (𝓝 0) := by
      have h2 : ContinuousWithinAt g' (Ici 0) |0| := by rw [abs_zero]; exact hc' 0 self_mem_Ici
      have h3 := h2.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_abs.tendsto 0), Eventually.of_forall fun t => abs_nonneg t⟩)
      rw [abs_zero, h0] at h3
      exact h3
    show Tendsto (oddExt g') (𝓝 0) (𝓝 (oddExt g' 0))
    rw [oddExt_of_nonneg le_rfl, h0]
    refine squeeze_zero_norm (fun t => ?_) (by simpa using h1.norm)
    rcases le_or_gt 0 t with h | h
    · rw [oddExt_of_nonneg h, abs_of_nonneg h]
      exact (Real.norm_eq_abs _).le
    · rw [oddExt_of_neg h, abs_of_neg h, norm_neg]
      exact (Real.norm_eq_abs _).le
  · have h1 : ContinuousWithinAt g'' (Ici 0) |0| := by rw [abs_zero]; exact hc'' 0 self_mem_Ici
    exact (h1.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_abs.tendsto 0), Eventually.of_forall fun t => abs_nonneg t⟩))

/-! ### The column equations and the profile hypotheses -/

/-- A real `C²` column `(u, v)` with `𝓛(u, v) = λ(u, v)` on the line (even extension), bounded, with
the flux formulas `d m_dy'(x) = −∫_x^∞m_dg_y`. -/
structure ColODE (a ν lam μ : ℝ) (E F u u' v v' : ℝ → ℝ) : Prop where
  du : ∀ x, HasDerivAt u (u' x) x
  dv : ∀ x, HasDerivAt v (v' x) x
  du' : ∀ x, HasDerivAt u' (ν⁻¹ * (a * x * u' x + (lam - μ + E x) * u x + F x * v x)) x
  dv' : ∀ x, HasDerivAt v' (a * x * v' x + lam * v x - ν⁻¹ * E x * u x - ν⁻¹ * F x * v x) x
  u'0 : u' 0 = 0
  v'0 : v' 0 = 0
  bdd : ∃ A, ∀ x, 0 ≤ x → |u x| ≤ A ∧ |v x| ≤ A
  contE : ContinuousOn E (Ici 0)
  contF : ContinuousOn F (Ici 0)
  fluxU : ∀ x, 0 ≤ x → ν * gmL a (1 / ν) x * u' x =
    -∫ t in Ioi x, gmL a (1 / ν) t * ((lam - μ + E t) * u t + F t * v t)
  fluxV : ∀ x, 0 ≤ x → 1 * gmL a (1 / 1) x * v' x =
    -∫ t in Ioi x, gmL a (1 / 1) t * (lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t)

/-- The profile facts used for the fast column: `λ ≍ P²`, `E, F ≤ C_MP²` (`F = Ef`), `F ≤ ε` on
the hot side `x ≥ x_Z`, `E, F ≤ ε` on the cold side `x ≤ x_c`, and `P` large. -/
structure FastHyp (a ν lam μ P cL CM ε xc xZ : ℝ) (E F f : ℝ → ℝ) : Prop where
  ha : 32 ≤ a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hcL0 : 0 < cL
  hcL1 : cL ≤ 1
  hCM : 1 ≤ CM
  hPa : 16 * a ≤ P
  hPc : 64 * CM ≤ cL ^ 2 * P
  hlam1 : cL * P ^ 2 ≤ lam
  hlam2 : lam ≤ CM * P ^ 2
  hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ CM * P ^ 2
  hF : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ CM * P ^ 2
  hf : ∀ x, 0 ≤ x → 0 ≤ f x ∧ F x = E x * f x
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hexp : exp (-(cL * P ^ 2 / (128 * a))) ≤ ε
  hhot : ∀ x, xZ ≤ x → F x ≤ ε
  hcold : ∀ x ∈ Icc 0 xc, E x ≤ ε ∧ F x ≤ ε
  hxc : 1 / 2 ≤ xc ∧ xc ≤ 1
  hxZ : 1 ≤ xZ ∧ xZ ≤ 2

section

variable {a ν lam μ P cL CM ε xc xZ : ℝ} {E F f u u' v v' : ℝ → ℝ}

lemma FastHyp.basic (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f) :
    0 < a ∧ 0 < ν ∧ 512 ≤ P ∧ 0 < lam ∧ 0 < ν⁻¹ ∧ ν⁻¹ ≤ 2 ∧ 512 * (64 * CM) ≤ cL * lam ∧
      64 * a ≤ lam ∧ 0 < CM / cL ∧ 1 ≤ CM / cL ∧ P ^ 2 / lam ≤ 1 / cL ∧ 1000 ≤ lam := by
  have ha := H.ha
  have hν := H.hν1
  have hP : 512 ≤ P := by linarith [H.hPa]
  have hP0 : 0 < P := by linarith
  have hP2 : 0 < P ^ 2 := by positivity
  have hlam : 0 < lam := lt_of_lt_of_le (mul_pos H.hcL0 hP2) H.hlam1
  have hν0 : 0 < ν := by linarith
  have hCM0 : 0 < CM := by linarith [H.hCM]
  have h1 : 512 * (64 * CM) ≤ cL * lam := by
    have h2 : 512 * (64 * CM) ≤ P * (cL ^ 2 * P) := by
      have := mul_le_mul hP H.hPc (by positivity) hP0.le
      linarith
    have h3 : cL * (cL * P ^ 2) ≤ cL * lam := mul_le_mul_of_nonneg_left H.hlam1 H.hcL0.le
    nlinarith
  have h4 : cL * lam ≤ lam := by
    have := mul_le_mul_of_nonneg_right H.hcL1 hlam.le; linarith
  have h5 : 1 ≤ cL * P := by
    have h6 : cL ^ 2 * P ≤ cL * P := by
      have : cL ^ 2 ≤ cL := by nlinarith [H.hcL0, H.hcL1]
      exact mul_le_mul_of_nonneg_right this hP0.le
    linarith [H.hPc, H.hCM]
  have h64 : 64 ≤ cL * P := by
    have h6 : cL ^ 2 * P ≤ cL * P := by
      have : cL ^ 2 ≤ cL := by nlinarith [H.hcL0, H.hcL1]
      exact mul_le_mul_of_nonneg_right this hP0.le
    linarith [H.hPc, H.hCM]
  refine ⟨by linarith, hν0, hP, hlam, inv_pos.mpr hν0, ?_, h1, ?_, div_pos hCM0 H.hcL0, ?_, ?_, ?_⟩
  · rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  · have h7 : 64 * P ≤ cL * P * P := mul_le_mul_of_nonneg_right h64 hP0.le
    have h8 : cL * P * P = cL * P ^ 2 := by ring
    linarith [H.hlam1, H.hPa]
  · rw [le_div_iff₀ H.hcL0]; linarith [H.hcL1, H.hCM]
  · rw [div_le_div_iff₀ hlam H.hcL0]; linarith [H.hlam1]
  · linarith [H.hCM]

/-- The operator form of the two equations. -/
lemma ColODE.op (R : ColODE a ν lam μ E F u u' v v') (hν : 0 < ν) (x : ℝ) :
    odeOp ν (fun x => a * x) (fun x => lam - μ + E x) u x = -(F x * v x) ∧
      odeOp 1 (fun x => a * x) (fun x => lam - ν⁻¹ * F x) v x = ν⁻¹ * E x * u x := by
  have e1 : deriv u = u' := funext fun z => (R.du z).deriv
  have e2 : deriv v = v' := funext fun z => (R.dv z).deriv
  constructor
  · unfold odeOp
    rw [e1, (R.du' x).deriv]
    field_simp
    ring
  · unfold odeOp
    rw [e2, (R.dv' x).deriv]
    ring

lemma ColODE.diff (R : ColODE a ν lam μ E F u u' v v') :
    (∀ x, DifferentiableAt ℝ u x) ∧ (∀ x, DifferentiableAt ℝ (deriv u) x) ∧
      (∀ x, DifferentiableAt ℝ v x) ∧ (∀ x, DifferentiableAt ℝ (deriv v) x) := by
  have e1 : deriv u = u' := funext fun z => (R.du z).deriv
  have e2 : deriv v = v' := funext fun z => (R.dv z).deriv
  refine ⟨fun x => (R.du x).differentiableAt, fun x => ?_, fun x => (R.dv x).differentiableAt,
    fun x => ?_⟩
  · rw [e1]; exact (R.du' x).differentiableAt
  · rw [e2]; exact (R.dv' x).differentiableAt

/-- **Values on a hot half-line** `[x₁, ∞)`: if `F ≤ ε` there and `|u(x₁)| ≤ B_u(1 + x₁)`,
`|v(x₁)| ≤ B_v(1 + x₁)`, and `|v| ≤ V(1 + x)`, then `|u| ≤ max(B_u, 4εV/λ)(1 + x)`; and
`|u| ≤ U(1 + x)` gives `|v| ≤ max(B_v, 8(C_M/c_L)U)(1 + x)`. -/
lemma hot_step (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f) (R : ColODE a ν lam μ E F u u' v v')
    {x₁ : ℝ} (hx₁ : xZ ≤ x₁) :
    (∀ {V : ℝ}, (∀ x, x₁ ≤ x → |v x| ≤ V * (1 + x)) →
      ∀ x, x₁ ≤ x → |u x| ≤ (1 + x) * max (|u x₁| / (1 + x₁)) (4 * ε * V / lam)) ∧
    (∀ {U : ℝ}, (∀ x, x₁ ≤ x → |u x| ≤ U * (1 + x)) →
      ∀ x, x₁ ≤ x → |v x| ≤ (1 + x) * max (|v x₁| / (1 + x₁)) (8 * (CM / cL) * U)) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, -, hlama, -, -, hPlam, hlam1⟩ := H.basic
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  obtain ⟨A, hA⟩ := R.bdd
  have hx₁1 : 1 ≤ x₁ := H.hxZ.1.trans hx₁
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 le_rfl).1
  have hgrow : ∀ {y : ℝ → ℝ}, (∀ x, 0 ≤ x → |y x| ≤ A) → ∀ x ≥ x₁, |y x| ≤ A * (1 + x) ^ (1 : ℝ) := by
    intro y hy x hx
    rw [Real.rpow_one]
    have hx' : x₁ ≤ x := hx
    exact (hy x (by linarith)).trans (le_mul_of_one_le_right hA0 (by linarith))
  constructor
  · intro V hV x hx
    have h := hotmax (x₁ := x₁) (d := ν) (k := 1) (a := a) (lam := lam / 2) (Cy := A) (k₀ := 1)
      (G := ε * V) (c := fun x => lam / 2 - μ + E x) (y := u) (g := fun x => -(F x * v x))
      (U := univ) (by linarith) hν0 H.hν2 zero_le_one (by linarith [H.ha]) (by linarith)
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have := (H.hE z (by linarith)).1
        show 0 ≤ lam / 2 - μ + E z
        linarith [H.hμ1])
      isOpen_univ (subset_univ _) (fun z _ => hud z) (fun z _ => hud' z)
      (hgrow fun z hz => (hA z hz).1)
      (fun z hz => by
        have h1 := (R.op hν0 z).1
        rw [← h1]
        unfold odeOp
        ring)
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have hz0 : 0 ≤ z := by linarith
        rw [Real.rpow_one, abs_neg, abs_mul, abs_of_nonneg (H.hF z hz0).1]
        calc F z * |v z| ≤ ε * (V * (1 + z)) :=
              mul_le_mul (H.hhot z (hx₁.trans hz')) (hV z hz') (abs_nonneg _) H.hε0.le
          _ = ε * V * (1 + z) := by ring) x hx
    rw [Real.rpow_one, Real.rpow_one] at h
    have e : 2 * (ε * V) / (lam / 2) = 4 * ε * V / lam := by field_simp; ring
    rw [e] at h
    exact h
  · intro U hU x hx
    have hP0 : 0 < P := by linarith
    have h := hotmax (x₁ := x₁) (d := 1) (k := 1) (a := a) (lam := lam / 2) (Cy := A) (k₀ := 1)
      (G := 2 * (CM * P ^ 2) * U) (c := fun x => lam / 2 - ν⁻¹ * F x) (y := v)
      (g := fun x => ν⁻¹ * E x * u x)
      (U := univ) (by linarith) one_pos le_rfl zero_le_one (by linarith [H.ha]) (by linarith)
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have h1 := (H.hF z (by linarith)).1
        have h2 := H.hhot z (hx₁.trans hz')
        have h3 : ν⁻¹ * F z ≤ 2 * 1 := mul_le_mul hL2 (h2.trans H.hε1) h1 (by norm_num)
        show 0 ≤ lam / 2 - ν⁻¹ * F z
        linarith)
      isOpen_univ (subset_univ _) (fun z _ => hvd z) (fun z _ => hvd' z)
      (hgrow fun z hz => (hA z hz).2)
      (fun z hz => by
        have h1 := (R.op hν0 z).2
        rw [← h1]
        unfold odeOp
        ring)
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have hz0 : 0 ≤ z := by linarith
        obtain ⟨hE0, hE1⟩ := H.hE z hz0
        rw [Real.rpow_one, abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg hE0]
        calc ν⁻¹ * E z * |u z| ≤ 2 * (CM * P ^ 2) * (U * (1 + z)) :=
              mul_le_mul (mul_le_mul hL2 hE1 hE0 (by norm_num)) (hU z hz') (abs_nonneg _)
                (by have := H.hCM; positivity)
          _ = 2 * (CM * P ^ 2) * U * (1 + z) := by ring) x hx
    rw [Real.rpow_one, Real.rpow_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (by linarith))
    have hU0 : 0 ≤ U := by
      have h1 := (abs_nonneg _).trans (hU x₁ le_rfl)
      by_contra hneg
      rw [not_le] at hneg
      have : U * (1 + x₁) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    have e : 2 * (2 * (CM * P ^ 2) * U) / (lam / 2) = 8 * CM * U * (P ^ 2 / lam) := by
      field_simp; ring
    rw [e]
    have hCU : 0 ≤ 8 * CM * U := by have := H.hCM; positivity
    calc 8 * CM * U * (P ^ 2 / lam) ≤ 8 * CM * U * (1 / cL) := mul_le_mul_of_nonneg_left hPlam hCU
      _ = 8 * (CM / cL) * U := by ring

/-- **Values on the half-line**: `|u|, |v| ≤ B` on `[0, x_Z]` gives `|u| ≤ 4B(1 + x)`,
`|v| ≤ 33(C_M/c_L)B(1 + x)` everywhere. -/
theorem global_values (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hB : 0 < B)
    (hval : ∀ x ∈ Icc 0 xZ, |u x| ≤ B ∧ |v x| ≤ B) :
    ∀ x, 0 ≤ x → |u x| ≤ 33 * (CM / cL) * B * (1 + x) ∧ |v x| ≤ 33 * (CM / cL) * B * (1 + x) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  obtain ⟨A, hA⟩ := R.bdd
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 le_rfl).1
  have hxZ0 : 0 ≤ xZ := by linarith [H.hxZ.1]
  -- the weighted suprema
  have hbddset : ∀ {y : ℝ → ℝ}, (∀ x, 0 ≤ x → |y x| ≤ A) →
      BddAbove ((fun x => |y x| / (1 + x)) '' Ici xZ) := by
    intro y hy
    refine ⟨A, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : xZ ≤ x := hx
    show |y x| / (1 + x) ≤ A
    rw [div_le_iff₀ (by linarith)]
    exact (hy x (by linarith)).trans (le_mul_of_one_le_right hA0 (by linarith))
  obtain ⟨Mu, hMu⟩ : ∃ Mu, Mu = sSup ((fun x => |u x| / (1 + x)) '' Ici xZ) := ⟨_, rfl⟩
  obtain ⟨Mv, hMv⟩ : ∃ Mv, Mv = sSup ((fun x => |v x| / (1 + x)) '' Ici xZ) := ⟨_, rfl⟩
  have hle : ∀ {y : ℝ → ℝ} {M : ℝ}, (∀ x, 0 ≤ x → |y x| ≤ A) →
      M = sSup ((fun x => |y x| / (1 + x)) '' Ici xZ) → ∀ x, xZ ≤ x → |y x| ≤ M * (1 + x) := by
    intro y M hy hM x hx
    have h1 : |y x| / (1 + x) ≤ M := by rw [hM]; exact le_csSup (hbddset hy) ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ (by linarith)] at h1
  have hge : ∀ {y : ℝ → ℝ} {M K : ℝ}, M = sSup ((fun x => |y x| / (1 + x)) '' Ici xZ) →
      (∀ x, xZ ≤ x → |y x| ≤ (1 + x) * K) → M ≤ K := by
    intro y M K hM h
    rw [hM]
    refine csSup_le ⟨_, xZ, self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : xZ ≤ x := hx
    show |y x| / (1 + x) ≤ K
    rw [div_le_iff₀ (by linarith)]
    linarith [h x hx']
  have hu1 := hle (fun x hx => (hA x hx).1) hMu
  have hv1 := hle (fun x hx => (hA x hx).2) hMv
  obtain ⟨s1, s2⟩ := hot_step H R (x₁ := xZ) le_rfl
  have hBz := hval xZ ⟨hxZ0, le_rfl⟩
  have hdiv : ∀ {y : ℝ}, |y| ≤ B → |y| / (1 + xZ) ≤ B := by
    intro y hy
    rw [div_le_iff₀ (by linarith)]
    exact hy.trans (le_mul_of_one_le_right hB.le (by linarith))
  have hMu0 : 0 ≤ Mu := by
    have h1 := (abs_nonneg _).trans (hu1 xZ le_rfl)
    by_contra hneg
    rw [not_le] at hneg
    have : Mu * (1 + xZ) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have hMv0 : 0 ≤ Mv := by
    have h1 := (abs_nonneg _).trans (hv1 xZ le_rfl)
    by_contra hneg
    rw [not_le] at hneg
    have : Mv * (1 + xZ) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have h1 : Mu ≤ B + 4 * ε * Mv / lam := by
    refine (hge hMu (s1 hv1)).trans (max_le ?_ ?_)
    · have : 0 ≤ 4 * ε * Mv / lam := by have := H.hε0; positivity
      linarith [hdiv hBz.1]
    · linarith
  have h2 : Mv ≤ B + 8 * (CM / cL) * Mu := by
    refine (hge hMv (s2 hu1)).trans (max_le ?_ ?_)
    · have : 0 ≤ 8 * (CM / cL) * Mu := by positivity
      linarith [hdiv hBz.2]
    · linarith
  -- absorption
  have h3 : 4 * ε * Mv / lam ≤ B + Mu / 2 := by
    have h4 : 4 * ε * Mv ≤ 4 * (B + 8 * (CM / cL) * Mu) := by
      have := mul_le_mul H.hε1 h2 hMv0 zero_le_one
      linarith
    rw [div_le_iff₀ hlam]
    have h5 : 32 * (CM / cL) * Mu ≤ Mu / 2 * lam := by
      have h6 : 64 * (CM / cL) ≤ lam := by
        rw [← mul_div_assoc, div_le_iff₀ H.hcL0]
        linarith [H.hCM]
      have := mul_le_mul_of_nonneg_right h6 hMu0
      linarith
    have h7 : 4 * B ≤ B * lam := by
      have := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ lam) hB.le
      linarith
    nlinarith
  have hMu4 : Mu ≤ 4 * B := by linarith
  have hMv33 : Mv ≤ 33 * (CM / cL) * B := by
    have h4 : 8 * (CM / cL) * Mu ≤ 8 * (CM / cL) * (4 * B) :=
      mul_le_mul_of_nonneg_left hMu4 (by positivity)
    have h5 : B ≤ CM / cL * B := le_mul_of_one_le_left hB.le hq1
    linarith
  have hK : 4 * B ≤ 33 * (CM / cL) * B := by
    have h5 : B ≤ CM / cL * B := le_mul_of_one_le_left hB.le hq1
    linarith
  intro x hx
  rcases le_total x xZ with h | h
  · obtain ⟨b1, b2⟩ := hval x ⟨hx, h⟩
    have h6 : B ≤ 33 * (CM / cL) * B := by linarith
    have h7 : 33 * (CM / cL) * B ≤ 33 * (CM / cL) * B * (1 + x) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have hx1 : 0 ≤ 1 + x := by linarith
    exact ⟨(hu1 x h).trans (mul_le_mul_of_nonneg_right (hMu4.trans hK) hx1),
      (hv1 x h).trans (mul_le_mul_of_nonneg_right hMv33 hx1)⟩

/-! ### Derivatives -/

lemma FastHyp.pt (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f) (u v : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    |(lam - μ + E x) * u x + F x * v x| ≤ 2 * (CM * P ^ 2) * |u x| + F x * |v x| ∧
      |lam * v x - ν⁻¹ * E x * u x - ν⁻¹ * F x * v x| ≤
        (CM * P ^ 2 + 2 * F x) * |v x| + 2 * (CM * P ^ 2) * |u x| := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  obtain ⟨hE0, hE1⟩ := H.hE x hx
  obtain ⟨hF0, hF1⟩ := H.hF x hx
  have hl2 := H.hlam2
  have hμ0 := H.hμ0
  have hμ1 := H.hμ1
  have hCP : 0 ≤ CM * P ^ 2 := by have := H.hCM; positivity
  constructor
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ lam - μ + E x)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg hF0]
  · have h1 : |lam * v x| ≤ CM * P ^ 2 * |v x| := by
      rw [abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_right hl2 (abs_nonneg _)
    have h2 : |ν⁻¹ * E x * u x| ≤ 2 * (CM * P ^ 2) * |u x| := by
      rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hL2 hE1 hE0 (by norm_num)) (abs_nonneg _)
    have h3 : |ν⁻¹ * F x * v x| ≤ 2 * F x * |v x| := by
      rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg hF0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2 hF0) (abs_nonneg _)
    have h4 := abs_sub (lam * v x - ν⁻¹ * E x * u x) (ν⁻¹ * F x * v x)
    have h5 := abs_sub (lam * v x) (ν⁻¹ * E x * u x)
    linarith

/-- **Derivatives on `[0, 3]`** (interpolation on intervals of length `1/P`). -/
theorem deriv_near (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {G : ℝ} (hG : 0 < G)
    (hglob : ∀ x, 0 ≤ x → |u x| ≤ G * (1 + x) ∧ |v x| ≤ G * (1 + x)) :
    ∀ x ∈ Icc (0 : ℝ) 3, |u' x| ≤ 64 * CM * P * G ∧ |v' x| ≤ 64 * CM * P * G := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  have hP0 : 0 < P := by linarith
  have hCM := H.hCM
  have hval : ∀ x ∈ Icc (0 : ℝ) 3, |u x| ≤ 4 * G ∧ |v x| ≤ 4 * G := by
    intro x hx
    obtain ⟨h1, h2⟩ := hglob x hx.1
    have h3 : G * (1 + x) ≤ 4 * G := by
      have := mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 4) hG.le
      linarith
    exact ⟨h1.trans h3, h2.trans h3⟩
  have hfin : 2 * 1 * (2 / (1 / P) + 1 / P * (6 * (CM * P ^ 2))) * (4 * G) ≤ 64 * CM * P * G := by
    have e : 2 * 1 * (2 / (1 / P) + 1 / P * (6 * (CM * P ^ 2))) * (4 * G) =
        (16 + 48 * CM) * (P * G) := by field_simp; ring
    rw [e]
    have h1 : 16 + 48 * CM ≤ 64 * CM := by linarith
    have := mul_le_mul_of_nonneg_right h1 (mul_pos hP0 hG).le
    linarith
  have hsm : (1 : ℝ) * (6 * a) * (1 / P) ≤ 1 / 2 := by
    rw [one_mul, mul_one_div, div_le_iff₀ hP0]; linarith [H.hPa]
  have hh3 : (1 : ℝ) / P ≤ 3 := by rw [div_le_iff₀ hP0]; linarith
  intro x hx
  constructor
  · refine le_trans (weighted_interpolation (y := u) (y' := u')
      (y'' := fun x => ν⁻¹ * (a * x * u' x + (lam - μ + E x) * u x + F x * v x))
      (W := fun _ => 4 * G) (X := 3) (h := 1 / P) (A := 6 * a) (B := 6 * (CM * P ^ 2)) (ρ := 1)
      (by positivity) hh3 (by positivity) (by positivity) le_rfl
      (fun t _ => R.du t) (fun t _ => R.du' t) (fun _ _ => by positivity)
      (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => by simp) (fun t ht => (hval t ht).1)
      (fun t ht => ?_) hsm x hx) hfin
    obtain ⟨hu, hv⟩ := hval t ht
    obtain ⟨p1, -⟩ := H.pt u v ht.1
    obtain ⟨hF0, hF1⟩ := H.hF t ht.1
    have hCP : 0 ≤ CM * P ^ 2 := by positivity
    have k1 : |a * t * u' t| ≤ 3 * a * |u' t| := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg ht.1]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left ht.2 ha0.le
      linarith
    have k2 : |a * t * u' t + (lam - μ + E t) * u t + F t * v t| ≤
        3 * a * |u' t| + 3 * (CM * P ^ 2) * (4 * G) := by
      rw [add_assoc]
      refine (abs_add_le _ _).trans (add_le_add k1 (p1.trans ?_))
      have q1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (CM * P ^ 2))
      have q2 := mul_le_mul hF1 hv (abs_nonneg _) hCP
      linarith
    show |ν⁻¹ * (a * t * u' t + (lam - μ + E t) * u t + F t * v t)| ≤ _
    rw [abs_mul, abs_of_pos hL0]
    calc ν⁻¹ * |a * t * u' t + (lam - μ + E t) * u t + F t * v t| ≤
        2 * (3 * a * |u' t| + 3 * (CM * P ^ 2) * (4 * G)) :=
          mul_le_mul hL2 k2 (abs_nonneg _) (by norm_num)
      _ = 6 * a * |u' t| + 6 * (CM * P ^ 2) * (4 * G) := by ring
  · refine le_trans (weighted_interpolation (y := v) (y' := v')
      (y'' := fun x => a * x * v' x + lam * v x - ν⁻¹ * E x * u x - ν⁻¹ * F x * v x)
      (W := fun _ => 4 * G) (X := 3) (h := 1 / P) (A := 6 * a) (B := 6 * (CM * P ^ 2)) (ρ := 1)
      (by positivity) hh3 (by positivity) (by positivity) le_rfl
      (fun t _ => R.dv t) (fun t _ => R.dv' t) (fun _ _ => by positivity)
      (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => by simp) (fun t ht => (hval t ht).2)
      (fun t ht => ?_) hsm x hx) hfin
    obtain ⟨hu, hv⟩ := hval t ht
    obtain ⟨-, p2⟩ := H.pt u v ht.1
    obtain ⟨hF0, hF1⟩ := H.hF t ht.1
    have hCP : 0 ≤ CM * P ^ 2 := by positivity
    have k1 : |a * t * v' t| ≤ 6 * a * |v' t| := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg ht.1]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left ht.2 ha0.le
      linarith
    show |a * t * v' t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t| ≤ _
    rw [show a * t * v' t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t =
      a * t * v' t + (lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t) by ring]
    refine (abs_add_le _ _).trans (add_le_add k1 (p2.trans ?_))
    have q1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (CM * P ^ 2))
    have q2 : (CM * P ^ 2 + 2 * F t) * |v t| ≤ (3 * (CM * P ^ 2)) * (4 * G) :=
      mul_le_mul (by linarith) hv (abs_nonneg _) (by positivity)
    have q3 : 0 ≤ CM * P ^ 2 * G := by positivity
    linarith

lemma ColODE.contg (R : ColODE a ν lam μ E F u u' v v') {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t => (lam - μ + E t) * u t + F t * v t) (Ici x) ∧
      ContinuousOn (fun t => lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t) (Ici x) := by
  have hsub : Ici x ⊆ Ici 0 := Ici_subset_Ici.mpr hx
  have hE := R.contE.mono hsub
  have hF := R.contF.mono hsub
  have hu : ContinuousOn u (Ici x) := fun t _ => (R.du t).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Ici x) := fun t _ => (R.dv t).continuousAt.continuousWithinAt
  exact ⟨((continuousOn_const.add hE).mul hu).add (hF.mul hv),
    ((continuousOn_const.mul hv).sub ((continuousOn_const.mul hE).mul hu)).sub
      ((continuousOn_const.mul hF).mul hv)⟩

/-- **The derivatives on the whole half-line** (flux formula). -/
theorem deriv_global (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {G : ℝ} (hG : 0 < G)
    (hglob : ∀ x, 0 ≤ x → |u x| ≤ G * (1 + x) ∧ |v x| ≤ G * (1 + x)) :
    ∀ x, 0 ≤ x → |u' x| ≤ CM * P ^ 2 * G * (1 + x) ∧ |v' x| ≤ CM * P ^ 2 * G * (1 + x) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  have hP0 : 0 < P := by linarith
  have hCM := H.hCM
  have hCP : 0 ≤ CM * P ^ 2 := by positivity
  have ha32 := H.ha
  intro x hx
  rcases le_total x 1 with h | h
  · obtain ⟨h1, h2⟩ := deriv_near H R hG hglob x ⟨hx, by linarith⟩
    have h3 : 64 * CM * P * G ≤ CM * P ^ 2 * G * (1 + x) := by
      have h4 : 64 * CM * P * G ≤ CM * P ^ 2 * G := by
        have h5 : 0 ≤ CM * P * G := by positivity
        have h6 := mul_le_mul_of_nonneg_right (by linarith : (64 : ℝ) ≤ P) h5
        have e1 : 64 * (CM * P * G) = 64 * CM * P * G := by ring
        have e2 : P * (CM * P * G) = CM * P ^ 2 * G := by ring
        linarith
      exact h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    exact ⟨h1.trans h3, h2.trans h3⟩
  · have hx0 : 0 < x := by linarith
    have hax : 32 ≤ a * x := by
      have := mul_le_mul ha32 h zero_le_one ha0.le
      linarith
    obtain ⟨c1, c2⟩ := R.contg hx
    have hfrac : ∀ {K : ℝ}, 0 ≤ K → K ≤ 16 * (CM * P ^ 2 * G) → ∀ {d : ℝ}, 0 < d →
        (0 * exp (-1 * (x - 0)) / 1 + K * (2 * (1 + x) * d / (a * x))) / d ≤
          CM * P ^ 2 * G * (1 + x) := by
      intro K hK0 hK d hd
      have e : (0 * exp (-1 * (x - 0)) / 1 + K * (2 * (1 + x) * d / (a * x))) / d =
          K * 2 * (1 + x) / (a * x) := by field_simp; ring
      rw [e, div_le_iff₀ (by linarith)]
      have h1 : K * 2 * (1 + x) ≤ 32 * (CM * P ^ 2 * G) * (1 + x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : 0 ≤ CM * P ^ 2 * G * (1 + x) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hax h2
      linarith
    constructor
    · refine le_trans (flux_deriv_bound (d := ν) (a := a) (κ' := 1) (α := 0) (x := x) (K₁ := 0)
        (K₂ := 3 * (CM * P ^ 2 * G)) hν0 ha0 one_pos hx0 (by linarith [H.hν2]) c1 le_rfl
        (by positivity) (fun t ht => ?_) (R.fluxU x hx)) (hfrac (by positivity) ?_ hν0)
      · have ht0 : 0 ≤ t := hx.trans ht
        obtain ⟨p1, -⟩ := H.pt u v ht0
        obtain ⟨hu, hv⟩ := hglob t ht0
        obtain ⟨hF0, hF1⟩ := H.hF t ht0
        have q1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (CM * P ^ 2))
        have q2 := mul_le_mul hF1 hv (abs_nonneg _) hCP
        rw [zero_mul, zero_add]
        linarith
      · have : 0 ≤ CM * P ^ 2 * G := by positivity
        linarith
    · refine le_trans (flux_deriv_bound (d := 1) (a := a) (κ' := 1) (α := 0) (x := x) (K₁ := 0)
        (K₂ := 5 * (CM * P ^ 2 * G)) one_pos ha0 one_pos hx0 (by linarith) c2 le_rfl
        (by positivity) (fun t ht => ?_) (R.fluxV x hx)) (hfrac (by positivity) ?_ one_pos)
      · have ht0 : 0 ≤ t := hx.trans ht
        obtain ⟨-, p2⟩ := H.pt u v ht0
        obtain ⟨hu, hv⟩ := hglob t ht0
        obtain ⟨hF0, hF1⟩ := H.hF t ht0
        have q1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (CM * P ^ 2))
        have q2 : (CM * P ^ 2 + 2 * F t) * |v t| ≤ (3 * (CM * P ^ 2)) * (G * (1 + t)) :=
          mul_le_mul (by linarith) hv (abs_nonneg _) (by positivity)
        rw [zero_mul, zero_add]
        linarith
      · have : 0 ≤ CM * P ^ 2 * G := by positivity
        linarith

/-! ### Localization on the cold side -/

/-- **`rc9:fastloc`, the cold side**, `κ = c_LP/4`. -/
theorem cold_localization (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hB : 0 < B)
    (hval : ∀ x ∈ Icc 0 xZ, |u x| ≤ B ∧ |v x| ≤ B) :
    ∀ x ∈ Icc 0 xc,
      |u x| + |v x| ≤ 4 * B * exp (-(cL / 4 * P * (xc - x))) + ε * B ∧
      |u' x| ≤ 20 * CM * P * (4 * B * exp (-(cL / 4 * P * (xc - x))) + ε * B) ∧
      |v' x| ≤ 20 * CM * P * (4 * B * exp (-(cL / 4 * P * (xc - x))) + ε * B) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  have hP0 : 0 < P := by linarith
  have hCM := H.hCM
  have hcL0 := H.hcL0
  have hcL1 := H.hcL1
  have hxc0 : 0 < xc := by linarith [H.hxc.1]
  have hxcZ : xc ≤ xZ := H.hxc.2.trans H.hxZ.1
  have hε0 := H.hε0
  have hε1 := H.hε1
  have hκ0 : 0 ≤ cL / 4 * P := by positivity
  have hκ2 : (cL / 4 * P) ^ 2 ≤ lam / 16 := by
    have h1 : (cL / 4 * P) ^ 2 = cL * (cL * P ^ 2) / 16 := by ring
    rw [h1]
    have h2 : cL * (cL * P ^ 2) ≤ 1 * lam :=
      mul_le_mul hcL1 H.hlam1 (by positivity) zero_le_one
    linarith
  have hM : ∀ x ∈ Icc 0 xc, |u x| + |v x| ≤ 2 * B := by
    intro x hx
    obtain ⟨h1, h2⟩ := hval x ⟨hx.1, hx.2.trans hxcZ⟩
    linarith
  have hEf : ∀ x ∈ Icc 0 xc, E x * f x = F x := fun x hx => ((H.hf x hx.1).2).symm
  have hv1 : ∀ x ∈ Icc 0 xc, |u x| + |v x| ≤ 4 * B * exp (-(cL / 4 * P * (xc - x))) + ε * B := by
    intro x hx
    have h := fastloc_cold_exp (ν := ν) (a := a) (μ := μ) (L := ν⁻¹) (lam := lam)
      (κ := cL / 4 * P) (xc := xc) (ε := 2 * ε) (M := 2 * B) (E := E) (f := f) (u := u) (v := v)
      (U := univ) hxc0 hν0.le H.hν2 ha0.le H.hμ0 hL0.le hκ0 hlam (by
        have h1 : ν⁻¹ * (2 * ε) ≤ 2 * (2 * 1) :=
          mul_le_mul hL2 (by linarith) (by positivity) (by norm_num)
        linarith [H.hμ1])
      isOpen_univ (subset_univ _) (fun z _ => hud z) (fun z _ => hud' z) (fun z _ => hvd z)
      (fun z _ => hvd' z) (by rw [(R.du 0).deriv]; exact R.u'0)
      (by rw [(R.dv 0).deriv]; exact R.v'0) (fun z hz => (H.hE z hz.1).1)
      (fun z hz => (H.hf z hz.1).1) (fun z hz => by
        have h1 := H.hcold z hz
        rw [mul_add, mul_one, hEf z hz]; linarith) hM
      (fun z hz => by
        rw [hEf z (Ico_subset_Icc_self hz)]; exact (R.op hν0 z).1)
      (fun z hz => by
        have h1 := (R.op hν0 z).2
        rw [← h1]
        unfold odeOp
        beta_reduce
        rw [mul_assoc ν⁻¹ (E z) (f z), hEf z (Ico_subset_Icc_self hz)]) x hx
    refine h.trans (add_le_add (by ring_nf; exact le_rfl) ?_)
    rw [div_le_iff₀ hlam]
    have h2 : 4 * (1 + ν⁻¹) * (2 * ε) * (2 * B) ≤ 48 * (ε * B) := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + ν⁻¹ ≤ 3) (mul_pos hε0 hB).le
      linarith
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (48 : ℝ) ≤ lam) (mul_pos hε0 hB).le
    linarith
  have hexp : exp (cL / 4 * P / P) ≤ 3 / 2 := by
    rw [mul_div_assoc, div_self hP0.ne', mul_one]
    have h1 : cL / 4 ≤ 1 / 4 := by linarith
    refine (exp_le_exp.mpr h1).trans ?_
    have := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hd := fastloc_cold_deriv (ν := ν) (a := a) (μ := μ) (L := ν⁻¹) (lam := lam) (ε := ε)
    (M := 2 * B) (κ := cL / 4 * P) (δ := ε * B) (xc := xc) (P := P) (E := E) (f := f) (u := u)
    (u' := u') (u'' := fun x => ν⁻¹ * (a * x * u' x + (lam - μ + E x) * u x + F x * v x)) (v := v)
    (v' := v') (v'' := fun x => a * x * v' x + lam * v x - ν⁻¹ * E x * u x - ν⁻¹ * F x * v x)
    hν0 H.hν2 ha0.le H.hμ0 (by linarith [H.hμ1]) hL0.le hε0.le (by positivity) hκ0
    (mul_pos hε0 hB) hP0 H.hxc.2 (by
      rw [div_le_iff₀ hP0]
      have := mul_le_mul H.hxc.1 hP (by norm_num) hxc0.le
      linarith)
    (by
      have h1 : a / ν ≤ 2 * a := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hL2 ha0.le
      have h2 : exp (cL / 4 * P / P) * (a / ν) ≤ 3 / 2 * (2 * a) :=
        mul_le_mul hexp h1 (by positivity) (by norm_num)
      rw [mul_one_div, div_le_iff₀ hP0]
      linarith [H.hPa])
    (fun t _ => R.du t) (fun t _ => R.du' t) (fun t _ => R.dv t) (fun t _ => R.dv' t)
    (fun t ht => ⟨(H.hE t ht.1).1, (H.hcold t ht).1⟩)
    (fun t ht => by rw [hEf t ht]; exact ⟨(H.hF t ht.1).1, (H.hcold t ht).2⟩)
    (fun t ht => by
      rw [hEf t ht]
      show ν * (ν⁻¹ * (a * t * u' t + (lam - μ + E t) * u t + F t * v t)) = _
      rw [← mul_assoc, mul_inv_cancel₀ hν0.ne', one_mul])
    (fun t ht => by
      rw [hEf t ht]
      show a * t * v' t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t = _
      ring)
    (fun t ht => by
      have := hv1 t ht
      have e : 2 * (2 * B) = 4 * B := by ring
      rw [e]; exact this)
  intro x hx
  obtain ⟨d1, d2⟩ := hd x hx
  have e : 2 * (2 * B) = 4 * B := by ring
  rw [e] at d1 d2
  have hW : 0 ≤ 4 * B * exp (-(cL / 4 * P * (xc - x))) + ε * B := by positivity
  have hc1 : (lam + 2 * ε) / ν / P ≤ 4 * CM * P := by
    rw [div_le_iff₀ hP0, div_le_iff₀ hν0]
    have h1 : lam + 2 * ε ≤ 2 * (CM * P ^ 2) := by
      have := H.hlam2; linarith
    have h2 : 4 * CM * P * P * (1 / 2) ≤ 4 * CM * P * P * ν :=
      mul_le_mul_of_nonneg_left H.hν1 (by positivity)
    linarith
  have hc2 : (lam + 2 * ν⁻¹ * ε) / P ≤ 4 * CM * P := by
    rw [div_le_iff₀ hP0]
    have h1 : ν⁻¹ * ε ≤ 2 * 1 := mul_le_mul hL2 hε1 hε0.le (by norm_num)
    have h2 := H.hlam2
    have h3 : 4 * CM * P * P = 4 * (CM * P ^ 2) := by ring
    linarith
  have hcoef : ∀ {T : ℝ}, 0 ≤ T → T ≤ 4 * CM * P →
      2 * exp (cL / 4 * P / P) * (2 * P + T) ≤ 20 * CM * P := by
    intro T hT0 hT
    have h1 : 2 * P + T ≤ 6 * (CM * P) := by
      have : P ≤ CM * P := le_mul_of_one_le_left hP0.le hCM
      linarith
    have h2 : 2 * exp (cL / 4 * P / P) * (2 * P + T) ≤ 3 * (6 * (CM * P)) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h3 : 0 ≤ CM * P := by positivity
    linarith
  exact ⟨hv1 x hx, d1.trans (mul_le_mul_of_nonneg_right (hcoef (by positivity) hc1) hW),
    d2.trans (mul_le_mul_of_nonneg_right (hcoef (by positivity) hc2) hW)⟩

/-! ### Localization on the hot side -/

/-- **`rc9:fastloc`, the hot side: values** with `κ = c_LP/4`, `G = 33(C_M/c_L)B`. -/
theorem hot_localization_values (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {B G : ℝ} (hB : 0 < B) (hBG : B ≤ G)
    (hval : ∀ x ∈ Icc 0 xZ, |u x| ≤ B ∧ |v x| ≤ B)
    (hglob : ∀ x, 0 ≤ x → |u x| ≤ G * (1 + x) ∧ |v x| ≤ G * (1 + x)) :
    ∀ x, xZ ≤ x →
      |u x| ≤ B * exp (-(cL / 4 * P) * (x - xZ)) + 3 * (ε * G) * (1 + x) ∧
      |v x| ≤ 9 * (CM / cL) * B * exp (-(cL / 4 * P / 2) * (x - xZ)) +
        24 * (CM / cL) * (ε * G) * (1 + x) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  have hP0 : 0 < P := by linarith
  have hCM := H.hCM
  have hcL0 := H.hcL0
  have hcL1 := H.hcL1
  have hε0 := H.hε0
  have hε1 := H.hε1
  have hG : 0 < G := lt_of_lt_of_le hB hBG
  have hxZ0 : 0 ≤ xZ := by linarith [H.hxZ.1]
  have hκ0 : 0 ≤ cL / 4 * P := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = P / (2 * a) := ⟨_, rfl⟩
  have hX8 : 8 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith [H.hPa]
  have hXa : a * X = P / 2 := by rw [hX]; field_simp
  have hκ2 : (cL / 4 * P) ^ 2 ≤ lam / 16 := by
    have h1 : (cL / 4 * P) ^ 2 = cL * (cL * P ^ 2) / 16 := by ring
    rw [h1]
    have h2 : cL * (cL * P ^ 2) ≤ 1 * lam :=
      mul_le_mul hcL1 H.hlam1 (by positivity) zero_le_one
    linarith
  have hκ1 : cL / 4 * P ≤ lam / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ cL * P)
    have h2 := H.hlam1
    have e : cL * P * P = cL * P ^ 2 := by ring
    linarith
  have hEf : ∀ x, 0 ≤ x → E x * f x = F x := fun x hx => ((H.hf x hx).2).symm
  have h0 : ∀ z ∈ Ioo xZ X, 0 ≤ z := fun z hz => by linarith [hz.1]
  have hxZX : xZ ≤ X := by linarith [H.hxZ.2]
  have hmain := fastloc_hot_values (ν := ν) (a := a) (lam := lam) (μ := μ) (L := ν⁻¹)
    (Emax := CM * P ^ 2) (κ := cL / 4 * P) (α := xZ) (β := X) (A := B) (B := G) (Av := B)
    (Bv := G) (η := ε * G) (E := E) (f := f) (u := u) (v := v) (U := univ) hν0 ha0.le hκ0 hlam
    (by linarith [H.hμ1]) hL0.le hxZ0 hxZX
    (by
      have := mul_le_mul_of_nonneg_right H.hν2 (sq_nonneg (cL / 4 * P))
      linarith)
    (by
      have := mul_le_mul_of_nonneg_right H.hν2 hκ0
      linarith)
    (by
      have e : 8 * (a * X * (cL / 4 * P)) = cL * P ^ 2 := by rw [hXa]; ring
      rw [e]; exact H.hlam1)
    (by linarith) (by linarith) isOpen_univ (subset_univ _) (fun z _ => hud z)
    (fun z _ => hud' z) (fun z _ => hvd z) (fun z _ => hvd' z) (by positivity)
    (fun z hz => H.hE z (h0 z hz))
    (fun z hz => by
      rw [hEf z (h0 z hz)]
      have h1 := H.hhot z hz.1.le
      have h2 := (H.hF z (h0 z hz)).1
      have h3 : ν⁻¹ * F z ≤ 2 * 1 := mul_le_mul hL2 (h1.trans hε1) h2 (by norm_num)
      linarith)
    (fun z hz => by rw [hEf z (h0 z hz)]; exact (R.op hν0 z).1)
    (fun z hz => by
      have h1 := (R.op hν0 z).2
      rw [← h1]
      unfold odeOp
      beta_reduce
      rw [hEf z (h0 z hz)])
    (fun z hz => by
      rw [hEf z (h0 z hz), abs_mul, abs_of_nonneg (H.hF z (h0 z hz)).1]
      have h1 := mul_le_mul (H.hhot z hz.1.le) (hglob z (h0 z hz)).2 (abs_nonneg _) hε0.le
      linarith)
    (by positivity) hB.le hG.le (hval xZ ⟨hxZ0, le_rfl⟩).1 (hglob X (by linarith)).1
    hB.le hG.le (hval xZ ⟨hxZ0, le_rfl⟩).2 (hglob X (by linarith)).2
  -- constants
  have hCPl : CM * P ^ 2 / lam ≤ CM / cL := by
    have := mul_le_mul_of_nonneg_left hPlam (by linarith : 0 ≤ CM)
    calc CM * P ^ 2 / lam = CM * (P ^ 2 / lam) := by ring
      _ ≤ CM * (1 / cL) := this
      _ = CM / cL := by ring
  have hAv : B + 4 * ν⁻¹ * (CM * P ^ 2) * B / lam ≤ 9 * (CM / cL) * B := by
    have h1 : 4 * ν⁻¹ * (CM * P ^ 2) * B / lam ≤ 8 * (CM / cL) * B := by
      have e : 4 * ν⁻¹ * (CM * P ^ 2) * B / lam = 4 * ν⁻¹ * (CM * P ^ 2 / lam) * B := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hB.le
      exact mul_le_mul (by linarith) hCPl (by positivity) (by norm_num)
    have h2 : B ≤ CM / cL * B := le_mul_of_one_le_left hB.le hq1
    linarith
  have hBv : G + 4 * ν⁻¹ * (CM * P ^ 2) * G / lam ≤ 9 * (CM / cL) * G := by
    have h1 : 4 * ν⁻¹ * (CM * P ^ 2) * G / lam ≤ 8 * (CM / cL) * G := by
      have e : 4 * ν⁻¹ * (CM * P ^ 2) * G / lam = 4 * ν⁻¹ * (CM * P ^ 2 / lam) * G := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hG.le
      exact mul_le_mul (by linarith) hCPl (by positivity) (by norm_num)
    have h2 : G ≤ CM / cL * G := le_mul_of_one_le_left hG.le hq1
    linarith
  have hdu : 2 * (ε * G) / lam ≤ ε * G := by
    rw [div_le_iff₀ hlam]
    have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ lam) (mul_pos hε0 hG).le
    linarith
  have hdv : 4 * ν⁻¹ * (CM * P ^ 2) * (ε * G) / lam ^ 2 ≤ CM / cL * (ε * G) := by
    have e : 4 * ν⁻¹ * (CM * P ^ 2) * (ε * G) / lam ^ 2 =
        4 * ν⁻¹ / lam * (CM * P ^ 2 / lam) * (ε * G) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hε0 hG).le
    have h1 : 4 * ν⁻¹ / lam ≤ 1 := by rw [div_le_one hlam]; linarith
    calc 4 * ν⁻¹ / lam * (CM * P ^ 2 / lam) ≤ 1 * (CM / cL) :=
          mul_le_mul h1 hCPl (by positivity) zero_le_one
      _ = CM / cL := one_mul _
  -- the boundary terms
  have hbase : cL * P ^ 2 / (128 * a) = cL / 4 * P / 2 * (X / 8) := by
    rw [hX]; field_simp; ring
  have hsmallexp : ∀ {s : ℝ}, X / 8 ≤ s → exp (-(cL / 4 * P / 2 * s)) ≤ ε := by
    intro s hs
    refine (exp_le_exp.mpr ?_).trans H.hexp
    rw [hbase]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity))
  have hsmallexp' : ∀ {s : ℝ}, X / 8 ≤ s → exp (-(cL / 4 * P * s)) ≤ ε := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith
    refine (exp_le_exp.mpr ?_).trans (hsmallexp hs)
    have : 0 ≤ cL / 4 * P * s := by positivity
    linarith
  -- values up to `X/2`
  have hin : ∀ x, xZ ≤ x → x ≤ X / 2 →
      |u x| ≤ B * exp (-(cL / 4 * P) * (x - xZ)) + 2 * (ε * G) * (1 + x) ∧
      |v x| ≤ 9 * (CM / cL) * B * exp (-(cL / 4 * P / 2) * (x - xZ)) +
        10 * (CM / cL) * (ε * G) * (1 + x) := by
    intro x hx1 hx2
    have hx0 : 0 ≤ 1 + x := by linarith
    obtain ⟨m1, m2⟩ := hmain x ⟨hx1, by linarith⟩
    unfold hotBarrier at m1 m2
    have e1 : exp (cL / 4 * P * (x - X)) ≤ ε := by
      have := hsmallexp' (s := X - x) (by linarith)
      rwa [show -(cL / 4 * P * (X - x)) = cL / 4 * P * (x - X) by ring] at this
    have e2 : exp (cL / 4 * P / 2 * (x - X)) ≤ ε := by
      have := hsmallexp (s := X - x) (by linarith)
      rwa [show -(cL / 4 * P / 2 * (X - x)) = cL / 4 * P / 2 * (x - X) by ring] at this
    constructor
    · refine m1.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hx0) hG.le
      have h2 := mul_le_mul_of_nonneg_right hdu hx0
      linarith
    · refine m2.trans ?_
      have h1 := mul_le_mul hBv (mul_le_mul_of_nonneg_left e2 hx0)
        (mul_nonneg hx0 (exp_pos _).le) (by positivity : 0 ≤ 9 * (CM / cL) * G)
      have h2 := mul_le_mul_of_nonneg_right hdv hx0
      have h3 := mul_le_mul_of_nonneg_right hAv (exp_pos (-(cL / 4 * P / 2) * (x - xZ))).le
      linarith
  -- values beyond `X/2`
  have hX2 : xZ ≤ X / 2 := by linarith [H.hxZ.2]
  obtain ⟨s1, s2⟩ := hot_step H R hX2
  have hXp : 0 < 1 + X / 2 := by linarith
  obtain ⟨b1, b2⟩ := hin (X / 2) hX2 le_rfl
  have hgap : X / 8 ≤ X / 2 - xZ := by linarith [H.hxZ.2]
  have hU3 : ∀ x, X / 2 ≤ x → |u x| ≤ 3 * (ε * G) * (1 + x) := by
    intro x hx
    have h1 := s1 (V := G) (fun z hz => (hglob z (by linarith)).2) x hx
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (by linarith)
    · rw [div_le_iff₀ hXp]
      refine b1.trans ?_
      have h2 : exp (-(cL / 4 * P) * (X / 2 - xZ)) ≤ ε := by
        have := hsmallexp' hgap
        rwa [← neg_mul] at this
      have h3 : B * exp (-(cL / 4 * P) * (X / 2 - xZ)) ≤ ε * G := by
        have := mul_le_mul hBG h2 (exp_pos _).le hG.le
        linarith
      have h4 : ε * G ≤ ε * G * (1 + X / 2) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    · have e : 4 * ε * G / lam = 2 * (2 * (ε * G) / lam) := by ring
      rw [e]
      have : 0 ≤ ε * G := by positivity
      linarith
  have hV24 : ∀ x, X / 2 ≤ x → |v x| ≤ 24 * (CM / cL) * (ε * G) * (1 + x) := by
    intro x hx
    have h1 := s2 (U := 3 * (ε * G)) (fun z hz => hU3 z hz) x hx
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (by linarith)
    · rw [div_le_iff₀ hXp]
      refine b2.trans ?_
      have h2 : exp (-(cL / 4 * P / 2) * (X / 2 - xZ)) ≤ ε := by
        have := hsmallexp hgap
        rwa [← neg_mul] at this
      have h3 : B * exp (-(cL / 4 * P / 2) * (X / 2 - xZ)) ≤ ε * G := by
        have := mul_le_mul hBG h2 (exp_pos _).le hG.le
        linarith
      have h4 : ε * G ≤ ε * G * (1 + X / 2) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : 0 ≤ 9 * (CM / cL))
      have h6 : 0 ≤ CM / cL * (ε * G * (1 + X / 2)) := by positivity
      linarith
    · have h6 : 0 ≤ CM / cL * (ε * G) := by positivity
      linarith
  intro x hx
  have hx0 : 0 ≤ 1 + x := by linarith
  have h6 : 0 ≤ ε * G * (1 + x) := by positivity
  have h7 : 0 ≤ CM / cL * (ε * G * (1 + x)) := by positivity
  rcases le_total x (X / 2) with h | h
  · obtain ⟨c1, c2⟩ := hin x hx h
    exact ⟨by linarith, by linarith⟩
  · have c1 := hU3 x h
    have c2 := hV24 x h
    have h8 : 0 ≤ B * exp (-(cL / 4 * P) * (x - xZ)) := by positivity
    have h9 : 0 ≤ 9 * (CM / cL) * B * exp (-(cL / 4 * P / 2) * (x - xZ)) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- **`rc9:fastloc`, the hot side: derivatives** (flux formula). -/
theorem hot_localization_deriv (H : FastHyp a ν lam μ P cL CM ε xc xZ E F f)
    (R : ColODE a ν lam μ E F u u' v v') {B G : ℝ} (hB : 0 < B) (hBG : B ≤ G)
    (hval : ∀ x ∈ Icc 0 xZ, |u x| ≤ B ∧ |v x| ≤ B)
    (hglob : ∀ x, 0 ≤ x → |u x| ≤ G * (1 + x) ∧ |v x| ≤ G * (1 + x)) :
    ∀ x, xZ ≤ x →
      |u' x| ≤ 16 * (CM / cL) * P * B * exp (-(cL / 4 * P) * (x - xZ)) +
        CM * P ^ 2 * (ε * G) * (1 + x) ∧
      |v' x| ≤ 176 * (CM / cL) ^ 2 * P * B * exp (-(cL / 4 * P / 2) * (x - xZ)) +
        6 * CM * (CM / cL) * P ^ 2 * (ε * G) * (1 + x) := by
  obtain ⟨ha0, hν0, hP, hlam, hL0, hL2, hbig, hlama, hq0, hq1, hPlam, hlam1⟩ := H.basic
  have hP0 : 0 < P := by linarith
  have hCM := H.hCM
  have hcL0 := H.hcL0
  have hε0 := H.hε0
  have hε1 := H.hε1
  have hG : 0 < G := lt_of_lt_of_le hB hBG
  have hκ0 : 0 < cL / 4 * P := by positivity
  have hloc := hot_localization_values H R hB hBG hval hglob
  have hCP : 1 ≤ CM * P ^ 2 := by
    have h1 : 1 ≤ P ^ 2 := one_le_pow₀ (by linarith)
    have := mul_le_mul hCM h1 zero_le_one (by linarith)
    linarith
  intro x hx
  have hx1 : 1 ≤ x := H.hxZ.1.trans hx
  have hx0 : 0 < x := by linarith
  have hx0' : 0 ≤ 1 + x := by linarith
  have hax : 32 ≤ a * x := by
    have := mul_le_mul H.ha hx1 zero_le_one ha0.le
    linarith
  obtain ⟨c1, c2⟩ := R.contg hx0.le
  have hfrac : ∀ {K : ℝ}, 0 ≤ K → ∀ {d : ℝ}, 0 < d →
      K * (2 * (1 + x) * d / (a * x)) / d ≤ K / 16 * (1 + x) := by
    intro K hK d hd
    have e : K * (2 * (1 + x) * d / (a * x)) / d = K * 2 * (1 + x) / (a * x) := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ K / 16 * (1 + x) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hax h2
    linarith
  constructor
  · have hb := flux_deriv_bound (d := ν) (a := a) (κ' := cL / 4 * P) (α := xZ) (x := x)
      (K₁ := 2 * (CM * P ^ 2) * B) (K₂ := 7 * (CM * P ^ 2) * (ε * G)) hν0 ha0 hκ0 hx0
      (by linarith [H.hν2]) c1 (by positivity) (by positivity) (fun t ht => ?_)
      (R.fluxU x hx0.le)
    · refine hb.trans ?_
      rw [add_div]
      refine add_le_add ?_ ((hfrac (by positivity) hν0).trans ?_)
      · have e : 2 * (CM * P ^ 2) * B * exp (-(cL / 4 * P) * (x - xZ)) / (cL / 4 * P) / ν =
            ν⁻¹ * (8 * (CM / cL) * P * B * exp (-(cL / 4 * P) * (x - xZ))) := by
          field_simp; ring
        rw [e]
        have h1 : 0 ≤ 8 * (CM / cL) * P * B * exp (-(cL / 4 * P) * (x - xZ)) := by positivity
        have := mul_le_mul_of_nonneg_right hL2 h1
        linarith
      · refine mul_le_mul_of_nonneg_right ?_ hx0'
        have : 0 ≤ CM * P ^ 2 * (ε * G) := by positivity
        linarith
    · have htZ : xZ ≤ t := hx.trans ht
      have ht0 : 0 ≤ t := hx0.le.trans ht
      obtain ⟨p1, -⟩ := H.pt u v ht0
      obtain ⟨l1, -⟩ := hloc t htZ
      have hv := (hglob t ht0).2
      have q1 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 2 * (CM * P ^ 2))
      have q2 := mul_le_mul (H.hhot t htZ) hv (abs_nonneg _) hε0.le
      have q3 : ε * (G * (1 + t)) ≤ CM * P ^ 2 * (ε * (G * (1 + t))) :=
        le_mul_of_one_le_left (by positivity) hCP
      linarith
  · have hκh : 0 < cL / 4 * P / 2 := by positivity
    have hb := flux_deriv_bound (d := 1) (a := a) (κ' := cL / 4 * P / 2) (α := xZ) (x := x)
      (K₁ := 22 * (CM * P ^ 2) * (CM / cL) * B) (K₂ := 78 * (CM * P ^ 2) * (CM / cL) * (ε * G))
      one_pos ha0 hκh hx0 (by linarith) c2 (by positivity) (by positivity) (fun t ht => ?_)
      (R.fluxV x hx0.le)
    · refine hb.trans ?_
      rw [add_div]
      refine add_le_add ?_ ((hfrac (by positivity) one_pos).trans ?_)
      · have e : 22 * (CM * P ^ 2) * (CM / cL) * B * exp (-(cL / 4 * P / 2) * (x - xZ)) /
            (cL / 4 * P / 2) / 1 =
            176 * (CM / cL) ^ 2 * P * B * exp (-(cL / 4 * P / 2) * (x - xZ)) := by
          field_simp; ring
        rw [e]
      · refine mul_le_mul_of_nonneg_right ?_ hx0'
        have : 0 ≤ CM * (CM / cL) * P ^ 2 * (ε * G) := by positivity
        linarith
    · have htZ : xZ ≤ t := hx.trans ht
      have ht0 : 0 ≤ t := hx0.le.trans ht
      have ht1 : 0 ≤ 1 + t := by linarith
      obtain ⟨-, p2⟩ := H.pt u v ht0
      obtain ⟨l1, l2⟩ := hloc t htZ
      have hFt := H.hhot t htZ
      -- slow down the fuel exponential
      have hslow : exp (-(cL / 4 * P) * (t - xZ)) ≤ exp (-(cL / 4 * P / 2) * (t - xZ)) := by
        rw [exp_le_exp]
        have : 0 ≤ cL / 4 * P * (t - xZ) := mul_nonneg hκ0.le (by linarith)
        linarith
      have l1' : |u t| ≤ CM / cL * B * exp (-(cL / 4 * P / 2) * (t - xZ)) +
          3 * (CM / cL) * (ε * G) * (1 + t) := by
        refine l1.trans (add_le_add ?_ ?_)
        · have h1 : B ≤ CM / cL * B := le_mul_of_one_le_left hB.le hq1
          exact mul_le_mul h1 hslow (exp_pos _).le (by positivity)
        · have h1 : ε * G * (1 + t) ≤ CM / cL * (ε * G * (1 + t)) :=
            le_mul_of_one_le_left (by positivity) hq1
          linarith
      have q1 := mul_le_mul_of_nonneg_left l1' (by positivity : 0 ≤ 2 * (CM * P ^ 2))
      have q2 : (CM * P ^ 2 + 2 * F t) * |v t| ≤ 2 * (CM * P ^ 2) *
          (9 * (CM / cL) * B * exp (-(cL / 4 * P / 2) * (t - xZ)) +
            24 * (CM / cL) * (ε * G) * (1 + t)) := by
        refine mul_le_mul ?_ l2 (abs_nonneg _) (by positivity)
        have h1 : (512 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
        have h2 : P ^ 2 ≤ CM * P ^ 2 := le_mul_of_one_le_left (by positivity) hCM
        have h3 : F t ≤ 1 := hFt.trans hε1
        have h4 : (512 : ℝ) ^ 2 = 262144 := by norm_num
        linarith
      have h7 : 0 ≤ CM * P ^ 2 * (CM / cL * B * exp (-(cL / 4 * P / 2) * (t - xZ))) := by
        positivity
      have h8 : 0 ≤ CM * P ^ 2 * (CM / cL * (ε * G) * (1 + t)) := by positivity
      linarith

end

end ThermoBlowup.FastCol
