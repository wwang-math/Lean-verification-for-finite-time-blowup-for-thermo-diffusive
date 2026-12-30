/-
Copyright (c) 2026. All rights reserved.

# Lemma `hottempgradv5:localheat`, as stated

`drift_local_gradient` and `drift_local_gradient_trunc` (`HeatGradient.lean`) prove the local
gradient estimate on the backward cylinders `[s - r²/2, s] × [x - 4r, x + 4r]` and
`[s - r²T', s] × [x - 4r, x + 4r]`; `drift_strip_gradient(_I)` prove the unit estimate on
`[0, T] × (-4, 4)` with `dT ≤ 1/2`. This file states the lemma in the paper's geometry:

* `localheat_interior`: on the enlarged backward cylinder of spatial radius `2r` and time length
  `4r²` (`PaperCyl` with `ℓ = 4r²`), under `r|A(t)y| ≤ c_*`, `r²|A(t)| ≤ c_*` throughout
  (`c_* = 1/40`), `|z_x(s, x)| ≤ C(r⁻¹ sup|z| + r sup|H|)`;
* `localheat_truncated`: the cylinder truncated at `s₀` (`ℓ = s - s₀ ≤ 4r²`), with the additional
  term `sup|z_x(s₀, ·)|` on the initial spatial section;
* `localheat_unit`: in unit coordinates, `U_t = dU_yy - (b₀ + b₁y)U_y + F` on `[t₀, t₁] × [-2, 2]`
  with `d` in a fixed compact subinterval `[d₁, d₂]` of `(0, ∞)`, `|b₀| + |b₁| ≤ c_*` (`c_* = 1/80`)
  and `0 < T = t₁ - t₀ ≤ 1`: `|U_y(t₁, 0)| ≤ C(sup|U| + sup|F|)` if `T = 1`, and
  `|U_y(t₁, 0)| ≤ C(sup|U| + sup|F| + sup|U_y(t₀, ·)|)` if `T < 1`.

The cylinders of `HeatGradient.lean` are obtained by restriction (radius `r/2`) and, for the unit
estimate, by the rescaling `V(τ, η) = U(t₁ - T' + τ, η/2)` on the last `T' = min(T, 1/(8d₂))` time
units (`d' = 4d`, `b₀' = 2b₀`, `b₁' = b₁`).
-/
import ThermoBlowup.HeatGradient

open Real Set Filter Topology

namespace ThermoBlowup

/-- **Classical solutions of `z_t = z_yy - A(t)yz_y + H` on the backward cylinder**
`[s - ℓ, s] × [x - 2r, x + 2r]` (spatial radius `2r`, time length `ℓ`). -/
structure PaperCyl (s x r ℓ M M₁ Hm : ℝ) (A : ℝ → ℝ) (z H : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry z) (Icc (s - ℓ) s ×ˢ Icc (x - 2 * r) (x + 2 * r))
  bdd : ∀ t ∈ Icc (s - ℓ) s, ∀ y ∈ Icc (x - 2 * r) (x + 2 * r), |z t y| ≤ M
  space : ∀ t ∈ Ioo (s - ℓ) s, ContDiffOn ℝ 2 (z t) (Ioo (x - 2 * r) (x + 2 * r))
  dx_cont : ContinuousOn (Function.uncurry (dSpace z))
    (Ioo (s - ℓ) s ×ˢ Ioo (x - 2 * r) (x + 2 * r))
  dx_bdd : ∀ t ∈ Ioo (s - ℓ) s, ∀ y ∈ Icc (x - 7 / 4 * r) (x + 7 / 4 * r), |dSpace z t y| ≤ M₁
  time : ∀ t ∈ Ioo (s - ℓ) s, ∀ y ∈ Ioo (x - 2 * r) (x + 2 * r),
    HasDerivAt (fun t' => z t' y) (dTime z t y) t
  dt_cont : ContinuousOn (Function.uncurry (dTime z))
    (Ioo (s - ℓ) s ×ˢ Ioo (x - 2 * r) (x + 2 * r))
  Hcont : ContinuousOn (Function.uncurry H) (Ioo (s - ℓ) s ×ˢ Ioo (x - 2 * r) (x + 2 * r))
  Hbdd : ∀ t ∈ Ioo (s - ℓ) s, ∀ y ∈ Ioo (x - 2 * r) (x + 2 * r), |H t y| ≤ Hm
  pde : ∀ t ∈ Ioo (s - ℓ) s, ∀ y ∈ Ioo (x - 2 * r) (x + 2 * r),
    dTime z t y = dSpace2 z t y - A t * y * dSpace z t y + H t y

/-- Restriction of a cylinder solution to a shorter time interval. -/
lemma PaperCyl.mono {s x r ℓ ℓ' M M₁ Hm : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ}
    (hZ : PaperCyl s x r ℓ M M₁ Hm A z H) (hℓ : ℓ' ≤ ℓ) : PaperCyl s x r ℓ' M M₁ Hm A z H := by
  have h1 : Icc (s - ℓ') s ⊆ Icc (s - ℓ) s := Icc_subset_Icc (by linarith) le_rfl
  have h2 : Ioo (s - ℓ') s ⊆ Ioo (s - ℓ) s := Ioo_subset_Ioo (by linarith) le_rfl
  exact ⟨hZ.cont.mono (prod_mono h1 le_rfl), fun t ht => hZ.bdd t (h1 ht),
    fun t ht => hZ.space t (h2 ht), hZ.dx_cont.mono (prod_mono h2 le_rfl),
    fun t ht => hZ.dx_bdd t (h2 ht), fun t ht => hZ.time t (h2 ht),
    hZ.dt_cont.mono (prod_mono h2 le_rfl), hZ.Hcont.mono (prod_mono h2 le_rfl),
    fun t ht => hZ.Hbdd t (h2 ht), fun t ht => hZ.pde t (h2 ht)⟩

/-- A cylinder of time length `r²/8` is the cylinder of `drift_local_gradient` with radius
`r/2`. -/
lemma PaperCyl.toDriftCyl {s x r M M₁ Hm : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ}
    (hZ : PaperCyl s x r (r ^ 2 / 8) M M₁ Hm A z H) : DriftCyl s x (r / 2) M M₁ Hm A z H := by
  have e1 : s - (r / 2) ^ 2 / 2 = s - r ^ 2 / 8 := by ring
  have e2 : x - 4 * (r / 2) = x - 2 * r := by ring
  have e3 : x + 4 * (r / 2) = x + 2 * r := by ring
  have e4 : x - 7 / 2 * (r / 2) = x - 7 / 4 * r := by ring
  have e5 : x + 7 / 2 * (r / 2) = x + 7 / 4 * r := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2, e3, e4, e5]
  exacts [hZ.cont, hZ.bdd, hZ.space, hZ.dx_cont, hZ.dx_bdd, hZ.time, hZ.dt_cont, hZ.Hcont,
    hZ.Hbdd, hZ.pde]

/-- A cylinder of time length `ℓ ≤ r²/8` is the truncated cylinder of
`drift_local_gradient_trunc` with radius `r/2` and `T' = 4ℓ/r²`. -/
lemma PaperCyl.toDriftCylT {s x r ℓ M M₁ Hm : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ} (hr : 0 < r)
    (hZ : PaperCyl s x r ℓ M M₁ Hm A z H) :
    DriftCylT s x (r / 2) (4 * ℓ / r ^ 2) M M₁ Hm A z H := by
  have e1 : s - (r / 2) ^ 2 * (4 * ℓ / r ^ 2) = s - ℓ := by field_simp; ring
  have e2 : x - 4 * (r / 2) = x - 2 * r := by ring
  have e3 : x + 4 * (r / 2) = x + 2 * r := by ring
  have e4 : x - 7 / 2 * (r / 2) = x - 7 / 4 * r := by ring
  have e5 : x + 7 / 2 * (r / 2) = x + 7 / 4 * r := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2, e3, e4, e5]
  exacts [hZ.cont, hZ.bdd, hZ.space, hZ.dx_cont, hZ.dx_bdd, hZ.time, hZ.dt_cont, hZ.Hcont,
    hZ.Hbdd, hZ.pde]

/-- **Lemma `hottempgradv5:localheat`, the interior case, as stated**: there is a universal `C`
such that every classical solution of `z_t - z_yy + A(t)yz_y = H` on the enlarged backward
cylinder `[s - 4r², s] × [x - 2r, x + 2r]` (spatial radius `2r`, time length `4r²`) with
`r|A(t)y| ≤ c_*`, `r²|A(t)| ≤ c_*` throughout (`c_* = 1/40`), `|z| ≤ M`, `|H| ≤ H_m`, satisfies
`|z_x(s, x)| ≤ C(r⁻¹M + rH_m)`. -/
theorem localheat_interior : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {s x r M M₁ Hm : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ},
      PaperCyl s x r (4 * r ^ 2) M M₁ Hm A z H → Continuous A → 0 < r →
      (∀ t ∈ Icc (s - 4 * r ^ 2) s, ∀ y ∈ Icc (x - 2 * r) (x + 2 * r),
        r * |A t * y| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      ∀ {z' : ℝ}, HasDerivAt (z s) z' x → |z'| ≤ C * (M / r + r * Hm) := by
  obtain ⟨C, hC, h⟩ := drift_local_gradient
  refine ⟨2 * C, by positivity, ?_⟩
  intro s x r M M₁ Hm A z H hZ hA hr hAb z' hz'
  have hZ' : PaperCyl s x r (r ^ 2 / 8) M M₁ Hm A z H := hZ.mono (by nlinarith)
  have hAb' : ∀ t ∈ Icc (s - (r / 2) ^ 2 / 2) s,
      r / 2 * |A t * x| ≤ 1 / 40 ∧ (r / 2) ^ 2 * |A t| ≤ 1 / 40 := by
    intro t ht
    have ht' : t ∈ Icc (s - 4 * r ^ 2) s := ⟨by nlinarith [ht.1], ht.2⟩
    obtain ⟨h1, h2⟩ := hAb t ht' x ⟨by linarith, by linarith⟩
    have k1 : 0 ≤ r * |A t * x| := by positivity
    have k2 : 0 ≤ r ^ 2 * |A t| := by positivity
    constructor <;> nlinarith
  have hb := h hZ'.toDriftCyl hA (by positivity) hAb' hz'
  have e : C * (M / (r / 2) + r / 2 * Hm) ≤ 2 * C * (M / r + r * Hm) := by
    have hM : 0 ≤ M := le_trans (abs_nonneg _) (hZ.bdd s ⟨by nlinarith, le_rfl⟩ x
      ⟨by linarith, by linarith⟩)
    have hHm : 0 ≤ Hm := le_trans (abs_nonneg _) (hZ.Hbdd (s - r ^ 2) ⟨by nlinarith, by nlinarith⟩
      x ⟨by linarith, by linarith⟩)
    have e1 : M / (r / 2) = 2 * (M / r) := by field_simp
    rw [e1]
    have : 0 ≤ M / r := by positivity
    have : 0 ≤ r * Hm := by positivity
    nlinarith
  linarith

/-- **Lemma `hottempgradv5:localheat`, the truncated case, as stated**: there is a universal `C`
such that every classical solution of `z_t - z_yy + A(t)yz_y = H` on the backward cylinder
`[s₀, s] × [x - 2r, x + 2r]` truncated at the initial time `s₀` (`0 < s - s₀ ≤ 4r²`), with
`r|A(t)y| ≤ c_*`, `r²|A(t)| ≤ c_*` throughout (`c_* = 1/40`), `|z| ≤ M`, `|H| ≤ H_m`, whose initial
section is differentiable with `|z_x(s₀, ·)| ≤ L₀` on `(x - 2r, x + 2r)`, satisfies
`|z_x(s, x)| ≤ C(r⁻¹M + rH_m + L₀)`. -/
theorem localheat_truncated : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {s s₀ x r M M₁ Hm L₀ : ℝ} {A : ℝ → ℝ} {z H : ℝ → ℝ → ℝ} {z₀' : ℝ → ℝ},
      PaperCyl s x r (s - s₀) M M₁ Hm A z H → Continuous A → 0 < r → s₀ < s →
      s - s₀ ≤ 4 * r ^ 2 →
      (∀ t ∈ Icc s₀ s, ∀ y ∈ Icc (x - 2 * r) (x + 2 * r),
        r * |A t * y| ≤ 1 / 40 ∧ r ^ 2 * |A t| ≤ 1 / 40) →
      0 ≤ L₀ → (∀ y ∈ Ioo (x - 2 * r) (x + 2 * r), HasDerivAt (z s₀) (z₀' y) y ∧ |z₀' y| ≤ L₀) →
      ∀ {z' : ℝ}, HasDerivAt (z s) z' x → |z'| ≤ C * (M / r + r * Hm + L₀) := by
  obtain ⟨C₁, hC₁, h₁⟩ := drift_local_gradient
  obtain ⟨C₂, hC₂, h₂⟩ := drift_local_gradient_trunc
  refine ⟨2 * C₁ + 2 * C₂, by positivity, ?_⟩
  intro s s₀ x r M M₁ Hm L₀ A z H z₀' hZ hA hr hs hs4 hAb hL₀ hz₀ z' hz'
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hZ.bdd s ⟨by linarith, le_rfl⟩ x
    ⟨by linarith, by linarith⟩)
  have hHm : 0 ≤ Hm := le_trans (abs_nonneg _) (hZ.Hbdd ((s + s₀) / 2) ⟨by linarith, by linarith⟩
    x ⟨by linarith, by linarith⟩)
  have hMr : 0 ≤ M / r := by positivity
  have hrH : 0 ≤ r * Hm := by positivity
  have hpt : ∀ t, s₀ ≤ t → t ≤ s → r / 2 * |A t * x| ≤ 1 / 40 ∧ (r / 2) ^ 2 * |A t| ≤ 1 / 40 := by
    intro t ht1 ht2
    obtain ⟨h1, h2⟩ := hAb t ⟨ht1, ht2⟩ x ⟨by linarith, by linarith⟩
    have k1 : 0 ≤ r * |A t * x| := by positivity
    have k2 : 0 ≤ r ^ 2 * |A t| := by positivity
    constructor <;> nlinarith
  have e1 : M / (r / 2) = 2 * (M / r) := by field_simp
  by_cases hcase : r ^ 2 / 8 ≤ s - s₀
  · -- the last `r²/8` time units: the interior estimate
    have hZ' : PaperCyl s x r (r ^ 2 / 8) M M₁ Hm A z H := hZ.mono hcase
    have hAb' : ∀ t ∈ Icc (s - (r / 2) ^ 2 / 2) s,
        r / 2 * |A t * x| ≤ 1 / 40 ∧ (r / 2) ^ 2 * |A t| ≤ 1 / 40 := fun t ht =>
      hpt t (by nlinarith [ht.1]) ht.2
    have hb := h₁ hZ'.toDriftCyl hA (by positivity) hAb' hz'
    rw [e1] at hb
    nlinarith
  · -- the truncated cylinder with `T' = 4(s - s₀)/r² ≤ 1/2`
    push Not at hcase
    have hT0 : 0 < 4 * (s - s₀) / r ^ 2 := by positivity
    have hT1 : 4 * (s - s₀) / r ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e2 : s - (r / 2) ^ 2 * (4 * (s - s₀) / r ^ 2) = s₀ := by field_simp; ring
    have hAb' : ∀ t ∈ Icc (s - (r / 2) ^ 2 * (4 * (s - s₀) / r ^ 2)) s,
        r / 2 * |A t * x| ≤ 1 / 40 ∧ (r / 2) ^ 2 * |A t| ≤ 1 / 40 := by
      intro t ht
      rw [e2] at ht
      exact hpt t ht.1 ht.2
    have hz₀' : ∀ y ∈ Ioo (x - 4 * (r / 2)) (x + 4 * (r / 2)),
        HasDerivAt (z (s - (r / 2) ^ 2 * (4 * (s - s₀) / r ^ 2))) (z₀' y) y ∧ |z₀' y| ≤ L₀ := by
      intro y hy
      rw [e2]
      exact hz₀ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := h₂ (hZ.toDriftCylT hr) hA (by positivity) hT0 hT1 hAb' hL₀ hz₀' hz'
    rw [e1] at hb
    nlinarith

/-- **Classical solutions of `U_t = dU_yy - (b₀(t) + b₁(t)y)U_y + F` on `[t₀, t₁] × [-2, 2]`**
(the unit coordinates of Lemma `hottempgradv5:localheat`). -/
structure UnitStrip (t₀ t₁ d M M₁ Fm : ℝ) (b₀ b₁ : ℝ → ℝ) (U F : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry U) (Icc t₀ t₁ ×ˢ Icc (-2) 2)
  bdd : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (-2 : ℝ) 2, |U t y| ≤ M
  space : ∀ t ∈ Ioo t₀ t₁, ContDiffOn ℝ 2 (U t) (Ioo (-2) 2)
  dx_cont : ContinuousOn (Function.uncurry (dSpace U)) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  dx_bdd : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Icc (-(7 / 4) : ℝ) (7 / 4), |dSpace U t y| ≤ M₁
  time : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2, HasDerivAt (fun t' => U t' y) (dTime U t y) t
  dt_cont : ContinuousOn (Function.uncurry (dTime U)) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  Fcont : ContinuousOn (Function.uncurry F) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  Fbdd : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2, |F t y| ≤ Fm
  pde : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2,
    dTime U t y = d * dSpace2 U t y - (b₀ t + b₁ t * y) * dSpace U t y + F t y

set_option maxHeartbeats 1600000 in
/-- **The rescaling to the strip of `drift_strip_gradient`**: on the last `T'` time units,
`V(τ, η) = U(t₁ - T' + τ, η/2)` solves `V_τ = 4dV_ηη - (2b₀ + b₁η)V_η + F` on `[0, T'] × (-4, 4)`. -/
lemma UnitStrip.toDriftStrip {t₀ t₁ d M M₁ Fm T' : ℝ} {b₀ b₁ : ℝ → ℝ} {U F : ℝ → ℝ → ℝ}
    (hU : UnitStrip t₀ t₁ d M M₁ Fm b₀ b₁ U F) (hT' : 0 < T') (hT't : T' ≤ t₁ - t₀) :
    DriftStrip T' (4 * d) M (M₁ / 2) Fm (fun τ => 2 * b₀ (t₁ - T' + τ))
      (fun τ => b₁ (t₁ - T' + τ)) (fun τ η => U (t₁ - T' + τ) (η / 2))
      (fun τ η => F (t₁ - T' + τ) (η / 2)) := by
  set t₂ := t₁ - T' with ht₂
  have htime : ∀ τ ∈ Icc (0 : ℝ) T', t₂ + τ ∈ Icc t₀ t₁ := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have htime' : ∀ τ ∈ Ioo (0 : ℝ) T', t₂ + τ ∈ Ioo t₀ t₁ := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hspace : ∀ η ∈ Icc (-4 : ℝ) 4, η / 2 ∈ Icc (-2 : ℝ) 2 := fun η hη =>
    ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hspace' : ∀ η ∈ Ioo (-4 : ℝ) 4, η / 2 ∈ Ioo (-2 : ℝ) 2 := fun η hη =>
    ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hspace72 : ∀ η ∈ Icc (-(7 / 2) : ℝ) (7 / 2), η / 2 ∈ Icc (-(7 / 4) : ℝ) (7 / 4) :=
    fun η hη => ⟨by linarith [hη.1], by linarith [hη.2]⟩
  set V : ℝ → ℝ → ℝ := fun τ η => U (t₂ + τ) (η / 2) with hV
  set L : ℝ × ℝ → ℝ × ℝ := fun p => (t₂ + p.1, p.2 / 2) with hL
  have hLc : Continuous L := (continuous_const.add continuous_fst).prodMk
    (continuous_snd.div_const 2)
  have hhalf : ∀ η : ℝ, HasDerivAt (fun η : ℝ => η / 2) (1 / 2) η := fun η => by
    simpa using (hasDerivAt_id η).div_const 2
  have hspl : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (V τ) (dSpace U (t₂ + τ) (η / 2) * (1 / 2)) η := by
    intro τ hτ η hη
    have h1 : HasDerivAt (U (t₂ + τ)) (dSpace U (t₂ + τ) (η / 2)) (η / 2) :=
      (((hU.space _ (htime' τ hτ)).contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    exact h1.comp η (hhalf η)
  have hspl2 : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun e => dSpace U (t₂ + τ) (e / 2) * (1 / 2))
        (dSpace2 U (t₂ + τ) (η / 2) * (1 / 2) * (1 / 2)) η := by
    intro τ hτ η hη
    have h0 : ContDiffOn ℝ 1 (deriv (U (t₂ + τ))) (Ioo (-2) 2) :=
      (hU.space _ (htime' τ hτ)).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have h1 : HasDerivAt (fun y => dSpace U (t₂ + τ) y) (dSpace2 U (t₂ + τ) (η / 2)) (η / 2) :=
      ((h0.contDiffAt (isOpen_Ioo.mem_nhds (hspace' η hη))).differentiableAt
        (by norm_num)).hasDerivAt
    exact (h1.comp η (hhalf η)).mul_const (1 / 2)
  have hdSV : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace V τ η = dSpace U (t₂ + τ) (η / 2) * (1 / 2) := fun τ hτ η hη =>
    (hspl τ hτ η hη).deriv
  have hdS2V : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dSpace2 V τ η = dSpace2 U (t₂ + τ) (η / 2) * (1 / 2) * (1 / 2) := by
    intro τ hτ η hη
    have hev : deriv (V τ) =ᶠ[𝓝 η] fun e => dSpace U (t₂ + τ) (e / 2) * (1 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with e he
      exact (hspl τ hτ e he).deriv
    show deriv (deriv (V τ)) η = _
    rw [hev.deriv_eq, (hspl2 τ hτ η hη).deriv]
  have htd : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (fun τ' => V τ' η) (dTime U (t₂ + τ) (η / 2)) τ := by
    intro τ hτ η hη
    have h1 := hU.time _ (htime' τ hτ) _ (hspace' η hη)
    have h2 : HasDerivAt (fun τ => t₂ + τ) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add t₂
    have h3 : HasDerivAt (fun τ' => U (t₂ + τ') (η / 2)) (dTime U (t₂ + τ) (η / 2) * 1) τ :=
      h1.comp τ h2
    rw [mul_one] at h3
    exact h3
  have hdTV : ∀ τ ∈ Ioo (0 : ℝ) T', ∀ η ∈ Ioo (-4 : ℝ) 4,
      dTime V τ η = dTime U (t₂ + τ) (η / 2) := fun τ hτ η hη => (htd τ hτ η hη).deriv
  have hmaps1 : MapsTo L (Icc 0 T' ×ˢ Icc (-4) 4) (Icc t₀ t₁ ×ˢ Icc (-2) 2) := fun p hp =>
    ⟨htime p.1 hp.1, hspace p.2 hp.2⟩
  have hmaps2 : MapsTo L (Ioo 0 T' ×ˢ Ioo (-4) 4) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2) := fun p hp =>
    ⟨htime' p.1 hp.1, hspace' p.2 hp.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hU.cont.comp hLc.continuousOn hmaps1
  · intro τ hτ η hη; exact hU.bdd _ (htime τ hτ) _ (hspace η hη)
  · intro τ hτ
    have hmaps : MapsTo (fun η : ℝ => η / 2) (Ioo (-4) 4) (Ioo (-2) 2) := fun η hη => hspace' η hη
    exact (hU.space _ (htime' τ hτ)).comp (contDiff_id.div_const 2).contDiffOn hmaps
  · have hc : ContinuousOn (fun p : ℝ × ℝ => dSpace U (t₂ + p.1) (p.2 / 2) * (1 / 2))
        (Ioo 0 T' ×ˢ Ioo (-4) 4) :=
      (hU.dx_cont.comp hLc.continuousOn hmaps2).mul continuousOn_const
    exact hc.congr fun p hp => hdSV p.1 hp.1 p.2 hp.2
  · intro τ hτ η hη
    have hη4 : η ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    rw [hdSV τ hτ η hη4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := hU.dx_bdd _ (htime' τ hτ) _ (hspace72 η hη)
    linarith
  · intro τ hτ η hη
    rw [hdTV τ hτ η hη]; exact htd τ hτ η hη
  · have hc : ContinuousOn (fun p : ℝ × ℝ => dTime U (t₂ + p.1) (p.2 / 2))
        (Ioo 0 T' ×ˢ Ioo (-4) 4) := hU.dt_cont.comp hLc.continuousOn hmaps2
    exact hc.congr fun p hp => hdTV p.1 hp.1 p.2 hp.2
  · exact hU.Fcont.comp hLc.continuousOn hmaps2
  · intro τ hτ η hη
    exact hU.Fbdd _ (htime' τ hτ) _ (hspace' η hη)
  · intro τ hτ η hη
    rw [hdTV τ hτ η hη, hdS2V τ hτ η hη, hdSV τ hτ η hη,
      hU.pde _ (htime' τ hτ) _ (hspace' η hη)]
    ring


set_option maxHeartbeats 4000000 in
/-- **Lemma `hottempgradv5:localheat`, the unit coordinates, as stated**: for every fixed compact
range `d ∈ [d₁, d₂] ⊂ (0, ∞)` there is `C` such that every classical solution of
`U_t = dU_yy - (b₀(t) + b₁(t)y)U_y + F` on `[t₀, t₁] × [-2, 2]` with `|b₀| + |b₁| ≤ c_*`
(`c_* = 1/80`), `0 < T = t₁ - t₀ ≤ 1`, `|U| ≤ M`, `|F| ≤ F_m` satisfies
`|U_y(t₁, 0)| ≤ C(M + F_m)` when `T = 1`, and `|U_y(t₁, 0)| ≤ C(M + F_m + L₀)` whenever the initial
section has `|U_y(t₀, ·)| ≤ L₀` on `(-2, 2)` (the term `1_{T<1}sup|U_y(t₀, ·)|`). -/
theorem localheat_unit {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ d M M₁ Fm : ℝ} {b₀ b₁ : ℝ → ℝ} {U F : ℝ → ℝ → ℝ},
      UnitStrip t₀ t₁ d M M₁ Fm b₀ b₁ U F → Continuous b₀ → Continuous b₁ →
      d ∈ Icc d₁ d₂ → (∀ t ∈ Icc t₀ t₁, |b₀ t| + |b₁ t| ≤ 1 / 80) →
      0 < t₁ - t₀ → t₁ - t₀ ≤ 1 → ∀ {U' : ℝ}, HasDerivAt (U t₁) U' 0 →
        (t₁ - t₀ = 1 → |U'| ≤ C * (M + Fm)) ∧
        (∀ {L₀ : ℝ} {U₀' : ℝ → ℝ}, 0 ≤ L₀ →
          (∀ y ∈ Ioo (-2 : ℝ) 2, HasDerivAt (U t₀) (U₀' y) y ∧ |U₀' y| ≤ L₀) →
          |U'| ≤ C * (M + Fm + L₀)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hI⟩ := drift_strip_gradient_I
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  set τ₀ := min 1 (1 / (8 * d₂)) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min one_pos (by positivity)
  set θ₀ := 2 * d₁ * τ₀ with hθ₀
  have hθ₀0 : 0 < θ₀ := by positivity
  set C := 2 * (1 / √(π * θ₀) + 1 / d₁ + 2 * C₂ + 8001 * C₁ + 1) with hC
  have hsq0 : 0 < √(π * θ₀) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, by positivity, ?_⟩
  intro t₀ t₁ d M M₁ Fm b₀ b₁ U F hU hb₀ hb₁ hd hbb hT hT1 U' hU'
  have hd0 : 0 < d := lt_of_lt_of_le hd₁ hd.1
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hU.bdd t₁ ⟨by linarith, le_rfl⟩ 0
    ⟨by norm_num, by norm_num⟩)
  have hFm : 0 ≤ Fm := le_trans (abs_nonneg _) (hU.Fbdd ((t₀ + t₁) / 2)
    ⟨by linarith, by linarith⟩ 0 ⟨by norm_num, by norm_num⟩)
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  -- the common bound on `[t₁ - T', t₁]`
  have key : ∀ T' : ℝ, 0 < T' → T' ≤ t₁ - t₀ → T' ≤ 1 / (8 * d₂) →
      ∃ Θ : ℝ, 2 * d * T' ≤ Θ ∧ Θ ≤ 1 ∧ ∀ I₀ : ℝ,
        (I₀ = M * (1 / √(π * Θ)) ∨ ∃ (L₀ : ℝ) (U₀' : ℝ → ℝ), 0 ≤ L₀ ∧
          (∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (fun η => U (t₁ - T' + 0) (η / 2)) (U₀' x) x ∧
            |U₀' x| ≤ L₀) ∧ I₀ = 40 / 39 * L₀ + C₁ * M) →
        |U'| ≤ 2 * (I₀ + Fm / d₁ + 2 * C₂ * M + 8000 * C₁ * M) := by
    intro T' hT'0 hT't hT'd
    have hDS := hU.toDriftStrip hT'0 hT't
    have hbc : ∀ τ ∈ Icc 0 T', |(fun τ => 2 * b₀ (t₁ - T' + τ)) τ| ≤ 1 / 40 ∧
        |(fun τ => b₁ (t₁ - T' + τ)) τ| ≤ 1 / 40 := by
      intro τ hτ
      have h := hbb (t₁ - T' + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h0 := abs_nonneg (b₀ (t₁ - T' + τ))
      have h1 := abs_nonneg (b₁ (t₁ - T' + τ))
      simp only [abs_mul, abs_two]
      constructor <;> linarith
    have hc0 : Continuous fun τ => 2 * b₀ (t₁ - T' + τ) :=
      continuous_const.mul (hb₀.comp (continuous_const.add continuous_id))
    have hc1 : Continuous fun τ => b₁ (t₁ - T' + τ) :=
      hb₁.comp (continuous_const.add continuous_id)
    have hdT : 4 * d * T' ≤ 1 / 2 := by
      have h1 : 4 * d * T' ≤ 4 * d₂ * (1 / (8 * d₂)) :=
        mul_le_mul (by linarith [hd.2]) hT'd hT'0.le (by positivity)
      have h2 : 4 * d₂ * (1 / (8 * d₂)) = 1 / 2 := by field_simp; ring
      linarith
    have hV' : HasDerivAt (fun η => U (t₁ - T' + T') (η / 2)) (U' * (1 / 2)) 0 := by
      have e : (fun η : ℝ => U (t₁ - T' + T') (η / 2)) = fun η => U t₁ (η / 2) := by
        funext η; congr 1; ring
      rw [e]
      have h2 : HasDerivAt (fun η : ℝ => η / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
      have h1 : HasDerivAt (U t₁) U' (0 / 2) := by simpa using hU'
      exact h1.comp 0 h2
    obtain ⟨Θ, hΘ1, hΘ2, hb⟩ := hI hDS hc0 hc1 hbc le_rfl hT'0 (by linarith) (by positivity) hdT
      hV'
    refine ⟨Θ, by linarith, hΘ2, fun I₀ hI₀ => ?_⟩
    have h := hb I₀ hI₀
    have hΘ0 : 0 < Θ := by nlinarith
    have k1 : 2 * Fm / (4 * d) ≤ Fm / (2 * d₁) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hd.1]
    have k2 : 2 * √Θ / √π ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : √Θ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hΘ2
      nlinarith
    have k3 : (2 * Fm / (4 * d) + C₂ * M) * (2 * √Θ / √π) ≤ (Fm / (2 * d₁) + C₂ * M) * 2 := by
      have h0 : 0 ≤ 2 * √Θ / √π := by positivity
      have h0' : 0 ≤ Fm / (2 * d₁) + C₂ * M := by positivity
      calc (2 * Fm / (4 * d) + C₂ * M) * (2 * √Θ / √π) ≤ (Fm / (2 * d₁) + C₂ * M) * (2 * √Θ / √π) :=
            mul_le_mul_of_nonneg_right (by linarith) h0
        _ ≤ (Fm / (2 * d₁) + C₂ * M) * 2 := mul_le_mul_of_nonneg_left k2 h0'
    have k4 : 8000 * (C₁ * M) * Θ ≤ 8000 * C₁ * M := by
      have : 0 ≤ 8000 * (C₁ * M) := by positivity
      nlinarith
    have k5 : (Fm / (2 * d₁) + C₂ * M) * 2 = Fm / d₁ + 2 * C₂ * M := by field_simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    linarith
  -- the interior bound
  have hint : ∀ T' : ℝ, 0 < T' → T' ≤ t₁ - t₀ → T' ≤ 1 / (8 * d₂) → τ₀ ≤ T' →
      |U'| ≤ C * (M + Fm) := by
    intro T' hT'0 hT't hT'd hτ
    obtain ⟨Θ, hΘ1, hΘ2, hb⟩ := key T' hT'0 hT't hT'd
    have h := hb _ (Or.inl rfl)
    have hΘθ : θ₀ ≤ Θ := by
      have : 2 * d₁ * τ₀ ≤ 2 * d * T' := by
        have := hd.1
        have : 0 ≤ τ₀ := hτ₀0.le
        nlinarith
      linarith
    have k1 : M * (1 / √(π * Θ)) ≤ M * (1 / √(π * θ₀)) := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply one_div_le_one_div_of_le hsq0
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hC' : C * (M + Fm) = 2 * ((1 / √(π * θ₀) + 1 / d₁ + 2 * C₂ + 8001 * C₁ + 1) * (M + Fm)) := by
      rw [hC]; ring
    rw [hC']
    have e1 : 0 ≤ 1 / √(π * θ₀) * Fm := by positivity
    have e2 : Fm / d₁ ≤ 1 / d₁ * (M + Fm) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : 0 ≤ 1 / d₁ * M := by positivity
    have e4 : 0 ≤ C₂ * Fm := by positivity
    have e5 : 0 ≤ C₁ * Fm := by positivity
    have e6 : 0 ≤ C₁ * M := by positivity
    nlinarith
  refine ⟨fun hT1' => ?_, fun {L₀} {U₀'} hL₀ hU₀ => ?_⟩
  · -- `T = 1`: the last `τ₀` time units
    exact hint τ₀ hτ₀0 (by rw [hT1']; exact min_le_left _ _) (min_le_right _ _) le_rfl
  · by_cases hcase : t₁ - t₀ ≤ 1 / (8 * d₂)
    · -- the whole strip, with the initial term
      obtain ⟨Θ, hΘ1, hΘ2, hb⟩ := key (t₁ - t₀) hT le_rfl hcase
      have hinit : ∀ x ∈ Ioo (-4 : ℝ) 4,
          HasDerivAt (fun η => U (t₁ - (t₁ - t₀) + 0) (η / 2)) (U₀' (x / 2) * (1 / 2)) x ∧
            |U₀' (x / 2) * (1 / 2)| ≤ L₀ / 2 := by
        intro x hx
        have e : (fun η : ℝ => U (t₁ - (t₁ - t₀) + 0) (η / 2)) = fun η => U t₀ (η / 2) := by
          funext η; congr 1; ring
        rw [e]
        obtain ⟨h1, h2⟩ := hU₀ (x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨h1.comp x (by simpa using (hasDerivAt_id x).div_const 2), ?_⟩
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have h := hb (40 / 39 * (L₀ / 2) + C₁ * M)
        (Or.inr ⟨L₀ / 2, fun x => U₀' (x / 2) * (1 / 2), by positivity, hinit, rfl⟩)
      have hC' : C * (M + Fm + L₀) =
          2 * ((1 / √(π * θ₀) + 1 / d₁ + 2 * C₂ + 8001 * C₁ + 1) * (M + Fm + L₀)) := by
        rw [hC]; ring
      rw [hC']
      have e1 : 0 ≤ 1 / √(π * θ₀) * (M + Fm + L₀) := by positivity
      have e2 : Fm / d₁ ≤ 1 / d₁ * (M + Fm + L₀) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e4 : 0 ≤ C₂ * (Fm + L₀) := by positivity
      have e5 : 0 ≤ C₁ * (Fm + L₀) := by positivity
      have e6 : 0 ≤ C₁ * M := by positivity
      nlinarith
    · -- the last `1/(8d₂)` time units
      push Not at hcase
      have hτ : τ₀ ≤ 1 / (8 * d₂) := min_le_right _ _
      have hb := hint (1 / (8 * d₂)) (by positivity) hcase.le le_rfl hτ
      have : 0 ≤ C * L₀ := by positivity
      nlinarith


/-- **Classical solutions of `U_t = νU_yy - (b₀(t) + b₁(t)y)U_y + c(t, y)U` on `[t₀, t₁] × [-2, 2]`**
(Lemma `hotfuelgradv5:local`; the potential `c` is continuous, with no derivative assumed). -/
structure UnitStripPot (t₀ t₁ ν M M₁ : ℝ) (b₀ b₁ : ℝ → ℝ) (c U : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry U) (Icc t₀ t₁ ×ˢ Icc (-2) 2)
  bdd : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (-2 : ℝ) 2, |U t y| ≤ M
  space : ∀ t ∈ Ioo t₀ t₁, ContDiffOn ℝ 2 (U t) (Ioo (-2) 2)
  dx_cont : ContinuousOn (Function.uncurry (dSpace U)) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  dx_bdd : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Icc (-(7 / 4) : ℝ) (7 / 4), |dSpace U t y| ≤ M₁
  time : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2, HasDerivAt (fun t' => U t' y) (dTime U t y) t
  dt_cont : ContinuousOn (Function.uncurry (dTime U)) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  ccont : ContinuousOn (Function.uncurry c) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2)
  pde : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2,
    dTime U t y = ν * dSpace2 U t y - (b₀ t + b₁ t * y) * dSpace U t y + c t y * U t y

/-- **Lemma `hotfuelgradv5:local`, as stated**: for `ν` in a fixed compact `[ν₁, ν₂] ⊂ (0, ∞)` and
`|c| ≤ C₀` there is `C` such that every classical solution of
`U_t = νU_yy - [b₀(t) + b₁(t)y]U_y + c(t, y)U` on `[t₀, t₁] × [-2, 2]` with `|b₀| + |b₁| ≤ c_*`
(`c_* = 1/80`) and `|U| ≤ M` satisfies `|U_y(t₁, 0)| ≤ CM` if `t₁ - t₀ = 1`, and
`|U_y(t₁, 0)| ≤ C(M + L₀)` if `0 < t₁ - t₀ ≤ 1` and `|U_y(t₀, ·)| ≤ L₀` on `(-2, 2)`. No derivative
of `c` is used. -/
theorem hotfuelgradv5_local_stated {ν₁ ν₂ C₀ : ℝ} (hν₁ : 0 < ν₁) (hν₁₂ : ν₁ ≤ ν₂)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ ν M M₁ : ℝ} {b₀ b₁ : ℝ → ℝ} {c U : ℝ → ℝ → ℝ},
      UnitStripPot t₀ t₁ ν M M₁ b₀ b₁ c U → Continuous b₀ → Continuous b₁ →
      ν ∈ Icc ν₁ ν₂ → (∀ t ∈ Icc t₀ t₁, |b₀ t| + |b₁ t| ≤ 1 / 80) →
      (∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo (-2 : ℝ) 2, |c t y| ≤ C₀) →
      0 < t₁ - t₀ → t₁ - t₀ ≤ 1 → ∀ {U' : ℝ}, HasDerivAt (U t₁) U' 0 →
        (t₁ - t₀ = 1 → |U'| ≤ C * M) ∧
        (∀ {L₀ : ℝ} {U₀' : ℝ → ℝ}, 0 ≤ L₀ →
          (∀ y ∈ Ioo (-2 : ℝ) 2, HasDerivAt (U t₀) (U₀' y) y ∧ |U₀' y| ≤ L₀) →
          |U'| ≤ C * (M + L₀)) := by
  obtain ⟨C', hC', h⟩ := localheat_unit hν₁ hν₁₂
  refine ⟨C' * (1 + C₀) + C', by positivity, ?_⟩
  intro t₀ t₁ ν M M₁ b₀ b₁ c U hU hb₀ hb₁ hν hbb hc hT hT1 U' hU'
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hU.bdd t₁ ⟨by linarith, le_rfl⟩ 0
    ⟨by norm_num, by norm_num⟩)
  have hUS : UnitStrip t₀ t₁ ν M M₁ (C₀ * M) b₀ b₁ U (fun t y => c t y * U t y) := by
    refine ⟨hU.cont, hU.bdd, hU.space, hU.dx_cont, hU.dx_bdd, hU.time, hU.dt_cont, ?_, ?_, hU.pde⟩
    · have hUo : ContinuousOn (Function.uncurry U) (Ioo t₀ t₁ ×ˢ Ioo (-2) 2) :=
        hU.cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact hU.ccont.mul hUo
    · intro t ht y hy
      rw [abs_mul]
      exact mul_le_mul (hc t ht y hy) (hU.bdd t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy))
        (abs_nonneg _) hC₀
  obtain ⟨h1, h2⟩ := h hUS hb₀ hb₁ hν hbb hT hT1 hU'
  have e : C' * (M + C₀ * M) ≤ (C' * (1 + C₀) + C') * M := by
    have : 0 ≤ C' * M := by positivity
    nlinarith
  refine ⟨fun hT' => (h1 hT').trans e, fun {L₀} {U₀'} hL₀ hU₀ => ?_⟩
  have h3 := h2 hL₀ hU₀
  have : 0 ≤ C' * (1 + C₀) * L₀ := by positivity
  have : 0 ≤ C₀ * M := by positivity
  nlinarith

end ThermoBlowup
