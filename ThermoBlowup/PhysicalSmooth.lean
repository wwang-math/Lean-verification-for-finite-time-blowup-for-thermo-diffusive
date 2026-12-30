/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The physical flow is smooth up to the initial time (Lemma `rc9:physical`)

For a smooth rate and smooth data that are bounded with all their derivatives, a bounded classical
solution `(F, T)` of the thermo-diffusive system on `[0, τ_max)` is `C^∞` on `[0, τ_max) × ℝ`
(including the initial time), and all its derivatives are bounded on `[0, t₁] × ℝ` for
`t₁ < τ_max` (`smooth_solution`).

The proof has three steps.

* **Space.** `XReg t₁ n u` says that `u` has `n` space derivatives that are jointly continuous
  and bounded on `[0, t₁] × ℝ`. The class is closed under sums, products and composition with
  smooth functions, and the Duhamel formula gains one derivative (`XReg.duhamel_gain`:
  `∂ₓ∫₀ᵗS(d(t − s))h(s)ds = ∫₀ᵗ∂ₓS(d(t − s))h(s)ds`, and `∂ₓS = S∂ₓ` on differentiable sources).
  Induction on `n` gives all space derivatives of the solution (`xreg_solution`).
* **Time.** The time derivative is `∂_τF = ν∂ₓ²F − F g(T)`, also at `τ = 0` from the right
  (`fuel_time_deriv`, by the integral form of the equation); space and time derivatives commute
  (`time_deriv_dx`, differentiation under the integral); `TReg τ₁ m u` records `m` time
  derivatives, each smooth in space, and the solution has it for every `m` (`treg_solution`).
* **Joint smoothness.** A class of functions on a strip that is closed under both partial
  derivatives and consists of continuous functions consists of jointly `C^∞` functions
  (`contDiffOn_infty_of_partials`, through `hasFDerivWithinAt_of_partials`), with bounds for all
  iterated derivatives where the members are bounded
  (`iteratedFDerivWithin_bound_of_partials`).
-/
import ThermoBlowup.StabilityDeriv

open Real Set MeasureTheory Filter Topology
open scoped ContDiff Interval

namespace ThermoBlowup

namespace Smooth

/-! ### Space regularity classes -/

/-- `XReg t₁ n u`: on `[0, t₁] × ℝ`, the function `u` and its first `n` space derivatives exist,
are jointly continuous and are bounded. -/
def XReg (t₁ : ℝ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, u => ∃ M, SourceHyp t₁ M u
  | n + 1, u => (∃ M, SourceHyp t₁ M u) ∧ ∃ u' : ℝ → ℝ → ℝ, SourceC1 t₁ u u' ∧ XReg t₁ n u'

variable {t₁ : ℝ}

lemma XReg.base : ∀ {n : ℕ} {u : ℝ → ℝ → ℝ}, XReg t₁ n u → ∃ M, SourceHyp t₁ M u
  | 0, _, h => h
  | _ + 1, _, h => h.1

lemma XReg.mono : ∀ {n : ℕ} {u : ℝ → ℝ → ℝ}, XReg t₁ (n + 1) u → XReg t₁ n u
  | 0, _, h => h.1
  | n + 1, _, h => ⟨h.1, by
      obtain ⟨u', h1, h2⟩ := h.2
      exact ⟨u', h1, XReg.mono h2⟩⟩

lemma XReg.of_le {m n : ℕ} {u : ℝ → ℝ → ℝ} (hmn : m ≤ n) (h : XReg t₁ n u) : XReg t₁ m u := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.mono

lemma _root_.ThermoBlowup.SourceHyp.congr' {M : ℝ} {u v : ℝ → ℝ → ℝ} (h : SourceHyp t₁ M u)
    (e : ∀ s ∈ Icc 0 t₁, ∀ y, v s y = u s y) : SourceHyp t₁ M v :=
  ⟨h.cont.congr fun p hp => e p.1 hp.1 p.2, fun s hs y => by rw [e s hs y]; exact h.bdd s hs y⟩

lemma XReg.congr : ∀ {n : ℕ} {u v : ℝ → ℝ → ℝ}, XReg t₁ n u →
    (∀ s ∈ Icc 0 t₁, ∀ y, v s y = u s y) → XReg t₁ n v
  | 0, _, _, ⟨M, h⟩, e => ⟨M, h.congr' e⟩
  | _ + 1, u, v, ⟨⟨M, h⟩, u', h1, h2⟩, e => ⟨⟨M, h.congr' e⟩, u', ⟨fun s hs y => by
      have : v s = u s := funext fun y => e s hs y
      rw [this]; exact h1.deriv s hs y⟩, h2⟩

lemma XReg.const (c : ℝ) : ∀ n : ℕ, XReg t₁ n (fun _ _ => c)
  | 0 => ⟨|c|, ⟨continuousOn_const, fun _ _ _ => le_rfl⟩⟩
  | n + 1 => ⟨⟨|c|, ⟨continuousOn_const, fun _ _ _ => le_rfl⟩⟩, fun _ _ => 0,
      ⟨fun _ _ y => hasDerivAt_const y c⟩, XReg.const 0 n⟩

lemma XReg.add : ∀ {n : ℕ} {u v : ℝ → ℝ → ℝ}, XReg t₁ n u → XReg t₁ n v →
    XReg t₁ n (fun s y => u s y + v s y)
  | 0, _, _, ⟨M, h⟩, ⟨M', h'⟩ => ⟨M + M', ⟨h.cont.add h'.cont, fun s hs y =>
      (abs_add_le _ _).trans (add_le_add (h.bdd s hs y) (h'.bdd s hs y))⟩⟩
  | _ + 1, _, _, ⟨⟨M, h⟩, u', h1, h2⟩, ⟨⟨M', h'⟩, v', h1', h2'⟩ =>
    ⟨⟨M + M', ⟨h.cont.add h'.cont, fun s hs y =>
      (abs_add_le _ _).trans (add_le_add (h.bdd s hs y) (h'.bdd s hs y))⟩⟩,
     fun s y => u' s y + v' s y, ⟨fun s hs y => (h1.deriv s hs y).add (h1'.deriv s hs y)⟩,
     XReg.add h2 h2'⟩

lemma XReg.neg : ∀ {n : ℕ} {u : ℝ → ℝ → ℝ}, XReg t₁ n u → XReg t₁ n (fun s y => -u s y)
  | 0, _, ⟨M, h⟩ => ⟨M, ⟨h.cont.neg, fun s hs y => by rw [abs_neg]; exact h.bdd s hs y⟩⟩
  | _ + 1, _, ⟨⟨M, h⟩, u', h1, h2⟩ =>
    ⟨⟨M, ⟨h.cont.neg, fun s hs y => by rw [abs_neg]; exact h.bdd s hs y⟩⟩,
     fun s y => -u' s y, ⟨fun s hs y => (h1.deriv s hs y).neg⟩, XReg.neg h2⟩

lemma XReg.mul : ∀ {n : ℕ} {u v : ℝ → ℝ → ℝ}, XReg t₁ n u → XReg t₁ n v →
    XReg t₁ n (fun s y => u s y * v s y)
  | 0, _, _, ⟨M, h⟩, ⟨M', h'⟩ => ⟨|M| * |M'|, ⟨h.cont.mul h'.cont, fun s hs y => by
      rw [abs_mul]
      exact mul_le_mul ((h.bdd s hs y).trans (le_abs_self M))
        ((h'.bdd s hs y).trans (le_abs_self M')) (abs_nonneg _) (abs_nonneg _)⟩⟩
  | n + 1, u, v, hu, hv => by
    have hu0 : XReg t₁ n u := XReg.mono hu
    have hv0 : XReg t₁ n v := XReg.mono hv
    obtain ⟨⟨M, h⟩, u', h1, h2⟩ := hu
    obtain ⟨⟨M', h'⟩, v', h1', h2'⟩ := hv
    refine ⟨⟨|M| * |M'|, ⟨h.cont.mul h'.cont, fun s hs y => ?_⟩⟩,
      fun s y => u' s y * v s y + u s y * v' s y,
      ⟨fun s hs y => (h1.deriv s hs y).mul (h1'.deriv s hs y)⟩,
      XReg.add (XReg.mul h2 hv0) (XReg.mul hu0 h2')⟩
    rw [abs_mul]
    exact mul_le_mul ((h.bdd s hs y).trans (le_abs_self M))
      ((h'.bdd s hs y).trans (le_abs_self M')) (abs_nonneg _) (abs_nonneg _)

lemma XReg.const_mul (c : ℝ) {n : ℕ} {u : ℝ → ℝ → ℝ} (h : XReg t₁ n u) :
    XReg t₁ n (fun s y => c * u s y) := XReg.mul (XReg.const c n) h

lemma XReg.sub {n : ℕ} {u v : ℝ → ℝ → ℝ} (hu : XReg t₁ n u) (hv : XReg t₁ n v) :
    XReg t₁ n (fun s y => u s y - v s y) :=
  (XReg.add hu (XReg.neg hv)).congr fun _ _ _ => sub_eq_add_neg _ _

lemma XReg.comp : ∀ {n : ℕ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ g → XReg t₁ n u →
    XReg t₁ n (fun s y => g (u s y))
  | 0, g, u, hg, ⟨M, h⟩ => by
    obtain ⟨G, _, hG⟩ := exists_bound_on_Icc hg.continuous M
    exact ⟨G, ⟨hg.continuous.comp_continuousOn h.cont, fun s hs y => hG _ (h.bdd s hs y)⟩⟩
  | n + 1, g, u, hg, hu => by
    have hu0 : XReg t₁ n u := XReg.mono hu
    obtain ⟨⟨M, h⟩, u', h1, h2⟩ := hu
    obtain ⟨G, _, hG⟩ := exists_bound_on_Icc hg.continuous M
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    refine ⟨⟨G, ⟨hg.continuous.comp_continuousOn h.cont, fun s hs y => hG _ (h.bdd s hs y)⟩⟩,
      fun s y => deriv g (u s y) * u' s y, ⟨fun s hs y => ?_⟩,
      XReg.mul (XReg.comp hg' hu0) h2⟩
    have hgd : HasDerivAt g (deriv g (u s y)) (u s y) :=
      ((contDiff_infty_iff_deriv.mp hg).1 (u s y)).hasDerivAt
    exact hgd.comp y (h1.deriv s hs y)

/-! ### Smooth bounded data -/

/-- Smooth data, bounded with all derivatives. -/
structure CbSmooth (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  bdd : ∀ k : ℕ, ∃ C, ∀ x, |iteratedDeriv k φ x| ≤ C

lemma CbSmooth.derivative {φ : ℝ → ℝ} (h : CbSmooth φ) : CbSmooth (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, fun k => by
    obtain ⟨C, hC⟩ := h.bdd (k + 1)
    exact ⟨C, fun x => by rw [← iteratedDeriv_succ']; exact hC x⟩⟩

lemma CbSmooth.c1data {φ : ℝ → ℝ} (h : CbSmooth φ) :
    ∃ M₀ M₁, C1Data M₀ M₁ φ (_root_.deriv φ) := by
  obtain ⟨M₀, h0⟩ := h.bdd 0
  obtain ⟨M₁, h1⟩ := h.bdd 1
  refine ⟨M₀, M₁, ⟨h.smooth.continuous, fun y => ?_, ?_, fun y => ?_, fun y => ?_⟩⟩
  · exact ((contDiff_infty_iff_deriv.mp h.smooth).1 y).hasDerivAt
  · exact (contDiff_infty_iff_deriv.mp h.smooth).2.continuous
  · simpa using h0 y
  · simpa [iteratedDeriv_one] using h1 y

/-! ### Clamped sources -/

lemma _root_.ThermoBlowup.SourceHyp.clamp {M : ℝ} {h : ℝ → ℝ → ℝ} (H : SourceHyp t₁ M h) (ht₁ : 0 ≤ t₁) :
    GSource M (fun s y => h (clampT t₁ s) y) :=
  ⟨H.cont.comp_continuous (clampMap_continuous t₁) fun p => ⟨clampT_mem ht₁ p.1, mem_univ _⟩,
   fun s y => H.bdd _ (clampT_mem ht₁ s) y⟩

lemma duhOp_clamp {d : ℝ} (h : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) :
    duhOp d (fun s y => h (clampT t₁ s) y) t x = duhOp d h t x := by
  unfold duhOp
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have e : clampT t₁ s = s := clampT_of_mem ⟨hs.1, hs.2.trans ht.2⟩
  simp only [e]

lemma duhOpX_clamp {d : ℝ} (h : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) :
    duhOpX d (fun s y => h (clampT t₁ s) y) t x = duhOpX d h t x := by
  unfold duhOpX
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have e : clampT t₁ s = s := clampT_of_mem ⟨hs.1, hs.2.trans ht.2⟩
  simp only [e]

/-! ### The Duhamel formula gains one derivative -/

section Gain

variable {d : ℝ} {φ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {M : ℝ}

lemma duh_base (hd : 0 < d) (ht₁ : 0 ≤ t₁) (hφ : CbSmooth φ) (H : SourceHyp t₁ M h) :
    ∃ M', SourceHyp t₁ M' (fun s y => freeEvol d φ s y + duhOp d h s y) := by
  obtain ⟨M₀, M₁, hD⟩ := hφ.c1data
  have hc1 : Continuous (fun p : ℝ × ℝ => freeEvol d φ p.1 p.2) :=
    freeEvol_continuous hd hD.toCB
  have hc2 : Continuous (fun p : ℝ × ℝ => duhOp d (fun s y => h (clampT t₁ s) y) p.1 p.2) :=
    duhOp_continuous hd (H.clamp ht₁)
  refine ⟨M₀ + |M| * t₁, ⟨(hc1.add hc2).continuousOn.congr fun p hp => ?_, fun s hs y => ?_⟩⟩
  · show freeEvol d φ p.1 p.2 + duhOp d h p.1 p.2 = _
    simp only [Pi.add_apply]
    rw [duhOp_clamp h hp.1 p.2]
  · have h1 := abs_freeEvol_le hd.le hD s y
    have h2 := abs_duhOp_le H hd.le hs.1 hs.2 y
    have h3 : M * s ≤ |M| * t₁ :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) hs.1).trans
        (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg M))
    calc |freeEvol d φ s y + duhOp d h s y| ≤ |freeEvol d φ s y| + |duhOp d h s y| :=
          abs_add_le _ _
      _ ≤ M₀ + |M| * t₁ := by linarith

lemma duh_deriv (hd : 0 < d) (hφ : CbSmooth φ) (H : SourceHyp t₁ M h) :
    SourceC1 t₁ (fun s y => freeEvol d φ s y + duhOp d h s y)
      (fun s y => freeEvol d (deriv φ) s y + duhOpX d h s y) := by
  obtain ⟨M₀, M₁, hD⟩ := hφ.c1data
  refine ⟨fun s hs y => ?_⟩
  have h2 := hasDerivAt_duhOp_x hd H hs.1 hs.2 y
  rcases hs.1.eq_or_lt with h0 | hpos
  · exact (freeEvol_hasDerivAt_x_nonpos hD (le_of_eq h0.symm) y).add h2
  · exact (freeEvol_hasDerivAt_x hd hD hpos y).add h2

lemma duhX_base (hd : 0 < d) (ht₁ : 0 ≤ t₁) (hφ : CbSmooth φ) (H : SourceHyp t₁ M h) :
    ∃ M', SourceHyp t₁ M' (fun s y => freeEvol d (deriv φ) s y + duhOpX d h s y) := by
  obtain ⟨M₀, M₁, hD⟩ := hφ.derivative.c1data
  have hc1 : Continuous (fun p : ℝ × ℝ => freeEvol d (deriv φ) p.1 p.2) :=
    freeEvol_continuous hd hD.toCB
  have hc2 : Continuous (fun p : ℝ × ℝ => duhOpX d (fun s y => h (clampT t₁ s) y) p.1 p.2) :=
    duhOpX_continuous hd (H.clamp ht₁)
  refine ⟨M₀ + |M| * (2 * √t₁ / √(π * d)),
    ⟨(hc1.add hc2).continuousOn.congr fun p hp => ?_, fun s hs y => ?_⟩⟩
  · show freeEvol d (deriv φ) p.1 p.2 + duhOpX d h p.1 p.2 = _
    simp only [Pi.add_apply]
    rw [duhOpX_clamp h hp.1 p.2]
  · have h1 := abs_freeEvol_le hd.le hD s y
    have h2 := abs_duhOpX_le hd H hs.1 hs.2 y
    have hpos : 0 < √(π * d) := Real.sqrt_pos.mpr (by positivity)
    have h4 : 2 * √s / √(π * d) ≤ 2 * √t₁ / √(π * d) := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (by norm_num)
    have h5 : (0 : ℝ) ≤ 2 * √s / √(π * d) := by positivity
    have h3 : M * (2 * √s / √(π * d)) ≤ |M| * (2 * √t₁ / √(π * d)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) h5).trans
        (mul_le_mul_of_nonneg_left h4 (abs_nonneg M))
    calc |freeEvol d (deriv φ) s y + duhOpX d h s y|
        ≤ |freeEvol d (deriv φ) s y| + |duhOpX d h s y| := abs_add_le _ _
      _ ≤ M₀ + |M| * (2 * √t₁ / √(π * d)) := by linarith

end Gain

/-- **The Duhamel formula gains one space derivative**: if the data are smooth and bounded with
all derivatives and the source has `n` bounded continuous space derivatives, then
`S(dt)φ + ∫₀ᵗS(d(t − s))h(s)ds` has `n + 1`. -/
theorem XReg.duhamel_gain {d : ℝ} (hd : 0 < d) (ht₁ : 0 ≤ t₁) : ∀ (n : ℕ) {φ : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ}, CbSmooth φ → XReg t₁ n h →
    XReg t₁ (n + 1) (fun s y => freeEvol d φ s y + duhOp d h s y) := by
  intro n
  induction n with
  | zero =>
    intro φ h hφ hh
    obtain ⟨M, H⟩ := hh
    exact ⟨duh_base hd ht₁ hφ H, _, duh_deriv hd hφ H, duhX_base hd ht₁ hφ H⟩
  | succ n ih =>
    intro φ h hφ hh
    obtain ⟨⟨M, H⟩, h', hC, hh'⟩ := hh
    obtain ⟨M', H'⟩ := hh'.base
    refine ⟨duh_base hd ht₁ hφ H, _, duh_deriv hd hφ H, ?_⟩
    refine (ih hφ.derivative hh').congr fun s hs y => ?_
    rw [duhOpX_eq_duhOp_deriv hd H H' hC hs.1 hs.2 y]

/-! ### The solution is smooth in space -/

section Sol

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

lemma rep_F (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν) (hg : Continuous g)
    (ht₁ : 0 < t₁) (htm : t₁ < τmax) : ∀ s ∈ Icc 0 t₁, ∀ y,
    F s y = freeEvol ν F₀ s y + duhOp ν (fun s y => -(F s y * g (T s y))) s y := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_F0 hν hg ht₁ htm
  intro s hs y
  rcases hs.1.eq_or_lt with h0 | hpos
  · rw [← h0, freeEvol_of_nonpos le_rfl, duhOp_nonpos hν.le le_rfl, add_zero, hsol.initial_F]
  · have e := congrFun (H.eq_semigroup hpos hs.2) y
    have e0 : F 0 = F₀ := funext hsol.initial_F
    rw [e, freeEvol_of_pos hpos, e0]

lemma rep_T (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hg : Continuous g)
    (ht₁ : 0 < t₁) (htm : t₁ < τmax) : ∀ s ∈ Icc 0 t₁, ∀ y,
    T s y = freeEvol 1 T₀ s y + duhOp 1 (fun s y => F s y * g (T s y)) s y := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_T0 hg ht₁ htm
  intro s hs y
  rcases hs.1.eq_or_lt with h0 | hpos
  · rw [← h0, freeEvol_of_nonpos le_rfl, duhOp_nonpos zero_le_one le_rfl, add_zero,
      hsol.initial_T]
  · have e := congrFun (H.eq_semigroup hpos hs.2) y
    have e0 : T 0 = T₀ := funext hsol.initial_T
    rw [e, freeEvol_of_pos hpos, e0]

/-- **Space regularity of the solution**: for smooth bounded data and a smooth rate, the solution
has bounded continuous space derivatives of every order on `[0, t₁] × ℝ`, `t₁ < τ_max`. -/
theorem xreg_solution (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) (ht₁ : 0 < t₁)
    (htm : t₁ < τmax) : ∀ n : ℕ, XReg t₁ n F ∧ XReg t₁ n T := by
  have hsub : Icc 0 t₁ ×ˢ (univ : Set ℝ) ⊆ Ico 0 τmax ×ˢ univ :=
    prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 htm⟩) subset_rfl
  intro n
  induction n with
  | zero =>
    obtain ⟨M, hM⟩ := hsol.bounded t₁ ⟨ht₁.le, htm⟩
    exact ⟨⟨M, ⟨hsol.cont_F.mono hsub, fun s hs y => (hM s hs y).1⟩⟩,
      ⟨M, ⟨hsol.cont_T.mono hsub, fun s hs y => (hM s hs y).2⟩⟩⟩
  | succ n ih =>
    have hr : XReg t₁ n (fun s y => F s y * g (T s y)) := XReg.mul ih.1 (XReg.comp hg ih.2)
    exact ⟨(XReg.duhamel_gain hν ht₁.le n hF₀ (XReg.neg hr)).congr
        (rep_F hsol hν hg.continuous ht₁ htm),
      (XReg.duhamel_gain zero_lt_one ht₁.le n hT₀ hr).congr (rep_T hsol hg.continuous ht₁ htm)⟩

end Sol


/-! ### Iterated space derivatives -/

/-- The space derivative. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun s y => deriv (u s) y

/-- The `k`-th space derivative. -/
noncomputable def xD (k : ℕ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun s y => iteratedDeriv k (u s) y

lemma xD_zero (u : ℝ → ℝ → ℝ) : xD 0 u = u := by
  funext s y; simp [xD]

lemma xD_succ (k : ℕ) (u : ℝ → ℝ → ℝ) : xD (k + 1) u = xD k (dx u) := by
  funext s y
  show iteratedDeriv (k + 1) (u s) y = iteratedDeriv k (deriv (u s)) y
  rw [iteratedDeriv_succ']

lemma xD_two (u : ℝ → ℝ → ℝ) (s y : ℝ) : xD 2 u s y = deriv (deriv (u s)) y := by
  simp only [xD]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

lemma XReg.dxReg {n : ℕ} {u : ℝ → ℝ → ℝ} (h : XReg t₁ (n + 1) u) :
    SourceC1 t₁ u (dx u) ∧ XReg t₁ n (dx u) := by
  obtain ⟨_, u', h1, h2⟩ := h
  have e : ∀ s ∈ Icc 0 t₁, ∀ y, dx u s y = u' s y := fun s hs y => (h1.deriv s hs y).deriv
  exact ⟨⟨fun s hs y => by rw [e s hs y]; exact h1.deriv s hs y⟩, h2.congr e⟩

lemma XReg.xDReg : ∀ (k : ℕ) {n : ℕ} {u : ℝ → ℝ → ℝ}, XReg t₁ (n + k) u → XReg t₁ n (xD k u)
  | 0, _, u, h => by rw [xD_zero]; exact h
  | k + 1, n, u, h => by
    rw [xD_succ]
    have h' : XReg t₁ (n + k + 1) u := h
    exact XReg.xDReg k h'.dxReg.2

/-! ### Regularity on the strip `[0, τ₁) × ℝ` -/

/-- Space regularity of every order on `[0, t₁] × ℝ` for every `t₁ < τ₁`. -/
def XRegS (τ₁ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t₁ : ℝ, 0 < t₁ → t₁ < τ₁ → ∀ n : ℕ, XReg t₁ n u

lemma exists_between_strip {τ₁ s : ℝ} (hs : s ∈ Ico 0 τ₁) : ∃ t₁, 0 < t₁ ∧ s < t₁ ∧ t₁ < τ₁ :=
  ⟨(s + τ₁) / 2, by linarith [hs.1, hs.2], by linarith [hs.2], by linarith [hs.2]⟩

namespace XRegS

variable {τ₁ : ℝ} {u v : ℝ → ℝ → ℝ}

lemma congr (h : XRegS τ₁ u) (e : ∀ s ∈ Ico 0 τ₁, ∀ y, v s y = u s y) : XRegS τ₁ v :=
  fun t₁ h0 h1 n => (h t₁ h0 h1 n).congr fun s hs y => e s ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩ y

lemma add (hu : XRegS τ₁ u) (hv : XRegS τ₁ v) : XRegS τ₁ (fun s y => u s y + v s y) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).add (hv t₁ h0 h1 n)

lemma neg (hu : XRegS τ₁ u) : XRegS τ₁ (fun s y => -u s y) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).neg

lemma sub (hu : XRegS τ₁ u) (hv : XRegS τ₁ v) : XRegS τ₁ (fun s y => u s y - v s y) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).sub (hv t₁ h0 h1 n)

lemma mul (hu : XRegS τ₁ u) (hv : XRegS τ₁ v) : XRegS τ₁ (fun s y => u s y * v s y) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).mul (hv t₁ h0 h1 n)

lemma const_mul (c : ℝ) (hu : XRegS τ₁ u) : XRegS τ₁ (fun s y => c * u s y) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).const_mul c

lemma comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hu : XRegS τ₁ u) :
    XRegS τ₁ (fun s y => g (u s y)) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 n).comp hg

lemma dxS (hu : XRegS τ₁ u) : XRegS τ₁ (dx u) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 (n + 1)).dxReg.2

lemma xDS (k : ℕ) (hu : XRegS τ₁ u) : XRegS τ₁ (xD k u) :=
  fun t₁ h0 h1 n => (hu t₁ h0 h1 (n + k)).xDReg k

lemma hasDerivAt (hu : XRegS τ₁ u) {s : ℝ} (hs : s ∈ Ico 0 τ₁) (y : ℝ) :
    HasDerivAt (u s) (dx u s y) y := by
  obtain ⟨t₁, ht0, hst, htτ⟩ := exists_between_strip hs
  exact (hu t₁ ht0 htτ 1).dxReg.1.deriv s ⟨hs.1, hst.le⟩ y

lemma continuousOn (h : XRegS τ₁ u) :
    ContinuousOn (Function.uncurry u) (Ico 0 τ₁ ×ˢ univ) := by
  rintro ⟨s, y⟩ ⟨hs, -⟩
  obtain ⟨t₁, ht0, hst, htτ⟩ := exists_between_strip hs
  obtain ⟨M, H⟩ := (h t₁ ht0 htτ 0).base
  have hc := H.cont (s, y) ⟨⟨hs.1, hst.le⟩, mem_univ _⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Iio t₁ ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hst, mem_univ _⟩, ?_⟩
  rintro ⟨t, x⟩ ⟨⟨ht1, _⟩, ⟨ht2, _⟩⟩
  exact ⟨⟨ht2.1, le_of_lt ht1⟩, mem_univ _⟩

lemma time_continuousOn (h : XRegS τ₁ u) (y : ℝ) : ContinuousOn (fun s => u s y) (Ico 0 τ₁) :=
  DuhamelHyp.timeSlice h.continuousOn y

lemma bdd (h : XRegS τ₁ u) {t₁ : ℝ} (h0 : 0 < t₁) (h1 : t₁ < τ₁) :
    ∃ M, ∀ s ∈ Icc 0 t₁, ∀ y, |u s y| ≤ M := by
  obtain ⟨M, H⟩ := (h t₁ h0 h1 0).base
  exact ⟨M, H.bdd⟩

end XRegS

/-! ### The time derivative as an integral identity -/

section Integral

variable {τ₁ : ℝ} {w wt : ℝ → ℝ}

/-- A function with a continuous derivative within `[0, τ₁)` is the integral of its derivative. -/
lemma integral_identity_of_hasDerivWithinAt
    (hd : ∀ s ∈ Ico 0 τ₁, HasDerivWithinAt w (wt s) (Ico 0 τ₁) s)
    (hc : ContinuousOn wt (Ico 0 τ₁)) :
    ∀ a ∈ Ico 0 τ₁, ∀ b ∈ Ico 0 τ₁, w b - w a = ∫ s in a..b, wt s := by
  have key : ∀ a ∈ Ico 0 τ₁, ∀ b ∈ Ico 0 τ₁, a ≤ b → w b - w a = ∫ s in a..b, wt s := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ico 0 τ₁ := fun x hx => ⟨ha.1.trans hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ?_ ?_ ?_).symm
    · exact fun x hx => ((hd x (hsub hx)).continuousWithinAt).mono hsub
    · intro x hx
      exact (hd x (hsub ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
        (Ico_mem_nhds (lt_of_le_of_lt ha.1 hx.1) (lt_trans hx.2 hb.2))
    · exact (hc.mono hsub).intervalIntegrable_of_Icc hab
  intro a ha b hb
  rcases le_total a b with hab | hab
  · exact key a ha b hb hab
  · have := key b hb a ha hab
    rw [intervalIntegral.integral_symm]
    linarith

/-- Conversely, an integral identity with a continuous integrand gives the derivative within
`[0, τ₁)`, also at the left end. -/
lemma hasDerivWithinAt_of_integral_identity
    (hid : ∀ a ∈ Ico 0 τ₁, ∀ b ∈ Ico 0 τ₁, w b - w a = ∫ s in a..b, wt s)
    (hc : ContinuousOn wt (Ico 0 τ₁)) {s : ℝ} (hs : s ∈ Ico 0 τ₁) :
    HasDerivWithinAt w (wt s) (Ico 0 τ₁) s := by
  set r : ℝ → ℝ := fun x => wt (max x 0) with hr
  have hrc : ContinuousOn r (Iio τ₁) :=
    hc.comp (continuous_id.max continuous_const).continuousOn
      fun x hx => ⟨le_max_right _ _, max_lt hx (lt_of_le_of_lt hs.1 hs.2)⟩
  have hG : HasDerivAt (fun t => ∫ x in s..t, r x) (r s) s :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hrc.stronglyMeasurableAtFilter isOpen_Iio s hs.2) (hrc.continuousAt (Iio_mem_nhds hs.2))
  have hrs : r s = wt s := by simp only [hr, max_eq_left hs.1]
  rw [hrs] at hG
  have hG' : HasDerivAt (fun t => w s + ∫ x in s..t, r x) (wt s) s := hG.const_add (w s)
  have heq : ∀ t ∈ Ico 0 τ₁, w t = w s + ∫ x in s..t, r x := by
    intro t ht
    have h1 := hid s hs t ht
    have h2 : ∫ x in s..t, r x = ∫ x in s..t, wt x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hx0 : 0 ≤ x := le_trans (le_min hs.1 ht.1) hx.1
      simp only [hr, max_eq_left hx0]
    rw [h2]; linarith
  exact hG'.hasDerivWithinAt.congr heq (heq s hs)

end Integral

/-- **The space derivative commutes with the time derivative.** -/
lemma time_deriv_dx {τ₁ : ℝ} {u ut : ℝ → ℝ → ℝ} (hu : XRegS τ₁ u) (hut : XRegS τ₁ ut)
    (hd : ∀ s ∈ Ico 0 τ₁, ∀ y, HasDerivWithinAt (fun t => u t y) (ut s y) (Ico 0 τ₁) s) :
    ∀ s ∈ Ico 0 τ₁, ∀ y, HasDerivWithinAt (fun t => dx u t y) (dx ut s y) (Ico 0 τ₁) s := by
  intro s hs y
  refine hasDerivWithinAt_of_integral_identity (w := fun t => dx u t y)
    (wt := fun t => dx ut t y) ?_ (hut.dxS.time_continuousOn y) hs
  intro a ha b hb
  -- the identity for the values
  have hval : ∀ y', u b y' - u a y' = ∫ r in a..b, ut r y' := fun y' =>
    integral_identity_of_hasDerivWithinAt (w := fun t => u t y') (wt := fun t => ut t y')
      (fun s hs => hd s hs y') (hut.time_continuousOn y') a ha b hb
  -- a common time interval
  obtain ⟨t₁, ht0, hmax, htτ⟩ := exists_between_strip
    (show max a b ∈ Ico 0 τ₁ from ⟨le_max_of_le_left ha.1, max_lt ha.2 hb.2⟩)
  have hat : a ∈ Icc 0 t₁ := ⟨ha.1, (le_max_left a b).trans hmax.le⟩
  have hbt : b ∈ Icc 0 t₁ := ⟨hb.1, (le_max_right a b).trans hmax.le⟩
  have hsubU : uIcc a b ⊆ Icc 0 t₁ := Set.uIcc_subset_Icc hat hbt
  have hsubI : Ι a b ⊆ Icc 0 t₁ := Set.uIoc_subset_uIcc.trans hsubU
  have hC1 := (hut t₁ ht0 htτ 1).dxReg
  obtain ⟨M', H'⟩ := hC1.2.base
  obtain ⟨M, H⟩ := (hut t₁ ht0 htτ 0).base
  have htc : ∀ y', ContinuousOn (fun r => ut r y') (Icc 0 t₁) := fun y' =>
    DuhamelHyp.timeSlice H.cont y'
  have htc' : ContinuousOn (fun r => dx ut r y) (Icc 0 t₁) := DuhamelHyp.timeSlice H'.cont y
  -- differentiate the right side under the integral
  have hR := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y' r => ut r y') (F' := fun y' r => dx ut r y') (x₀ := y) (s := univ)
    (a := a) (b := b) (bound := fun _ => M') univ_mem
    (Eventually.of_forall fun y' =>
      ((htc y').mono hsubI).aestronglyMeasurable measurableSet_uIoc)
    ((htc y).mono hsubU).intervalIntegrable
    ((htc'.mono hsubI).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun r hr y' _ => by
      rw [Real.norm_eq_abs]; exact H'.bdd r (hsubI hr) y')
    intervalIntegrable_const
    (Eventually.of_forall fun r hr y' _ => hC1.1.deriv r (hsubI hr) y')).2
  -- differentiate the left side
  have hL : HasDerivAt (fun y' => u b y' - u a y') (dx u b y - dx u a y) y :=
    (hu.hasDerivAt hb y).sub (hu.hasDerivAt ha y)
  have hfun : (fun y' => u b y' - u a y') = fun y' => ∫ r in a..b, ut r y' := funext hval
  rw [hfun] at hL
  exact hL.unique hR

/-! ### Regularity in time -/

/-- `TReg τ₁ m u`: `u` has `m` time derivatives on `[0, τ₁) × ℝ` (one-sided at `0`), and `u` and
these time derivatives have bounded continuous space derivatives of every order on
`[0, t₁] × ℝ`, `t₁ < τ₁`. -/
def TReg (τ₁ : ℝ) : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, u => XRegS τ₁ u
  | m + 1, u => XRegS τ₁ u ∧ ∃ ut : ℝ → ℝ → ℝ,
      (∀ s ∈ Ico 0 τ₁, ∀ y, HasDerivWithinAt (fun t => u t y) (ut s y) (Ico 0 τ₁) s) ∧
        TReg τ₁ m ut

section TRegLemmas

variable {τ₁ : ℝ}

lemma TReg.base : ∀ {m : ℕ} {u : ℝ → ℝ → ℝ}, TReg τ₁ m u → XRegS τ₁ u
  | 0, _, h => h
  | _ + 1, _, h => h.1

lemma TReg.mono : ∀ {m : ℕ} {u : ℝ → ℝ → ℝ}, TReg τ₁ (m + 1) u → TReg τ₁ m u
  | 0, _, h => h.1
  | m + 1, _, h => ⟨h.1, by
      obtain ⟨ut, h1, h2⟩ := h.2
      exact ⟨ut, h1, TReg.mono h2⟩⟩

lemma TReg.congr : ∀ {m : ℕ} {u v : ℝ → ℝ → ℝ}, TReg τ₁ m u →
    (∀ s ∈ Ico 0 τ₁, ∀ y, v s y = u s y) → TReg τ₁ m v
  | 0, _, _, h, e => XRegS.congr h e
  | _ + 1, _, _, ⟨h, ut, h1, h2⟩, e => ⟨XRegS.congr h e, ut,
      fun s hs y => (h1 s hs y).congr (fun t ht => e t ht y) (e s hs y), h2⟩

lemma TReg.add : ∀ {m : ℕ} {u v : ℝ → ℝ → ℝ}, TReg τ₁ m u → TReg τ₁ m v →
    TReg τ₁ m (fun s y => u s y + v s y)
  | 0, _, _, hu, hv => XRegS.add hu hv
  | _ + 1, _, _, ⟨hu, ut, h1, h2⟩, ⟨hv, vt, h1', h2'⟩ => ⟨XRegS.add hu hv,
      fun s y => ut s y + vt s y, fun s hs y => (h1 s hs y).add (h1' s hs y), TReg.add h2 h2'⟩

lemma TReg.neg : ∀ {m : ℕ} {u : ℝ → ℝ → ℝ}, TReg τ₁ m u → TReg τ₁ m (fun s y => -u s y)
  | 0, _, hu => XRegS.neg hu
  | _ + 1, _, ⟨hu, ut, h1, h2⟩ => ⟨XRegS.neg hu, fun s y => -ut s y,
      fun s hs y => (h1 s hs y).neg, TReg.neg h2⟩

lemma TReg.sub {m : ℕ} {u v : ℝ → ℝ → ℝ} (hu : TReg τ₁ m u) (hv : TReg τ₁ m v) :
    TReg τ₁ m (fun s y => u s y - v s y) :=
  (TReg.add hu (TReg.neg hv)).congr fun _ _ _ => sub_eq_add_neg _ _

lemma TReg.mul : ∀ {m : ℕ} {u v : ℝ → ℝ → ℝ}, TReg τ₁ m u → TReg τ₁ m v →
    TReg τ₁ m (fun s y => u s y * v s y)
  | 0, _, _, hu, hv => XRegS.mul hu hv
  | m + 1, u, v, hu, hv => by
    have hu0 : TReg τ₁ m u := TReg.mono hu
    have hv0 : TReg τ₁ m v := TReg.mono hv
    obtain ⟨hu', ut, h1, h2⟩ := hu
    obtain ⟨hv', vt, h1', h2'⟩ := hv
    exact ⟨XRegS.mul hu' hv', fun s y => ut s y * v s y + u s y * vt s y,
      fun s hs y => (h1 s hs y).mul (h1' s hs y),
      TReg.add (TReg.mul h2 hv0) (TReg.mul hu0 h2')⟩

lemma TReg.const : ∀ (m : ℕ) (c : ℝ), TReg τ₁ m (fun _ _ => c)
  | 0, c => fun _ _ _ n => XReg.const c n
  | m + 1, c => ⟨fun _ _ _ n => XReg.const c n, fun _ _ => 0,
      fun _ _ _ => hasDerivWithinAt_const _ _ _, TReg.const m 0⟩

lemma TReg.const_mul (c : ℝ) {m : ℕ} {u : ℝ → ℝ → ℝ} (hu : TReg τ₁ m u) :
    TReg τ₁ m (fun s y => c * u s y) := TReg.mul (TReg.const m c) hu

lemma TReg.comp : ∀ {m : ℕ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ g → TReg τ₁ m u →
    TReg τ₁ m (fun s y => g (u s y))
  | 0, _, _, hg, hu => XRegS.comp hg hu
  | m + 1, g, u, hg, hu => by
    have hu0 : TReg τ₁ m u := TReg.mono hu
    obtain ⟨hu', ut, h1, h2⟩ := hu
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    refine ⟨XRegS.comp hg hu', fun s y => deriv g (u s y) * ut s y, fun s hs y => ?_,
      TReg.mul (TReg.comp hg' hu0) h2⟩
    have hgd : HasDerivAt g (deriv g (u s y)) (u s y) :=
      ((contDiff_infty_iff_deriv.mp hg).1 (u s y)).hasDerivAt
    exact hgd.comp_hasDerivWithinAt s (h1 s hs y)

lemma TReg.dxT : ∀ {m : ℕ} {u : ℝ → ℝ → ℝ}, TReg τ₁ m u → TReg τ₁ m (dx u)
  | 0, _, hu => XRegS.dxS hu
  | _ + 1, _, ⟨hu, ut, h1, h2⟩ => ⟨XRegS.dxS hu, dx ut, time_deriv_dx hu h2.base h1,
      TReg.dxT h2⟩

lemma TReg.xDT : ∀ (k : ℕ) {m : ℕ} {u : ℝ → ℝ → ℝ}, TReg τ₁ m u → TReg τ₁ m (xD k u)
  | 0, _, u, h => by rw [xD_zero]; exact h
  | k + 1, _, u, h => by rw [xD_succ]; exact TReg.xDT k h.dxT

end TRegLemmas

/-! ### The solution is smooth in time -/

section SolT

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

lemma xregS_solution (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) :
    XRegS τmax F ∧ XRegS τmax T :=
  ⟨fun _ h0 h1 n => (xreg_solution hsol hν hg hF₀ hT₀ h0 h1 n).1,
   fun _ h0 h1 n => (xreg_solution hsol hν hg hF₀ hT₀ h0 h1 n).2⟩

/-- The time derivative of the fuel, also at `τ = 0` (from the right). -/
lemma fuel_time_deriv (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) :
    ∀ s ∈ Ico 0 τmax, ∀ y, HasDerivWithinAt (fun t => F t y)
      (ν * xD 2 F s y - F s y * g (T s y)) (Ico 0 τmax) s := by
  obtain ⟨hXF, hXT⟩ := xregS_solution hsol hν hg hF₀ hT₀
  have hR : XRegS τmax (fun s y => ν * xD 2 F s y - F s y * g (T s y)) :=
    ((hXF.xDS 2).const_mul ν).sub (hXF.mul (hXT.comp hg))
  intro s hs y
  refine hasDerivWithinAt_of_integral_identity (w := fun t => F t y)
    (wt := fun t => ν * xD 2 F t y - F t y * g (T t y)) ?_ (hR.time_continuousOn y) hs
  have key : ∀ a ∈ Ico 0 τmax, ∀ b ∈ Ico 0 τmax, a ≤ b →
      F b y - F a y = ∫ r in a..b, (ν * xD 2 F r y - F r y * g (T r y)) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ico 0 τmax := fun x hx => ⟨ha.1.trans hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => F t y)
      (f' := fun r => ν * xD 2 F r y - F r y * g (T r y)) hab ?_ ?_ ?_).symm
    · exact (DuhamelHyp.timeSlice hsol.cont_F y).mono hsub
    · intro x hx
      have hx' : x ∈ Ioo 0 τmax := ⟨lt_of_le_of_lt ha.1 hx.1, lt_trans hx.2 hb.2⟩
      have h1 := (hsol.diffTime_F x hx' y).hasDerivAt
      have h2 := hsol.pde_F x hx' y
      unfold dTime dSpace2 at h2
      rw [h2, ← xD_two] at h1
      exact h1
    · exact ((hR.time_continuousOn y).mono hsub).intervalIntegrable_of_Icc hab
  intro a ha b hb
  rcases le_total a b with hab | hab
  · exact key a ha b hb hab
  · have := key b hb a ha hab
    rw [intervalIntegral.integral_symm]
    linarith

/-- The time derivative of the temperature, also at `τ = 0` (from the right). -/
lemma temp_time_deriv (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) :
    ∀ s ∈ Ico 0 τmax, ∀ y, HasDerivWithinAt (fun t => T t y)
      (xD 2 T s y + F s y * g (T s y)) (Ico 0 τmax) s := by
  obtain ⟨hXF, hXT⟩ := xregS_solution hsol hν hg hF₀ hT₀
  have hR : XRegS τmax (fun s y => xD 2 T s y + F s y * g (T s y)) :=
    (hXT.xDS 2).add (hXF.mul (hXT.comp hg))
  intro s hs y
  refine hasDerivWithinAt_of_integral_identity (w := fun t => T t y)
    (wt := fun t => xD 2 T t y + F t y * g (T t y)) ?_ (hR.time_continuousOn y) hs
  have key : ∀ a ∈ Ico 0 τmax, ∀ b ∈ Ico 0 τmax, a ≤ b →
      T b y - T a y = ∫ r in a..b, (xD 2 T r y + F r y * g (T r y)) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ico 0 τmax := fun x hx => ⟨ha.1.trans hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => T t y)
      (f' := fun r => xD 2 T r y + F r y * g (T r y)) hab ?_ ?_ ?_).symm
    · exact (DuhamelHyp.timeSlice hsol.cont_T y).mono hsub
    · intro x hx
      have hx' : x ∈ Ioo 0 τmax := ⟨lt_of_le_of_lt ha.1 hx.1, lt_trans hx.2 hb.2⟩
      have h1 := (hsol.diffTime_T x hx' y).hasDerivAt
      have h2 := hsol.pde_T x hx' y
      unfold dTime dSpace2 at h2
      rw [h2, ← xD_two] at h1
      exact h1
    · exact ((hR.time_continuousOn y).mono hsub).intervalIntegrable_of_Icc hab
  intro a ha b hb
  rcases le_total a b with hab | hab
  · exact key a ha b hb hab
  · have := key b hb a ha hab
    rw [intervalIntegral.integral_symm]
    linarith

/-- **Regularity of the solution in time**: every time derivative exists on `[0, τ_max) × ℝ` and
has bounded continuous space derivatives of every order. -/
theorem treg_solution (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) :
    ∀ m : ℕ, TReg τmax m F ∧ TReg τmax m T := by
  obtain ⟨hXF, hXT⟩ := xregS_solution hsol hν hg hF₀ hT₀
  intro m
  induction m with
  | zero => exact ⟨hXF, hXT⟩
  | succ m ih =>
    have hr : TReg τmax m (fun s y => F s y * g (T s y)) := ih.1.mul (ih.2.comp hg)
    exact ⟨⟨hXF, _, fuel_time_deriv hsol hν hg hF₀ hT₀, ((ih.1.xDT 2).const_mul ν).sub hr⟩,
      ⟨hXT, _, temp_time_deriv hsol hν hg hF₀ hT₀, (ih.2.xDT 2).add hr⟩⟩

end SolT



/-! ### Joint smoothness from the partial derivatives -/

section Joint

/-- The Fréchet derivative built from the two partial derivatives. -/
noncomputable def partialsCLM (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma partialsCLM_apply (a b : ℝ) (p : ℝ × ℝ) : partialsCLM a b p = a * p.1 + b * p.2 := by
  simp [partialsCLM]

/-- **Fréchet differentiability within a strip from the partial derivatives**, the time
derivative being continuous. -/
lemma hasFDerivWithinAt_of_partials {I : Set ℝ} (hI : Convex ℝ I) {u ut : ℝ → ℝ → ℝ}
    {a s₀ y₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hd : ∀ s ∈ I, ∀ y, HasDerivWithinAt (fun t => u t y) (ut s y) I s)
    (hx : HasDerivAt (u s₀) a y₀)
    (hc : ContinuousWithinAt (Function.uncurry ut) (I ×ˢ univ) (s₀, y₀)) :
    HasFDerivWithinAt (Function.uncurry u) (partialsCLM (ut s₀ y₀) a) (I ×ˢ univ) (s₀, y₀) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  obtain ⟨δ₁, hδ₁, H1⟩ := Metric.continuousWithinAt_iff.mp hc (c / 2) (half_pos hc0)
  have h2 := (hasDerivAt_iff_isLittleO.mp hx).def (half_pos hc0)
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.eventually_nhds_iff.mp h2
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (s₀, y₀) (lt_min hδ₁ hδ₂))]
    with p hp
  obtain ⟨⟨hpI, -⟩, hpb⟩ := hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpb
  obtain ⟨hp1, hp2⟩ := hpb
  rw [Real.dist_eq] at hp1 hp2
  have hseg : uIcc s₀ p.1 ⊆ I := hI.ordConnected.uIcc_subset hs₀ hpI
  -- the time increment
  have hmvt : ‖(u p.1 p.2 - ut s₀ y₀ * p.1) - (u s₀ p.2 - ut s₀ y₀ * s₀)‖
      ≤ c / 2 * ‖p.1 - s₀‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => u t p.2 - ut s₀ y₀ * t) (f' := fun t => ut t p.2 - ut s₀ y₀)
      (s := uIcc s₀ p.1) (fun t ht => ?_) (fun t ht => ?_) (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    · have h1 := (hd t (hseg ht) p.2).mono hseg
      have h2 : HasDerivWithinAt (fun t => ut s₀ y₀ * t) (ut s₀ y₀) (uIcc s₀ p.1) t := by
        simpa using (hasDerivWithinAt_id t (uIcc s₀ p.1)).const_mul (ut s₀ y₀)
      exact h1.sub h2
    · have htd : |t - s₀| ≤ |p.1 - s₀| := Set.abs_sub_left_of_mem_uIcc ht
      have hdist : dist ((t, p.2) : ℝ × ℝ) (s₀, y₀) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_of_le_of_lt htd (lt_of_lt_of_le hp1 (min_le_left _ _)))
          (lt_of_lt_of_le hp2 (min_le_left _ _))
      have := H1 (x := (t, p.2)) ⟨hseg ht, mem_univ _⟩ hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
  have hy := H2 (y := p.2) (by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hp2 (min_le_right _ _))
  have hn1 : ‖p.1 - s₀‖ ≤ ‖p - (s₀, y₀)‖ := norm_fst_le (p - (s₀, y₀))
  have hn2 : ‖p.2 - y₀‖ ≤ ‖p - (s₀, y₀)‖ := norm_snd_le (p - (s₀, y₀))
  rw [partialsCLM_apply]
  have e : Function.uncurry u p - Function.uncurry u (s₀, y₀)
      - (ut s₀ y₀ * (p - (s₀, y₀)).1 + a * (p - (s₀, y₀)).2)
      = ((u p.1 p.2 - ut s₀ y₀ * p.1) - (u s₀ p.2 - ut s₀ y₀ * s₀))
        + (u s₀ p.2 - u s₀ y₀ - (p.2 - y₀) • a) := by
    simp only [Function.uncurry, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [e]
  calc ‖((u p.1 p.2 - ut s₀ y₀ * p.1) - (u s₀ p.2 - ut s₀ y₀ * s₀))
        + (u s₀ p.2 - u s₀ y₀ - (p.2 - y₀) • a)‖
      ≤ ‖(u p.1 p.2 - ut s₀ y₀ * p.1) - (u s₀ p.2 - ut s₀ y₀ * s₀)‖
        + ‖u s₀ p.2 - u s₀ y₀ - (p.2 - y₀) • a‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖p.1 - s₀‖ + c / 2 * ‖p.2 - y₀‖ := add_le_add hmvt hy
    _ ≤ c * ‖p - (s₀, y₀)‖ := by
      have h3 := mul_le_mul_of_nonneg_left hn1 (half_pos hc0).le
      have h4 := mul_le_mul_of_nonneg_left hn2 (half_pos hc0).le
      linarith

variable {I : Set ℝ} {K : (ℝ → ℝ → ℝ) → Prop}

/-- **A class of functions on a strip that is closed under both partial derivatives consists of
jointly `Cⁿ` functions**, for every `n`. -/
theorem contDiffOn_of_partials (hI : Convex ℝ I) (hI' : (interior I).Nonempty)
    (hcont : ∀ u, K u → ContinuousOn (Function.uncurry u) (I ×ˢ univ))
    (hpart : ∀ u, K u → ∃ ut ux : ℝ → ℝ → ℝ, K ut ∧ K ux ∧ ∀ s ∈ I, ∀ y,
      HasDerivWithinAt (fun t => u t y) (ut s y) I s ∧ HasDerivAt (u s) (ux s y) y) :
    ∀ (n : ℕ) (u : ℝ → ℝ → ℝ), K u → ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_convex hI hI').prod uniqueDiffOn_univ
  intro n
  induction n with
  | zero =>
    intro u hu
    exact_mod_cast contDiffOn_zero.mpr (hcont u hu)
  | succ n ih =>
    intro u hu
    obtain ⟨ut, ux, hKt, hKx, hp⟩ := hpart u hu
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [e, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    refine ⟨fun h => by simp at h, fun p => partialsCLM (ut p.1 p.2) (ux p.1 p.2), ?_, ?_⟩
    · have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ => ut p.1 p.2) (I ×ˢ univ) := ih ut hKt
      have h2 : ContDiffOn ℝ n (fun p : ℝ × ℝ => ux p.1 p.2) (I ×ˢ univ) := ih ux hKx
      show ContDiffOn ℝ n (fun p : ℝ × ℝ => ut p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
        + ux p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (I ×ˢ univ)
      exact (h1.smul contDiffOn_const).add (h2.smul contDiffOn_const)
    · rintro ⟨s, y⟩ ⟨hs, -⟩
      exact hasFDerivWithinAt_of_partials hI hs (fun s hs y => (hp s hs y).1) (hp s hs y).2
        ((hcont ut hKt) (s, y) ⟨hs, mem_univ _⟩)

/-- The same class consists of jointly smooth functions. -/
theorem contDiffOn_infty_of_partials (hI : Convex ℝ I) (hI' : (interior I).Nonempty)
    (hcont : ∀ u, K u → ContinuousOn (Function.uncurry u) (I ×ˢ univ))
    (hpart : ∀ u, K u → ∃ ut ux : ℝ → ℝ → ℝ, K ut ∧ K ux ∧ ∀ s ∈ I, ∀ y,
      HasDerivWithinAt (fun t => u t y) (ut s y) I s ∧ HasDerivAt (u s) (ux s y) y)
    (u : ℝ → ℝ → ℝ) (hu : K u) : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) :=
  contDiffOn_infty.mpr fun n => contDiffOn_of_partials hI hI' hcont hpart n u hu

/-- **Bounds for all the iterated derivatives** of the members of such a class, on a part of the
strip where the members are bounded. -/
theorem iteratedFDerivWithin_bound_of_partials (hI : Convex ℝ I) (hI' : (interior I).Nonempty)
    {J : Set ℝ} (hJ : J ⊆ I)
    (hcont : ∀ u, K u → ContinuousOn (Function.uncurry u) (I ×ˢ univ))
    (hpart : ∀ u, K u → ∃ ut ux : ℝ → ℝ → ℝ, K ut ∧ K ux ∧ ∀ s ∈ I, ∀ y,
      HasDerivWithinAt (fun t => u t y) (ut s y) I s ∧ HasDerivAt (u s) (ux s y) y)
    (hbdd : ∀ u, K u → ∃ C, ∀ s ∈ J, ∀ y, |u s y| ≤ C) :
    ∀ (n : ℕ) (u : ℝ → ℝ → ℝ), K u → ∃ C, ∀ p ∈ J ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ n (Function.uncurry u) (I ×ˢ univ) p‖ ≤ C := by
  have hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_convex hI hI').prod uniqueDiffOn_univ
  have hsub : J ×ˢ (univ : Set ℝ) ⊆ I ×ˢ univ := prod_mono hJ subset_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    obtain ⟨C, hC⟩ := hbdd u hu
    refine ⟨C, fun p hp => ?_⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
    exact hC p.1 hp.1 p.2
  | succ n ih =>
    intro u hu
    obtain ⟨ut, ux, hKt, hKx, hp⟩ := hpart u hu
    obtain ⟨C₁, hC₁⟩ := ih ut hKt
    obtain ⟨C₂, hC₂⟩ := ih ux hKx
    set L₁ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) with hL₁
    set L₂ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL₂
    refine ⟨‖L₁‖ * C₁ + ‖L₂‖ * C₂, fun p hpJ => ?_⟩
    have hpS : p ∈ I ×ˢ (univ : Set ℝ) := hsub hpJ
    have hfd : EqOn (fderivWithin ℝ (Function.uncurry u) (I ×ˢ univ))
        ((L₁ ∘ Function.uncurry ut) + (L₂ ∘ Function.uncurry ux)) (I ×ˢ univ) := by
      rintro ⟨s, y⟩ ⟨hs, -⟩
      have h := hasFDerivWithinAt_of_partials hI hs (fun s hs y => (hp s hs y).1) (hp s hs y).2
        ((hcont ut hKt) (s, y) ⟨hs, mem_univ _⟩)
      rw [h.fderivWithin (hU (s, y) ⟨hs, mem_univ _⟩)]
      simp [partialsCLM, hL₁, hL₂]
    have hct : ContDiffWithinAt ℝ n (Function.uncurry ut) (I ×ˢ univ) p :=
      contDiffOn_of_partials hI hI' hcont hpart n ut hKt p hpS
    have hcx : ContDiffWithinAt ℝ n (Function.uncurry ux) (I ×ˢ univ) p :=
      contDiffOn_of_partials hI hI' hcont hpart n ux hKx p hpS
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hpS, iteratedFDerivWithin_congr hfd hpS,
      iteratedFDerivWithin_add_apply (hct.continuousLinearMap_comp L₁)
        (hcx.continuousLinearMap_comp L₂) hU hpS,
      L₁.iteratedFDerivWithin_comp_left hct hU hpS le_rfl,
      L₂.iteratedFDerivWithin_comp_left hcx hU hpS le_rfl]
    calc ‖L₁.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n (Function.uncurry ut)
            (I ×ˢ univ) p) + L₂.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n
            (Function.uncurry ux) (I ×ˢ univ) p)‖
        ≤ ‖L₁.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n (Function.uncurry ut)
            (I ×ˢ univ) p)‖ + ‖L₂.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n
            (Function.uncurry ux) (I ×ˢ univ) p)‖ :=
          ContinuousMultilinearMap.opNorm_add_le _ _
      _ ≤ ‖L₁‖ * ‖iteratedFDerivWithin ℝ n (Function.uncurry ut) (I ×ˢ univ) p‖
          + ‖L₂‖ * ‖iteratedFDerivWithin ℝ n (Function.uncurry ux) (I ×ˢ univ) p‖ :=
        add_le_add (L₁.norm_compContinuousMultilinearMap_le _)
          (L₂.norm_compContinuousMultilinearMap_le _)
      _ ≤ ‖L₁‖ * C₁ + ‖L₂‖ * C₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hC₁ p hpJ) L₁.opNorm_nonneg)
          (mul_le_mul_of_nonneg_left (hC₂ p hpJ) L₂.opNorm_nonneg)

end Joint

/-! ### The solution is jointly smooth up to the initial time -/

section SolJ

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- The class of functions on `[0, τ₁) × ℝ` with all time derivatives, each smooth and bounded
in space. -/
def TRegAll (τ₁ : ℝ) (u : ℝ → ℝ → ℝ) : Prop := ∀ m : ℕ, TReg τ₁ m u

lemma TRegAll.continuousOn {τ₁ : ℝ} {u : ℝ → ℝ → ℝ} (h : TRegAll τ₁ u) :
    ContinuousOn (Function.uncurry u) (Ico 0 τ₁ ×ˢ univ) := (h 0).base.continuousOn

lemma TRegAll.partials {τ₁ : ℝ} {u : ℝ → ℝ → ℝ} (h : TRegAll τ₁ u) :
    ∃ ut ux : ℝ → ℝ → ℝ, TRegAll τ₁ ut ∧ TRegAll τ₁ ux ∧ ∀ s ∈ Ico 0 τ₁, ∀ y,
      HasDerivWithinAt (fun t => u t y) (ut s y) (Ico 0 τ₁) s ∧ HasDerivAt (u s) (ux s y) y := by
  refine ⟨fun s y => derivWithin (fun t => u t y) (Ico 0 τ₁) s, dx u, fun m => ?_,
    fun m => (h m).dxT, fun s hs y => ⟨?_, (h 0).base.hasDerivAt hs y⟩⟩
  · obtain ⟨_, ut', h1, h2⟩ := h (m + 1)
    exact h2.congr fun s hs y => (h1 s hs y).derivWithin (uniqueDiffOn_Ico 0 τ₁ s hs)
  · obtain ⟨_, ut', h1, _⟩ := h 1
    exact (h1 s hs y).differentiableWithinAt.hasDerivWithinAt

/-- **Smoothness of the solution up to the initial time, with bounded derivatives.** For smooth
bounded data and a smooth rate, a classical solution on `[0, τ_max)` is `C^∞` on
`[0, τ_max) × ℝ`, and all its derivatives are bounded on `[0, t₁] × ℝ` for `t₁ < τ_max`. -/
theorem smooth_solution (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hν : 0 < ν)
    (hg : ContDiff ℝ ∞ g) (hF₀ : CbSmooth F₀) (hT₀ : CbSmooth T₀) :
    ContDiffOn ℝ ∞ (Function.uncurry F) (Ico 0 τmax ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry T) (Ico 0 τmax ×ˢ univ) ∧
    ∀ t₁ : ℝ, 0 < t₁ → t₁ < τmax → ∀ n : ℕ, ∃ C, ∀ p ∈ Icc 0 t₁ ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ n (Function.uncurry F) (Ico 0 τmax ×ˢ univ) p‖ ≤ C ∧
      ‖iteratedFDerivWithin ℝ n (Function.uncurry T) (Ico 0 τmax ×ˢ univ) p‖ ≤ C := by
  have hI : Convex ℝ (Ico 0 τmax) := convex_Ico 0 τmax
  have hI' : (interior (Ico 0 τmax)).Nonempty := by
    rw [interior_Ico]; exact nonempty_Ioo.mpr hsol.pos_time
  have hFK : TRegAll τmax F := fun m => (treg_solution hsol hν hg hF₀ hT₀ m).1
  have hTK : TRegAll τmax T := fun m => (treg_solution hsol hν hg hF₀ hT₀ m).2
  refine ⟨contDiffOn_infty_of_partials hI hI' (fun u hu => TRegAll.continuousOn hu)
      (fun u hu => TRegAll.partials hu) F hFK,
    contDiffOn_infty_of_partials hI hI' (fun u hu => TRegAll.continuousOn hu)
      (fun u hu => TRegAll.partials hu) T hTK, fun t₁ h0 h1 n => ?_⟩
  have hJ : Icc 0 t₁ ⊆ Ico 0 τmax := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩
  obtain ⟨C₁, hC₁⟩ := iteratedFDerivWithin_bound_of_partials hI hI' hJ
    (fun u hu => TRegAll.continuousOn hu) (fun u hu => TRegAll.partials hu)
    (fun u (hu : TRegAll τmax u) => (hu 0).base.bdd h0 h1) n F hFK
  obtain ⟨C₂, hC₂⟩ := iteratedFDerivWithin_bound_of_partials hI hI' hJ
    (fun u hu => TRegAll.continuousOn hu) (fun u hu => TRegAll.partials hu)
    (fun u (hu : TRegAll τmax u) => (hu 0).base.bdd h0 h1) n T hTK
  exact ⟨max C₁ C₂, fun p hp => ⟨(hC₁ p hp).trans (le_max_left _ _),
    (hC₂ p hp).trans (le_max_right _ _)⟩⟩

end SolJ

end Smooth

end ThermoBlowup
