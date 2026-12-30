/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: the frame columns on the hot side and on the strip

For a real `C²` solution `(u, v)` of `𝓛(u, v) = λ(u, v)` (`ColODE`) with `λ ≍ a` (`FrameHyp`),
paper lines 27298–27330 (Step 2) and 27331–27333, from `|u|, |v| ≤ B` at the points `s`, `x_Z`:

* `frame_hot_step`, `hot_coarse`: `|u| ≤ 2B(1 + x)`, `|v| ≤ 3P²B(1 + x)` for `x ≥ s`;
* `hot_fuel`: `|u| ≤ P^{−H−8}B(1 + x)` for `x ≥ x_Z` (Lemma `uc8:strip` (b), Lemma `uc8:hotmax`);
* `hot_temp`, `hot_grad`: `|v| ≤ V(1 + x)`, `x|v'| ≤ 7V(1 + x)`, `x|u'| ≤ P^{−H−6}B(1 + x)` for
  `x ≥ x_Z`, whenever `|v(x_Z)| ≤ V`, `P^{−H−6}B ≤ V`;
* `strip_grad`: `|u'|, |v'| ≤ (27aP + 630P²(x_Z − x_c))B` on `[x_c, x_Z]`.
-/
import ThermoBlowup.FrameColCold

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol

section

variable {a ν lam μ P θ ε H xc s xZ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-! ### The hot side -/

/-- The best constant in `|y| ≤ M(1 + x)` on `[r, ∞)` for a bounded `y`. -/
lemma weighted_sup {y : ℝ → ℝ} {A r : ℝ} (hr : 0 ≤ r) (hA : ∀ x, 0 ≤ x → |y x| ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, r ≤ x → |y x| ≤ M * (1 + x)) ∧
      ∀ K : ℝ, (∀ x, r ≤ x → |y x| ≤ (1 + x) * K) → M ≤ K := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 le_rfl)
  have hbdd : BddAbove ((fun x => |y x| / (1 + x)) '' Ici r) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : r ≤ x := hx
    show |y x| / (1 + x) ≤ A
    rw [div_le_iff₀ (by linarith)]
    exact (hA x (by linarith)).trans (le_mul_of_one_le_right hA0 (by linarith))
  refine ⟨sSup ((fun x => |y x| / (1 + x)) '' Ici r), ?_, fun x hx => ?_, fun K hK => ?_⟩
  · exact le_csSup_of_le hbdd ⟨r, self_mem_Ici, rfl⟩ (div_nonneg (abs_nonneg _) (by linarith))
  · have h1 : |y x| / (1 + x) ≤ sSup ((fun x => |y x| / (1 + x)) '' Ici r) :=
      le_csSup hbdd ⟨x, hx, rfl⟩
    rwa [div_le_iff₀ (by linarith)] at h1
  · refine csSup_le ⟨_, r, self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : r ≤ x := hx
    show |y x| / (1 + x) ≤ K
    rw [div_le_iff₀ (by linarith)]
    linarith [hK x hx']

/-- **Values on a hot half-line** `[x₁, ∞)`, `x₁ ≥ s` (Lemma `uc8:hotmax`, `k = 1`). -/
lemma frame_hot_step (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {x₁ : ℝ} (hx₁ : s ≤ x₁) :
    (∀ {V : ℝ}, 0 ≤ V → (∀ x, x₁ ≤ x → |v x| ≤ V * (1 + x)) →
      ∀ x, x₁ ≤ x → |u x| ≤ (1 + x) * max (|u x₁| / (1 + x₁)) (2 * ε * V)) ∧
    (∀ {U : ℝ}, 0 ≤ U → (∀ x, x₁ ≤ x → |u x| ≤ U * (1 + x)) →
      ∀ x, x₁ ≤ x → |v x| ≤ (1 + x) * max (|v x₁| / (1 + x₁)) (P ^ 2 * U)) := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, -, -, -, -⟩ := h.basic
  obtain ⟨e1, -, -, -, -, -⟩ := h.eps
  obtain ⟨hud, hud', hvd, hvd'⟩ := R.diff
  obtain ⟨A, hA⟩ := R.bdd
  have ha := h.ha
  have hε0 := h.hε0
  have hx₁1 : 1 ≤ x₁ := h.hs.trans hx₁
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 le_rfl).1
  have hθa : 3 / 4 * a ≤ θ * a := mul_le_mul_of_nonneg_right h.hθ0 ha0.le
  have hgrow : ∀ {y : ℝ → ℝ}, (∀ x, 0 ≤ x → |y x| ≤ A) → ∀ x ≥ x₁, |y x| ≤ A * (1 + x) ^ (1 : ℝ) := by
    intro y hy x hx
    rw [Real.rpow_one]
    have hx' : x₁ ≤ x := hx
    exact (hy x (by linarith)).trans (le_mul_of_one_le_right hA0 (by linarith))
  constructor
  · intro V hV0 hV x hx
    have h1 := hotmax (x₁ := x₁) (d := ν) (k := 1) (a := a) (lam := lam - μ) (Cy := A) (k₀ := 1)
      (G := ε * V) (c := E) (y := u) (g := fun x => -(F x * v x))
      (U := univ) (by linarith) hν0 h.hν2 zero_le_one (by linarith) (by linarith [h.hθ2])
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        exact (h.hE z (by linarith)).1)
      isOpen_univ (subset_univ _) (fun z _ => hud z) (fun z _ => hud' z)
      (hgrow fun z hz => (hA z hz).1)
      (fun z _ => (R.op hν0 z).1)
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have hz0 : 0 ≤ z := by linarith
        rw [Real.rpow_one, abs_neg, abs_mul, abs_of_nonneg (h.hF z hz0).1]
        calc F z * |v z| ≤ ε * (V * (1 + z)) :=
              mul_le_mul (h.hhot z (hx₁.trans hz')) (hV z hz') (abs_nonneg _) hε0.le
          _ = ε * V * (1 + z) := by ring) x hx
    rw [Real.rpow_one, Real.rpow_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (by linarith))
    have e : 2 * (ε * V) = 2 * ε * V := by ring
    rw [e]
    exact div_le_self (by positivity) (by linarith [h.hθ2])
  · intro U hU0 hU x hx
    have hP0 : 0 < P := by linarith
    have h1 := hotmax (x₁ := x₁) (d := 1) (k := 1) (a := a) (lam := lam / 2) (Cy := A) (k₀ := 1)
      (G := 4 * P ^ 2 * U) (c := fun x => lam / 2 - ν⁻¹ * F x) (y := v)
      (g := fun x => ν⁻¹ * E x * u x)
      (U := univ) (by linarith) one_pos le_rfl zero_le_one (by linarith)
      (by linarith [h.hθ2, h.hμ0])
      (fun z hz => by
        have hz' : x₁ ≤ z := hz
        have h1 := (h.hF z (by linarith)).1
        have h2 := h.hhot z (hx₁.trans hz')
        have h3 : ν⁻¹ * F z ≤ 2 * 1 := mul_le_mul hL2 (h2.trans e1) h1 (by norm_num)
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
        obtain ⟨hE0, hE1⟩ := h.hE z hz0
        rw [Real.rpow_one, abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg hE0]
        calc ν⁻¹ * E z * |u z| ≤ 2 * (2 * P ^ 2) * (U * (1 + z)) :=
              mul_le_mul (mul_le_mul hL2 hE1 hE0 (by norm_num)) (hU z hz') (abs_nonneg _)
                (by positivity)
          _ = 4 * P ^ 2 * U * (1 + z) := by ring) x hx
    rw [Real.rpow_one, Real.rpow_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ P ^ 2 * U := by positivity
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ lam / 2) h2
    linarith

/-- **Coarse values on the hot side**: `|u| ≤ 2B(1 + x)`, `|v| ≤ 3P²B(1 + x)` for `x ≥ s`. -/
theorem hot_coarse (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u s| ≤ B) (hv : |v s| ≤ B) :
    ∀ x, s ≤ x → |u x| ≤ 2 * B * (1 + x) ∧ |v x| ≤ 3 * P ^ 2 * B * (1 + x) := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, -, -, -, -⟩ := h.basic
  obtain ⟨e1, e2, -, -, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hP1 : 1 ≤ P ^ 2 := one_le_pow₀ (by linarith)
  obtain ⟨A, hA⟩ := R.bdd
  have hs0 : 0 ≤ s := by linarith [h.hs]
  obtain ⟨Mu, hMu0, hMu1, hMu2⟩ := weighted_sup hs0 (fun x hx => (hA x hx).1)
  obtain ⟨Mv, hMv0, hMv1, hMv2⟩ := weighted_sup hs0 (fun x hx => (hA x hx).2)
  obtain ⟨s1, s2⟩ := frame_hot_step h R (x₁ := s) le_rfl
  have hdiv : ∀ {y : ℝ}, |y| ≤ B → |y| / (1 + s) ≤ B := by
    intro y hy
    rw [div_le_iff₀ (by linarith)]
    exact hy.trans (le_mul_of_one_le_right hB (by linarith))
  have h1 : Mu ≤ B + 2 * ε * Mv := by
    refine (hMu2 _ (s1 hMv0 hMv1)).trans (max_le ?_ ?_)
    · have : 0 ≤ 2 * ε * Mv := by positivity
      linarith [hdiv hu]
    · linarith
  have h2 : Mv ≤ B + P ^ 2 * Mu := by
    refine (hMv2 _ (s2 hMu0 hMu1)).trans (max_le ?_ ?_)
    · have : 0 ≤ P ^ 2 * Mu := by positivity
      linarith [hdiv hv]
    · linarith
  have h3 : 2 * ε * Mv ≤ 1 / 4 * B + 1 / 4 * Mu := by
    have q1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * ε)
    have q2 : ε * P ^ 2 * Mu ≤ 1 / 8 * Mu := mul_le_mul_of_nonneg_right (by linarith) hMu0
    have q3 : ε * 1 ≤ ε * P ^ 2 := mul_le_mul_of_nonneg_left hP1 hε0.le
    have q4 : ε * B ≤ 1 / 8 * B := mul_le_mul_of_nonneg_right (by linarith) hB
    linarith
  have hMuB : Mu ≤ 2 * B := by linarith
  have hMvB : Mv ≤ 3 * P ^ 2 * B := by
    have q1 := mul_le_mul_of_nonneg_left hMuB (by linarith : 0 ≤ P ^ 2)
    have q2 : 1 * B ≤ P ^ 2 * B := mul_le_mul_of_nonneg_right hP1 hB
    linarith
  intro x hx
  have hx0 : 0 ≤ 1 + x := by linarith
  exact ⟨(hMu1 x hx).trans (mul_le_mul_of_nonneg_right hMuB hx0),
    (hMv1 x hx).trans (mul_le_mul_of_nonneg_right hMvB hx0)⟩

/-- **The fuel component beyond the hot cut**: `|u| ≤ P^{−H−8}B(1 + x)` for `x ≥ x_Z` (Lemma
`uc8:strip` (b) on `[x_Z, 2]`, Lemma `uc8:hotmax` beyond). -/
theorem hot_fuel (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ} (hu : |u s| ≤ B) (hv : |v s| ≤ B) :
    ∀ x, xZ ≤ x → |u x| ≤ P ^ (-H) / P ^ 8 * B * (1 + x) := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, -, hq0, hq1, -⟩ := h.basic
  obtain ⟨e1, e2, -, -, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have hP0 : 0 < P := by linarith
  have hcoarse := hot_coarse h R hu hv
  obtain ⟨q, hq⟩ : ∃ q, q = P ^ (-H) := ⟨_, rfl⟩
  have hεq := h.hε1
  rw [← hq] at hq0 hq1 hεq ⊢
  have hlog0 : 0 < log P := log_pos (by linarith)
  have hgap := h.hgap
  have hsZ : s < xZ := by
    have h1 : 0 < 90 * (H + 10) * log P := by have := h.hH; positivity
    have h2 : 0 < P * (xZ - s) := lt_of_lt_of_le h1 hgap
    have h3 := (mul_pos_iff_of_pos_left hP0).mp h2
    linarith
  have hxZ := h.hxZ
  have hs1 := h.hs
  -- `ε ≤ q/P¹²`
  have hεq' : ε * P ^ 2 ≤ q / P ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    calc ε * P ^ 2 * P ^ 10 = ε * P ^ 12 := by ring
      _ ≤ q := hεq
  have hP2 : (10 : ℝ) ^ 14 ≤ P ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 7) hP 2
    refine le_trans (by norm_num) this
  have hq10 : 100000 * (q / P ^ 10) ≤ q / P ^ 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 100000 * P ^ 8 ≤ P ^ 10 := by
      have := mul_le_mul_of_nonneg_right (le_trans (by norm_num : (100000 : ℝ) ≤ 10 ^ 14) hP2)
        (by positivity : (0 : ℝ) ≤ P ^ 8)
      calc 100000 * P ^ 8 ≤ P ^ 2 * P ^ 8 := this
        _ = P ^ 10 := by ring
    have := mul_le_mul_of_nonneg_left h1 hq0.le
    linarith
  -- the decay on `[x_Z, 2]`
  have hnear : ∀ x ∈ Icc xZ 2, |u x| ≤ q / P ^ 8 * B := by
    intro x hx
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = xZ - s := ⟨_, rfl⟩
    have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
    have hin : ∀ z ∈ Icc (x - ℓ) (x + ℓ), s ≤ z ∧ z ≤ 5 / 2 := by
      intro z hz
      constructor
      · linarith [hz.1, hx.1]
      · linarith [hz.2, hx.2]
    have eu : deriv u = u' := funext fun z => (R.du z).deriv
    have hsqrt : √(P ^ 2 / 2000) * √(P ^ 2 / 2000) = P ^ 2 / 2000 :=
      mul_self_sqrt (by positivity)
    have hsq0 : 0 ≤ √(P ^ 2 / 2000) := sqrt_nonneg _
    have hsqP : P / 45 ≤ √(P ^ 2 / 2000) := by
      refine le_sqrt_of_sq_le ?_
      have : (P / 45) ^ 2 = P ^ 2 / 2025 := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have hd := strip_decay (η₀ := x) (ℓ := ℓ) (c₁ := P ^ 2 / 2000) (M := 7 * B)
      (G := 21 * (ε * P ^ 2) * B)
      (b := fun z => ν⁻¹ * (a * z)) (c := fun z => ν⁻¹ * (lam - μ + E z)) (y := u)
      (Gf := fun z => ν⁻¹ * (F z * v z)) (U := univ) hℓ0 (by positivity) isOpen_univ
      (subset_univ _) (fun z _ => (R.du z).differentiableAt)
      (fun z _ => by rw [eu]; exact (R.du' z).differentiableAt)
      (fun z _ => by rw [eu, (R.du' z).deriv]; ring)
      (fun z hz => by
        obtain ⟨z1, z2⟩ := hin z hz
        have h1 := h.hEhot z ⟨z1, by linarith⟩
        have h2 : P ^ 2 / 2000 ≤ lam - μ + E z := by linarith [h.hμ1]
        calc P ^ 2 / 2000 = 1 * (P ^ 2 / 2000) := (one_mul _).symm
          _ ≤ ν⁻¹ * (lam - μ + E z) := mul_le_mul hL1 h2 (by positivity) hL0.le)
      (fun z hz => by
        obtain ⟨z1, z2⟩ := hin z hz
        rw [abs_of_nonneg (by have : 0 ≤ z := by linarith
                              positivity)]
        have h1 : ν⁻¹ * (a * z) ≤ 2 * (a * (5 / 2)) :=
          mul_le_mul hL2 (mul_le_mul_of_nonneg_left z2 ha0.le)
            (mul_nonneg ha0.le (by linarith)) (by norm_num)
        linarith [h.haP])
      (fun z hz => by
        obtain ⟨z1, z2⟩ := hin z hz
        refine (hcoarse z z1).1.trans ?_
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + z ≤ 7 / 2)
          (by linarith : 0 ≤ 2 * B)
        linarith)
      (fun z hz => by
        obtain ⟨z1, z2⟩ := hin z hz
        rw [abs_mul, abs_of_pos hL0, abs_mul, abs_of_nonneg (h.hF z (by linarith)).1]
        have h1 := (hcoarse z z1).2
        have h2 : |v z| ≤ 3 * P ^ 2 * B * (7 / 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have h3 := mul_le_mul (h.hhot z z1) h2 (abs_nonneg _) hε0.le
        have h4 := mul_le_mul hL2 h3 (mul_nonneg (h.hF z (by linarith)).1 (abs_nonneg _))
          (by norm_num)
        linarith)
    refine hd.trans ?_
    have h1 : exp (-(√(P ^ 2 / 2000) * ℓ / 2)) ≤ q / P ^ 10 := by
      have h2 : (H + 10) * log P ≤ √(P ^ 2 / 2000) * ℓ / 2 := by
        have h3 := mul_le_mul_of_nonneg_right hsqP hℓ0.le
        rw [← hℓ] at hgap
        linarith
      have h3 : exp (-((H + 10) * log P)) = q / P ^ 10 := by
        rw [hq, ← rpow_neg_eq_exp hP0, neg_add, rpow_add hP0, rpow_neg hP0.le 10, div_eq_mul_inv]
        congr 2
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]
      rw [← h3]
      exact exp_le_exp.mpr (by linarith)
    have h2 : 21 * (ε * P ^ 2) * B / (P ^ 2 / 2000) ≤ 42000 * (q / P ^ 10) * B := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : ε * B ≤ q / P ^ 10 * B := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hεq') hB
        exact le_mul_of_one_le_right hε0.le (one_le_pow₀ (by linarith))
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ P ^ 2)
      linarith
    have h3 : 2 * exp (-(√(P ^ 2 / 2000) * ℓ / 2)) * (7 * B) ≤ 14 * (q / P ^ 10) * B := by
      have := mul_le_mul_of_nonneg_right h1 hB
      linarith
    have h4 := mul_le_mul_of_nonneg_right hq10 hB
    have h5 : 0 ≤ q / P ^ 10 * B := by positivity
    linarith
  intro x hx
  have hqB : 0 ≤ q / P ^ 8 * B := by positivity
  rcases le_total x 2 with hx2 | hx2
  · exact (hnear x ⟨hx, hx2⟩).trans (le_mul_of_one_le_right hqB (by linarith))
  · obtain ⟨s1, -⟩ := frame_hot_step h R (x₁ := 2) (by linarith)
    have h1 := s1 (V := 3 * P ^ 2 * B) (by positivity)
      (fun z hz => (hcoarse z (by linarith)).2) x hx2
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (by linarith)
    · have h2 := hnear 2 ⟨by linarith, le_rfl⟩
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · have h3 := mul_le_mul_of_nonneg_right hεq' hB
      have h4 := mul_le_mul_of_nonneg_right hq10 hB
      have h5 : 0 ≤ q / P ^ 10 * B := by positivity
      linarith

/-- **The temperature component beyond the hot cut**: `|v| ≤ V(1 + x)` for `x ≥ x_Z` as soon as
`|v(x_Z)| ≤ V` and `P^{−H−6}B ≤ V`. -/
theorem hot_temp (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B V : ℝ} (hu : |u s| ≤ B) (hv : |v s| ≤ B)
    (hsZ : s ≤ xZ) (hvZ : |v xZ| ≤ V) (hV : P ^ (-H) / P ^ 6 * B ≤ V) :
    ∀ x, xZ ≤ x → |v x| ≤ V * (1 + x) := by
  obtain ⟨-, -, -, -, -, hP, -, -, hq0, -, -⟩ := h.basic
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hP0 : 0 < P := by linarith
  have hfuel := hot_fuel h R hu hv
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hvZ
  obtain ⟨-, s2⟩ := frame_hot_step h R (x₁ := xZ) hsZ
  have hxZ1 : 1 ≤ xZ := h.hs.trans hsZ
  intro x hx
  have h1 := s2 (U := P ^ (-H) / P ^ 8 * B) (by positivity) hfuel x hx
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    exact hvZ.trans (le_mul_of_one_le_right hV0 (by linarith))
  · refine le_trans (le_of_eq ?_) hV
    field_simp

/-- **The gradients beyond the hot cut** (flux formula): `x|u'| ≤ P^{−H−6}B(1 + x)`,
`x|v'| ≤ 7V(1 + x)`. -/
theorem hot_grad (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B V : ℝ} (hu : |u s| ≤ B) (hv : |v s| ≤ B)
    (hsZ : s ≤ xZ) (hvZ : |v xZ| ≤ V) (hV : P ^ (-H) / P ^ 6 * B ≤ V) :
    ∀ x, xZ ≤ x → x * |u' x| ≤ P ^ (-H) / P ^ 6 * B * (1 + x) ∧ x * |v' x| ≤ 7 * V * (1 + x) := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, -, hq0, hq1, -⟩ := h.basic
  obtain ⟨e1, -, -, -, -, -⟩ := h.eps
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hε0 := h.hε0
  have ha := h.ha
  have hP0 : 0 < P := by linarith
  have hfuel := hot_fuel h R hu hv
  have htemp := hot_temp h R hu hv hsZ hvZ hV
  have hcoarse := hot_coarse h R hu hv
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hvZ
  have hxZ1 : 1 ≤ xZ := h.hs.trans hsZ
  have hεq := h.hε1
  obtain ⟨q, hq⟩ : ∃ q, q = P ^ (-H) := ⟨_, rfl⟩
  rw [← hq] at hq0 hq1 hεq hV hfuel ⊢
  have hq6 : P ^ 2 * (q / P ^ 8 * B) = q / P ^ 6 * B := by field_simp
  have hεP : ε * (P ^ 2 * B) ≤ q / P ^ 6 * B := by
    have h1 : ε * P ^ 2 ≤ q / P ^ 6 := by
      rw [le_div_iff₀ (by positivity)]
      calc ε * P ^ 2 * P ^ 6 = ε * P ^ 8 := by ring
        _ ≤ ε * P ^ 12 := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0.le
        _ ≤ q := hεq
    have := mul_le_mul_of_nonneg_right h1 hB
    linarith
  intro x hx
  have hx1 : 1 ≤ x := hxZ1.trans hx
  have hx0 : 0 < x := by linarith
  have hx0' : 0 ≤ x := hx0.le
  have hax : 50000 ≤ a * x := by
    have := mul_le_mul ha hx1 zero_le_one ha0.le
    linarith
  obtain ⟨c1, c2⟩ := R.contg hx0'
  have hW0 : 0 ≤ q / P ^ 6 * B := by positivity
  have hfrac : ∀ {K d : ℝ}, 0 < d →
      (0 * exp (-1 * (x - 0)) / 1 + K * (2 * (1 + x) * d / (a * x))) / d =
        2 * K * (1 + x) / (a * x) := by
    intro K d hd
    field_simp
    ring
  constructor
  · have hb := flux_deriv_bound (d := ν) (a := a) (κ' := 1) (α := 0) (x := x) (K₁ := 0)
      (K₂ := 6 * (q / P ^ 6 * B)) hν0 ha0 one_pos hx0 (by linarith [h.hν2]) c1 le_rfl
      (by positivity) (fun t ht => ?_) (R.fluxU x hx0')
    · rw [hfrac hν0, le_div_iff₀ (by positivity)] at hb
      have h1 : a * (x * |u' x|) ≤ a * (q / P ^ 6 * B * (1 + x)) := by
        have h2 : 12 * (q / P ^ 6 * B * (1 + x)) ≤ a * (q / P ^ 6 * B * (1 + x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      exact le_of_mul_le_mul_left h1 ha0
    · have ht' : x ≤ t := ht
      have ht0 : 0 ≤ t := by linarith
      have htZ : xZ ≤ t := hx.trans ht'
      rw [zero_mul, zero_add]
      have f1 := hfuel t htZ
      have f2 := (hcoarse t (hsZ.trans htZ)).2
      obtain ⟨g1, g2⟩ := h.hE t ht0
      have g3 := (h.hF t ht0).1
      have g4 := h.hhot t (hsZ.trans htZ)
      have q1 : |(lam - μ + E t) * u t| ≤ 3 * P ^ 2 * (q / P ^ 8 * B * (1 + t)) := by
        rw [abs_mul]
        refine mul_le_mul ?_ f1 (abs_nonneg _) (by positivity)
        rw [abs_of_nonneg (by linarith [h.hμ1])]
        have r1 : 3 * a ≤ P ^ 2 := by
          have r2 : P * 1 ≤ P * P := mul_le_mul_of_nonneg_left (by linarith) hP0.le
          have r3 : P ^ 2 = P * P := by ring
          linarith [h.haP]
        linarith [h.hlam2, h.hμ0]
      have q2 : |F t * v t| ≤ ε * (3 * P ^ 2 * B * (1 + t)) := by
        rw [abs_mul, abs_of_nonneg g3]
        exact mul_le_mul g4 f2 (abs_nonneg _) hε0.le
      have q3 := abs_add_le ((lam - μ + E t) * u t) (F t * v t)
      have q4 : 3 * P ^ 2 * (q / P ^ 8 * B * (1 + t)) = 3 * (q / P ^ 6 * B) * (1 + t) := by
        rw [← hq6]; ring
      have q5 := mul_le_mul_of_nonneg_right hεP (by linarith : 0 ≤ 3 * (1 + t))
      linarith
  · have hb := flux_deriv_bound (d := 1) (a := a) (κ' := 1) (α := 0) (x := x) (K₁ := 0)
      (K₂ := (3 * a + 6) * V) one_pos ha0 one_pos hx0 (by linarith) c2 le_rfl
      (by positivity) (fun t ht => ?_) (R.fluxV x hx0')
    · rw [hfrac one_pos, le_div_iff₀ (by positivity)] at hb
      have h1 : a * (x * |v' x|) ≤ a * (7 * V * (1 + x)) := by
        have h2 : 2 * (3 * a + 6) * (V * (1 + x)) ≤ 7 * a * (V * (1 + x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      exact le_of_mul_le_mul_left h1 ha0
    · have ht' : x ≤ t := ht
      have ht0 : 0 ≤ t := by linarith
      have htZ : xZ ≤ t := hx.trans ht'
      rw [zero_mul, zero_add]
      have f1 := hfuel t htZ
      have f2 := htemp t htZ
      obtain ⟨g1, g2⟩ := h.hE t ht0
      have g3 := (h.hF t ht0).1
      have g4 := h.hhot t (hsZ.trans htZ)
      have q1 : |lam * v t| ≤ 3 * a * (V * (1 + t)) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul h.hlam2 f2 (abs_nonneg _) (by linarith)
      have q2 : |ν⁻¹ * E t * u t| ≤ 2 * (2 * P ^ 2) * (q / P ^ 8 * B * (1 + t)) := by
        rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg g1]
        exact mul_le_mul (mul_le_mul hL2 g2 g1 (by norm_num)) f1 (abs_nonneg _) (by positivity)
      have q3 : |ν⁻¹ * F t * v t| ≤ 2 * 1 * (V * (1 + t)) := by
        rw [abs_mul, abs_mul, abs_of_pos hL0, abs_of_nonneg g3]
        exact mul_le_mul (mul_le_mul hL2 (g4.trans e1) g3 (by norm_num)) f2 (abs_nonneg _)
          (by norm_num)
      have q4 : 2 * (2 * P ^ 2) * (q / P ^ 8 * B * (1 + t)) = 4 * (q / P ^ 6 * B) * (1 + t) := by
        rw [← hq6]; ring
      have q5 := mul_le_mul_of_nonneg_right hV (by linarith : 0 ≤ 4 * (1 + t))
      have q6 := abs_sub (lam * v t - ν⁻¹ * E t * u t) (ν⁻¹ * F t * v t)
      have q7 := abs_sub (lam * v t) (ν⁻¹ * E t * u t)
      linarith

/-! ### The strip -/

/-- **The gradients on the strip**: `|u'|, |v'| ≤ 27aPB + 630P²(x_Z − x_c)B` on `[x_c, x_Z]`. -/
theorem strip_grad (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : ColODE a ν lam μ E F u u' v v') {B : ℝ}
    (hB : ∀ x ∈ Icc xc xZ, |u x| ≤ B ∧ |v x| ≤ B) :
    ∀ x ∈ Icc xc xZ, |u' x| ≤ (27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B ∧
      |v' x| ≤ (27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B := by
  obtain ⟨ha0, hν0, hL0, hL1, hL2, hP, hlam, -, -, -, -⟩ := h.basic
  have hP0 : 0 < P := by linarith
  have hxc0 := h.hxc0
  intro x hx
  have hcZ : xc ≤ xZ := hx.1.trans hx.2
  obtain ⟨hu, hv⟩ := hB xc ⟨le_rfl, hcZ⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hu
  obtain ⟨d1, d2⟩ := cold_deriv h R hu hv xc ⟨by linarith, le_rfl⟩
  have hsub : Icc xc x ⊆ Icc xc xZ := Icc_subset_Icc_right hx.2
  have haP2 : 3 * a ≤ P ^ 2 := by
    have r2 : P * 1 ≤ P * P := mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have r3 : P ^ 2 = P * P := by ring
    linarith [h.haP]
  have key : ∀ {d : ℝ} {y' y2 : ℝ → ℝ}, 1 / 2 ≤ d → (∀ t, HasDerivAt y' (y2 t) t) →
      |y' xc| ≤ 9 * a * P * B →
      (∀ t ∈ Icc xc x, |y2 t - a * t / d * y' t| ≤ 210 * P ^ 2 * B) →
      |y' x| ≤ (27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B := by
    intro d y' y2 hd hdy h0 hb
    have hd0 : 0 < d := by linarith
    have g0 := gaussW_pos a d xc
    have gx := gaussW_pos a d x
    have h1 := (convex_Icc xc x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := gaussW a d xc * (210 * P ^ 2 * B)) (f := fun t => gaussW a d t * y' t)
      (fun t _ => (flux_hasDerivAt (a := a) (d := d) (hdy t)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussW_pos a d t)]
        exact mul_le_mul (gaussW_anti ha0.le hd0 (by linarith) ht.1) (hb t ht) (abs_nonneg _) g0.le)
      (⟨le_rfl, hx.1⟩ : xc ∈ Icc xc x) (⟨hx.1, le_rfl⟩ : x ∈ Icc xc x)
    beta_reduce at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - xc)] at h1
    have h2 : |gaussW a d x * y' x| ≤ |gaussW a d xc * y' xc| +
        gaussW a d xc * (210 * P ^ 2 * B) * (x - xc) := by
      have := abs_sub_abs_le_abs_sub (gaussW a d x * y' x) (gaussW a d xc * y' xc)
      linarith
    rw [abs_mul, abs_mul, abs_of_pos gx, abs_of_pos g0] at h2
    have h3 : gaussW a d xc ≤ 3 * gaussW a d x := by
      have e : gaussW a d xc = exp (a * (x ^ 2 - xc ^ 2) / (2 * d)) * gaussW a d x := by
        unfold gaussW
        rw [← exp_add]; congr 1; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ gx.le
      have h4 : a * (x ^ 2 - xc ^ 2) / (2 * d) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]
        have h5 : x ^ 2 - xc ^ 2 = (x - xc) * (x + xc) := by ring
        rw [h5]
        have h6 : (x - xc) * (x + xc) ≤ (xZ - xc) * (5 / 2) :=
          mul_le_mul (by linarith [hx.2]) (by linarith [hx.2, h.hxZ, h.hxc1])
            (by linarith [hx.1]) (by linarith)
        have h7 := mul_le_mul_of_nonneg_left h6 ha0.le
        linarith [h.hlen]
      refine (exp_le_exp.mpr h4).trans ?_
      linarith [exp_one_lt_d9]
    have h4 : gaussW a d x * |y' x| ≤
        gaussW a d x * ((27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B) := by
      have q1 : |y' xc| + 210 * P ^ 2 * B * (x - xc) ≤
          9 * a * P * B + 210 * P ^ 2 * B * (xZ - xc) :=
        add_le_add h0 (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
      have q0 : 0 ≤ 9 * a * P * B + 210 * P ^ 2 * B * (xZ - xc) := by
        have : 0 ≤ xZ - xc := by linarith
        positivity
      have q2 := mul_le_mul_of_nonneg_left q1 g0.le
      have q3 := mul_le_mul_of_nonneg_right h3 q0
      have q4 : gaussW a d xc * (|y' xc| + 210 * P ^ 2 * B * (x - xc)) =
          gaussW a d xc * |y' xc| + gaussW a d xc * (210 * P ^ 2 * B) * (x - xc) := by ring
      have q5 : 3 * gaussW a d x * (9 * a * P * B + 210 * P ^ 2 * B * (xZ - xc)) =
          gaussW a d x * ((27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B) := by ring
      linarith
    exact le_of_mul_le_mul_left h4 gx
  have hb : ∀ t ∈ Icc xc x, 0 ≤ t ∧ |u t| ≤ B ∧ |v t| ≤ B := fun t ht =>
    ⟨by linarith [ht.1], hB t (hsub ht)⟩
  constructor
  · refine key h.hν1 R.du' d1 fun t ht => ?_
    obtain ⟨t0, b1, b2⟩ := hb t ht
    obtain ⟨g1, g2⟩ := h.hE t t0
    obtain ⟨g3, g4⟩ := h.hF t t0
    have e : ν⁻¹ * (a * t * u' t + (lam - μ + E t) * u t + F t * v t) - a * t / ν * u' t =
        ν⁻¹ * ((lam - μ + E t) * u t + F t * v t) := by rw [div_eq_mul_inv]; ring
    rw [e, abs_mul, abs_of_pos hL0]
    have q1 : |(lam - μ + E t) * u t| ≤ 3 * P ^ 2 * B := by
      rw [abs_mul]
      refine mul_le_mul ?_ b1 (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by linarith [h.hμ1])]
      linarith [h.hlam2, h.hμ0]
    have q2 : |F t * v t| ≤ 100 * P ^ 2 * B := by
      rw [abs_mul, abs_of_nonneg g3]
      exact mul_le_mul g4 b2 (abs_nonneg _) (by positivity)
    have q3 := abs_add_le ((lam - μ + E t) * u t) (F t * v t)
    have q4 := mul_le_mul hL2 (q3.trans (add_le_add q1 q2)) (abs_nonneg _) (by norm_num)
    have q5 : 0 ≤ P ^ 2 * B := by positivity
    linarith
  · refine key (d := 1) (by norm_num) R.dv' d2 fun t ht => ?_
    obtain ⟨t0, b1, b2⟩ := hb t ht
    obtain ⟨g1, g2⟩ := h.hE t t0
    obtain ⟨g3, g4⟩ := h.hF t t0
    have e : a * t * v' t + lam * v t - ν⁻¹ * E t * u t - ν⁻¹ * F t * v t - a * t / 1 * v' t =
        lam * v t - ν⁻¹ * (E t * u t + F t * v t) := by ring
    rw [e]
    have q1 : |lam * v t| ≤ P ^ 2 * B := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (h.hlam2.trans haP2) b2 (abs_nonneg _) (by positivity)
    have q2 : |E t * u t| ≤ 2 * P ^ 2 * B := by
      rw [abs_mul, abs_of_nonneg g1]
      exact mul_le_mul g2 b1 (abs_nonneg _) (by positivity)
    have q3 : |F t * v t| ≤ 100 * P ^ 2 * B := by
      rw [abs_mul, abs_of_nonneg g3]
      exact mul_le_mul g4 b2 (abs_nonneg _) (by positivity)
    have q4 : |ν⁻¹ * (E t * u t + F t * v t)| ≤ 2 * (2 * P ^ 2 * B + 100 * P ^ 2 * B) := by
      rw [abs_mul, abs_of_pos hL0]
      exact mul_le_mul hL2 ((abs_add_le _ _).trans (add_le_add q2 q3)) (abs_nonneg _) (by norm_num)
    have q5 := abs_sub (lam * v t) (ν⁻¹ * (E t * u t + F t * v t))
    have q6 : 0 ≤ P ^ 2 * B := by positivity
    linarith

end

end ThermoBlowup.FrameCol
