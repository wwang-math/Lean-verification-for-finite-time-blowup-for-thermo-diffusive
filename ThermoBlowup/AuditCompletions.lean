/-
Copyright (c) 2026. All rights reserved.

# Small completions found by the December 2026 audit

These complete the full statements of two results whose main estimates were already proved.
* **Lemma `directv4:tail-growth`**: the "in particular" bound on the whole half-line,
  `|u| + |v| + |u'| + |v'| ≤ C(1 + x)` for `x ≥ 0` (`tail_growth_stated`).
* **Lemma `uc8:strip` (a)**: the vector form for `Y ∈ ℝⁿ` with diagonal drift and a coupling
  matrix `𝖼` (`strip_deriv_bound_vec`).
-/
import ThermoBlowup.TailLocal
import ThermoBlowup.StripGrowth

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section TailGrowth

/-- On `x ≥ 1`: `x^{-3/2} ≤ 1`, `x^{1/2} ≤ 1 + x` and `x^{-1/2} ≤ 1`. -/
lemma tail_rpow_facts {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(3 / 2) : ℝ) ≤ 1 ∧ x ^ (1 / 2 : ℝ) ≤ 1 + x ∧ x ^ (-(1 / 2) : ℝ) ≤ 1 := by
  refine ⟨Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num), ?_,
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)⟩
  have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [Real.rpow_one] at h1
  linarith

/-- **Lemma `directv4:tail-growth`, as stated.** Let `a > 0`, `L > 1`, `|λ| ≤ a/16`; let `E`, `Ef`
be nonnegative with `E ≤ C_E(1 + x)^{-2}`, `Ef ≤ C_F(1 + x)^{-1}` for `x ≥ 1` (`Ef` continuous
there); let the real pair `(u, v)` be `C²` on `[0, ∞)` (continuous with continuous first
derivatives on `[0, ∞)`, twice differentiable on an open set containing `[1, ∞)`), lie in `L²(m)`,
`m = e^{-ax²/2}`, and solve the tail system for `x ≥ 1`. Then there are `R ≥ 1` and `C` with
`|u| ≤ Cx^{-3/2}`, `|v| ≤ Cx^{1/2}`, `|u'| + |v'| ≤ Cx^{-1/2}` for `x ≥ R`; in particular
`|u| + |v| + |u'| + |v'| ≤ C(1 + x)` on the whole half-line; and `mv' → 0`,
`m_ν(hu)' = m(u' + a(L - 1)xu) → 0`. -/
theorem tail_growth_stated {a L lam μ CE CF : ℝ} {E Ef u v : ℝ → ℝ} {U : Set ℝ}
    (ha : 0 < a) (hL : 1 < L) (hlam : |lam| ≤ a / 16)
    (hU : IsOpen U) (hIU : Ici 1 ⊆ U)
    (hu1 : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv v) x)
    (hEfc : ContinuousOn Ef (Ici 1))
    (hE0 : ∀ x ≥ 1, 0 ≤ E x) (hEf0 : ∀ x ≥ 1, 0 ≤ Ef x)
    (hE : ∀ x ≥ 1, E x * (1 + x) ^ 2 ≤ CE) (hEf : ∀ x ≥ 1, Ef x * (1 + x) ≤ CF)
    (hequ : ∀ x ≥ 1, deriv (deriv u) x + (L - 2) * a * x * deriv u x -
      (a * (L - 1) * (a * x ^ 2 - 1) + L * (lam - μ) + L * E x) * u x +
      L ^ 2 * E x * v x = 0)
    (heqv : ∀ x ≥ 1, deriv (deriv v) x - a * x * deriv v x - (lam - L * Ef x) * v x -
      Ef x * u x = 0)
    (hL2 : IntegrableOn (fun s => (u s ^ 2 + v s ^ 2) * gw a s) (Ioi 0))
    (hcu : ContinuousOn u (Ici 0)) (hcv : ContinuousOn v (Ici 0))
    (hcu' : ContinuousOn (deriv u) (Ici 0)) (hcv' : ContinuousOn (deriv v) (Ici 0)) :
    ∃ R ≥ 1, ∃ C, (∀ x ≥ R, |u x| ≤ C * x ^ (-(3 / 2) : ℝ) ∧ |v x| ≤ C * x ^ (1 / 2 : ℝ) ∧
        |deriv u x| + |deriv v x| ≤ C * x ^ (-(1 / 2) : ℝ)) ∧
      (∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ C * (1 + x)) ∧
      Tendsto (fun x => gw a x * deriv v x) atTop (𝓝 0) ∧
      Tendsto (fun x => gw a x * (deriv u x + a * (L - 1) * x * u x)) atTop (𝓝 0) := by
  obtain ⟨R, hR1, C, htail, hf1, hf2⟩ := tail_growth_full ha hL hlam hU hIU hu1 hu2 hv1 hv2 hEfc
    hE0 hEf0 hE hEf hequ heqv hL2
  have hR0 : 0 ≤ R := by linarith
  -- `C ≥ 0` from the bound on `|v|` at `R`
  have hC0 : 0 ≤ C := by
    have h := (htail R le_rfl).2.1
    have hp : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    by_contra hneg
    push Not at hneg
    have : C * R ^ (1 / 2 : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (v R)]
  -- the bound on the compact part `[0, R]`
  have hgc : ContinuousOn (fun x => |u x| + |v x| + |deriv u x| + |deriv v x|) (Icc 0 R) :=
    (((hcu.abs.add hcv.abs).add hcu'.abs).add hcv'.abs).mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn hgc
  set C' : ℝ := max B 0 + 3 * C with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨R, hR1, C', fun x hx => ?_, fun x hx => ?_, hf1, hf2⟩
  · -- the tail bounds with the larger constant
    obtain ⟨h1, h2, h3⟩ := htail x hx
    have hx0 : 0 < x := by linarith
    have hCC : C ≤ C' := by rw [hC']; have := le_max_right B 0; linarith
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_pos_of_pos hx0 _).le),
      h2.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_pos_of_pos hx0 _).le),
      h3.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_pos_of_pos hx0 _).le)⟩
  · rcases le_or_gt x R with hxR | hxR
    · have h := hB x ⟨hx, hxR⟩
      rw [Real.norm_eq_abs] at h
      have hnn : 0 ≤ |u x| + |v x| + |deriv u x| + |deriv v x| := by positivity
      rw [abs_of_nonneg hnn] at h
      have hBle : B ≤ max B 0 := le_max_left _ _
      have h1x : 1 ≤ 1 + x := by linarith
      calc |u x| + |v x| + |deriv u x| + |deriv v x| ≤ max B 0 := h.trans hBle
        _ ≤ C' := by rw [hC']; linarith
        _ = C' * 1 := (mul_one _).symm
        _ ≤ C' * (1 + x) := mul_le_mul_of_nonneg_left h1x hC'0
    · obtain ⟨h1, h2, h3⟩ := htail x hxR.le
      obtain ⟨r1, r2, r3⟩ := tail_rpow_facts (by linarith : (1 : ℝ) ≤ x)
      have e1 : |u x| ≤ C * (1 + x) := by
        have : C * x ^ (-(3 / 2) : ℝ) ≤ C * 1 := mul_le_mul_of_nonneg_left r1 hC0
        have h1x : C * 1 ≤ C * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hC0
        linarith
      have e2 : |v x| ≤ C * (1 + x) := h2.trans (mul_le_mul_of_nonneg_left r2 hC0)
      have e3 : |deriv u x| + |deriv v x| ≤ C * (1 + x) := by
        have : C * x ^ (-(1 / 2) : ℝ) ≤ C * 1 := mul_le_mul_of_nonneg_left r3 hC0
        have h1x : C * 1 ≤ C * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hC0
        linarith
      have hmax : 0 ≤ max B 0 * (1 + x) := mul_nonneg (le_max_right _ _) (by linarith)
      calc |u x| + |v x| + |deriv u x| + |deriv v x| ≤ 3 * C * (1 + x) := by linarith
        _ ≤ C' * (1 + x) := by rw [hC', add_mul]; linarith

end TailGrowth

section StripVec

/-- **Lemma `uc8:strip` (a), the vector form.** Let `Y : ℝ → ℝⁿ` (components `Y_i`) be `C²` on
`[η₀ - 1, η₀]` with `Y'' = 𝖻Y' + 𝖼Y + 𝖦`, `𝖻 = diag(b_i)` with `|b_i| ≤ b₀` and a coupling
matrix `𝖼(η)` of `ℓ^∞`-operator norm `max_i ∑_j |c_ij| ≤ c₀`. Then, in the sup norm,
`|Y'(η₀)| ≤ e^{2b₀}[(2 + c₀) sup|Y| + sup|𝖦|]`. -/
theorem strip_deriv_bound_vec {n : ℕ} {η₀ b₀ c₀ M Gs : ℝ} {Y Y' Y'' G : ℝ → Fin n → ℝ}
    {b : Fin n → ℝ → ℝ} {c : ℝ → Fin n → Fin n → ℝ} (hb : ∀ i, Continuous (b i))
    (hb0 : ∀ i, ∀ η ∈ Icc (η₀ - 1) η₀, |b i η| ≤ b₀)
    (hc0 : ∀ η ∈ Icc (η₀ - 1) η₀, ∀ i, ∑ j, |c η i j| ≤ c₀)
    (hYc : ∀ i, ContinuousOn (fun η => Y η i) (Icc (η₀ - 1) η₀))
    (hY : ∀ i, ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt (fun η => Y η i) (Y' η i) η)
    (hY' : ∀ i, ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt (fun η => Y' η i) (Y'' η i) η)
    (hode : ∀ i, ∀ η ∈ Ioc (η₀ - 1) η₀,
      Y'' η i = b i η * Y' η i + ∑ j, c η i j * Y η j + G η i)
    (hM : ∀ η ∈ Icc (η₀ - 1) η₀, ∀ i, |Y η i| ≤ M)
    (hG : ∀ η ∈ Icc (η₀ - 1) η₀, ∀ i, |G η i| ≤ Gs) :
    ∀ i, |Y' η₀ i| ≤ exp (2 * b₀) * ((2 + c₀) * M + Gs) := by
  intro i
  have hη₀ : η₀ ∈ Icc (η₀ - 1) η₀ := ⟨by linarith, le_rfl⟩
  -- the coupling term is a forcing of size `c₀M`
  have hF : ∀ η ∈ Icc (η₀ - 1) η₀, |∑ j, c η i j * Y η j + G η i| ≤ c₀ * M + Gs := by
    intro η hη
    have hsum : |∑ j, c η i j * Y η j| ≤ c₀ * M := by
      calc |∑ j, c η i j * Y η j| ≤ ∑ j, |c η i j * Y η j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |c η i j| * |Y η j| := by simp only [abs_mul]
        _ ≤ ∑ j, |c η i j| * M :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM η hη j) (abs_nonneg _)
        _ = (∑ j, |c η i j|) * M := by rw [Finset.sum_mul]
        _ ≤ c₀ * M := by
            have hM0 : 0 ≤ M := by
              rcases Nat.eq_zero_or_pos n with hn | hn
              · subst hn; exact i.elim0
              · exact le_trans (abs_nonneg _) (hM η hη i)
            exact mul_le_mul_of_nonneg_right (hc0 η hη i) hM0
    calc |∑ j, c η i j * Y η j + G η i| ≤ |∑ j, c η i j * Y η j| + |G η i| := abs_add_le _ _
      _ ≤ c₀ * M + Gs := add_le_add hsum (hG η hη i)
  have h := strip_deriv_bound (y := fun η => Y η i) (y' := fun η => Y' η i)
    (y'' := fun η => Y'' η i) (b := b i) (F := fun η => ∑ j, c η i j * Y η j + G η i)
    (M := M) (Fs := c₀ * M + Gs) (hb i) (hb0 i) (hYc i) (hY i) (hY' i)
    (fun η hη => by rw [hode i η hη]; ring) (fun η hη => hM η hη i) hF
  calc |Y' η₀ i| ≤ exp (2 * b₀) * (2 * M + (c₀ * M + Gs)) := h
    _ = exp (2 * b₀) * ((2 + c₀) * M + Gs) := by ring

end StripVec

end ThermoBlowup
