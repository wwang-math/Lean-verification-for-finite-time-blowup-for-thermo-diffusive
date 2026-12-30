/-
# Corollary `outv4:scale`: the outer coefficient at `z = a^{3/2}`

> At the real sequence `z = a^{3/2}`, uniformly for `0 ≤ μ ≤ 1`,
> `c_out(a^{3/2}) = (1 − ν)/a + O_ν(a^{−3/2})`.

With `λ = z − a = a^{3/2} − a`, `Q_d = √(a² + 4dλ)` and `Δ = v_{+,ν} − v_{+,1}`:

* `outer_numerator_explicit`: the explicit numerator error of the proof of `outv4:theorem`,
  `|𝓔_N| ≤ 36te^{−t/48} + 3456aρ/t³ + 4/t` (`t = √(a² + ρ)`, `ρ = |λ|`);
* `Delta_three_halves`: `1 − ν − 27a^{−1/2} ≤ Δ ≤ 1 − ν` and `a ≤ Q₁ ≤ a + 2√a`;
* `cout_three_halves`: for `a ≥ a₀(ν)` and all solutions as in `outv4:theorem`,
  `|c_out(a^{3/2}) − (1 − ν)/a| ≤ 7·10⁵a^{−3/2}` (the constant is absolute; only the threshold
  depends on `ν`), and `cout_three_halves_exists` combines this with the existence of the
  solutions (`outer_cout_exists`).
-/
import ThermoBlowup.OuterNumerator
import ThermoBlowup.OuterRecessive
import ThermoBlowup.OuterExistence
import ThermoBlowup.TransitionParameter

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Numerator

variable {a d s : ℝ}

theorem outer_numerator_explicit {a ν μ : ℝ} {lam : ℂ} {g g1 g2 h h1 h2 : ℝ → ℂ}
    (ha : 25 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hsec96 : -(1 / 96 * ‖lam‖) ≤ lam.re) (hM : 248832 * a ≤ (1 - ν) * ‖lam‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = lam * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (lam - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1) :
    g 1 ≠ 0 ∧ h 1 ≠ 0 ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) - (rootV a ν lam 1 - rootV a 1 lam 1)‖ ≤
        36 * √(a ^ 2 + ‖lam‖) * Real.exp (-(√(a ^ 2 + ‖lam‖) / 48)) +
          3456 * a * ‖lam‖ / √(a ^ 2 + ‖lam‖) ^ 3 + 4 / √(a ^ 2 + ‖lam‖) := by
  have ha0 : 0 ≤ a := by linarith
  have hν : 0 < ν := by linarith
  have hνpos : 0 < 1 - ν := by linarith
  -- sizes of `λ` and `λ' = λ - μ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖lam‖ := ⟨_, rfl⟩
  have hρa : 248832 * a ≤ ρ := by
    rw [hρ]
    have : (1 - ν) * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hlam0 : lam ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hρ; linarith
  have hμn : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
  have hl1 : ρ - 1 ≤ ‖lam - μ‖ := by
    have := norm_sub_norm_le lam (μ : ℂ); rw [hμn] at this; linarith
  have hl2 : ‖lam - μ‖ ≤ ρ + 1 := by
    have := norm_sub_le lam (μ : ℂ); rw [hμn] at this; linarith
  have hl0 : lam - μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl1; linarith
  have hsec96' : -(1 / 96 * ρ) ≤ lam.re := by rw [hρ]; exact hsec96
  have hsec : -(1 / 48 * ‖lam‖) ≤ lam.re := by rw [← hρ]; linarith
  have hsec' : -(1 / 48 * ‖lam - μ‖) ≤ (lam - μ).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have hl8 : 8 * a + 4 * 0 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hl8' : 8 * a + 4 * 0 ≤ ‖lam - μ‖ := by linarith
  -- the two even solutions in the form of `riccati_even_root`
  have hodeg' : ∀ x ∈ Icc (0 : ℝ) 1, ((1 : ℝ) : ℂ) * g2 x + (a * x : ℝ) * g1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * g x = lam * g x := by
    intro x hx; have := hodeg x hx
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hodeh' : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x -
      (((fun _ : ℝ => (0 : ℝ)) x : ℝ) : ℂ) * h x = (lam - μ) * h x := by
    intro x hx; have := hodeh x hx
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]; exact this
  have hr1 := riccati_even_root (E := fun _ => 0) (ε := 0) one_pos ha0 (by norm_num) (by norm_num)
    hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeg'
    hneug hg0
  have hrν := riccati_even_root (E := fun _ => 0) (ε := 0) hν ha0 (by norm_num) (by norm_num)
    hsec' hl0 hl8' hh hh1 hhc hh1c continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hodeh'
    hneuh hh0
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨(hr1 1 h1mem).1, (hrν 1 h1mem).1, ?_⟩
  -- the restarted estimates
  obtain ⟨q1, hq1⟩ : ∃ q, q = √(((a * (1 / 2)) ^ 2 + 4 * 1 * ‖lam‖) / 2) := ⟨_, rfl⟩
  obtain ⟨qν, hqν⟩ : ∃ q, q = √(((a * (1 / 2)) ^ 2 + 4 * ν * ‖lam - μ‖) / 2) := ⟨_, rfl⟩
  have hR1 := riccati_even_restart (E := fun _ => 0) (ε := 0) (X := 1) one_pos ha0 (by norm_num)
    (by norm_num) hsec hlam0 hl8 hg hg1 hgc hg1c continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) hodeg' hneug hg0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hq1
  have hRν := riccati_even_restart (E := fun _ => 0) (ε := 0) (X := 1) hν ha0 (by norm_num)
    (by norm_num) hsec' hl0 hl8' hh hh1 hhc hh1c continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) hodeh' hneuh hh0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hqν
  -- the scale `t = √(a² + ρ)`
  obtain ⟨t, ht⟩ : ∃ t, t = √(a ^ 2 + ρ) := ⟨_, rfl⟩
  have hρ00 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have ht2 : t ^ 2 = a ^ 2 + ρ := by rw [ht]; exact Real.sq_sqrt (add_nonneg (sq_nonneg a) hρ00)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hat : a ≤ t := (sq_le_sq₀ ha0 ht0).mp (by rw [ht2]; linarith)
  have htpos : 0 < t := by linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hQup : ∀ (d : ℝ) (l : ℂ) (x : ℝ), 0 < d → d ≤ 1 → -(1 / 48 * ‖l‖) ≤ l.re →
      ‖l‖ ≤ 2 * ρ → x ∈ Icc (0 : ℝ) 1 → ‖rootQ a d l x‖ ≤ 3 * t :=
    fun d l x hd hd1 hsl hl hx => outer_Q_upper ha0 hd hd1 hsl hl hx ht2 ht0
  have hQlo : ∀ (d : ℝ) (l : ℂ), 1 / 2 ≤ d → -(1 / 48 * ‖l‖) ≤ l.re → ρ / 2 ≤ ‖l‖ →
      t / 2 ≤ ‖rootQ a d l 1‖ :=
    fun d l hd hsl hl => outer_Q_lower hd hsl hl ht2 ht0
  have hqlo : ∀ (d L q : ℝ), 1 / 2 ≤ d → ρ / 2 ≤ L → q = √(((a * (1 / 2)) ^ 2 + 4 * d * L) / 2) →
      t / 3 ≤ q :=
    fun d L q hd hL hq => outer_q_lower hd hL hρ0 hq ht2 ht0
  have hρ2 : ρ / 2 ≤ ρ - 1 := by linarith
  have hlam2 : ‖lam‖ ≤ 2 * ρ := by rw [← hρ]; linarith
  have hlam2' : ‖lam - μ‖ ≤ 2 * ρ := by linarith
  have hlamh : ρ / 2 ≤ ‖lam‖ := by rw [← hρ]; linarith
  have hlamh' : ρ / 2 ≤ ‖lam - μ‖ := by linarith
  have hq1t := hqlo 1 ‖lam‖ q1 (by norm_num) hlamh hq1
  have hqνt := hqlo ν ‖lam - μ‖ qν hν0 hlamh' hqν
  -- the pieces
  have hX1a := restart_exp_piece one_pos le_rfl ht0 (norm_nonneg _) (hr1 (1 / 2) hhalf).2.1
    (hQup 1 lam (1 / 2) one_pos le_rfl hsec hlam2 hhalf) hq1t
  have hX1b := restart_exp_piece hν hν1.le ht0 (norm_nonneg _) (hrν (1 / 2) hhalf).2.1
    (hQup ν (lam - μ) (1 / 2) hν hν1.le hsec' hlam2' hhalf) hqνt
  have hX2a := restart_poly_piece ha0 one_pos le_rfl (norm_nonneg _) hlam2 htpos hq1t
  have hX2b := restart_poly_piece ha0 hν hν1.le (norm_nonneg _) hlam2' htpos hqνt
  have hshift := rootV_shift (a := a) hν (by norm_num) (by norm_num) hsec' hsec hl0 1
  have hX3 : 4 * ‖(lam - μ) - lam‖ / (‖rootQ a ν (lam - μ) 1‖ + ‖rootQ a ν lam 1‖) ≤ 4 / t := by
    have hn : ‖(lam - μ) - lam‖ = μ := by
      rw [show (lam - μ) - lam = -(μ : ℂ) by ring, norm_neg, hμn]
    rw [hn]
    have k1 := hQlo ν (lam - μ) hν0 hsec' hlamh'
    have k2 := hQlo ν lam hν0 hsec hlamh
    calc 4 * μ / (‖rootQ a ν (lam - μ) 1‖ + ‖rootQ a ν lam 1‖) ≤ 4 * 1 / (t / 2 + t / 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)
      _ = 4 / t := by field_simp; ring
  have hΔ := Delta_norm_lower (a := a) (s := 1 / 48) ha0 hν0 hν1 (by norm_num) (by norm_num)
    hsec hlam0
  have hΔ' : (1 - ν) * ρ ^ 2 / (12 * t ^ 3) ≤ ‖rootV a ν lam 1 - rootV a 1 lam 1‖ := by
    refine le_trans ?_ hΔ
    have k1 := hQup 1 lam 1 one_pos le_rfl hsec hlam2 h1mem
    have k2 := hQup ν lam 1 hν hν1.le hsec hlam2 h1mem
    rw [← hρ]
    have hden : (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) ≤ (6 * t) * (4 * t) * (4 * t) := by
      have e1 : ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ ≤ 6 * t := by linarith
      have e2 : a + ‖rootQ a ν lam 1‖ ≤ 4 * t := by linarith
      have e3 : a + ‖rootQ a 1 lam 1‖ ≤ 4 * t := by linarith
      have p1 : 0 ≤ ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ := by positivity
      have p2 : 0 ≤ a + ‖rootQ a ν lam 1‖ := by positivity
      have p3 : 0 ≤ a + ‖rootQ a 1 lam 1‖ := by positivity
      exact mul_le_mul (mul_le_mul e1 e2 p2 (by positivity)) e3 p3 (by positivity)
    have hdenpos : 0 < (‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖) * (a + ‖rootQ a ν lam 1‖) *
        (a + ‖rootQ a 1 lam 1‖) := by
      have hQ1p : 0 < ‖rootQ a 1 lam 1‖ :=
        lt_of_lt_of_le (half_pos htpos) (hQlo 1 lam (by norm_num) hsec hlamh)
      have p1 : 0 < ‖rootQ a 1 lam 1‖ + ‖rootQ a ν lam 1‖ := by
        have := norm_nonneg (rootQ a ν lam 1); linarith
      have p2 : 0 < a + ‖rootQ a ν lam 1‖ := by
        have := hQlo ν lam hν0 hsec hlamh; linarith [half_pos htpos]
      have p3 : 0 < a + ‖rootQ a 1 lam 1‖ := by linarith
      exact mul_pos (mul_pos p1 p2) p3
    have hnum0 : 0 ≤ 8 * (1 - ν) * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hνpos.le) (sq_nonneg ρ)
    calc (1 - ν) * ρ ^ 2 / (12 * t ^ 3) = 8 * (1 - ν) * ρ ^ 2 / ((6 * t) * (4 * t) * (4 * t)) := by
          field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 hdenpos hden
  -- the decomposition `𝓔_N = e_ν(1) - e₁(1) + (shift)`
  have hdec : (h1 1 / h 1 - g1 1 / g 1) - (rootV a ν lam 1 - rootV a 1 lam 1) =
      (h1 1 / h 1 - rootV a ν (lam - μ) 1) - (g1 1 / g 1 - rootV a 1 lam 1) +
        (rootV a ν (lam - μ) 1 - rootV a ν lam 1) := by ring
  rw [hdec]
  have htri := norm_add_le ((h1 1 / h 1 - rootV a ν (lam - μ) 1) - (g1 1 / g 1 - rootV a 1 lam 1))
    (rootV a ν (lam - μ) 1 - rootV a ν lam 1)
  have htri2 := norm_sub_le (h1 1 / h 1 - rootV a ν (lam - μ) 1) (g1 1 / g 1 - rootV a 1 lam 1)
  -- the explicit assembly
  have hR1' : ‖g1 1 / g 1 - rootV a 1 lam 1‖ ≤
      12 * t / 1 * Real.exp (-(t / 48)) + 1728 * a * ρ / t ^ 3 := by
    refine hR1.trans ?_
    have := hX2a
    rw [← hρ] at this
    linarith
  have hRν' : ‖h1 1 / h 1 - rootV a ν (lam - μ) 1‖ ≤
      12 * t / ν * Real.exp (-(t / 48)) + 1728 * a * ρ / t ^ 3 := by
    refine hRν.trans ?_
    linarith
  have hν2 : 12 * t / ν ≤ 24 * t := by
    rw [div_le_iff₀ hν]
    have := mul_le_mul_of_nonneg_left hν0 (by linarith : (0 : ℝ) ≤ 24 * t)
    linarith
  have he := (Real.exp_pos (-(t / 48))).le
  have k2 := mul_le_mul_of_nonneg_right hν2 he
  have k1 : 12 * t / 1 * Real.exp (-(t / 48)) = 12 * t * Real.exp (-(t / 48)) := by ring
  rw [k1] at hR1'
  have hsh : ‖rootV a ν (lam - μ) 1 - rootV a ν lam 1‖ ≤ 4 / t := hshift.trans hX3
  rw [← hρ, ← ht]
  have e3 : 3456 * a * ρ / t ^ 3 = 1728 * a * ρ / t ^ 3 + 1728 * a * ρ / t ^ 3 := by ring
  rw [e3]
  linarith

end Numerator

/-! ### The real computation at `λ = a^{3/2} − a` -/

/-- For a real argument with nonnegative radicand, `Q = √(a²x² + 4dl)` is real. -/
lemma rootQ_real {a d l x : ℝ} (hw : 0 ≤ (a * x) ^ 2 + 4 * d * l) :
    rootQ a d (l : ℂ) x = ((√((a * x) ^ 2 + 4 * d * l) : ℝ) : ℂ) := by
  unfold rootQ rootW
  have e : (((a * x) ^ 2 : ℝ) : ℂ) + 4 * d * (l : ℂ) = (((a * x) ^ 2 + 4 * d * l : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hw,
    Real.sqrt_eq_rpow]
  norm_num

/-- `a ≤ √(a² + 4dl) ≤ a + 2d(s − 1)` for `l = a(s − 1) ≥ 0`, `a ≥ 0`, `d ≥ 0`. -/
lemma root_three_halves_bounds {a s d : ℝ} (ha : 0 ≤ a) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    a ≤ √(a ^ 2 + 4 * d * (a * (s - 1))) ∧
      √(a ^ 2 + 4 * d * (a * (s - 1))) ≤ a + 2 * d * (s - 1) := by
  have hl : 0 ≤ a * (s - 1) := mul_nonneg ha (by linarith)
  have h4 : 0 ≤ 4 * d * (a * (s - 1)) := by positivity
  constructor
  · calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ √(a ^ 2 + 4 * d * (a * (s - 1))) := Real.sqrt_le_sqrt (by linarith)
  · rw [Real.sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (2 * d * (s - 1))]

set_option maxHeartbeats 1000000 in
/-- **The transition numerator at `λ = a^{3/2} − a`**: with `s = √a ≥ 1`, `l = a(s − 1)`,
`Q_d = √(a² + 4dl)`, `V_d = (Q_d − a)/(2d)`, `Δ = V_ν − V₁`:
`1 − ν − 27/s ≤ Δ ≤ 1 − ν`. -/
lemma Delta_three_halves {a s ν : ℝ} (hs : 1 ≤ s) (has : a = s ^ 2) (hν0 : 1 / 2 ≤ ν)
    (hν1 : ν < 1) :
    1 - ν - 27 / s ≤
        (√(a ^ 2 + 4 * ν * (a * (s - 1))) - a) / (2 * ν) -
          (√(a ^ 2 + 4 * 1 * (a * (s - 1))) - a) / (2 * 1) ∧
      (√(a ^ 2 + 4 * ν * (a * (s - 1))) - a) / (2 * ν) -
          (√(a ^ 2 + 4 * 1 * (a * (s - 1))) - a) / (2 * 1) ≤ 1 - ν := by
  have ha : 0 ≤ a := by rw [has]; positivity
  have hs0 : 0 < s := by linarith
  have hν : 0 < ν := by linarith
  have hapos : 0 < a := by rw [has]; positivity
  obtain ⟨hQν1, hQν2⟩ := root_three_halves_bounds (d := ν) ha hs hν.le
  obtain ⟨hQ11, hQ12⟩ := root_three_halves_bounds (d := 1) ha hs zero_le_one
  have hl0 : 0 ≤ a * (s - 1) := mul_nonneg ha (by linarith)
  have hQνsq : √(a ^ 2 + 4 * ν * (a * (s - 1))) ^ 2 = a ^ 2 + 4 * ν * (a * (s - 1)) :=
    Real.sq_sqrt (by positivity)
  have hQ1sq : √(a ^ 2 + 4 * 1 * (a * (s - 1))) ^ 2 = a ^ 2 + 4 * 1 * (a * (s - 1)) :=
    Real.sq_sqrt (by positivity)
  generalize √(a ^ 2 + 4 * ν * (a * (s - 1))) = Qν at hQν1 hQν2 hQνsq ⊢
  generalize √(a ^ 2 + 4 * 1 * (a * (s - 1))) = Q1 at hQ11 hQ12 hQ1sq ⊢
  generalize hl : a * (s - 1) = l at hl0 hQνsq hQ1sq hQν2 hQ12 ⊢
  have hl2 : l ^ 2 = s ^ 4 * (s - 1) ^ 2 := by rw [← hl, has]; ring
  -- `V_d = 2l/(Q_d + a)`
  have hVν : (Qν - a) / (2 * ν) = 2 * l / (Qν + a) := by
    rw [div_eq_div_iff (by positivity) (by linarith)]
    linear_combination hQνsq
  have hV1 : (Q1 - a) / (2 * 1) = 2 * l / (Q1 + a) := by
    rw [div_eq_div_iff (by positivity) (by linarith)]
    linear_combination hQ1sq
  rw [hVν, hV1]
  -- `Δ = 8(1 − ν)l²/D`
  have hdiff : (Q1 - Qν) * (Q1 + Qν) = 4 * (1 - ν) * l := by
    linear_combination hQ1sq - hQνsq
  have p3 : 0 < Q1 + Qν := by linarith
  have p1 : 0 < Qν + a := by linarith
  have p2 : 0 < Q1 + a := by linarith
  have hD0 : 0 < (Q1 + Qν) * (Qν + a) * (Q1 + a) := mul_pos (mul_pos p3 p1) p2
  have hΔ : 2 * l / (Qν + a) - 2 * l / (Q1 + a) =
      8 * (1 - ν) * l ^ 2 / ((Q1 + Qν) * (Qν + a) * (Q1 + a)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith), div_eq_div_iff (mul_pos p1 p2).ne' hD0.ne']
    linear_combination (2 * l * (Qν + a) * (Q1 + a)) * hdiff
  rw [hΔ]
  set D := (Q1 + Qν) * (Qν + a) * (Q1 + a) with hD
  -- the bounds on `D`
  have hD1 : 8 * a ^ 3 ≤ D := by
    have h1 : 2 * a ≤ Q1 + Qν := by linarith
    have h2 : 2 * a ≤ Qν + a := by linarith
    have h3 : 2 * a ≤ Q1 + a := by linarith
    calc 8 * a ^ 3 = (2 * a) * (2 * a) * (2 * a) := by ring
      _ ≤ D := mul_le_mul (mul_le_mul h1 h2 (by positivity) p3.le) h3 (by positivity)
          (mul_pos p3 p1).le
  have hνs : 2 * ν * (s - 1) ≤ 2 * s := by nlinarith
  have hD2 : D ≤ 8 * (a + 2 * s) ^ 3 := by
    have h1 : Q1 + Qν ≤ 2 * (a + 2 * s) := by linarith
    have h2 : Qν + a ≤ 2 * (a + 2 * s) := by linarith
    have h3 : Q1 + a ≤ 2 * (a + 2 * s) := by linarith
    have p1 : 0 ≤ Q1 + Qν := by linarith
    have p2 : 0 ≤ Qν + a := by linarith
    have p3 : 0 ≤ Q1 + a := by linarith
    calc D ≤ (2 * (a + 2 * s)) * (2 * (a + 2 * s)) * (2 * (a + 2 * s)) :=
          mul_le_mul (mul_le_mul h1 h2 p2 (by positivity)) h3 p3 (by positivity)
      _ = 8 * (a + 2 * s) ^ 3 := by ring
  have hk : 8 * l ^ 2 ≤ 8 * a ^ 3 := by
    rw [hl2, has]
    have h1 : (s - 1) ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : s ^ 4 * (s - 1) ^ 2 ≤ s ^ 4 * s ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 8 * (s ^ 2) ^ 3 = 8 * (s ^ 4 * s ^ 2) := by ring
    rw [e]; linarith
  have hνp : 0 ≤ 1 - ν := by linarith
  constructor
  · -- lower bound
    rw [le_div_iff₀ hD0]
    set E := 8 * (a + 2 * s) ^ 3 - 8 * l ^ 2 with hE
    have hE0 : 0 ≤ E := by
      have hk2 : a ^ 3 ≤ (a + 2 * s) ^ 3 := pow_le_pow_left₀ ha (by linarith) 3
      rw [hE]; linarith
    have key : E * s ≤ 27 * (8 * a ^ 3) := by
      rw [hE, hl2, has]
      have e : (8 * (s ^ 2 + 2 * s) ^ 3 - 8 * (s ^ 4 * (s - 1) ^ 2)) * s =
          8 * s ^ 4 * (8 * s ^ 2 + 11 * s + 8) := by ring
      rw [e]
      have h1 : 8 * s ^ 2 + 11 * s + 8 ≤ 27 * s ^ 2 := by nlinarith
      have h2 : 0 ≤ 8 * s ^ 4 := by positivity
      calc 8 * s ^ 4 * (8 * s ^ 2 + 11 * s + 8) ≤ 8 * s ^ 4 * (27 * s ^ 2) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = 27 * (8 * (s ^ 2) ^ 3) := by ring
    have s1 : (1 - ν) * D ≤ (1 - ν) * (8 * l ^ 2 + E) :=
      mul_le_mul_of_nonneg_left (by rw [hE]; linarith) hνp
    have s2 : (1 - ν) * E ≤ E := mul_le_of_le_one_left hE0 (by linarith)
    have s3 : E ≤ 27 / s * D := by
      have h1 : E ≤ 27 * (8 * a ^ 3) / s := by rw [le_div_iff₀ hs0]; exact key
      have h2 : 27 * (8 * a ^ 3) / s ≤ 27 * D / s :=
        div_le_div_of_nonneg_right (by linarith) hs0.le
      have e : 27 * D / s = 27 / s * D := by ring
      linarith
    have e1 : (1 - ν - 27 / s) * D = (1 - ν) * D - 27 / s * D := by ring
    have e2 : (1 - ν) * (8 * l ^ 2 + E) = 8 * (1 - ν) * l ^ 2 + (1 - ν) * E := by ring
    rw [e1]
    linarith
  · -- upper bound
    rw [div_le_iff₀ hD0]
    have h1 : (1 - ν) * (8 * l ^ 2) ≤ (1 - ν) * D :=
      mul_le_mul_of_nonneg_left (by linarith) hνp
    have e : 8 * (1 - ν) * l ^ 2 = (1 - ν) * (8 * l ^ 2) := by ring
    linarith

/-- `t e^{−t/48} ≤ 4608/t` for `t > 0`. -/
lemma mul_exp_neg_div48_le_inv {t : ℝ} (ht : 0 < t) : t * exp (-(t / 48)) ≤ 4608 / t := by
  have h1 := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 48)
  have h2 : t ^ 2 / 4608 ≤ exp (t / 48) := by nlinarith [ht]
  have he : 0 < exp (t / 48) := exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he ht]
  nlinarith

/-- The numerator error at `λ = a^{3/2} − a`: with `s = √a ≥ 100`, `ρ = a(s − 1)`,
`t = √(a² + ρ)`: `36te^{−t/48} + 3456aρ/t³ + 4/t ≤ 5115/s`. -/
lemma numerator_error_three_halves {a s : ℝ} (hs : 100 ≤ s) (has : a = s ^ 2) :
    36 * √(a ^ 2 + a * (s - 1)) * exp (-(√(a ^ 2 + a * (s - 1)) / 48)) +
        3456 * a * (a * (s - 1)) / √(a ^ 2 + a * (s - 1)) ^ 3 + 4 / √(a ^ 2 + a * (s - 1)) ≤
      5115 / s := by
  have hs0 : 0 < s := by linarith
  have ha : 0 < a := by rw [has]; positivity
  have hρ : 0 ≤ a * (s - 1) := mul_nonneg ha.le (by linarith)
  set t := √(a ^ 2 + a * (s - 1)) with ht
  have hat : a ≤ t := by
    rw [ht]
    calc a = √(a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ ≤ √(a ^ 2 + a * (s - 1)) := Real.sqrt_le_sqrt (by linarith)
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  have h1 : 36 * t * exp (-(t / 48)) ≤ 36 * 4608 / a := by
    have := mul_exp_neg_div48_le_inv ht0
    have h2 : 4608 / t ≤ 4608 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
    calc 36 * t * exp (-(t / 48)) = 36 * (t * exp (-(t / 48))) := by ring
      _ ≤ 36 * (4608 / a) := by linarith
      _ = 36 * 4608 / a := by ring
  have h2 : 3456 * a * (a * (s - 1)) / t ^ 3 ≤ 3456 * s / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    have ht3 : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha.le hat 3
    have k : a * (s - 1) ≤ a * s := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have k2 : 3456 * a * (a * (s - 1)) * a ≤ 3456 * a * (a * s) * a := by
      have := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ 3456 * a)
      nlinarith
    calc 3456 * a * (a * (s - 1)) * a ≤ 3456 * a * (a * s) * a := k2
      _ = 3456 * s * a ^ 3 := by ring
      _ ≤ 3456 * s * t ^ 3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
  have h3 : 4 / t ≤ 4 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
  have hsum : 36 * 4608 / a + 3456 * s / a + 4 / a ≤ 5115 / s := by
    rw [has]
    have e : 36 * 4608 / s ^ 2 + 3456 * s / s ^ 2 + 4 / s ^ 2 = (165892 / s + 3456) / s := by
      field_simp; ring
    rw [e, div_le_div_iff_of_pos_right hs0]
    have : 165892 / s ≤ 1659 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **Corollary `outv4:scale`, the outer coefficient at `z = a^{3/2}`**: for fixed
`ν ∈ [1/2, 1)` there is `a₀` such that for `a ≥ a₀` and `0 ≤ μ ≤ 1`, with `λ = a^{3/2} − a` and
any solutions as in Theorem `outv4:theorem` (`g = g₁`, `h = g_ν` even with `g(0) = 1`, `g'(0) = 0`,
and `g₋` recessive on `[1, ∞)`), `c_out = (V_ν(1) − V₁(1))/(V₁(1) − U(1))` satisfies
`|c_out(a^{3/2}) − (1 − ν)/a| ≤ 20000a^{−3/2}`. -/
theorem cout_three_halves {ν : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) :
    ∃ a₀ : ℝ, ∀ a, a₀ ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
    ∀ {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ},
      (∀ x, HasDerivAt g (g1 x) x) → (∀ x, HasDerivAt g1 (g2 x) x) → Continuous g →
      Continuous g1 →
      (∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = ((a * √a - a : ℝ) : ℂ) * g x) →
      g1 0 = 0 → g 0 = 1 →
      (∀ x, HasDerivAt h (h1 x) x) → (∀ x, HasDerivAt h1 (h2 x) x) → Continuous h →
      Continuous h1 →
      (∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x =
        (((a * √a - a : ℝ) : ℂ) - μ) * h x) → h1 0 = 0 → h 0 = 1 →
      (∀ x, HasDerivAt gm (gm1 x) x) → (∀ x, HasDerivAt gm1 (gm2 x) x) → Continuous gm →
      Continuous gm1 →
      (∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = ((a * √a - a : ℝ) : ℂ) * gm x) →
      (∀ x, 1 ≤ x → gm x ≠ 0) →
      Tendsto (fun x => gm1 x / gm x - rootVm a ((a * √a - a : ℝ) : ℂ) x) atTop (𝓝 0) →
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1) - (((1 - ν) / a : ℝ) : ℂ)‖ ≤
        20000 * a ^ (-(3 : ℝ) / 2) := by
  refine ⟨(1 + 248832 / (1 - ν)) ^ 2 + 10000, fun a ha μ hμ0 hμ1 g g1 g2 h h1 h2 gm gm1 gm2
    hg hg1 hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem hmnz
    hmlim => ?_⟩
  have hνp : 0 < 1 - ν := by linarith
  have hν : 0 < ν := by linarith
  have hK : 0 ≤ 248832 / (1 - ν) := by positivity
  have ha1 : 10000 ≤ a := by nlinarith [sq_nonneg (1 + 248832 / (1 - ν))]
  have ha0 : 0 < a := by linarith
  set s := √a with hs
  have has : a = s ^ 2 := (Real.sq_sqrt ha0.le).symm
  have hsK : 1 + 248832 / (1 - ν) ≤ s := by
    rw [hs]
    calc 1 + 248832 / (1 - ν) = √((1 + 248832 / (1 - ν)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ √a := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + 248832 / (1 - ν))])
  have hs100 : 100 ≤ s := by
    rw [hs]
    calc (100 : ℝ) = √(100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √a := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  -- the argument `λ`
  have hlamv : a * s - a = a * (s - 1) := by ring
  have hρ0 : 0 ≤ a * (s - 1) := mul_nonneg ha0.le (by linarith)
  have hlamn : ‖((a * s - a : ℝ) : ℂ)‖ = a * (s - 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, hlamv, abs_of_nonneg hρ0]
  have hlamre : (((a * s - a : ℝ) : ℂ)).re = a * (s - 1) := by
    rw [Complex.ofReal_re, hlamv]
  have hsec96 : -(1 / 96 * ‖((a * s - a : ℝ) : ℂ)‖) ≤ (((a * s - a : ℝ) : ℂ)).re := by
    rw [hlamn, hlamre]; nlinarith
  have hsec48 : -(1 / 48 * ‖((a * s - a : ℝ) : ℂ)‖) ≤ (((a * s - a : ℝ) : ℂ)).re := by
    rw [hlamn, hlamre]; nlinarith
  have hM : 248832 * a ≤ (1 - ν) * ‖((a * s - a : ℝ) : ℂ)‖ := by
    rw [hlamn]
    have h1 : 248832 ≤ (1 - ν) * (s - 1) := by
      have : 248832 / (1 - ν) ≤ s - 1 := by linarith
      rw [div_le_iff₀ hνp] at this; linarith
    nlinarith
  have hM96 : 96 * a ≤ ‖((a * s - a : ℝ) : ℂ)‖ := by
    rw [hlamn]; nlinarith
  -- the numerator and the denominator
  obtain ⟨-, -, hN⟩ := outer_numerator_explicit (by linarith) hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1
    hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0
  have hD := outer_denominator_error (by linarith) hsec48 hM96 hg hg1 hgc hg1c hodeg hneug hg0
    hm hm1 hmc hm1c hodem hmnz hmlim
  rw [hlamn] at hN
  have hX := numerator_error_three_halves hs100 has
  -- the real values of the roots
  have hrad : ∀ d : ℝ, 0 ≤ d → 0 ≤ (a * 1) ^ 2 + 4 * d * (a * s - a) := by
    intro d hd; rw [hlamv]; positivity
  have hQ : ∀ d : ℝ, 0 ≤ d → rootQ a d ((a * s - a : ℝ) : ℂ) 1 =
      ((√(a ^ 2 + 4 * d * (a * (s - 1))) : ℝ) : ℂ) := by
    intro d hd
    rw [rootQ_real (hrad d hd)]
    congr 2; ring
  have hV : ∀ d : ℝ, 0 < d → rootV a d ((a * s - a : ℝ) : ℂ) 1 =
      (((√(a ^ 2 + 4 * d * (a * (s - 1))) - a) / (2 * d) : ℝ) : ℂ) := by
    intro d hd
    unfold rootV
    rw [hQ d hd.le]
    push_cast; ring
  obtain ⟨hΔ1, hΔ2⟩ := Delta_three_halves (hs := by linarith) has hν0 hν1
  obtain ⟨hQ11, hQ12⟩ := root_three_halves_bounds (d := 1) ha0.le (by linarith : (1 : ℝ) ≤ s)
    zero_le_one
  set Δr := (√(a ^ 2 + 4 * ν * (a * (s - 1))) - a) / (2 * ν) -
    (√(a ^ 2 + 4 * 1 * (a * (s - 1))) - a) / (2 * 1) with hΔr
  set Q1r := √(a ^ 2 + 4 * 1 * (a * (s - 1))) with hQ1r
  have hVdiff : rootV a ν ((a * s - a : ℝ) : ℂ) 1 - rootV a 1 ((a * s - a : ℝ) : ℂ) 1 =
      ((Δr : ℝ) : ℂ) := by
    rw [hV ν hν, hV 1 one_pos, hΔr]; push_cast; ring
  have hQ1c : rootQ a 1 ((a * s - a : ℝ) : ℂ) 1 = ((Q1r : ℝ) : ℂ) := hQ 1 zero_le_one
  rw [hVdiff] at hN
  rw [hQ1c] at hD
  generalize h1 1 / h 1 - g1 1 / g 1 = N at hN ⊢
  generalize g1 1 / g 1 - gm1 1 / gm 1 = Dn at hD ⊢
  -- `‖N − (1 − ν)‖ ≤ 5142/s`
  have hN1 : ‖N - ((1 - ν : ℝ) : ℂ)‖ ≤ 5142 / s := by
    have e : N - ((1 - ν : ℝ) : ℂ) = (N - ((Δr : ℝ) : ℂ)) + (((Δr - (1 - ν) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [e]
    have h1 := norm_add_le (N - ((Δr : ℝ) : ℂ)) (((Δr - (1 - ν) : ℝ)) : ℂ)
    have h2 : ‖(((Δr - (1 - ν) : ℝ)) : ℂ)‖ ≤ 27 / s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h3 : 5115 / s + 27 / s = 5142 / s := by ring
    linarith
  -- `‖Dn − a‖ ≤ 13s` and `‖Dn‖ ≥ a/2`
  have hD1 : ‖Dn - ((a : ℝ) : ℂ)‖ ≤ 13 * s := by
    have e : Dn - ((a : ℝ) : ℂ) = (Dn - ((Q1r : ℝ) : ℂ)) + (((Q1r - a : ℝ)) : ℂ) := by
      push_cast; ring
    rw [e]
    have h1 := norm_add_le (Dn - ((Q1r : ℝ) : ℂ)) (((Q1r - a : ℝ)) : ℂ)
    have h2 : ‖(((Q1r - a : ℝ)) : ℂ)‖ ≤ 2 * s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith
  have hDn : a / 2 ≤ ‖Dn‖ := by
    have h1 := norm_sub_norm_le ((a : ℝ) : ℂ) Dn
    have h2 : ‖((a : ℝ) : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h3 : ‖((a : ℝ) : ℂ) - Dn‖ = ‖Dn - ((a : ℝ) : ℂ)‖ := norm_sub_rev _ _
    have h26 : 26 * s ≤ a := by rw [has]; nlinarith
    linarith
  have hDn0 : Dn ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hDn; linarith
  -- the final estimate
  set c : ℝ := (1 - ν) / a with hc
  have hca : (c : ℂ) * ((a : ℝ) : ℂ) = ((1 - ν : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hc, div_mul_cancel₀ _ ha0.ne']
  have e0 : N - (c : ℂ) * Dn = (N - ((1 - ν : ℝ) : ℂ)) - (c : ℂ) * (Dn - ((a : ℝ) : ℂ)) := by
    linear_combination -hca
  have e1 : N / Dn - (c : ℂ) = (N - (c : ℂ) * Dn) / Dn := by
    rw [sub_div, mul_div_assoc, div_self hDn0, mul_one]
  rw [e1, e0, norm_div]
  have hc0 : 0 ≤ c := div_nonneg hνp.le ha0.le
  have hc1 : c ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hnum : ‖(N - ((1 - ν : ℝ) : ℂ)) - (c : ℂ) * (Dn - ((a : ℝ) : ℂ))‖ ≤ 5155 / s := by
    have h1 := norm_sub_le (N - ((1 - ν : ℝ) : ℂ)) ((c : ℂ) * (Dn - ((a : ℝ) : ℂ)))
    have h2 : ‖(c : ℂ) * (Dn - ((a : ℝ) : ℂ))‖ ≤ 13 / s := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      calc c * ‖Dn - ((a : ℝ) : ℂ)‖ ≤ (1 / a) * (13 * s) :=
            mul_le_mul hc1 hD1 (norm_nonneg _) (by positivity)
        _ = 13 / s := by rw [has]; field_simp
    have h3 : 5142 / s + 13 / s = 5155 / s := by ring
    linarith
  have hpow : a ^ (-(3 : ℝ) / 2) = 1 / (a * s) := by
    rw [show (-(3 : ℝ) / 2) = -(1 + 1 / 2) by ring, Real.rpow_neg ha0.le,
      Real.rpow_add ha0, Real.rpow_one, ← Real.sqrt_eq_rpow, ← hs, one_div]
  rw [hpow]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖Dn‖)]
  calc ‖(N - ((1 - ν : ℝ) : ℂ)) - (c : ℂ) * (Dn - ((a : ℝ) : ℂ))‖ ≤ 5155 / s := hnum
    _ ≤ 20000 * (1 / (a * s)) * (a / 2) := by
        rw [show 20000 * (1 / (a * s)) * (a / 2) = 10000 / s by field_simp; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hs0.le
    _ ≤ 20000 * (1 / (a * s)) * ‖Dn‖ := mul_le_mul_of_nonneg_left hDn (by positivity)

/-- **Corollary `outv4:scale`, with the solutions**: for fixed `ν ∈ [1/2, 1)`, for all large `a`
and `0 ≤ μ ≤ 1` the solutions of Theorem `outv4:theorem` at `λ = a^{3/2} − a` exist, and for every
choice of them `|c_out(a^{3/2}) − (1 − ν)/a| ≤ 20000a^{−3/2}`. -/
theorem cout_three_halves_exists {ν : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) :
    ∃ a₀ : ℝ, ∀ a, a₀ ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
    ∃ g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ,
      ((∀ x, HasDerivAt g (g1 x) x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = ((a * √a - a : ℝ) : ℂ) * g x) ∧
        g1 0 = 0 ∧ g 0 = 1) ∧
      ((∀ x, HasDerivAt h (h1 x) x) ∧ (∀ x, HasDerivAt h1 (h2 x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x =
          (((a * √a - a : ℝ) : ℂ) - μ) * h x) ∧ h1 0 = 0 ∧ h 0 = 1) ∧
      ((∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = ((a * √a - a : ℝ) : ℂ) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧
        Tendsto (fun x => gm1 x / gm x - rootVm a ((a * √a - a : ℝ) : ℂ) x) atTop (𝓝 0)) ∧
      ‖(h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1) - (((1 - ν) / a : ℝ) : ℂ)‖ ≤
        20000 * a ^ (-(3 : ℝ) / 2) := by
  obtain ⟨a₀, H⟩ := cout_three_halves hν0 hν1
  refine ⟨max a₀ ((1 + 248832 / (1 - ν)) ^ 2 + 10000), fun a ha μ hμ0 hμ1 => ?_⟩
  have ha₀ : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha1 : (1 + 248832 / (1 - ν)) ^ 2 + 10000 ≤ a := le_trans (le_max_right _ _) ha
  have hνp : 0 < 1 - ν := by linarith
  have hK : 0 ≤ 248832 / (1 - ν) := by positivity
  have ha10 : 10000 ≤ a := by nlinarith [sq_nonneg (1 + 248832 / (1 - ν))]
  have ha0 : 0 < a := by linarith
  set s := √a with hs
  have has : a = s ^ 2 := (Real.sq_sqrt ha0.le).symm
  have hsK : 1 + 248832 / (1 - ν) ≤ s := by
    rw [hs]
    calc 1 + 248832 / (1 - ν) = √((1 + 248832 / (1 - ν)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ √a := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + 248832 / (1 - ν))])
  have hlamv : a * s - a = a * (s - 1) := by ring
  have hρ0 : 0 ≤ a * (s - 1) := mul_nonneg ha0.le (by linarith)
  have hlamn : ‖((a * s - a : ℝ) : ℂ)‖ = a * (s - 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, hlamv, abs_of_nonneg hρ0]
  have hlamre : (((a * s - a : ℝ) : ℂ)).re = a * (s - 1) := by
    rw [Complex.ofReal_re, hlamv]
  have hsec96 : -(1 / 96 * ‖((a * s - a : ℝ) : ℂ)‖) ≤ (((a * s - a : ℝ) : ℂ)).re := by
    rw [hlamn, hlamre]; nlinarith
  have hM : 248832 * a ≤ (1 - ν) * ‖((a * s - a : ℝ) : ℂ)‖ := by
    rw [hlamn]
    have h1 : 248832 ≤ (1 - ν) * (s - 1) := by
      have : 248832 / (1 - ν) ≤ s - 1 := by linarith
      rw [div_le_iff₀ hνp] at this; linarith
    nlinarith
  obtain ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg, hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, -, -, -⟩ :=
    outer_cout_exists (by linarith) hν0 hν1 hμ0 hμ1 hsec96 hM
  refine ⟨g, g1, g2, h, h1, h2, gm, gm1, gm2, ⟨hg, hg1, hodeg, hneug, hg0⟩,
    ⟨hh, hh1, hodeh, hneuh, hh0⟩, ⟨hm, hm1, hodem, hmnz, hmlim⟩, ?_⟩
  exact H a ha₀ μ hμ0 hμ1 hg hg1 (continuous_iff_continuousAt.2 fun x => (hg x).continuousAt)
    (continuous_iff_continuousAt.2 fun x => (hg1 x).continuousAt) hodeg hneug hg0 hh hh1
    (continuous_iff_continuousAt.2 fun x => (hh x).continuousAt)
    (continuous_iff_continuousAt.2 fun x => (hh1 x).continuousAt) hodeh hneuh hh0 hm hm1
    (continuous_iff_continuousAt.2 fun x => (hm x).continuousAt)
    (continuous_iff_continuousAt.2 fun x => (hm1 x).continuousAt) hodem (fun x _ => hmnz x) hmlim

/-! ### The complex transition coefficient and its limits -/

/-- `S_d(w) = (1 + 4dw)^{1/2}` (principal root). -/
noncomputable def sqrtC (d : ℝ) (w : ℂ) : ℂ := (1 + 4 * (d : ℂ) * w) ^ (2⁻¹ : ℂ)

/-- The complex scale-free transition coefficient `Φ_ν(w) = ((S_ν − 1)/(2ν) − (S₁ − 1)/2)/S₁`. -/
noncomputable def ctrC (ν : ℝ) (w : ℂ) : ℂ :=
  ((sqrtC ν w - 1) / (2 * (ν : ℂ)) - (sqrtC 1 w - 1) / 2) / sqrtC 1 w

lemma sqrtC_sq (d : ℝ) (w : ℂ) : sqrtC d w ^ 2 = 1 + 4 * (d : ℂ) * w := by
  unfold sqrtC
  exact Complex.cpow_ofNat_inv_pow _ 2

/-- For `Re(1 + 4dw) > 0` the root has positive real part. -/
lemma sqrtC_re_pos {d : ℝ} {w : ℂ} (h : 0 < (1 + 4 * (d : ℂ) * w).re) : 0 < (sqrtC d w).re := by
  have hz : (1 + 4 * (d : ℂ) * w) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at h; exact lt_irrefl _ h
  unfold sqrtC
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have harg : |Complex.arg (1 + 4 * (d : ℂ) * w)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  have him : (Complex.log (1 + 4 * (d : ℂ) * w) * (2⁻¹ : ℂ)).im =
      Complex.arg (1 + 4 * (d : ℂ) * w) / 2 := by
    rw [Complex.mul_im, Complex.log_im, Complex.log_re]
    norm_num; ring
  rw [him]
  rw [abs_lt] at harg
  constructor <;> linarith [Real.pi_pos]

/-- **The transition parameter is `λ/a²`, for complex `λ`**: with `Q_d = (a² + 4dλ)^{1/2}`,
`Q_d = aS_d(λ/a²)` and `Δ/Q₁ = Φ_ν(λ/a²)`. -/
lemma rootQ_scaling {a d : ℝ} (ha : 0 < a) (lam : ℂ) :
    rootQ a d lam 1 = (a : ℂ) * sqrtC d (lam / (a : ℂ) ^ 2) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  unfold rootQ rootW sqrtC
  have e : (((a * 1) ^ 2 : ℝ) : ℂ) + 4 * d * lam =
      (a : ℂ) ^ 2 * (1 + 4 * (d : ℂ) * (lam / (a : ℂ) ^ 2)) := by
    push_cast; field_simp
  rw [e]
  have harg : Complex.arg ((a : ℂ) ^ 2) = 0 := by
    rw [← Complex.ofReal_pow]; exact Complex.arg_ofReal_of_nonneg (by positivity)
  rw [Complex.mul_cpow (by rw [harg, zero_add]; exact Complex.arg_mem_Ioc _)]
  congr 1
  exact Complex.sq_cpow_two_inv (by simpa using ha)

theorem ctr_scaling_complex {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (lam : ℂ) :
    (rootV a ν lam 1 - rootV a 1 lam 1) / rootQ a 1 lam 1 = ctrC ν (lam / (a : ℂ) ^ 2) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
  unfold rootV ctrC
  rw [rootQ_scaling ha, rootQ_scaling ha]
  generalize lam / (a : ℂ) ^ 2 = w
  by_cases hS : sqrtC 1 w = 0
  · simp [hS]
  · push_cast
    field_simp
    ring

set_option maxHeartbeats 2000000 in
/-- **The small-`λ/a²` limit, for complex `w`**: `Φ_ν(w)/w² → 1 − ν` as `w → 0` in `ℂ`
(that is, `c_tr ~ (1 − ν)λ²/a⁴` for `|λ| ≪ a²`). -/
theorem ctrC_small {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun w => ctrC ν w / w ^ 2) (𝓝[≠] 0) (𝓝 ((1 - ν : ℝ) : ℂ)) := by
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
  have hS : ∀ d : ℝ, ContinuousAt (sqrtC d) 0 := by
    intro d
    unfold sqrtC
    have h1 : ContinuousAt (fun w : ℂ => 1 + 4 * (d : ℂ) * w) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    refine h1.cpow continuousAt_const ?_
    rw [Complex.mem_slitPlane_iff]
    left
    simp
  have hS0 : ∀ d : ℝ, sqrtC d 0 = 1 := by intro d; simp [sqrtC]
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ, D = fun w => sqrtC 1 w * ((sqrtC 1 w + sqrtC ν w) *
      (1 + sqrtC ν w) * (1 + sqrtC 1 w)) := ⟨_, rfl⟩
  have hDc : ContinuousAt D 0 := by
    rw [hD]
    exact (hS 1).mul ((((hS 1).add (hS ν)).mul (continuousAt_const.add (hS ν))).mul
      (continuousAt_const.add (hS 1)))
  have hD0 : D 0 = 8 := by
    rw [hD]; simp only [hS0]; norm_num
  have hlim : Tendsto (fun w => 8 * ((1 - ν : ℝ) : ℂ) / D w) (𝓝 0) (𝓝 ((1 - ν : ℝ) : ℂ)) := by
    have h := (tendsto_const_nhds (x := 8 * ((1 - ν : ℝ) : ℂ)) (f := 𝓝 (0 : ℂ))).div
      hDc.tendsto (by rw [hD0]; norm_num)
    rw [hD0] at h
    convert h using 2
    ring
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  -- near `0`, all the roots have positive real part
  have hre1 : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (1 + 4 * ((1 : ℝ) : ℂ) * w).re := by
    have hc : ContinuousAt (fun w : ℂ => (1 + 4 * ((1 : ℝ) : ℂ) * w).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    exact hc.eventually (lt_mem_nhds (by simp))
  have hreν : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (1 + 4 * (ν : ℂ) * w).re := by
    have hc : ContinuousAt (fun w : ℂ => (1 + 4 * (ν : ℂ) * w).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    exact hc.eventually (lt_mem_nhds (by simp))
  filter_upwards [nhdsWithin_le_nhds hre1, nhdsWithin_le_nhds hreν, self_mem_nhdsWithin]
    with w h1 hν' hw
  have hw0 : w ≠ 0 := hw
  have p1 := sqrtC_re_pos h1
  have pν := sqrtC_re_pos hν'
  have ne_of_re : ∀ z : ℂ, 0 < z.re → z ≠ 0 := fun z hz h0 => by
    rw [h0, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have n1 : sqrtC 1 w ≠ 0 := ne_of_re _ p1
  have n2 : 1 + sqrtC 1 w ≠ 0 := ne_of_re _ (by rw [Complex.add_re, Complex.one_re]; linarith)
  have n3 : 1 + sqrtC ν w ≠ 0 := ne_of_re _ (by rw [Complex.add_re, Complex.one_re]; linarith)
  have n4 : sqrtC 1 w + sqrtC ν w ≠ 0 := ne_of_re _ (by rw [Complex.add_re]; linarith)
  have hsq1 : sqrtC 1 w ^ 2 = 1 ^ 2 + 4 * w := by rw [sqrtC_sq]; push_cast; ring
  have hsqν : sqrtC ν w ^ 2 = 1 ^ 2 + 4 * (ν : ℂ) * w := by rw [sqrtC_sq]; ring
  have e1 := delta_formula (𝕜 := ℂ) (a := 1) (ν := (ν : ℂ)) (lam := w) (Q₁ := sqrtC 1 w)
    (Qν := sqrtC ν w) hsq1 hsqν hν0 n2 n3 n4
  have e2 : ctrC ν w = 8 * (1 - (ν : ℂ)) * w ^ 2 / D w := by
    unfold ctrC
    rw [e1, div_div, hD]
    ring
  have hDw : D w ≠ 0 := by
    rw [hD]
    exact mul_ne_zero n1 (mul_ne_zero (mul_ne_zero n4 n3) n2)
  rw [e2]
  push_cast
  field_simp

/-- **The large-`λ/a²` limit, for complex `w`**: `Φ_ν(w) → (ν^{−1/2} − 1)/2` as `|w| → ∞` with
`Re w ≥ −1/8` (this half-plane contains `λ/a²` for every `λ` of Theorem `outv4:theorem` once
`a` is large). -/
theorem ctrC_large {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ∀ ε > 0, ∃ R : ℝ, ∀ w : ℂ, -(1 / 8) ≤ w.re → R ≤ ‖w‖ →
      ‖ctrC ν w - (((1 / √ν - 1) / 2 : ℝ) : ℂ)‖ ≤ ε := by
  intro ε hε
  have hsν : 0 < √ν := Real.sqrt_pos.2 hν0
  -- choose `R` with `(1/√ν + 1/ν)/√(4R − 1) ≤ ε`
  set K := (1 - ν) / √ν / (2 * ν) + 1 / (2 * ν) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  refine ⟨1 + (K + 1) ^ 2 / ε ^ 2, fun w hwre hwR => ?_⟩
  have hR1 : 1 ≤ ‖w‖ := by
    have : 0 ≤ (K + 1) ^ 2 / ε ^ 2 := by positivity
    linarith
  -- the radicands
  have hre : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → 0 < (1 + 4 * (d : ℂ) * w).re := by
    intro d hd0 hd1
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    norm_num
    nlinarith
  have hz1 := hre 1 zero_le_one le_rfl
  have hzν := hre ν hν0.le hν1
  set F1 := sqrtC 1 w with hF1
  set Fν := sqrtC ν w with hFν
  have hF1sq : F1 ^ 2 = 1 + 4 * w := by rw [hF1, sqrtC_sq]; push_cast; ring
  have hFνsq : Fν ^ 2 = 1 + 4 * (ν : ℂ) * w := sqrtC_sq ν w
  have hp1 : 0 < F1.re := sqrtC_re_pos hz1
  have hpν : 0 < Fν.re := sqrtC_re_pos hzν
  have hF1ne : F1 ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hp1; exact lt_irrefl _ hp1
  -- `|F₁|² = |1 + 4w| ≥ 4|w| − 1`
  have hnF1 : 4 * ‖w‖ - 1 ≤ ‖F1‖ ^ 2 := by
    rw [← norm_pow, hF1sq]
    have := norm_sub_norm_le (4 * w) (-1 : ℂ)
    rw [sub_neg_eq_add, add_comm] at this
    simp only [norm_mul, norm_neg, norm_one] at this
    norm_num at this
    linarith
  have h4R : (K + 1) ^ 2 / ε ^ 2 ≤ 4 * ‖w‖ - 1 := by
    have : 0 ≤ (K + 1) ^ 2 / ε ^ 2 := by positivity
    linarith
  have hF1big : (K + 1) / ε ≤ ‖F1‖ := by
    have h1 : ((K + 1) / ε) ^ 2 ≤ ‖F1‖ ^ 2 := by rw [div_pow]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 h1
  have hF1pos : 0 < ‖F1‖ := norm_pos_iff.2 hF1ne
  -- the ratio `r = F_ν/F₁`
  set r := Fν / F1 with hr
  have hr2 : r ^ 2 - (ν : ℂ) = (1 - (ν : ℂ)) / F1 ^ 2 := by
    rw [hr, div_pow, hFνsq, hF1sq]
    have h1 : (1 + 4 * w) ≠ 0 := by rw [← hF1sq]; exact pow_ne_zero 2 hF1ne
    field_simp
    ring
  -- `Re r > 0`: the arguments of `F₁, F_ν` lie in `(−π/4, π/4)`
  have hrre : 0 < r.re := by
    have hz1' : (1 + 4 * ((1 : ℝ) : ℂ) * w) ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hz1; exact lt_irrefl _ hz1
    have hzν' : (1 + 4 * (ν : ℂ) * w) ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hzν; exact lt_irrefl _ hzν
    have harg1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz1)
    have hargν := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hzν)
    have e : r = Complex.exp ((Complex.log (1 + 4 * (ν : ℂ) * w) -
        Complex.log (1 + 4 * ((1 : ℝ) : ℂ) * w)) * 2⁻¹) := by
      rw [hr, hFν, hF1]
      unfold sqrtC
      rw [Complex.cpow_def_of_ne_zero hzν', Complex.cpow_def_of_ne_zero hz1', ← Complex.exp_sub]
      ring_nf
    rw [e, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    have him : ((Complex.log (1 + 4 * (ν : ℂ) * w) - Complex.log (1 + 4 * ((1 : ℝ) : ℂ) * w)) *
        2⁻¹).im = (Complex.arg (1 + 4 * (ν : ℂ) * w) - Complex.arg (1 + 4 * ((1 : ℝ) : ℂ) * w)) / 2 := by
      rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.log_im, Complex.log_im]
      norm_num; ring
    rw [him]
    rw [abs_lt] at harg1 hargν
    constructor <;> linarith [Real.pi_pos]
  -- `|r − √ν| ≤ |r² − ν|/√ν`
  have hrs : ‖r - (√ν : ℂ)‖ ≤ (1 - ν) / √ν / ‖F1‖ ^ 2 := by
    have hsum : √ν ≤ ‖r + (√ν : ℂ)‖ := by
      have h1 : (r + (√ν : ℂ)).re = r.re + √ν := by simp
      have h2 := Complex.re_le_norm (r + (√ν : ℂ))
      linarith
    have hprod : (r - (√ν : ℂ)) * (r + (√ν : ℂ)) = (1 - (ν : ℂ)) / F1 ^ 2 := by
      rw [← hr2]
      have : ((√ν : ℝ) : ℂ) ^ 2 = (ν : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hν0.le]
      linear_combination (-1 : ℂ) * this
    have hn : ‖(r - (√ν : ℂ))‖ * ‖r + (√ν : ℂ)‖ = (1 - ν) / ‖F1‖ ^ 2 := by
      rw [← norm_mul, hprod, norm_div, norm_pow]
      congr 1
      rw [show (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hpos : 0 < ‖r + (√ν : ℂ)‖ := lt_of_lt_of_le hsν hsum
    have e : ‖r - (√ν : ℂ)‖ = ((1 - ν) / ‖F1‖ ^ 2) / ‖r + (√ν : ℂ)‖ := by
      rw [← hn]; field_simp
    rw [e, show (1 - ν) / √ν / ‖F1‖ ^ 2 = ((1 - ν) / ‖F1‖ ^ 2) / √ν by ring]
    have h0 : 0 ≤ (1 - ν) / ‖F1‖ ^ 2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    exact div_le_div_of_nonneg_left h0 hsν hsum
  -- the coefficient
  have hctr : ctrC ν w - (((1 / √ν - 1) / 2 : ℝ) : ℂ) =
      (r - (√ν : ℂ)) / (2 * (ν : ℂ)) + (1 / 2 - 1 / (2 * (ν : ℂ))) / F1 := by
    have hν0' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν0.ne'
    have hsν' : ((√ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsν.ne'
    have hsq : ((√ν : ℝ) : ℂ) * ((√ν : ℝ) : ℂ) = (ν : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hν0.le]
    unfold ctrC
    rw [← hF1, ← hFν, hr]
    push_cast
    field_simp
    linear_combination F1 * hsq
  rw [hctr]
  have hν2 : 0 < 2 * ν := by linarith
  calc ‖(r - (√ν : ℂ)) / (2 * (ν : ℂ)) + (1 / 2 - 1 / (2 * (ν : ℂ))) / F1‖
      ≤ ‖(r - (√ν : ℂ)) / (2 * (ν : ℂ))‖ + ‖(1 / 2 - 1 / (2 * (ν : ℂ))) / F1‖ := norm_add_le _ _
    _ ≤ (1 - ν) / √ν / ‖F1‖ ^ 2 / (2 * ν) + 1 / (2 * ν) / ‖F1‖ := by
        apply add_le_add
        · rw [norm_div, show (2 * (ν : ℂ)) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν2]
          exact div_le_div_of_nonneg_right hrs hν2.le
        · rw [norm_div]
          apply div_le_div_of_nonneg_right _ (norm_nonneg _)
          rw [show (1 / 2 - 1 / (2 * (ν : ℂ))) = (((1 / 2 - 1 / (2 * ν)) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor
          · linarith
          · have : 1 / 2 ≤ 1 / (2 * ν) := by
              rw [div_le_div_iff₀ (by norm_num) hν2]; linarith
            linarith
    _ ≤ K / ‖F1‖ := by
        have hF11 : 1 ≤ ‖F1‖ := by
          have h3 : 3 ≤ ‖F1‖ ^ 2 := by linarith
          nlinarith [norm_nonneg F1]
        rw [hK]
        have h1 : (1 - ν) / √ν / ‖F1‖ ^ 2 / (2 * ν) ≤ (1 - ν) / √ν / (2 * ν) / ‖F1‖ := by
          have hX : 0 ≤ (1 - ν) / √ν / (2 * ν) := by
            have : 0 ≤ 1 - ν := by linarith
            positivity
          have e1 : (1 - ν) / √ν / ‖F1‖ ^ 2 / (2 * ν) = (1 - ν) / √ν / (2 * ν) / ‖F1‖ ^ 2 := by
            ring
          rw [e1]
          apply div_le_div_of_nonneg_left hX hF1pos
          nlinarith
        have e : ((1 - ν) / √ν / (2 * ν) + 1 / (2 * ν)) / ‖F1‖ =
            (1 - ν) / √ν / (2 * ν) / ‖F1‖ + 1 / (2 * ν) / ‖F1‖ := by ring
        rw [e]; linarith
    _ ≤ ε := by
        rw [div_le_iff₀ hF1pos]
        have := (div_le_iff₀ hε).1 hF1big
        nlinarith

end ThermoBlowup
