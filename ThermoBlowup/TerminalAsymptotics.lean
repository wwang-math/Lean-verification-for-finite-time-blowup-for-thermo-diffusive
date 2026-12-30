/-
# The asymptotic formula of Corollary `evo:terminal`

Corollary `evo:terminal` of the paper states that the terminal temperature satisfies, with
`U = log(1/|X|²)`,
`T_*(X)^ρ = U + (2/p) log U + 2 log log U + log[2ν(ρK_∞/p)²] + o(1)` and
`T_*(X) = U^{1/ρ} + o(1)` as `X → 0`.

Its proof has two parts.

* **PDE part.** Duhamel/heat-kernel estimates produce, along the matching sequence `s_r`,
  `T_*(X) = B_r^{1/ρ} + q_r^{-1}[2 log P_r + log(ν/2) - 2 log D - 𝒲_h(s_r) + o(1)]`, with
  `B_r = U + 2 log D + 𝒲_h(s_r)` and `q_r = ρ B_r^{1-1/ρ}`.
  This part is not formalized here.
* **Closing computation.** That expansion is converted into the stated formula. This needs
  the bracket to be bounded, `B_r/U → 1`, `β_r = ρ K(s_r) B_r^{1/p}`, `P_r ∼ β_r a_r` and
  `a_r ∼ (2/p) log B_r`.

This file formalizes the closing computation completely, along an arbitrary filter. In the
paper the filter is `X → 0`, and `tendsto_log_one_div_sq` shows that `U → ∞` there.

* `terminal_power_step`: raising to the power `ρ`.
* `terminal_expansion`: bookkeeping of the parameter asymptotics.
* `terminal_root`: taking the `ρ`-th root.
* `terminal_asymptotics`: everything combined.
-/
import ThermoBlowup.OriginRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Real Filter Topology Asymptotics

namespace ThermoBlowup

variable {α : Type*} {l : Filter α}

/-- `U = log(1/X²) → ∞` as `X → 0`, `X ≠ 0`. -/
lemma tendsto_log_one_div_sq : Tendsto (fun X : ℝ => log (1 / X ^ 2)) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun X : ℝ => X ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun X : ℝ => X ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with X hX
      have hX' : X ≠ 0 := hX
      exact even_two.pow_pos hX'
  have h2 : Tendsto (fun X : ℝ => 1 / X ^ 2) (𝓝[≠] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp h1).congr fun X => by simp [Function.comp, one_div]
  exact tendsto_log_atTop.comp h2

/-! ### Raising to the power `ρ` -/

/-- `(1 + t)^ρ = 1 + ρ t + o(t)` as `t → 0`. -/
lemma one_add_rpow_isLittleO (ρ : ℝ) :
    (fun t : ℝ => (1 + t) ^ ρ - 1 - t * ρ) =o[𝓝 0] fun t => t := by
  have h : HasDerivAt (fun t : ℝ => (1 + t) ^ ρ) ρ 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := ρ) (Or.inl (by norm_num))
    simpa using this
  have := h.isLittleO
  simpa using this

/-- **Raising to the power `ρ`** (the step "raising to the power `ρ` and using
`q_r = ρ B_r^{1-1/ρ}`" in the proof of Corollary `evo:terminal`). If
`T_* = B^{1/ρ} + ε/q` with `q = ρ B^{1-1/ρ}`, `B → ∞` and `ε` bounded, then
`T_*^ρ = B + ε + o(1)`. -/
theorem terminal_power_step {ρ : ℝ} (hρ : 0 < ρ) {B ε q Ts : α → ℝ}
    (hB : Tendsto B l atTop) (hε : ∃ C, ∀ᶠ i in l, |ε i| ≤ C)
    (hq : ∀ᶠ i in l, q i = ρ * B i ^ (1 - 1 / ρ))
    (hT : ∀ᶠ i in l, Ts i = B i ^ (1 / ρ) + ε i / q i) :
    Tendsto (fun i => Ts i ^ ρ - (B i + ε i)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hε
  set t : α → ℝ := fun i => ε i / (ρ * B i) with ht
  have hρB : Tendsto (fun i => ρ * B i) l atTop := hB.const_mul_atTop hρ
  have htlim : Tendsto t l (𝓝 0) := by
    have hinv : Tendsto (fun i => C / (ρ * B i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hρB
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hinv
    filter_upwards [hC, hB.eventually (eventually_gt_atTop 0)] with i hi hBi
    simp only [ht, Function.comp_apply, abs_div, abs_of_pos (mul_pos hρ hBi)]
    exact div_le_div_of_nonneg_right hi (mul_pos hρ hBi).le
  have hsmall := (one_add_rpow_isLittleO ρ).comp_tendsto htlim
  have hBO : (fun i => B i * t i) =O[l] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (C / ρ)
    filter_upwards [hC, hB.eventually (eventually_gt_atTop 0)] with i hi hBi
    simp only [ht, norm_one, mul_one, Real.norm_eq_abs]
    rw [show B i * (ε i / (ρ * B i)) = ε i / ρ by field_simp, abs_div, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right hi hρ.le
  have hprod : (fun i => B i * ((1 + t i) ^ ρ - 1 - t i * ρ)) =o[l] (fun _ => (1 : ℝ)) :=
    ((isBigO_refl B l).mul_isLittleO hsmall).trans_isBigO hBO
  have hlim : Tendsto (fun i => B i * ((1 + t i) ^ ρ - 1 - t i * ρ)) l (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp hprod
  refine hlim.congr' ?_
  filter_upwards [hq, hT, hB.eventually (eventually_gt_atTop 0),
    htlim.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with i hqi hTi hBi hti
  have hti' : -1 < t i := hti
  have hx : 0 < B i ^ (1 / ρ) := rpow_pos_of_pos hBi _
  have hy : 0 < B i ^ (1 - 1 / ρ) := rpow_pos_of_pos hBi _
  have hsplit : B i ^ (1 / ρ) * B i ^ (1 - 1 / ρ) = B i := by
    rw [← rpow_add hBi]; simp
  have e1 : Ts i = B i ^ (1 / ρ) * (1 + t i) := by
    rw [hTi, hqi]
    simp only [ht]
    set x := B i ^ (1 / ρ) with hxdef
    set y := B i ^ (1 - 1 / ρ) with hydef
    have hBne : B i ≠ 0 := hBi.ne'
    have e2 : ε i / (ρ * y) = x * (ε i / (ρ * B i)) := by
      rw [← hsplit]
      field_simp
    rw [e2]; ring
  have e3 : Ts i ^ ρ = B i * (1 + t i) ^ ρ := by
    rw [e1, mul_rpow hx.le (by linarith), ← rpow_mul hBi.le, one_div_mul_cancel hρ.ne', rpow_one]
  have e4 : B i * t i * ρ = ε i := by
    simp only [ht]; field_simp
  rw [e3]
  linear_combination (-1 : ℝ) * e4

/-! ### Bookkeeping of the parameter asymptotics -/

/-- `log log B - log log U → 0` when `U → ∞` and `B/U → 1`. -/
lemma loglog_sub_tendsto {U B : α → ℝ} (hU : Tendsto U l atTop)
    (hBU : Tendsto (fun i => B i / U i) l (𝓝 1)) :
    Tendsto (fun i => log (log (B i)) - log (log (U i))) l (𝓝 0) := by
  have hlogU : Tendsto (fun i => log (U i)) l atTop := tendsto_log_atTop.comp hU
  have h1 : Tendsto (fun i => log (B i / U i)) l (𝓝 0) := by
    simpa using hBU.log one_ne_zero
  have h2 : Tendsto (fun i => log (B i / U i) / log (U i)) l (𝓝 0) := h1.div_atTop hlogU
  have h3 : Tendsto (fun i => log (1 + log (B i / U i) / log (U i))) l (𝓝 0) := by
    simpa using (h2.const_add 1).log (by norm_num)
  refine h3.congr' ?_
  filter_upwards [hU.eventually (eventually_gt_atTop 2),
    hBU.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with i hUi hBi
  have hUpos : 0 < U i := by linarith
  have hBpos : 1 < B i := by
    have := (lt_div_iff₀ hUpos).mp hBi
    linarith
  have hlogU' : 0 < log (U i) := log_pos (by linarith)
  have hlogB : 0 < log (B i) := log_pos hBpos
  rw [log_div (by linarith) hUpos.ne']
  have : 1 + (log (B i) - log (U i)) / log (U i) = log (B i) / log (U i) := by
    field_simp; ring
  rw [this, log_div hlogB.ne' hlogU'.ne']

/-- **Parameter bookkeeping in Corollary `evo:terminal`.** Suppose `U → ∞`, `B/U → 1`,
`K → K_∞ > 0`, `β = ρ K B^{1/p}`, `P/(β a) → 1`, `a/((2/p) log B) → 1`, and
`S = U + 2 log P + log(ν/2) + o(1)`. Then
`S = U + (2/p) log U + 2 log log U + log[2ν(ρK_∞/p)²] + o(1)`. -/
theorem terminal_expansion {ρ p ν Kinf : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hν : 0 < ν)
    (hK : 0 < Kinf) {U B K β P a S : α → ℝ}
    (hU : Tendsto U l atTop)
    (hBU : Tendsto (fun i => B i / U i) l (𝓝 1))
    (hKlim : Tendsto K l (𝓝 Kinf))
    (hβ : ∀ᶠ i in l, β i = ρ * K i * B i ^ (1 / p))
    (hP : Tendsto (fun i => P i / (β i * a i)) l (𝓝 1))
    (ha : Tendsto (fun i => a i / (2 / p * log (B i))) l (𝓝 1))
    (hS : Tendsto (fun i => S i - (U i + 2 * log (P i) + log (ν / 2))) l (𝓝 0)) :
    Tendsto (fun i => S i - (U i + 2 / p * log (U i) + 2 * log (log (U i)) +
      log (2 * ν * (ρ * Kinf / p) ^ 2))) l (𝓝 0) := by
  have t1 : Tendsto (fun i => log (P i / (β i * a i))) l (𝓝 0) := by
    simpa using hP.log one_ne_zero
  have t2 : Tendsto (fun i => log (K i) - log Kinf) l (𝓝 0) := by
    simpa using (hKlim.log hK.ne').sub_const (log Kinf)
  have t3 : Tendsto (fun i => log (B i / U i)) l (𝓝 0) := by
    simpa using hBU.log one_ne_zero
  have t4 : Tendsto (fun i => log (a i / (2 / p * log (B i)))) l (𝓝 0) := by
    simpa using ha.log one_ne_zero
  have t5 := loglog_sub_tendsto hU hBU
  have hsum := (((((t1.const_mul 2).add (t2.const_mul 2)).add (t3.const_mul (2 / p))).add
    (t4.const_mul 2)).add (t5.const_mul 2)).add hS
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hU.eventually (eventually_gt_atTop 2),
    hBU.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    hKlim.eventually (lt_mem_nhds hK), hP.eventually (lt_mem_nhds one_pos),
    ha.eventually (lt_mem_nhds one_pos), hβ] with i hUi hBi hKi hPi hai hβi
  have hUpos : 0 < U i := by linarith
  have hBpos : 1 < B i := by
    have := (lt_div_iff₀ hUpos).mp hBi
    linarith
  have hB0 : 0 < B i := by linarith
  have hlogB : 0 < log (B i) := log_pos hBpos
  have hlogU : 0 < log (U i) := log_pos (by linarith)
  have hβpos : 0 < β i := by rw [hβi]; positivity
  have h2p : 0 < 2 / p * log (B i) := by positivity
  have hapos : 0 < a i := (div_pos_iff_of_pos_right h2p).mp hai
  have hβa : 0 < β i * a i := mul_pos hβpos hapos
  have hPpos : 0 < P i := (div_pos_iff_of_pos_right hβa).mp hPi
  -- logarithmic identities
  have l1 : log (P i / (β i * a i)) = log (P i) - log (β i) - log (a i) := by
    rw [log_div hPpos.ne' hβa.ne', log_mul hβpos.ne' hapos.ne']; ring
  have l2 : log (β i) = log ρ + log (K i) + 1 / p * log (B i) := by
    rw [hβi, log_mul (by positivity) (rpow_pos_of_pos hB0 _).ne', log_mul hρ.ne' hKi.ne',
      log_rpow hB0]
  have l3 : log (B i / U i) = log (B i) - log (U i) := log_div hB0.ne' hUpos.ne'
  have l4 : log (a i / (2 / p * log (B i))) = log (a i) - (log 2 - log p) - log (log (B i)) := by
    rw [log_div hapos.ne' h2p.ne', log_mul (by positivity) hlogB.ne', log_div (by norm_num) hp.ne']
    ring
  have l5 : log (2 * ν * (ρ * Kinf / p) ^ 2) =
      log 2 + log ν + 2 * (log ρ + log Kinf - log p) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hν.ne', log_pow,
      log_div (by positivity) hp.ne', log_mul hρ.ne' hK.ne']
    push_cast; ring
  have l6 : log (ν / 2) = log ν - log 2 := log_div hν.ne' (by norm_num)
  rw [l1, l3, l4, l5, l6, l2]
  ring

/-! ### Taking the root -/

/-- **Taking the root.** If `T_* ≥ 0` and
`T_*^ρ = U + c₁ log U + c₂ log log U + c₀ + o(1)` with `U → ∞` and `ρ > 1`, then
`T_* = U^{1/ρ} + o(1)`. -/
theorem terminal_root {ρ c₀ c₁ c₂ : ℝ} (hρ : 1 < ρ) {U Tst : α → ℝ} (hU : Tendsto U l atTop)
    (hT0 : ∀ᶠ i in l, 0 ≤ Tst i)
    (hexp : Tendsto (fun i => Tst i ^ ρ -
      (U i + c₁ * log (U i) + c₂ * log (log (U i)) + c₀)) l (𝓝 0)) :
    Tendsto (fun i => Tst i - U i ^ (1 / ρ)) l (𝓝 0) := by
  have hlogU : Tendsto (fun i => log (U i)) l atTop := tendsto_log_atTop.comp hU
  have hXB : ∀ᶠ i in l, |Tst i ^ ρ - U i| ≤ (|c₁| + |c₂| + 1) * log (U i) := by
    filter_upwards [hexp.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos),
      hU.eventually (eventually_gt_atTop (exp 1)),
      hlogU.eventually (eventually_ge_atTop (|c₀| + 1))] with i hi hUe hlog
    have hU0 : 0 < U i := lt_trans (exp_pos 1) hUe
    have hL1 : 1 < log (U i) := by
      rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hUe
    have hLL0 : 0 < log (log (U i)) := log_pos hL1
    have hLL : log (log (U i)) ≤ log (U i) :=
      (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1 : |c₁ * log (U i)| ≤ |c₁| * log (U i) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < log (U i))]
    have h2 : |c₂ * log (log (U i))| ≤ |c₂| * log (U i) := by
      rw [abs_mul, abs_of_pos hLL0]; exact mul_le_mul_of_nonneg_left hLL (abs_nonneg _)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    obtain ⟨hlo, hhi⟩ := hi
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self c₀, neg_abs_le c₀, abs_nonneg c₁, abs_nonneg c₂]
  have h := rpow_inv_sub_tendsto_zero hρ hU hXB
  refine h.congr' ?_
  filter_upwards [hT0] with i hi
  rw [← rpow_mul hi, mul_one_div_cancel (by linarith : ρ ≠ 0), rpow_one]

/-! ### The closing computation of Corollary `evo:terminal` -/

/-- **Corollary `evo:terminal`: the closing computation.**

The PDE part of the proof provides the following inputs along `X → 0` (here along any filter):

* `U → ∞`;
* `B_r = U + 2 log D + 𝒲_h`;
* `q_r = ρ B_r^{1-1/ρ}`;
* `T_* = B_r^{1/ρ} + q_r^{-1}[2 log P_r + log(ν/2) - 2 log D - 𝒲_h + o(1)]`, where
  `2 log P_r - 𝒲_h = O(1)`;
* the parameter asymptotics `B_r/U → 1`, `β_r = ρ K B_r^{1/p}`, `K → K_∞ > 0`,
  `P_r ∼ β_r a_r` and `a_r ∼ (2/p) log B_r`.

From these, both stated asymptotics follow:
`T_*^ρ = U + (2/p) log U + 2 log log U + log[2ν(ρK_∞/p)²] + o(1)` and
`T_* = U^{1/ρ} + o(1)`. -/
theorem terminal_asymptotics {ρ p ν Kinf D : ℝ} (hρ : 1 < ρ) (hp : 0 < p) (hν : 0 < ν)
    (hK : 0 < Kinf) {U B K β P a q W o Tst : α → ℝ}
    (hU : Tendsto U l atTop)
    (hB : ∀ᶠ i in l, B i = U i + 2 * log D + W i)
    (hq : ∀ᶠ i in l, q i = ρ * B i ^ (1 - 1 / ρ))
    (hT : ∀ᶠ i in l, Tst i = B i ^ (1 / ρ) +
      (2 * log (P i) + log (ν / 2) - 2 * log D - W i + o i) / q i)
    (ho : Tendsto o l (𝓝 0))
    (hbr : ∃ C, ∀ᶠ i in l, |2 * log (P i) - W i| ≤ C)
    (hT0 : ∀ᶠ i in l, 0 ≤ Tst i)
    (hBU : Tendsto (fun i => B i / U i) l (𝓝 1))
    (hKlim : Tendsto K l (𝓝 Kinf))
    (hβ : ∀ᶠ i in l, β i = ρ * K i * B i ^ (1 / p))
    (hP : Tendsto (fun i => P i / (β i * a i)) l (𝓝 1))
    (ha : Tendsto (fun i => a i / (2 / p * log (B i))) l (𝓝 1)) :
    Tendsto (fun i => Tst i ^ ρ - (U i + 2 / p * log (U i) + 2 * log (log (U i)) +
        log (2 * ν * (ρ * Kinf / p) ^ 2))) l (𝓝 0) ∧
      Tendsto (fun i => Tst i - U i ^ (1 / ρ)) l (𝓝 0) := by
  have hρ0 : 0 < ρ := by linarith
  -- `B → ∞`
  have hBlim : Tendsto B l atTop := by
    have h := Tendsto.pos_mul_atTop one_pos hBU hU
    refine h.congr' ?_
    filter_upwards [hU.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
  -- the bracket is bounded
  obtain ⟨C, hC⟩ := hbr
  have hε : ∃ C', ∀ᶠ i in l, |2 * log (P i) + log (ν / 2) - 2 * log D - W i + o i| ≤ C' := by
    refine ⟨C + |log (ν / 2)| + |2 * log D| + 1, ?_⟩
    filter_upwards [hC, ho.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)]
      with i hi hoi
    obtain ⟨hoi1, hoi2⟩ := hoi
    have e : 2 * log (P i) + log (ν / 2) - 2 * log D - W i + o i =
        (2 * log (P i) - W i) + log (ν / 2) - 2 * log D + o i := by ring
    rw [e]
    have := abs_le.mp hi
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log (ν / 2)), neg_abs_le (log (ν / 2)),
      le_abs_self (2 * log D), neg_abs_le (2 * log D)]
  have hpow := terminal_power_step hρ0 hBlim hε hq hT
  -- `T_*^ρ = U + 2 log P + log(ν/2) + o(1)`
  have hS : Tendsto (fun i => Tst i ^ ρ - (U i + 2 * log (P i) + log (ν / 2))) l (𝓝 0) := by
    have h := hpow.add ho
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hB] with i hBi
    rw [hBi]; ring
  have hexp := terminal_expansion hp hρ0 hν hK hU hBU hKlim hβ hP ha hS
  exact ⟨hexp, terminal_root (c₁ := 2 / p) (c₂ := 2) (c₀ := log (2 * ν * (ρ * Kinf / p) ^ 2))
    hρ hU hT0 hexp⟩

end ThermoBlowup
