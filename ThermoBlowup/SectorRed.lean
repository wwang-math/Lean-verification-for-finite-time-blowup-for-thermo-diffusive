/-
# Task P (round 5), M1: the native data of the actual profile

Theorem `nativesectorv4:green` ends with: "For the actual profile the hypotheses hold after
increasing the fixed logarithmic cut; its physical scalar kernel obeys `𝔑_z = νPΦ̂_z`." For a
profile satisfying `DirectHyp` (the facts of the constructed family, `directHyp_family`) and `z` in
the sector `Re z ≥ −σ|z|` (`0 ≤ σ ≤ 1/96`), `|z| ≥ 196a²`, this file constructs the data; the
theorems for the actual profile are in `SectorRed2`:

* the facts of the true scale (`scale_facts`, `window_facts`, `cut_points`): `P ≥ 10⁸`,
  `log P ≥ a/3`, `0 ≤ μ ≤ 1`, and for `Z = 100 log P`: `Z + |c₀| ≤ P/4`, `2aZ ≤ P`, `160a ≤ P`,
  `b = x(−Z) ∈ [3/4, 1]`, `x(Z) ∈ [1, 5/4]`;
* `q_lower`, `hot_lower`: `E(x(t))/(νP²) ≥ 1/400` on `[20, P + c₀]` (`hH3i`) and
  `E(y) ≥ P²/(800(1 + y)²)` beyond `x(Z)` (`hH3i`, `hH3ii`);
* `epsE_le_one`: the cold smallness `ε_E = C_qP²e^{−100 log P} ≤ 1` for `C_q ≤ P`;
* `scalarAct`: the scalar data `V = μ − E(max x 0)` of the common operator (`ScalarData`);
* `nativeAct`: the native data `N : Native` with the true scale `P`, `a`, `ν`, `μ`, `z`,
  `q(η) = E(x(η))/(νP²)` (clipped at `x = 0`), the anchor `h = 20`, `c_h = 1/400`, a Robin
  coefficient `θ_c`, `c_θ = 3/32`;
* `cold_data`: the even cold solution (`EvenSol.exists`, `E` clipped beyond `b`) has no zero on
  `[0, 1]`, and `θ_c = (g_c'(b)/g_c(b) + ab/(2ν))/P` satisfies the `hθ` field with `c_θ = 3/32`
  and `|θ_c| ≤ 37√|z|/P` (`native_cold_size`, `native_robin_bound`).
-/
import ThermoBlowup.SectorFrame3
import ThermoBlowup.ActualB2
import ThermoBlowup.ColdRiccati
import ThermoBlowup.OuterExistence

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.SectorRed

open SectorGreen SectorGreen.Robin AgmonScalar SectorFrame CutIdent

/-! ### Numerical facts of the true scale -/

/-- `10⁵a⁶ ≤ e^{a/3}` for `a ≥ 400`. -/
lemma pow_six_le_exp {a : ℝ} (ha : 400 ≤ a) : 10 ^ 5 * a ^ 6 ≤ Real.exp (a / 3) := by
  have h := Real.pow_div_factorial_le_exp (a / 3) (by linarith) 18
  have hf : ((Nat.factorial 18 : ℕ) : ℝ) = 6402373705728000 := by norm_num [Nat.factorial]
  rw [hf] at h
  have ha6 : (0 : ℝ) < a ^ 6 := by positivity
  have h12 : (400 : ℝ) ^ 12 ≤ a ^ 12 := pow_le_pow_left₀ (by norm_num) ha 12
  have key : 10 ^ 5 * a ^ 6 ≤ (a / 3) ^ 18 / 6402373705728000 := by
    rw [le_div_iff₀ (by norm_num), div_pow]
    have e : (a ^ 18 : ℝ) = a ^ 12 * a ^ 6 := by ring
    rw [e]
    have h3 : (3 : ℝ) ^ 18 = 387420489 := by norm_num
    rw [h3]
    have : (10 ^ 5 * 6402373705728000 * 387420489 : ℝ) ≤ a ^ 12 := by
      have : (10 ^ 5 * 6402373705728000 * 387420489 : ℝ) ≤ 400 ^ 12 := by norm_num
      linarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- The facts of the true scale used below: `P ≥ 10⁸`, `log P ≥ a/3`, `0 ≤ μ ≤ 1`
(`μ ≤ 10⁵a⁶P^{−1/ν} ≤ 10⁵a⁶/P ≤ 1`). -/
lemma scale_facts {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (h : DirectHyp a ν μ P c₀ Cq E F f f') :
    10 ^ 8 ≤ P ∧ a / 3 ≤ Real.log P ∧ 0 ≤ μ ∧ μ ≤ 1 := by
  have ha := h.ha
  have hPe := h.hPa.1
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPe
  have hlog : a / 3 ≤ Real.log P := by
    rw [← Real.log_exp (a / 3)]; exact Real.log_le_log (Real.exp_pos _) hPe
  have hexp := pow_six_le_exp ha
  have hP1 : 1 ≤ P := le_trans (Real.one_le_exp (by linarith)) hPe
  have hν0 : 0 < ν := by linarith [h.hν1]
  obtain ⟨hμl, hμu⟩ := h.hμ
  have hrp : 0 < P ^ (-(1 / ν)) := Real.rpow_pos_of_pos hP0 _
  refine ⟨?_, hlog, ?_, ?_⟩
  · have h5 := Real.pow_div_factorial_le_exp (a / 3) (by linarith) 5
    have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf] at h5
    have : (10 : ℝ) ^ 8 ≤ (a / 3) ^ 5 / 120 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (400 / 3 : ℝ) ^ 5 ≤ (a / 3) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have h2 : (10 : ℝ) ^ 8 * 120 ≤ (400 / 3) ^ 5 := by norm_num
      linarith
    linarith
  · have : 0 ≤ P ^ (-(1 / ν)) / 10 ^ 5 := by positivity
    linarith
  · -- `P^{−1/ν} ≤ P^{−1}` since `1/ν ≥ 1`
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [h.hν2]
    have hr : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    rw [Real.rpow_neg_one] at hr
    have h6 : 10 ^ 5 * a ^ 6 ≤ P := hexp.trans hPe
    have ha6 : 0 ≤ 10 ^ 5 * a ^ 6 := by positivity
    have h7 : 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) ≤ 10 ^ 5 * a ^ 6 * P⁻¹ :=
      mul_le_mul_of_nonneg_left hr ha6
    have h8 : 10 ^ 5 * a ^ 6 * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP0]; exact h6
    linarith

/-- `log P ≤ 4P^{1/4}` and `(log P)² ≤ 16√P` for `P ≥ 1`. -/
lemma log_le_quarter {P : ℝ} (hP : 1 ≤ P) : Real.log P ≤ 4 * √(√P) ∧
    Real.log P ^ 2 ≤ 16 * √P := by
  have hP0 : 0 < P := by linarith
  have hs : 0 < √P := Real.sqrt_pos.mpr hP0
  have hss : 0 < √(√P) := Real.sqrt_pos.mpr hs
  have e : Real.log P = 4 * Real.log (√(√P)) := by
    have h1 : √(√P) ^ 4 = P := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hs.le, Real.sq_sqrt hP0.le]
    calc Real.log P = Real.log (√(√P) ^ 4) := by rw [h1]
      _ = 4 * Real.log (√(√P)) := by rw [Real.log_pow]; norm_num
  have h2 : Real.log (√(√P)) ≤ √(√P) - 1 := Real.log_le_sub_one_of_pos hss
  have h0 : 0 ≤ Real.log P := Real.log_nonneg hP
  have h1 : Real.log P ≤ 4 * √(√P) := by linarith
  refine ⟨h1, ?_⟩
  have h3 : Real.log P ^ 2 ≤ (4 * √(√P)) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (4 * √(√P)) ^ 2 = 16 * √P := by rw [mul_pow, Real.sq_sqrt hs.le]; norm_num
  linarith

/-- The window facts for `Z = 100 log P`: `Z + |c₀| ≤ P/4`, `200a log P ≤ P`, `160a ≤ P`,
`22 < Z`, for `P ≥ 10⁸`, `a/3 ≤ log P`, `|c₀| ≤ 2`. -/
lemma window_facts {a P c₀ : ℝ} (hP : 10 ^ 8 ≤ P) (hlog : a / 3 ≤ Real.log P)
    (ha : 0 ≤ a) (hc₀ : |c₀| ≤ 2) :
    100 * Real.log P + |c₀| ≤ P / 4 ∧ 2 * a * (100 * Real.log P) ≤ P ∧ 160 * a ≤ P ∧
      22 < 100 * Real.log P := by
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨hq, hq2⟩ := log_le_quarter hP1
  have hs : 10 ^ 4 ≤ √P := by
    rw [show (10 : ℝ) ^ 4 = √((10 ^ 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsP : √P * √P = P := Real.mul_self_sqrt (by linarith)
  have hss : √(√P) ≤ √P := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hl0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have ha3 : a ≤ 3 * Real.log P := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `100 log P + 2 ≤ 400√P ≤ P/4`
    nlinarith
  · -- `200a log P ≤ 600 log²P ≤ 9600√P ≤ P`
    have h1 : 2 * a * (100 * Real.log P) ≤ 600 * Real.log P ^ 2 := by nlinarith
    nlinarith
  · nlinarith
  · have : (8 : ℝ) / 3 ≤ Real.log P := by
      have h1 : Real.exp 3 ≤ 10 ^ 8 := by
        have := Real.exp_one_lt_d9
        calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 3
          _ ≤ 10 ^ 8 := by norm_num
      have h2 : 3 ≤ Real.log P := by
        rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) (h1.trans hP)
      linarith
    linarith

/-! ### The cold and hot facts of the profile -/

/-- The cold cut `b = x(−Z)` lies in `[3/4, 1]` and the hot cut `x(Z)` in `[1, 5/4]`
(`x(η) = 1 + (η − c₀)/P`, `Z + |c₀| ≤ P/4`, `|c₀| ≤ Z`). -/
lemma cut_points {P c₀ Z : ℝ} (hP : 0 < P) (hw : Z + |c₀| ≤ P / 4) (hcZ : |c₀| ≤ Z) :
    3 / 4 ≤ 1 + (-Z - c₀) / P ∧ 1 + (-Z - c₀) / P ≤ 1 ∧
      1 ≤ 1 + (Z - c₀) / P ∧ 1 + (Z - c₀) / P ≤ 5 / 4 := by
  have h1 := le_abs_self c₀
  have h2 := neg_abs_le c₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : -(1 / 4 : ℝ) ≤ (-Z - c₀) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  · have : (-Z - c₀) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
    linarith
  · have : 0 ≤ (Z - c₀) / P := div_nonneg (by linarith) hP.le
    linarith
  · have : (Z - c₀) / P ≤ 1 / 4 := by rw [div_le_iff₀ hP]; linarith
    linarith

/-- The clipped cold coefficient `E_c(x) = E(max (min x b) 0)`: `E` on `[0, b]`, constant
outside. -/
noncomputable def coldE (E : ℝ → ℝ) (b x : ℝ) : ℝ := E (max (min x b) 0)

lemma coldE_eq {E : ℝ → ℝ} {b x : ℝ} (hx : x ∈ Icc 0 b) : coldE E b x = E (max x 0) := by
  unfold coldE; rw [min_eq_left hx.2]

lemma coldE_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : max (min x b) 0 ∈ Icc 0 b :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hb⟩

lemma coldE_continuous {E : ℝ → ℝ} (hE : ContinuousOn E (Ici 0)) (b : ℝ) :
    Continuous (coldE E b) := by
  have hc : Continuous fun x : ℝ => max (min x b) 0 :=
    (continuous_id.min continuous_const).max continuous_const
  exact hE.comp_continuous hc fun _ => mem_Ici.mpr (le_max_right _ _)

/-- The cold smallness: `ε_E = C_qP²e^{−100 log P} ≤ 1` for `C_q ≤ P`, `P ≥ 1`. -/
lemma epsE_le_one {P Cq : ℝ} (hP : 1 ≤ P) (hCq : Cq ≤ P) :
    Cq * P ^ 2 * Real.exp (-(100 * Real.log P)) ≤ 1 := by
  have hP0 : 0 < P := by linarith
  have hl : 0 ≤ Real.log P := Real.log_nonneg hP
  have key : P ^ 3 * Real.exp (-(100 * Real.log P)) ≤ 1 := by
    have e1 : P ^ 3 = Real.exp (Real.log P) ^ 3 := by rw [Real.exp_log hP0]
    rw [e1, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith
  have he : 0 ≤ Real.exp (-(100 * Real.log P)) := (Real.exp_pos _).le
  rcases le_or_gt Cq 0 with hC | hC
  · have : Cq * P ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    have := mul_nonpos_of_nonpos_of_nonneg this he
    linarith
  · have h1 : Cq * P ^ 2 ≤ P ^ 3 := by
      calc Cq * P ^ 2 ≤ P * P ^ 2 := mul_le_mul_of_nonneg_right hCq (by positivity)
        _ = P ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h1 he
    linarith

/-- The fuel on the window: `E(x(t))/(νP²) ≥ 1/400` for `t ∈ [20, P + c₀]` (`hH3i`, `f > 0`). -/
lemma q_lower {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ} (h : DirectHyp a ν μ P c₀ Cq E F f f')
    (hc₀ : c₀ ≤ 20) {t : ℝ} (ht : t ∈ Icc 20 (P + c₀)) :
    1 / 400 ≤ E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2) := by
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) h.hPa.1
  have hν0 : 0 < ν := by linarith [h.hν1]
  set ξ := 1 + (t - c₀) / P with hξ
  have hξ1 : c₀ + P * (ξ - 1) = t := by rw [hξ]; field_simp; ring
  have hξ2 : ξ ≤ 2 := by
    have : (t - c₀) / P ≤ 1 := by rw [div_le_iff₀ hP0]; linarith [ht.2]
    linarith
  have hξ0 : 0 ≤ ξ := by
    have : 0 ≤ (t - c₀) / P := div_nonneg (by linarith [ht.1]) hP0.le
    linarith
  have hi := h.hH3i ξ (by rw [hξ1]; exact ht.1) hξ2
  have hf := (h.henv ξ hξ0).1
  have hE0 := (h.hE ξ hξ0).1
  rw [max_eq_left hξ0]
  have hq0 : 0 ≤ E ξ / (ν * P ^ 2) := by positivity
  nlinarith

/-- The hot lower bound: `P²/(800(1 + y)²) ≤ E(y)` for `y > x(Z)`, `Z ≥ 20`
(`hH3i` on `(x(Z), 2]`, `hH3ii` beyond). -/
lemma hot_lower {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ} (h : DirectHyp a ν μ P c₀ Cq E F f f')
    {Z : ℝ} (hZ : 20 ≤ Z) (hcZ : |c₀| ≤ Z) {y : ℝ} (hy : 1 + (Z - c₀) / P < y) :
    1 / 800 * P ^ 2 / (1 + y) ^ 2 ≤ E (max y 0) := by
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) h.hPa.1
  have hν0 : 0 < ν := by linarith [h.hν1]
  have hc := le_abs_self c₀
  have hy1 : 1 ≤ y := by
    have : 0 ≤ (Z - c₀) / P := div_nonneg (by linarith) hP0.le
    linarith
  have hy0 : 0 ≤ y := by linarith
  rw [max_eq_left hy0]
  have hsq : 1 ≤ (1 + y) ^ 2 := by nlinarith
  have hsq0 : 0 < (1 + y) ^ 2 := by positivity
  rcases le_or_gt y 2 with hy2 | hy2
  · -- `hH3i`: `E ≥ νP²/400 ≥ P²/800`
    have hη : 20 ≤ c₀ + P * (y - 1) := by
      have : Z - c₀ < P * (y - 1) := by
        have h1 : (Z - c₀) / P < y - 1 := by linarith
        rwa [div_lt_iff₀ hP0, mul_comm] at h1
      linarith
    have hi := h.hH3i y hη hy2
    have hf := (h.henv y hy0).1
    have hE0 := (h.hE y hy0).1
    have hq0 : 0 ≤ E y / (ν * P ^ 2) := by positivity
    have h1 : 1 / 400 ≤ E y / (ν * P ^ 2) := by nlinarith
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 1 / 800 * P ^ 2 ≤ E y := by nlinarith [h.hν1]
    calc 1 / 800 * P ^ 2 / (1 + y) ^ 2 ≤ 1 / 800 * P ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hsq
      _ ≤ E y := by rw [div_one]; exact h2
  · have hii := (h.hH3ii y hy2.le).1
    calc 1 / 800 * P ^ 2 / (1 + y) ^ 2 ≤ P ^ 2 / (400 * (1 + y) ^ 2) := by
          rw [div_le_div_iff₀ hsq0 (by positivity)]; nlinarith [sq_nonneg P]
      _ ≤ E y := hii

/-! ### The scalar data and the native data of the actual profile -/

section Actual

variable {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}

lemma P_pos (h : DirectHyp a ν μ P c₀ Cq E F f f') : 0 < P :=
  lt_of_lt_of_le (Real.exp_pos _) h.hPa.1

lemma nu_pos (h : DirectHyp a ν μ P c₀ Cq E F f f') : 0 < ν := by linarith [h.hν1]

/-- `x ↦ E(max x 0)` is continuous. -/
lemma E_max_continuous (h : DirectHyp a ν μ P c₀ Cq E F f f') :
    Continuous fun x => E (max x 0) :=
  h.hEc.comp_continuous (continuous_id.max continuous_const) fun _ => mem_Ici.mpr (le_max_right _ _)

/-- **The scalar data of the actual profile**: the common operator `ν∂² − ax∂ + V` with
`V(x) = μ − E(max x 0)` (the fuel potential of the paper, `E` taken even), `|V| ≤ μ + νP²/2`,
`V ≤ μ`. -/
noncomputable def scalarAct (h : DirectHyp a ν μ P c₀ Cq E F f f') : ScalarData a where
  ha := by linarith [h.ha]
  ν := ν
  hν1 := h.hν1
  hν2 := h.hν2.le
  V := fun x => μ - E (max x 0)
  hV := (continuous_const.sub (E_max_continuous h)).measurable
  K := μ + ν * P ^ 2 / 2
  hK0 := by
    have := (scale_facts h).2.2.1
    have := nu_pos h
    positivity
  hK := fun x => by
    have hμ0 := (scale_facts h).2.2.1
    obtain ⟨h0, h1⟩ := h.hE (max x 0) (le_max_right _ _)
    rw [abs_le]; constructor <;> linarith
  μ := μ
  hVμ := fun x => by
    have := (h.hE (max x 0) (le_max_right _ _)).1
    linarith
  hμa := by linarith [(scale_facts h).2.2.2, h.ha]

lemma scalarAct_V (h : DirectHyp a ν μ P c₀ Cq E F f f') (x : ℝ) :
    (scalarAct h).V x = μ - E (max x 0) := rfl

lemma scalarAct_ν (h : DirectHyp a ν μ P c₀ Cq E F f f') : (scalarAct h).ν = ν := rfl

lemma scalarAct_μ (h : DirectHyp a ν μ P c₀ Cq E F f f') : (scalarAct h).μ = μ := rfl

/-- The fuel coefficient of the native problem, `q(t) = E(x(t))/(νP²)` (clipped at `x = 0`). -/
noncomputable def qAct (ν P c₀ : ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2)

/-- The cold cut `b = x(−100 log P)` of the actual profile. -/
noncomputable def bAct (P c₀ : ℝ) : ℝ := 1 + (-(100 * Real.log P) - c₀) / P

/-- **The native data of the actual profile** (`nativesectorv4:green`): the true scale `P`,
`a`, `ν`, `μ`, `z`, the fuel coefficient `q = E(x(·))/(νP²)`, the anchor `h = 20` with
`c_h = 1/400` (from `hH3i`), and a Robin coefficient `θ_c` with `c_θ = 3/32`. -/
noncomputable def nativeAct (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 196 * a ^ 2 ≤ ‖z‖) (θc : ℂ)
    (hθ : 3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * θc).re) :
    Native where
  P := P
  c₀ := c₀
  a := a
  ν := ν
  μ := μ
  σ := σ
  z := z
  θc := θc
  cθ := 3 / 32
  q := qAct ν P c₀ E
  h := 20
  ch := 1 / 400
  ha := by linarith [h.ha]
  hν1 := h.hν1
  hν2 := h.hν2.le
  hμ0 := (scale_facts h).2.2.1
  hμ1 := (scale_facts h).2.2.2
  hσ0 := hσ0
  hσ := by linarith
  hre := hre
  hR := by have := sq_nonneg a; linarith
  hP := P_pos h
  hq := by
    have hc : Continuous fun t : ℝ => max (1 + (t - c₀) / P) 0 :=
      ((continuous_const.add ((continuous_id.sub continuous_const).div_const _)).max
        continuous_const)
    exact ((h.hEc.comp_continuous hc fun _ => mem_Ici.mpr (le_max_right _ _)).div_const _).measurable
  hq0 := fun t => div_nonneg (h.hE _ (le_max_right _ _)).1
    (mul_nonneg (nu_pos h).le (sq_nonneg P))
  hch := by norm_num
  hqh := fun t ht => q_lower h (by linarith [le_abs_self c₀]) ht
  hcθ := by norm_num
  hθ := hθ

/-- **The cold data of the actual profile**: the even solution `g_c` of the cold equation
`νg'' + axg' − E_c g = (z − a − μ)g` with the clipped coefficient `E_c = E(clamp(x, 0, b))`,
`b = x(−100 log P)` (`EvenSol.exists`), has no zero at `b`, and its Robin coefficient
`θ_c = (g_c'(b)/g_c(b) + ab/(2ν))/P` obeys the bound of `Native.hθ` with `c_θ = 3/32`
(`native_robin_bound`; on `[0, b]`, `E ≤ C_qP²e^{−100 log P} ≤ 1` by `hH4`). -/
theorem cold_data (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2) (hCq : Cq ≤ P)
    {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 196 * a ^ 2 ≤ ‖z‖) :
    ∃ g g1 g2 : ℝ → ℂ, EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2 ∧
      (∀ x ∈ Icc 0 1, g x ≠ 0) ∧
      3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) *
        ((g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ)) /
          (P : ℂ))).re ∧
      ‖(g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ)) / (P : ℂ)‖ ≤
        37 * (√‖z‖ / P) := by
  obtain ⟨hP8, hlog, hμ0, hμ1⟩ := scale_facts h
  have ha := h.ha
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have hP0 := P_pos h
  have hν0 := nu_pos h
  have hcZ : |c₀| ≤ 100 * Real.log P := by linarith
  obtain ⟨hb1, hb2, -, -⟩ := cut_points hP0 hw1 hcZ
  have hb0 : 0 ≤ bAct P c₀ := by unfold bAct; linarith
  have hEc := coldE_continuous h.hEc (bAct P c₀)
  have hE0 : ∀ x, 0 ≤ coldE E (bAct P c₀) x := fun x =>
    (h.hE _ (coldE_mem hb0 x).1).1
  have hEε : ∀ x, coldE E (bAct P c₀) x ≤ Cq * P ^ 2 * Real.exp (-(100 * Real.log P)) :=
    fun x => h.hH4 _ (coldE_mem hb0 x)
  have hε1 := epsE_le_one (by linarith) hCq
  obtain ⟨g, g1, g2, hS⟩ := EvenSol.exists (z := z) (a := a) (μ := μ) hν0 hEc hE0
  have hsize := native_cold_size (by linarith) hσ hμ0 hμ1 h.hν1 h.hν2.le hε1 hre hR hS.hg hS.hg1
    hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  have hrob := native_robin_bound (by linarith) hσ0 hσ hμ0 hμ1 h.hν1 h.hν2.le hε1 hb1 hb2 hre hR
    hS.hg hS.hg1 hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  refine ⟨g, g1, g2, hS, fun x hx => (hsize x hx).1, ?_, ?_⟩
  · set X : ℂ := g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ) with hX
    set w : ℂ := conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) with hw
    have e1 : (w * (X / (P : ℂ))).re = (w * X).re / P := by
      rw [← mul_div_assoc, Complex.div_ofReal_re]
    rw [e1]
    have e : 3 / 32 * (√‖z‖ / P) = 3 * √‖z‖ / 32 / P := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hrob.2 hP0.le
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
    have e : 37 * (√‖z‖ / P) = 37 * √‖z‖ / P := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hrob.1 hP0.le

end Actual

end ThermoBlowup.SectorRed
