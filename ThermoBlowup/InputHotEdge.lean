/-
# The regional premises, I: the hot edge data feed the reaction interval

Step 2 of the proof of Proposition `inputv3:all-premises`:

> To check their boundary hypotheses without differentiating an asymptotic error, put
> `F(v) = 1 - (1 + v)e^{-v}`, `h(v) = e^{-v/2}/√2 - √F(v)/v` ... `κ := u₊ - λ√F(A)/A =
> (u₊ - √q₊ + ε₊) - ε₊ + λh(A)` ... `|κ| ≤ C(A + a/P)`, `|∂_rκ| ≤ C(ZA + a/P)`,
> `|∂_μκ| ≤ C/P`. The hot estimates also give `|p₊| + |∂_jp₊| ≤ C/P`. These are precisely the
> independent-parameter hypotheses of Lemma `zonev3:C1`.

Here `h` is handled through `G(v) = F(v)/v²` (`edgeH`, `abs_edgeH_le`, `abs_edgeHD_le`), the
edge data of the hot solutions satisfy the hypotheses `ZoneHyp` of the reaction-interval lemma
with `C₀ = 3·10⁹` (`hot_zoneHyp`), and the derivative of `κ` along curves is bounded as in the
paper (`hot_kappa_C1`).
-/
import ThermoBlowup.HotC1Edge
import ThermoBlowup.ZoneC1

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The function `h` -/

/-- `G(v) = F(v)/v²`, so that `√F(v)/v = √G(v)` for `v > 0`. -/
noncomputable def edgeG (v : ℝ) : ℝ := innerF v / v ^ 2

/-- The derivative of `G`. -/
noncomputable def edgeGD (v : ℝ) : ℝ :=
  (v * exp (-v) * v ^ 2 - innerF v * (2 * v)) / (v ^ 2) ^ 2

/-- `h(v) = e^{-v/2}/√2 - √F(v)/v`. -/
noncomputable def edgeH (v : ℝ) : ℝ := exp (-v / 2) / √2 - √(innerF v) / v

/-- The derivative of `h`. -/
noncomputable def edgeHD (v : ℝ) : ℝ :=
  exp (-v / 2) * (-1 / 2) / √2 - edgeGD v / (2 * √(edgeG v))

lemma sqrt_innerF_div {v : ℝ} (hv : 0 < v) : √(innerF v) / v = √(edgeG v) := by
  unfold edgeG
  rw [sqrt_div (innerF_pos hv).le, sqrt_sq hv.le]

lemma edgeG_ge {v : ℝ} (hv : 0 < v) : exp (-v) / 2 ≤ edgeG v := by
  unfold edgeG
  rw [le_div_iff₀ (by positivity)]
  have := innerF_ge hv.le
  linarith

lemma hasDerivAt_edgeG {v : ℝ} (hv : 0 < v) : HasDerivAt edgeG (edgeGD v) v := by
  have h := (hasDerivAt_innerF v).div (hasDerivAt_pow 2 v) (by positivity)
  unfold edgeG edgeGD
  refine h.congr_deriv ?_
  push_cast
  ring

lemma hasDerivAt_edgeH {v : ℝ} (hv : 0 < v) : HasDerivAt edgeH (edgeHD v) v := by
  have h1 : HasDerivAt (fun x => exp (-x / 2) / √2) (exp (-v / 2) * (-1 / 2) / √2) v :=
    (((hasDerivAt_id' v).fun_neg.div_const 2).exp).div_const √2
  have hG0 : 0 < edgeG v := lt_of_lt_of_le (by positivity) (edgeG_ge hv)
  have h2 := (hasDerivAt_edgeG hv).sqrt hG0.ne'
  have h3 := h1.sub h2
  have heq : (fun x => exp (-x / 2) / √2 - √(edgeG x)) =ᶠ[𝓝 v] edgeH := by
    filter_upwards [lt_mem_nhds hv] with x hx
    unfold edgeH
    rw [sqrt_innerF_div hx]
  exact (h3.congr_of_eventuallyEq heq.symm).congr_deriv (by unfold edgeHD; ring)

/-- `T(v) = e^{-v}(1 + v + v²/2) - 1 ∈ [-v³/6, 0]`. -/
lemma edgeT_bounds {v : ℝ} (hv : 0 ≤ v) :
    -(v ^ 3 / 6) ≤ exp (-v) * (1 + v + v ^ 2 / 2) - 1 ∧
      exp (-v) * (1 + v + v ^ 2 / 2) - 1 ≤ 0 := by
  constructor
  · have hmono : MonotoneOn (fun x => exp (-x) * (1 + x + x ^ 2 / 2) - 1 + x ^ 3 / 6) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun x => x ^ 2 * (1 - exp (-x)) / 2)
      · exact (by fun_prop : Continuous fun x : ℝ =>
          exp (-x) * (1 + x + x ^ 2 / 2) - 1 + x ^ 3 / 6).continuousOn
      · intro x _
        have h := ((((hasDerivAt_id' x).fun_neg.exp).fun_mul
          (((hasDerivAt_id' x).const_add 1).fun_add
            ((hasDerivAt_pow 2 x).div_const 2))).sub_const 1).fun_add
              ((hasDerivAt_pow 3 x).div_const 6)
        refine (h.congr_deriv ?_).hasDerivWithinAt
        norm_num; ring
      · intro x hx
        rw [interior_Ici] at hx
        have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.out])
        have : 0 ≤ x ^ 2 * (1 - exp (-x)) := mul_nonneg (sq_nonneg _) (by linarith)
        show 0 ≤ x ^ 2 * (1 - exp (-x)) / 2
        linarith
    have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hv) hv
    simp only at h
    norm_num at h
    linarith
  · have h1 := quadratic_le_exp hv
    have h2 : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
    have h3 : exp (-v) * (1 + v + v ^ 2 / 2) ≤ exp (-v) * exp v :=
      mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    linarith

/-- `U(v) = e^{-v}(v² + 2v + 2) - 2 ∈ [-v³/3, 0]`. -/
lemma edgeU_bounds {v : ℝ} (hv : 0 ≤ v) :
    -(v ^ 3 / 3) ≤ exp (-v) * (v ^ 2 + 2 * v + 2) - 2 ∧
      exp (-v) * (v ^ 2 + 2 * v + 2) - 2 ≤ 0 := by
  obtain ⟨h1, h2⟩ := edgeT_bounds hv
  constructor <;> nlinarith

lemma edgeGD_eq {v : ℝ} (hv : 0 < v) :
    edgeGD v = (exp (-v) * (v ^ 2 + 2 * v + 2) - 2) / v ^ 3 := by
  unfold edgeGD innerF
  field_simp
  ring

lemma abs_edgeGD_le {v : ℝ} (hv : 0 < v) : |edgeGD v| ≤ 1 / 3 := by
  rw [edgeGD_eq hv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < v ^ 3), div_le_iff₀ (by positivity)]
  obtain ⟨h1, h2⟩ := edgeU_bounds hv.le
  rw [abs_le]; constructor <;> linarith

lemma sqrt_two_bounds : (14 : ℝ) / 10 ≤ √2 ∧ √2 ≤ 15 / 10 := by
  constructor
  · rw [show (14 : ℝ) / 10 = √((14 / 10) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by norm_num)
  · rw [show (15 : ℝ) / 10 = √((15 / 10) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by norm_num)

lemma exp_neg_one_ge : (36 : ℝ) / 100 ≤ exp (-1) := by
  have h := Real.exp_one_lt_d9
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos 1)]
  linarith

/-- `|h(v)| ≤ v/2` on `(0, 1]`. -/
lemma abs_edgeH_le {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : |edgeH v| ≤ v / 2 := by
  have hX : 0 < exp (-v / 2) / √2 := by positivity
  have hG0 : 0 < edgeG v := lt_of_lt_of_le (by positivity) (edgeG_ge hv)
  have e1 : edgeH v = exp (-v / 2) / √2 - √(edgeG v) := by
    unfold edgeH; rw [sqrt_innerF_div hv]
  rw [e1]
  set X := exp (-v / 2) / √2 with hXdef
  set Y := √(edgeG v) with hYdef
  have hY0 : 0 ≤ Y := sqrt_nonneg _
  have hX2 : X ^ 2 = exp (-v) / 2 := by
    rw [hXdef, div_pow, sq_sqrt (by norm_num), ← exp_nat_mul]; norm_num; ring_nf
  have hY2 : Y ^ 2 = edgeG v := sq_sqrt hG0.le
  have hdiff : X ^ 2 - Y ^ 2 = (exp (-v) * (1 + v + v ^ 2 / 2) - 1) / v ^ 2 := by
    rw [hX2, hY2]; unfold edgeG innerF; field_simp; ring
  obtain ⟨hT1, hT2⟩ := edgeT_bounds hv.le
  have habs : |X ^ 2 - Y ^ 2| ≤ v / 6 := by
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < v ^ 2), div_le_iff₀ (by positivity)]
    rw [abs_le]; constructor <;> nlinarith
  -- `X ≥ e^{-1/2}/√2 ≥ 0.4`
  have hXlow : 4 / 10 ≤ X := by
    have h1 : exp (-1) ≤ exp (-v) := exp_le_exp.mpr (by linarith)
    have h2 : (18 : ℝ) / 100 ≤ X ^ 2 := by rw [hX2]; linarith [exp_neg_one_ge]
    nlinarith
  have e2 : X - Y = (X ^ 2 - Y ^ 2) / (X + Y) := by
    field_simp; ring
  rw [e2, abs_div, abs_of_pos (by linarith : (0 : ℝ) < X + Y), div_le_iff₀ (by linarith)]
  have h3 : v / 6 ≤ v / 2 * (X + Y) := by nlinarith
  linarith

/-- `|h'(v)| ≤ 1` on `(0, 1]`. -/
lemma abs_edgeHD_le {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : |edgeHD v| ≤ 1 := by
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hG := edgeG_ge hv
  have h1 : exp (-1) ≤ exp (-v) := exp_le_exp.mpr (by linarith)
  have hG1 : 18 / 100 ≤ edgeG v := by linarith [exp_neg_one_ge]
  have hsG : 42 / 100 ≤ √(edgeG v) := by
    rw [show (42 : ℝ) / 100 = √((42 / 100) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith)
  have hGD := abs_edgeGD_le hv
  have t1 : |exp (-v / 2) * (-1 / 2) / √2| ≤ 4 / 10 := by
    rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < √2)]
    have : exp (-v / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [div_le_iff₀ (by positivity)]
    norm_num
    nlinarith
  have t2 : |edgeGD v / (2 * √(edgeG v))| ≤ 4 / 10 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(edgeG v)), div_le_iff₀ (by positivity)]
    nlinarith
  unfold edgeHD
  have := abs_sub (exp (-v / 2) * (-1 / 2) / √2) (edgeGD v / (2 * √(edgeG v)))
  linarith

/-! ### The edge parameter `κ` -/

lemma sqrt_hotq {β lam s : ℝ} (hlam : 0 < lam) :
    √(hotq β lam s) = lam * exp (-hotA β lam s / 2) / √2 := by
  unfold hotq
  have h1 : exp (-hotA β lam s / 2) ^ 2 = exp (-hotA β lam s) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : lam ^ 2 * exp (-hotA β lam s) / 2 = (lam * exp (-hotA β lam s / 2) / √2) ^ 2 := by
    rw [div_pow, mul_pow, h1, h2]
  rw [e, sqrt_sq (by positivity)]

/-- **The splitting of `κ`**: `u - λ√F(A)/A = (u - √q₊ + ε) - ε + λh(A)`. -/
lemma kappa_split {β lam s u ε : ℝ} (hlam : 0 < lam) :
    u - lam * √(innerF (hotA β lam s)) / hotA β lam s =
      (u - √(hotq β lam s) + ε) - ε + lam * edgeH (hotA β lam s) := by
  rw [sqrt_hotq hlam]
  unfold edgeH
  ring

/-- The regime facts used for the reaction interval. -/
lemma HotReg.zone_facts {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    10 ^ 18 * a ^ 6 ≤ Pstar a ∧ cutZ β ≤ 6 * a ∧ 360000 ≤ cutZ β ∧ μ ≤ 1 ∧
      hotA β lam s * cutZ β ≤ 1 / Pstar a := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := h.facts
  have h' := h
  obtain ⟨hβ, -, haβ, ha3, hPβ, -, hμC, -, -⟩ := h'
  have ha0 : 0 < a := by linarith
  have hZ : cutZ β = 6 * log β := rfl
  have hP0 : 0 < Pstar a := by nlinarith
  -- `P ≥ 10¹⁸a⁶`
  have hP6 : 10 ^ 18 * a ^ 6 ≤ Pstar a := by
    have h1 := (Pstar_bounds (by linarith : (1 : ℝ) ≤ a)).1
    have h2 : 1 ≤ √a := by
      rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt (by linarith)
    have h3 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 14
    have h4 : (50000 : ℝ) ^ 8 ≤ a ^ 8 := pow_le_pow_left₀ (by norm_num) ha5 8
    have e : (a / 2) ^ 14 / (Nat.factorial 14 : ℝ) = a ^ 8 * a ^ 6 / (2 ^ 14 * 87178291200) := by
      rw [show (Nat.factorial 14 : ℝ) = 87178291200 by norm_num [Nat.factorial]]; ring
    rw [e] at h3
    have h5 : 10 ^ 18 * a ^ 6 ≤ a ^ 8 * a ^ 6 / (2 ^ 14 * 87178291200) := by
      rw [le_div_iff₀ (by norm_num)]
      have h6 : (10 : ℝ) ^ 18 * (2 ^ 14 * 87178291200) ≤ 50000 ^ 8 := by norm_num
      have h7 : 0 ≤ a ^ 6 := by positivity
      nlinarith
    have h8 : exp (a / 2) ≤ √a * exp (a / 2) := le_mul_of_one_le_left (exp_pos _).le h2
    linarith
  refine ⟨hP6, by rw [hZ]; linarith, by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀], ?_, ?_⟩
  · -- `μ ≤ C₀a/β ≤ (3/4)(log β)²/β ≤ 1`
    have hb0 : 0 < β := by
      by_contra hb
      have hb' : β ≤ 0 := le_of_not_gt hb
      have : 32 * β * a ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hb' ha0.le; linarith
      linarith
    have hβe : β = exp (log β) := (exp_log hb0).symm
    have hx : 60000 ≤ log β := by linarith [abs_nonneg C₀, abs_nonneg c₀]
    have h3 := Real.pow_div_factorial_le_exp (log β) (by linarith) 3
    rw [← hβe, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h3
    have h4 : C₀ * a ≤ log β / 4 * (3 * log β) := by
      have h5 : C₀ ≤ log β / 4 := by linarith [le_abs_self C₀, abs_nonneg c₀]
      have h6 : C₀ * a ≤ log β / 4 * a := mul_le_mul_of_nonneg_right h5 ha0.le
      have h7 : log β / 4 * a ≤ log β / 4 * (3 * log β) :=
        mul_le_mul_of_nonneg_left ha3 (by linarith)
      linarith
    have h8 : C₀ * a / β ≤ 1 := by
      rw [div_le_one hb0]
      have : log β / 4 * (3 * log β) ≤ log β ^ 3 / 6 := by
        nlinarith [mul_nonneg (sq_nonneg (log β)) (by linarith : (0 : ℝ) ≤ log β / 6 - 3 / 4)]
      linarith
    linarith
  · -- `AZ ≤ 1/P`
    have h1 : Pstar a ^ 2 * hotA β lam s ≤ a / (8 * 10 ^ 20) := by
      have := (div_le_iff₀ ha0).mp hsm; linarith
    rw [le_div_iff₀ hP0]
    have h2 : cutZ β ≤ 6 * a := by rw [hZ]; linarith
    have h3 : hotA β lam s * cutZ β * Pstar a ≤ hotA β lam s * (6 * a) * Pstar a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA0.le) hP0.le
    have h4 : hotA β lam s * (6 * a) * Pstar a * Pstar a ≤ 6 * a * (a / (8 * 10 ^ 20)) := by
      have e : hotA β lam s * (6 * a) * Pstar a * Pstar a = 6 * a * (Pstar a ^ 2 * hotA β lam s) := by
        ring
      rw [e]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : 6 * a * (a / (8 * 10 ^ 20)) ≤ 1 * Pstar a := by nlinarith
    have h6 : hotA β lam s * (6 * a) * Pstar a ≤ 1 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.mp hc) hP0
      linarith
    linarith

/-- **The hot edge data satisfy the hypotheses of the reaction-interval lemma** (Step 2 of
`inputv3:all-premises`, values): with `u = u₊`, `p = p₊`, `c = c₀`, `Z = 6 log β` and
`C₀ = 3·10⁹`. -/
theorem hot_zoneHyp {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s) (hsol : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    ZoneHyp ν a (Pstar a) μ c₀ (cutZ β) s lam (3 * 10 ^ 9)
      (-f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a))) (w' (hotR c₀ β a) / Pstar a) := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg.zone_facts
  have hreg' := hreg
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg'
  have hl := abs_le.mp hlam
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := by nlinarith
  have hZ : cutZ β = 6 * log β := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfuel, htl, htu, -⟩ := hsol
  -- `κ`
  have hκ : |-f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a)) -
      lam * √(innerF (zA lam (cutZ β) s)) / zA lam (cutZ β) s| ≤
      3 * 10 ^ 9 * (zA lam (cutZ β) s + a / Pstar a) := by
    have hzA : zA lam (cutZ β) s = hotA β lam s := rfl
    rw [hzA, kappa_split (ε := a * hotR c₀ β a / (2 * ν * Pstar a)) (by linarith)]
    have hε0 : 0 ≤ a * hotR c₀ β a / (2 * ν * Pstar a) := by positivity
    have hε : a * hotR c₀ β a / (2 * ν * Pstar a) ≤ 11 / 10 * (a / Pstar a) := by
      rw [div_le_iff₀ (by positivity)]
      have e : 11 / 10 * (a / Pstar a) * (2 * ν * Pstar a) = 11 / 10 * a * (2 * ν) := by
        field_simp
      rw [e]
      have : a * hotR c₀ β a ≤ 11 / 10 * a := by nlinarith
      nlinarith
    have hh := abs_edgeH_le hA0 (by nlinarith [hsm])
    have hlh : |lam * edgeH (hotA β lam s)| ≤ 11 / 10 * (hotA β lam s / 2) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) hh (abs_nonneg _) (by norm_num)
    have h13 : 13 / Pstar a ≤ a / Pstar a := div_le_div_of_nonneg_right (by linarith) hP0.le
    have h1 := abs_add_le ((-f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a)) -
      √(hotq β lam s) + a * hotR c₀ β a / (2 * ν * Pstar a)) -
        a * hotR c₀ β a / (2 * ν * Pstar a)) (lam * edgeH (hotA β lam s))
    have h2 := abs_sub (-f' (hotR c₀ β a) / (Pstar a * f (hotR c₀ β a)) -
      √(hotq β lam s) + a * hotR c₀ β a / (2 * ν * Pstar a))
        (a * hotR c₀ β a / (2 * ν * Pstar a))
    rw [abs_of_nonneg hε0] at h2
    have h3 : 0 ≤ a / Pstar a := by positivity
    linarith [hA0.le]
  refine ⟨hν1, hν2, by linarith, by linarith, ?_, hsab, by linarith, by linarith, ?_, hμ0.le, hμ1,
    by norm_num, hAZ, hκ, ?_, ?_⟩
  · rw [hZ]; linarith [abs_nonneg C₀]
  · -- `10Z ≤ P`
    have : 60 * a ≤ 1000 * a ^ 2 := by nlinarith
    linarith
  · -- `|p₊| ≤ C₀/P`
    rw [abs_le]
    have h1 : -(3 * 10 ^ 9 / Pstar a) ≤ -(2 / Pstar a) := by
      apply neg_le_neg; exact div_le_div_of_nonneg_right (by norm_num) hP0.le
    have h2 : 0 ≤ 3 * 10 ^ 9 / Pstar a := by positivity
    constructor <;> linarith
  · -- `(C₀ + 13)aZ²/P ≤ 1/1000`
    unfold zEps
    rw [mul_div_assoc', div_le_iff₀ hP0]
    have h1 : a * cutZ β ^ 2 ≤ 36 * a ^ 3 := by
      have : cutZ β ^ 2 ≤ (6 * a) ^ 2 := pow_le_pow_left₀ (by linarith) hZa 2
      nlinarith
    have h2 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ (by linarith)
    have h4 : a ^ 3 ≤ a ^ 6 := by
      have e : a ^ 6 = a ^ 3 * a ^ 3 := by ring
      rw [e]; exact le_mul_of_one_le_left (by linarith) h2
    have h5 : (3 * 10 ^ 9 + 13) * (a * cutZ β ^ 2) ≤ (3 * 10 ^ 9 + 13) * (36 * a ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith

set_option maxHeartbeats 16000000 in
/-- **The derivative of `κ` along curves** (Step 2 of `inputv3:all-premises`): along every
curve `t ↦ (a, μ, λ, s)` differentiable at `t₀` in the regime, `κ = u₊ - λ√F(A)/A` is
differentiable with `|∂κ| ≤ 2·10⁹H/P + 2a|a'|/P + 3ZA(|λ'| + |s'|)`. In particular
`|∂_rκ| ≤ C(ZA + a/P)` for `r = a, λ, s` and `|∂_μκ| ≤ C/P`. -/
theorem hot_kappa_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ κD : ℝ, HasDerivAt (fun t =>
        -F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
          lam t * √(innerF (zA (lam t) (cutZ β) (s t))) / zA (lam t) (cutZ β) (s t)) κD t₀ ∧
      |κD| ≤ 2 * 10 ^ 9 * (|a'| + |μ'| + |lam'| + |s'|) / Pstar (a t₀) +
        2 * a t₀ * |a'| / Pstar (a t₀) +
        3 * cutZ β * zA (lam t₀) (cutZ β) (s t₀) * (|lam'| + |s'|) := by
  obtain ⟨uD, hG, huD⟩ := hot_edge_fuel_C1 ha hμ hl hs hreg hsol
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨haRD, -⟩ := hreg0.RD_le a'
  obtain ⟨-, -, hZ0, -, -⟩ := hreg0.zone_facts
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hR0 : 0 < hotR c₀ β (a t₀) := by linarith
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  have hl0 : 0 < lam t₀ := by have := (abs_le.mp hlam).1; linarith
  have hZ : cutZ β = 6 * log β := rfl
  have hZnn : 0 ≤ cutZ β := by linarith
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have hAd := hasDerivAt_hotA_curve (β := β) hl hs
  have hε := (ha.fun_mul hRd).fun_div (hPd.const_mul (2 * ν)) (by positivity)
  have hh := (hasDerivAt_edgeH hA0).comp t₀ hAd
  have hlh := hl.fun_mul hh
  have hκ := (hG.fun_sub hε).fun_add hlh
  have heq : (fun t => -F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
      lam t * √(innerF (zA (lam t) (cutZ β) (s t))) / zA (lam t) (cutZ β) (s t)) =ᶠ[𝓝 t₀]
      fun t => (-F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
          √(hotq β (lam t) (s t)) + a t * hotR c₀ β (a t) / (2 * ν * Pstar (a t)) -
        a t * hotR c₀ β (a t) / (2 * ν * Pstar (a t))) +
        lam t * (edgeH ∘ fun t => hotA β (lam t) (s t)) t := by
    filter_upwards [hreg] with t hrt
    have hrt' := hrt
    obtain ⟨-, -, -, -, -, -, -, hlt, -⟩ := hrt'
    have hlt0 : 0 < lam t := by have := (abs_le.mp hlt).1; linarith
    exact kappa_split hlt0
  -- opaque names for the pieces
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = hotA β (lam t₀) (s t₀) := ⟨_, rfl⟩
  obtain ⟨εD, hεDdef⟩ : ∃ εD, εD = ((a' * hotR c₀ β (a t₀) + a t₀ * hotRD c₀ β (a t₀) a') *
      (2 * ν * Pstar (a t₀)) - a t₀ * hotR c₀ β (a t₀) * (2 * ν * (PstarD (a t₀) * a'))) /
        (2 * ν * Pstar (a t₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨AD, hADdef⟩ : ∃ AD, AD = hotAD β (lam t₀) (s t₀) lam' s' := ⟨_, rfl⟩
  have hκ' : HasDerivAt (fun t =>
      -F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
        lam t * √(innerF (zA (lam t) (cutZ β) (s t))) / zA (lam t) (cutZ β) (s t))
      (uD - εD + (lam' * edgeH A₀ + lam t₀ * (edgeHD A₀ * AD))) t₀ := by
    rw [hA₀, hεDdef, hADdef]; exact hκ.congr_of_eventuallyEq heq
  refine ⟨_, hκ', ?_⟩
  -- the bound
  have hPD : |PstarD (a t₀) * a'| ≤ Pstar (a t₀) * |a'| := by
    rw [abs_mul, abs_of_pos (PstarD_pos ha0)]
    exact mul_le_mul_of_nonneg_right (PstarD_le (by linarith) (by nlinarith)) (abs_nonneg _)
  have hεD : |εD| ≤ 2 * a t₀ * |a'| / Pstar (a t₀) := by
    rw [hεDdef]
    exact abs_edge_epsD_le ha5 hR1 hR2 hν1 hP0 hPD haRD
  have hhb : |edgeH A₀| ≤ A₀ / 2 := by rw [hA₀]; exact abs_edgeH_le hA0 hA1
  have hhD : |edgeHD A₀| ≤ 1 := by rw [hA₀]; exact abs_edgeHD_le hA0 hA1
  have hAD : |AD| ≤ A₀ * (cutZ β + 2) * (|lam'| + |s'|) := by
    rw [hADdef, hA₀]; exact abs_hotAD_le (β := β) hlam hsab hZnn
  have hA0' : 0 < A₀ := by rw [hA₀]; exact hA0
  have hlb : |lam t₀| ≤ 11 / 10 := by
    rw [abs_of_pos hl0]; linarith [(abs_le.mp hlam).2]
  set L := |lam'| + |s'| with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have t1 : |lam' * edgeH A₀| ≤ A₀ / 2 * L := by
    rw [abs_mul]
    have h1 : |lam'| * |edgeH A₀| ≤ L * (A₀ / 2) :=
      mul_le_mul (by rw [hLdef]; linarith [abs_nonneg s']) hhb (abs_nonneg _) hL0
    linarith
  have t2 : |lam t₀ * (edgeHD A₀ * AD)| ≤ 11 / 10 * (A₀ * (cutZ β + 2) * L) := by
    rw [abs_mul, abs_mul]
    have h1 : |edgeHD A₀| * |AD| ≤ 1 * (A₀ * (cutZ β + 2) * L) :=
      mul_le_mul hhD hAD (abs_nonneg _) zero_le_one
    exact mul_le_mul hlb (by linarith) (by positivity) (by norm_num)
  have t3 : A₀ / 2 * L + 11 / 10 * (A₀ * (cutZ β + 2) * L) ≤ 3 * cutZ β * A₀ * L := by
    have h1 : 0 ≤ A₀ * L := mul_nonneg hA0'.le hL0
    nlinarith
  have h1 := abs_add_le (uD - εD) (lam' * edgeH A₀ + lam t₀ * (edgeHD A₀ * AD))
  have h2 := abs_sub uD εD
  have h3 := abs_add_le (lam' * edgeH A₀) (lam t₀ * (edgeHD A₀ * AD))
  have e2 : zA (lam t₀) (cutZ β) (s t₀) = A₀ := by rw [hA₀]; rfl
  rw [e2]
  linarith

/-- **The hot centroid, zeroth order** (Step 6 of `inputv3:all-premises`): the hot fuel decay
gives `|H₊| ≤ 240PA`. -/
theorem hot_centroid_le {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s) (hsol : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    |1 / ν * ∫ x in hotR c₀ β a..2, (x - 1) * exp (w x) * f x| ≤ 240 * Pstar a * hotA β lam s := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg.facts
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := by nlinarith
  have hν0 : 0 < ν := by linarith
  have hreac := (hot_reaction_le hsol hR1 hR2 hA1 hμa hμ0 ha0).2
  set R := hotR c₀ β a with hRdef
  have h1 := intervalIntegral.integral_comp_add_left (fun x => (x - 1) * exp (w x) * f x) R
    (a := 0) (b := 2 - R)
  rw [add_zero, show R + (2 - R) = 2 by ring] at h1
  rw [← h1]
  have hl : 0 ≤ 2 - R := by linarith
  have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hl
    (f := fun y => (R + y - 1) * exp (w (R + y)) * f (R + y))
    (g := fun y => 6 * Pstar a ^ 2 * hotA β lam s * exp (-(Pstar a / 20 * y)))
    (Filter.Eventually.of_forall fun y hy => by
      have hy' : y ∈ Icc 0 (2 - R) := ⟨hy.1.le, hy.2⟩
      have hb := hreac y hy'
      have hpos : 0 ≤ exp (w (R + y)) * f (R + y) := by
        obtain ⟨-, -, -, -, -, -, -, hfpos, -⟩ := hsol
        exact mul_nonneg (exp_pos _).le (hfpos (R + y) (by rw [hRdef]; linarith [hy.1])).le
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hpos,
        abs_of_nonneg (by linarith [hy.1] : (0 : ℝ) ≤ R + y - 1)]
      have h3 : R + y - 1 ≤ 1 := by linarith [hy.2]
      calc (R + y - 1) * (exp (w (R + y)) * f (R + y)) ≤ 1 * (exp (w (R + y)) * f (R + y)) :=
            mul_le_mul_of_nonneg_right h3 hpos
        _ ≤ _ := by rw [one_mul]; exact hb)
    ((by fun_prop : Continuous fun y : ℝ =>
      6 * Pstar a ^ 2 * hotA β lam s * exp (-(Pstar a / 20 * y))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  have h4 := integral_exp_neg_le (L := 2 - R) (by positivity : 0 < Pstar a / 20)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 * Pstar a ^ 2 * hotA β lam s)
  have e : 6 * Pstar a ^ 2 * hotA β lam s * (1 / (Pstar a / 20)) = 120 * Pstar a * hotA β lam s := by
    field_simp; ring
  rw [Real.norm_eq_abs] at h2
  have h6 : |∫ y in (0 : ℝ)..(2 - R), (R + y - 1) * exp (w (R + y)) * f (R + y)| ≤
      120 * Pstar a * hotA β lam s := by linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ν)]
  have h7 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have e2 : 240 * Pstar a * hotA β lam s = 2 * (120 * Pstar a * hotA β lam s) := by ring
  rw [e2]
  exact mul_le_mul h7 (by simpa only [add_sub_assoc'] using h6) (abs_nonneg _) (by norm_num)

end ThermoBlowup
