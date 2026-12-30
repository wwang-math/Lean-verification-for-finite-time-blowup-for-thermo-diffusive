import ThermoBlowup.FrameRate
import ThermoBlowup.FinS1c
import ThermoBlowup.FinalInst
import ThermoBlowup.DynPF3
import ThermoBlowup.FinalProfileHyp

/-!
# Gaussian norms of the dilated remainders (equation `rc9:Dchi`)

The summary of the section on the four pinned remainders `χ_i = φ_i − c_iF_a`, `i ∈ {1, 2, f, amp}`, ends with two consequences
in Gaussian norms: `‖(1 + x)Dχ_i‖_{X²} ≤ N(a)θ_i√P` and `sup_{[0,3]}|Dχ_i| ≤ N(a)θ_iP`.

* `dil_norm_of_summary`: the pointwise bounds of the summary imply the two consequences;
* `rc9_Dchi_final`: the two estimates for the four selected columns of the final profile family.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ColumnNorms

open ThermoBlowup.Dyn

/-- The Gaussian moment `∫_0^∞e^{-s²/2}(1 + s)^{10}ds`. -/
noncomputable def mom10 : ℝ := ∫ s in Ioi (0 : ℝ), ouW 1 s * (1 + s) ^ 10

lemma mom10_nonneg : 0 ≤ mom10 := setIntegral_nonneg measurableSet_Ioi fun s hs =>
  mul_nonneg (ouW_pos _ _).le (pow_nonneg (by have := mem_Ioi.mp hs; linarith) 10)

lemma integrableOn_mom10 {a : ℝ} (ha : 0 < a) : IntegrableOn (fun s => ouW a s * (1 + s) ^ 10) (Ioi 0) := by
  have := isFiniteMeasure_ouMeasure ha
  have hm : MemLp (fun s : ℝ => (1 + s) ^ 10) 2 (ouMeasure a) :=
    memLp_of_poly_growth ha (by fun_prop) (C := 1) (k := 10) fun s hs => by
      rw [one_mul, abs_of_nonneg (by positivity)]
  exact integrableOn_ouW_mul ha (hm.integrable one_le_two)

/-- `e^{-ax²/4} ≤ 3e^{-a/4}` for `x ≥ 1 − 2/a`. -/
lemma gauss_edge {a x : ℝ} (ha : 400 ≤ a) (hx : 1 - 2 / a ≤ x) :
    Real.exp (-(a * x ^ 2 / 4)) ≤ 3 * Real.exp (-(a / 4)) := by
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ 1 - 2 / a := by rw [sub_nonneg, div_le_one ha0]; linarith
  have h1 := pow_le_pow_left₀ h0 hx 2
  have h2 : a * (1 - 2 / a) ^ 2 = a - 4 + 4 / a := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left h1 ha0.le
  have h4 : 0 ≤ 4 / a := by positivity
  have h5 : -(a * x ^ 2 / 4) ≤ 1 + -(a / 4) := by linarith
  calc _ ≤ Real.exp (1 + -(a / 4)) := Real.exp_le_exp.mpr h5
    _ = Real.exp 1 * Real.exp (-(a / 4)) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (-(a / 4)) := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

set_option maxHeartbeats 1600000 in
/-- **The pointwise bounds of the summary imply the Gaussian bounds** `‖(1 + x)Dχ‖_{X²} ≤ Ca³θ√P` and
`sup_{[0,3]}|Dχ| ≤ 200a²θP`, `D = −x∂_x`. -/
theorem dil_norm_of_summary : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a P μ ν θ xc : ℝ} {u v : ℝ → ℝ}, 400 ≤ a → √a * Real.exp (a / 2) ≤ P →
    P ≤ 4 * √a * Real.exp (a / 2) → 1 / 2 ≤ ν → ν ≤ 1 → 0 ≤ μ → μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) → 0 ≤ θ →
    1 - 1 / a ≤ xc → xc ≤ 1 →
    (∀ x ∈ Icc 0 xc, gwNu a ν x * |deriv u x| ≤ θ * μ * P ∧ gw a x * |deriv v x| ≤ θ) →
    (∀ x ≥ xc, |deriv u x| + |deriv v x| ≤ θ * P * (1 + x) ^ 3) →
    x2Norm a (fun x => (1 + x) * Dyn.dilOp u x) (fun x => (1 + x) * Dyn.dilOp v x) ≤ C * a ^ 3 * θ * √P ∧
      ∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp u x| + |Dyn.dilOp v x| ≤ 200 * a ^ 2 * θ * P := by
  refine ⟨√(324 + 36864 * mom10), Real.sqrt_nonneg _,
    fun {a P μ ν θ xc u v} ha hPl hPu hν1 hν2 hμ0 hμ hθ hxc0 hxc1 hcold hrest => ?_⟩
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith
  have hm := mom10_nonneg
  have hs0 : 0 < √a := Real.sqrt_pos.mpr ha0
  have hs1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hss : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hsa : √a ≤ a := by nlinarith
  have hB := Real.exp_pos (a / 2)
  have hPB : Real.exp (a / 2) ≤ P := le_trans (le_mul_of_one_le_left hB.le hs1) hPl
  have hP0 : 0 < P := lt_of_lt_of_le hB hPB
  have hP1 : 1 ≤ P := le_trans (Real.one_le_exp (by linarith)) hPB
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsPP : √P * √P = P := Real.mul_self_sqrt hP0.le
  have hxc : 0 ≤ xc := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
    linarith
  -- `e^{a/4} ≤ √P` and `Pe^{-a/4} ≤ 2a√P`
  have hq1 : Real.exp (a / 4) ≤ √P := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (a / 4) = a / 2 := by push_cast; ring
    rw [this]; exact hPB
  have hq2 : P * Real.exp (-(a / 4)) ≤ 2 * a * √P := by
    have h1 : √P ≤ 2 * a * Real.exp (a / 4) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h2 : (2 * a * Real.exp (a / 4)) ^ 2 = 4 * a * a * Real.exp (a / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (a / 4) = a / 2 := by push_cast; ring
        rw [this]; ring
      rw [h2]
      refine hPu.trans (mul_le_mul_of_nonneg_right ?_ hB.le)
      nlinarith
    calc P * Real.exp (-(a / 4)) = √P * (√P * Real.exp (-(a / 4))) := by rw [← mul_assoc, hsPP]
      _ ≤ √P * (2 * a * Real.exp (a / 4) * Real.exp (-(a / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hsP.le
      _ = 2 * a * √P := by rw [mul_assoc (2 * a), ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  have hq3 : P * Real.exp (-(a / 2)) ≤ 4 * a := by
    calc P * Real.exp (-(a / 2)) ≤ 4 * √a * Real.exp (a / 2) * Real.exp (-(a / 2)) :=
          mul_le_mul_of_nonneg_right hPu (Real.exp_pos _).le
      _ = 4 * √a := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 4 * a := by linarith
  -- the derivatives on the cold interval
  have hcu : ∀ x ∈ Icc 0 xc, |deriv u x| ≤ 4 * a ^ 2 * θ * P * Real.exp (-(a / (2 * ν)) + a * x ^ 2 / (2 * ν)) := by
    intro x hx
    have h1 := (hcold x hx).1
    unfold gwNu at h1
    have h2 : Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a / ν * x ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, show a * x ^ 2 / (2 * ν) + -(a / ν * x ^ 2) / 2 = 0 by field_simp; ring, Real.exp_zero]
    calc |deriv u x| = Real.exp (a * x ^ 2 / (2 * ν)) * (Real.exp (-(a / ν * x ^ 2) / 2) * |deriv u x|) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ Real.exp (a * x ^ 2 / (2 * ν)) * (θ * μ * P) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (a * x ^ 2 / (2 * ν)) * (θ * (4 * a ^ 2 * Real.exp (-(a / (2 * ν)))) * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ hθ) hP0.le)
            (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add]; ring
  have hcv : ∀ x ∈ Icc 0 xc, |deriv v x| ≤ θ * Real.exp (a * x ^ 2 / 2) := by
    intro x hx
    have h1 := (hcold x hx).2
    unfold gw at h1
    have h2 : Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * x ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, show a * x ^ 2 / 2 + -(a * x ^ 2) / 2 = 0 by ring, Real.exp_zero]
    calc |deriv v x| = Real.exp (a * x ^ 2 / 2) * (Real.exp (-(a * x ^ 2) / 2) * |deriv v x|) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ Real.exp (a * x ^ 2 / 2) * θ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  constructor
  · -- the norm
    unfold x2Norm
    obtain ⟨A, hA⟩ : ∃ A, A = 18 * a ^ 3 * θ * √P := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    obtain ⟨M, hM⟩ : ∃ M, M = θ ^ 2 * P ^ 2 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have hi := integrableOn_mom10 ha0
    have hsub : Ioi xc ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hxc hx
    have hgw : ∀ x, gw a x = ouW a x := fun x => by unfold gw ouW; ring_nf
    -- the dominating function
    have hdom : ∀ x ∈ Ioi (0 : ℝ), (((1 + x) * Dyn.dilOp u x) ^ 2 + ((1 + x) * Dyn.dilOp v x) ^ 2) * gw a x ≤
        (Ioc 0 xc).indicator (fun _ => A ^ 2) x + (Ioi xc).indicator (fun x => M * (ouW a x * (1 + x) ^ 10)) x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hsq : ((1 + x) * Dyn.dilOp u x) ^ 2 + ((1 + x) * Dyn.dilOp v x) ^ 2 ≤
          (x * (1 + x) * (|deriv u x| + |deriv v x|)) ^ 2 := by
        unfold Dyn.dilOp
        have e1 : ((1 + x) * -(x * deriv u x)) ^ 2 = (x * (1 + x)) ^ 2 * |deriv u x| ^ 2 := by rw [sq_abs]; ring
        have e2 : ((1 + x) * -(x * deriv v x)) ^ 2 = (x * (1 + x)) ^ 2 * |deriv v x| ^ 2 := by rw [sq_abs]; ring
        have e4 : (x * (1 + x) * (|deriv u x| + |deriv v x|)) ^ 2 =
            (x * (1 + x)) ^ 2 * (|deriv u x| + |deriv v x|) ^ 2 := mul_pow _ _ 2
        rw [e1, e2, e4, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (x * (1 + x)))
        have h0 := mul_nonneg (abs_nonneg (deriv u x)) (abs_nonneg (deriv v x))
        have e3 : (|deriv u x| + |deriv v x|) ^ 2 = |deriv u x| ^ 2 + |deriv v x| ^ 2 + 2 * (|deriv u x| * |deriv v x|) := by
          ring
        rw [e3]; linarith
      rcases le_or_gt x xc with h | h
      · rw [indicator_of_mem (show x ∈ Ioc 0 xc from ⟨hx0, h⟩), indicator_of_notMem (show x ∉ Ioi xc from not_lt.mpr h),
          add_zero]
        have hx1 : x ≤ 1 := h.trans hxc1
        have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
        have h1 := hcu x ⟨hx0.le, h⟩
        have h2 := hcv x ⟨hx0.le, h⟩
        have hw0 := Real.exp_pos (-(a * x ^ 2 / 4))
        have k1 : |deriv u x| * Real.exp (-(a * x ^ 2 / 4)) ≤ 8 * a ^ 3 * θ * √P := by
          have h3 : Real.exp (-(a / (2 * ν)) + a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / 4)) ≤ Real.exp (-(a / 4)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h5 : a / 4 ≤ a / (2 * ν) := div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
            have h6 : a * x ^ 2 / (2 * ν) = a / (2 * ν) * x ^ 2 := by ring
            have h7 := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr h5)
            rw [h6]; linarith
          calc _ ≤ 4 * a ^ 2 * θ * P * Real.exp (-(a / (2 * ν)) + a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / 4)) :=
                mul_le_mul_of_nonneg_right h1 hw0.le
            _ = 4 * a ^ 2 * θ * P * (Real.exp (-(a / (2 * ν)) + a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / 4))) := by
                ring
            _ ≤ 4 * a ^ 2 * θ * P * Real.exp (-(a / 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 4 * a ^ 2 * θ * (P * Real.exp (-(a / 4))) := by ring
            _ ≤ 4 * a ^ 2 * θ * (2 * a * √P) := mul_le_mul_of_nonneg_left hq2 (by positivity)
            _ = _ := by ring
        have k2 : |deriv v x| * Real.exp (-(a * x ^ 2 / 4)) ≤ a ^ 3 * θ * √P := by
          calc _ ≤ θ * Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * x ^ 2 / 4)) := mul_le_mul_of_nonneg_right h2 hw0.le
            _ = θ * Real.exp (a * x ^ 2 / 4) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ θ * √P := by
                refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) hq1) hθ
                have := mul_le_mul_of_nonneg_left hx2 ha0.le
                linarith
            _ ≤ a ^ 3 * (θ * √P) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha1)
            _ = _ := by ring
        have e : (x * (1 + x) * (|deriv u x| + |deriv v x|)) ^ 2 * gw a x =
            (x * (1 + x) * (|deriv u x| * Real.exp (-(a * x ^ 2 / 4)) + |deriv v x| * Real.exp (-(a * x ^ 2 / 4)))) ^ 2 := by
          have : gw a x = Real.exp (-(a * x ^ 2 / 4)) ^ 2 := by
            unfold gw; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [this]; ring
        refine (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans ?_
        rw [e]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have hx3 : x * (1 + x) ≤ 2 := by
          have := mul_le_mul hx1 (by linarith : 1 + x ≤ 2) (by linarith) zero_le_one
          linarith
        calc _ ≤ 2 * (8 * a ^ 3 * θ * √P + a ^ 3 * θ * √P) :=
              mul_le_mul hx3 (add_le_add k1 k2) (by positivity) zero_le_two
          _ = A := by rw [hA]; ring
      · rw [indicator_of_notMem (show x ∉ Ioc 0 xc from fun h' => not_le.mpr h h'.2), zero_add,
          indicator_of_mem (show x ∈ Ioi xc from h)]
        have h1 := hrest x h.le
        refine (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans ?_
        rw [hgw]
        have h2 : (x * (1 + x) * (|deriv u x| + |deriv v x|)) ^ 2 ≤ M * (1 + x) ^ 10 := by
          have h3 : x * (1 + x) * (|deriv u x| + |deriv v x|) ≤ θ * P * (1 + x) ^ 5 := by
            calc _ ≤ (1 + x) * (1 + x) * (θ * P * (1 + x) ^ 3) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) h1 (by positivity) (by positivity)
              _ = _ := by ring
          calc _ ≤ (θ * P * (1 + x) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
            _ = _ := by rw [hM]; ring
        calc _ ≤ M * (1 + x) ^ 10 * ouW a x := mul_le_mul_of_nonneg_right h2 (ouW_pos _ _).le
          _ = _ := by ring
    have hI1 : IntegrableOn ((Ioc 0 xc).indicator fun _ => A ^ 2) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn
    have hI2 : IntegrableOn ((Ioi xc).indicator fun x => M * (ouW a x * (1 + x) ^ 10)) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr ((hi.mono_set hsub).const_mul M)).integrableOn
    have hint : ∫ x in Ioi (0 : ℝ), (((1 + x) * Dyn.dilOp u x) ^ 2 + ((1 + x) * Dyn.dilOp v x) ^ 2) * gw a x ≤
        A ^ 2 + M * (ouW a xc * (1 + xc) ^ 10 * mom10) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by positivity) (gw_pos a x).le) (hI1.add hI2)
        (ae_restrict_of_forall_mem measurableSet_Ioi hdom)).trans ?_
      rw [Pi.add_def, integral_add hI1 hI2]
      refine add_le_add ?_ ?_
      · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (show Ioc (0 : ℝ) xc ⊆ Ioi 0 from fun x hx => hx.1),
          setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hxc, smul_eq_mul]
        exact mul_le_of_le_one_left (sq_nonneg A) hxc1
      · rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ((gauss_poly_tail ha0 10 hxc).trans ?_) hM0
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ouW_pos _ _).le (by positivity))
        refine setIntegral_mono_on hi (integrableOn_mom10 one_pos) measurableSet_Ioi fun s hs => ?_
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by have := mem_Ioi.mp hs; linarith) 10)
        unfold ouW
        refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ two_pos.le))
        exact mul_le_mul_of_nonneg_right ha1 (sq_nonneg s)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hint.trans ?_⟩
    have h5 : ouW a xc ≤ 9 * Real.exp (-(a / 2)) := by
      have h21 : 1 / a ≤ 2 / a := div_le_div_of_nonneg_right (by norm_num) ha0.le
      have h6 := gauss_edge ha (x := xc) (by linarith)
      have h7 : ouW a xc = Real.exp (-(a * xc ^ 2 / 4)) ^ 2 := by
        unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h7]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le h6 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * -(a / 4) = -(a / 2) := by push_cast; ring
      rw [this]; norm_num
    have h6 : (1 + xc) ^ 10 ≤ 1024 := by
      have : (1 + xc) ^ 10 ≤ 2 ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
      linarith
    have h7 : M * (ouW a xc * (1 + xc) ^ 10 * mom10) ≤ 36864 * mom10 * (a ^ 6 * θ ^ 2 * P) := by
      calc _ ≤ M * (9 * Real.exp (-(a / 2)) * 1024 * mom10) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul h5 h6 (by positivity) (by positivity)) hm) hM0
        _ = 9216 * mom10 * θ ^ 2 * P * (P * Real.exp (-(a / 2))) := by rw [hM]; ring
        _ ≤ 9216 * mom10 * θ ^ 2 * P * (4 * a) := mul_le_mul_of_nonneg_left hq3 (by positivity)
        _ = 36864 * mom10 * (a * (θ ^ 2 * P)) := by ring
        _ ≤ 36864 * mom10 * (a ^ 6 * (θ ^ 2 * P)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ ha1 (by norm_num)) (by positivity))
              (by positivity)
        _ = _ := by ring
    have h8 : A ^ 2 = 324 * (a ^ 6 * θ ^ 2 * P) := by
      rw [hA, mul_pow, Real.sq_sqrt hP0.le]; ring
    have h9 : (√(324 + 36864 * mom10) * a ^ 3 * θ * √P) ^ 2 = (324 + 36864 * mom10) * (a ^ 6 * θ ^ 2 * P) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hP0.le]; ring
    rw [h9, h8, add_mul]
    linarith
  · -- the supremum
    intro x hx
    unfold Dyn.dilOp
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx.1, ← mul_add]
    have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have hθP : 0 ≤ θ * P := by positivity
    rcases le_or_gt x xc with h | h
    · have hx1 : x ≤ 1 := h.trans hxc1
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx1
      have h1 := hcu x ⟨hx.1, h⟩
      have h2 := hcv x ⟨hx.1, h⟩
      have h3 : Real.exp (-(a / (2 * ν)) + a * x ^ 2 / (2 * ν)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have h6 : a * x ^ 2 / (2 * ν) = a / (2 * ν) * x ^ 2 := by ring
        have h7 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ a / (2 * ν))
        rw [h6]; linarith
      have h4 : Real.exp (a * x ^ 2 / 2) ≤ P := le_trans (Real.exp_le_exp.mpr (by nlinarith)) hPB
      have h5 : |deriv u x| ≤ 4 * a ^ 2 * θ * P := h1.trans (mul_le_of_le_one_right (by positivity) h3)
      have h6 : |deriv v x| ≤ θ * P := h2.trans (mul_le_mul_of_nonneg_left h4 hθ)
      have h7 := mul_le_mul_of_nonneg_right ha2 hθP
      calc _ ≤ 1 * (4 * a ^ 2 * θ * P + θ * P) := mul_le_mul hx1 (add_le_add h5 h6) (by positivity) zero_le_one
        _ ≤ _ := by nlinarith
    · have h1 := hrest x h.le
      have h2 : (1 + x) ^ 3 ≤ 64 := by
        have : (1 + x) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 3
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hθP
      have h7 := mul_le_mul_of_nonneg_right ha2 hθP
      calc _ ≤ 3 * (θ * P * 64) := mul_le_mul hx.2 (h1.trans h3) (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith

/-- Beyond the cold cut a point lies on the strip or on the hot side. -/
lemma strip_or_hot {k P x : ℝ} (hP : 0 < P) (hx : Dyn.cutPoint (-k) P ≤ x) :
    |Dyn.etaCoord P x| ≤ k * Real.log P ∨ Dyn.cutPoint k P ≤ x := by
  unfold Dyn.cutPoint at hx ⊢
  unfold Dyn.etaCoord
  have h1 : (-k * Real.log P - innerC0) / P ≤ x - 1 := by linarith
  rw [div_le_iff₀ hP] at h1
  rcases le_total (innerC0 + P * (x - 1)) (k * Real.log P) with h | h
  · left; rw [abs_le]; constructor <;> nlinarith
  · right
    have h2 : (k * Real.log P - innerC0) / P ≤ x - 1 := by rw [div_le_iff₀ hP]; nlinarith
    linarith

/-- The cold cut lies in `[1 − 1/a, 1]`. -/
lemma cut_mem {a P k : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hk : 1 ≤ k) (hlog : Real.log P ≤ a) (hlog2 : 2 ≤ Real.log P)
    (hs : (k + 1) * a ^ 2 ≤ P) : 1 - 1 / a ≤ Dyn.cutPoint (-k) P ∧ Dyn.cutPoint (-k) P ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  unfold Dyn.cutPoint
  constructor
  · have h1 : (k * Real.log P + innerC0) / P ≤ 1 / a := by
      rw [div_le_div_iff₀ hP0 ha0]
      have h2 : k * Real.log P ≤ k * a := mul_le_mul_of_nonneg_left hlog (by linarith)
      have h3 : (k * Real.log P + innerC0) * a ≤ (k * a + 1) * a :=
        mul_le_mul_of_nonneg_right (by linarith [hc.2]) ha0.le
      nlinarith
    have e : (-k * Real.log P - innerC0) / P = -((k * Real.log P + innerC0) / P) := by ring
    rw [e]; linarith
  · have h1 : (-k * Real.log P - innerC0) / P ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hP0.le
      nlinarith [hc.1]
    linarith

open ThermoBlowup.Dyn.Final ThermoBlowup.Modes in
set_option maxHeartbeats 3200000 in
/-- **Equation `rc9:Dchi` for the final profile family**: there is a polynomial `N` such that for the four selected columns
`i ∈ {1, 2, f, amp}`, with the scales `θ_i` of `(rc9:scales)` formed with `N` (and any polynomial `N₀` in `ϖ_1`), for all
large `β`: `‖(1 + x)Dχ_i‖_{X²} ≤ θ_i√P` and `sup_{[0,3]}|Dχ_i| ≤ θ_iP`. -/
theorem rc9_Dchi_final : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 2 / 3 ≤ ν →
    ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → ∀ Φ : FinalData ν wPin, ∃ N : PosPoly, ∀ Np : PosPoly,
      ∃ βstar : ℝ, ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := Dyn.refP ν β
        let S := Φ.PF.five β hβ
        ∀ i ∈ selectedModes,
          let θi := colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
          x2Norm a (fun x => (1 + x) * Dyn.dilOp (S.chiU i) x) (fun x => (1 + x) * Dyn.dilOp (S.chiV i) x) ≤ θi * √P ∧
          ∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp (S.chiU i) x| + |Dyn.dilOp (S.chiV i) x| ≤ θi * P := by
  obtain ⟨ε₁, hε₁, h1⟩ := final_columns
  obtain ⟨ε₂, hε₂, h2⟩ := FrameRate.frame_factors_bounded
  obtain ⟨C₀, hC₀, hdil⟩ := dil_norm_of_summary
  obtain ⟨Np₀, hunif⟩ := Dyn.PF.profileHypH1_H9_unif
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 hν23 {wPin} hw Φ => ?_⟩
  have cols := (h1 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂])) hw).2 Φ
  obtain ⟨-, hϖ⟩ := h2 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂])) _ Φ.isNamed.named.frame
  obtain ⟨β₁, hϖ1⟩ := hϖ Np₀
  have hν1 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, hν1.le⟩
  -- the cuts
  obtain ⟨K₁, -, hfr⟩ := cols.frames hν23 hν1 Np₀ (1 / 800) 40000 (1 / 100) 21 6 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨c₂, hc₂, hfa⟩ := cols.fast hν23 hν1
  obtain ⟨K₂, -, hfa⟩ := hfa Np₀ (1 / 800) 40000 (1 / 100) 21 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K₃, ham⟩ := cols.amp
  obtain ⟨K₄, hk2⟩ := S.cutsK2_final Φ 6 8
  obtain ⟨k, hk⟩ : ∃ k, k = max 1 (max (max K₁ K₂) (max K₃ K₄)) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hk]; exact le_max_left _ _
  have hkK1 : K₁ ≤ k := by rw [hk]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hkK2 : K₂ ≤ k := by rw [hk]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hkK3 : K₃ ≤ k := by rw [hk]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hkK4 : K₄ ≤ k := by rw [hk]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨C, hCH, hCH0, hCKf⟩ : ∃ C : CutsData, C.H = 6 ∧ C.H0 = 8 ∧ C.Kf = k :=
    ⟨Dyn.PF.mkCutsData 6 4 8 k 1 1 1 1 le_rfl le_rfl le_rfl (by linarith) one_pos one_pos one_pos le_rfl, rfl, rfl, rfl⟩
  have hCK : 8 * k + 8 ≤ C.K := by have := C.hK_ge_Kf; rwa [hCKf] at this
  obtain ⟨kc, hkc⟩ : ∃ kc, kc = C.K - 1 := ⟨_, rfl⟩
  have hkc1 : 1 ≤ kc := by linarith
  obtain ⟨N₁, b₁, -, hF⟩ := hfr C kc hCH.le (by linarith) (by linarith)
  obtain ⟨N₂, b₂, -, hG⟩ := hfa C kc hCH.le (by linarith) (by linarith)
  obtain ⟨N₃, b₃, -, hA⟩ := ham C (by linarith)
  obtain ⟨Np₄, N₄, b₄, -, hT⟩ := hk2 C hCH hCH0 (by rw [hCKf]; exact hkK4)
  obtain ⟨b₅, hH⟩ := hunif C
  obtain ⟨b₆, hcp⟩ := FrameRate.cold_prof_family
  obtain ⟨b₇, hsc⟩ := eventually_atTop.mp ((tendsto_order.1 (FimiSpec.pow_div_scale hνI 2)).2 (1 / (C.K + 1))
    (by have : 0 < C.K := by linarith
        positivity))
  obtain ⟨b₈, hF0⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- the polynomial
  obtain ⟨N₀, hN₀⟩ := DynCold.exists_posPoly_ge (C₀ + 200) 3
  obtain ⟨Q, hQ⟩ : ∃ Q : PosPoly, ∀ a : ℝ, Q.eval a = N₁.eval a * Real.exp 12 + 1 + (N₂.eval a * 2 + 1) +
      (N₃.eval a + N₄.eval a) :=
    ⟨(((N₁.mul (PosPoly.const (Real.exp 12) (Real.exp_pos _))).add (PosPoly.const 1 one_pos)).add
      ((N₂.mul (PosPoly.const 2 two_pos)).add (PosPoly.const 1 one_pos))).add (N₃.add N₄), fun a => by
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]⟩
  refine ⟨N₀.mul Q, fun Np => ?_⟩
  obtain ⟨b₉, hone⟩ := FrameCol.one_le_frameVarpi hνI Np
  refine ⟨max (max (max β₁ b₁) (max b₂ b₃)) (max (max b₄ b₅) (max (max b₆ b₇) (max b₈ b₉))), fun β hβ hβs => ?_⟩
  simp only [max_le_iff] at hβs
  obtain ⟨⟨⟨s0, s1⟩, s2, s3⟩, ⟨s4, s5⟩, ⟨s6, s7⟩, s8, s9⟩ := hβs
  intro a P S i hi θi
  have hcp' := hcp β s6 ν hνI
  have Fc := hF0 β s8 ν hνI
  have hHyp := hH β s5 ν hνI
  have ha4 : 400 ≤ a := hcp'.ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨hPl, hPu⟩ := Pstar_bounds ha1
  have hP8 : (10 : ℝ) ^ 8 ≤ P := Fc.hPb
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hlogP : Real.log P ≤ a := Fc.hlogP
  have hlogP2 : 2 ≤ Real.log P := by
    have h3 : a / 2 ≤ Real.log P := by
      rw [Real.le_log_iff_exp_le hP0]; exact Fc.hexpP
    linarith
  have hsc' : (C.K + 1) * a ^ 2 ≤ P := by
    have h3 := hsc β s7
    rw [div_lt_div_iff₀ hP0 (by linarith)] at h3
    linarith
  have hsc'' : (kc + 1) * a ^ 2 ≤ P := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)) hsc'
    linarith
  have hN1 := N₁.eval_pos ha0.le
  have hN2 := N₂.eval_pos ha0.le
  have hN3 := N₃.eval_pos ha0.le
  have hN4 := N₄.eval_pos ha0.le
  have hQa := hQ a
  have hN0a := hN₀ a ha0.le
  have he12 := Real.exp_pos 12
  have hpow : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have hsP := Real.sqrt_nonneg P
  have hPneg : ∀ {h : ℝ}, 0 ≤ h → P ^ (-h) ≤ 1 := fun hh => Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hNe : (N₀.mul Q).eval a = N₀.eval a * Q.eval a := PosPoly.eval_mul _ _ _
  -- the conclusion from the summary with the scale `q σ`, `q ≤ Q(a)`, `N(a)σ ≤ θ_i`
  have fin : ∀ {q σ : ℝ} {K : ℝ}, 0 ≤ σ → 0 ≤ q → q ≤ Q.eval a → (N₀.mul Q).eval a * σ ≤ θi → 1 ≤ K →
      (K + 1) * a ^ 2 ≤ P →
      (∀ x ∈ Icc 0 (Dyn.cutPoint (-K) P), gwNu a ν x * |deriv (S.chiU i) x| ≤ q * σ * refMu ν β * P ∧
        gw a x * |deriv (S.chiV i) x| ≤ q * σ) →
      (∀ x ≥ Dyn.cutPoint (-K) P, |deriv (S.chiU i) x| + |deriv (S.chiV i) x| ≤ q * σ * P * (1 + x) ^ 3) →
      x2Norm a (fun x => (1 + x) * Dyn.dilOp (S.chiU i) x) (fun x => (1 + x) * Dyn.dilOp (S.chiV i) x) ≤ θi * √P ∧
        ∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp (S.chiU i) x| + |Dyn.dilOp (S.chiV i) x| ≤ θi * P := by
    intro q σ K hσ hq hqQ hθ hK hs hcold hrest
    obtain ⟨m1, m2⟩ := cut_mem ha1 hP1 hK hlogP hlogP2 hs
    obtain ⟨n1, n2⟩ := hdil ha4 hPl hPu hνI.1 hνI.2 hcp'.hμ0 hcp'.hμ (mul_nonneg hq hσ) m1 m2 hcold hrest
    have hqσ : q * σ ≤ Q.eval a * σ := mul_le_mul_of_nonneg_right hqQ hσ
    have hqσ0 : 0 ≤ q * σ := mul_nonneg hq hσ
    have hQσ0 : 0 ≤ Q.eval a * σ := hqσ0.trans hqσ
    rw [hNe] at hθ
    have k1 : C₀ * a ^ 3 * (q * σ) ≤ θi := by
      refine le_trans ?_ hθ
      calc _ ≤ N₀.eval a * (Q.eval a * σ) := mul_le_mul (by nlinarith) hqσ hqσ0 (N₀.eval_pos ha0.le).le
        _ = _ := by ring
    have k2 : 200 * a ^ 2 * (q * σ) ≤ θi := by
      refine le_trans ?_ hθ
      calc _ ≤ N₀.eval a * (Q.eval a * σ) := mul_le_mul (by nlinarith) hqσ hqσ0 (N₀.eval_pos ha0.le).le
        _ = _ := by ring
    refine ⟨n1.trans (mul_le_mul_of_nonneg_right k1 hsP), fun x hx => (n2 x hx).trans
      (mul_le_mul_of_nonneg_right k2 hP0.le)⟩
  -- points beyond the cold cut are nonnegative
  have hxpos : ∀ {K x : ℝ}, 1 ≤ K → (K + 1) * a ^ 2 ≤ P → Dyn.cutPoint (-K) P ≤ x → 0 ≤ x := by
    intro K x hK hs hx
    have := (cut_mem ha1 hP1 hK hlogP hlogP2 hs).1
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
    linarith
  have hcube : ∀ {x : ℝ}, 0 ≤ x → 1 ≤ (1 + x) ^ 3 ∧ 1 + x ≤ (1 + x) ^ 3 ∧ (1 + x) ^ 2 ≤ (1 + x) ^ 3 := fun {x} hx =>
    ⟨one_le_pow₀ (by linarith), le_self_pow₀ (by linarith) (by norm_num), pow_le_pow_right₀ (by linarith) (by norm_num)⟩
  -- the frame columns
  have frame : ∀ j ∈ frameModes, j = i → frameVarpi ν β (S.eig j) Np₀ ≤ Real.exp 12 →
      (N₀.mul Q).eval a * |S.pinCoeff j| ≤ θi →
      x2Norm a (fun x => (1 + x) * Dyn.dilOp (S.chiU i) x) (fun x => (1 + x) * Dyn.dilOp (S.chiV i) x) ≤ θi * √P ∧
        ∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp (S.chiU i) x| + |Dyn.dilOp (S.chiV i) x| ≤ θi * P := by
    intro j hj hji hϖj hθ
    obtain ⟨g1, g2, g3⟩ := hF β hβ s1 hHyp j hj
    rw [hji] at g1 g2 g3 hϖj hθ
    have hσ := abs_nonneg (S.pinCoeff i)
    have hq0 : 0 ≤ N₁.eval a * Real.exp 12 + 1 := by positivity
    have hϖ0 : 0 ≤ frameVarpi ν β (S.eig i) Np₀ := by
      unfold frameVarpi
      exact Real.rpow_nonneg (mul_nonneg (Np₀.eval_pos ha0.le).le hP0.le) _
    have hθj : N₁.eval a * frameVarpi ν β (S.eig i) Np₀ * |S.pinCoeff i| ≤ N₁.eval a * Real.exp 12 * |S.pinCoeff i| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖj hN1.le) hσ
    have hθj' : N₁.eval a * Real.exp 12 * |S.pinCoeff i| ≤ (N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i| :=
      mul_le_mul_of_nonneg_right (by linarith) hσ
    refine fin (q := N₁.eval a * Real.exp 12 + 1) (σ := |S.pinCoeff i|) (K := kc) hσ hq0 (by rw [hQa]; linarith) hθ hkc1
      hsc'' (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨-, -, g4, g5⟩ := g3 x hx
      refine ⟨g4.trans ?_, g5.trans (hθj.trans hθj')⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hθj.trans hθj') hcp'.hμ0) hP0.le
    · have hx0 := hxpos hkc1 hsc'' hx
      obtain ⟨c1, c2, c3⟩ := hcube hx0
      have hqσ0 : 0 ≤ (N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i| := mul_nonneg hq0 hσ
      rcases strip_or_hot hP0 hx with h | h
      · have h3 := g2 x hx0 h
        have h4 : P⁻¹ * (|deriv (S.chiU i) x| + |deriv (S.chiV i) x|) ≤ (N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i| := by
          have := abs_nonneg (S.chiU i x)
          have := abs_nonneg (S.chiV i x)
          linarith
        rw [inv_mul_le_iff₀ hP0] at h4
        calc _ ≤ P * ((N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i|) := h4
          _ = (N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i| * P * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
      · obtain ⟨h3, h4⟩ := g1 x h
        have h5 : |deriv (S.chiV i) x| ≤ N₁.eval a * Real.exp 12 * |S.pinCoeff i| * (1 + x) ^ 3 := by
          have h6 := abs_nonneg (S.chiV i x)
          calc _ ≤ N₁.eval a * frameVarpi ν β (S.eig i) Np₀ * |S.pinCoeff i| * (1 + x) := by linarith
            _ ≤ _ := mul_le_mul hθj c2 (by linarith) (by positivity)
        have h7 : |deriv (S.chiU i) x| ≤ |S.pinCoeff i| * (1 + x) ^ 3 := by
          have h6 := abs_nonneg (S.chiU i x)
          calc _ ≤ P ^ (-(6 : ℝ)) * |S.pinCoeff i| * (1 + x) ^ 3 := by linarith
            _ ≤ 1 * |S.pinCoeff i| * (1 + x) ^ 3 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPneg (by norm_num)) hσ) (by positivity)
            _ = _ := by ring
        calc _ ≤ (N₁.eval a * Real.exp 12 + 1) * |S.pinCoeff i| * 1 * (1 + x) ^ 3 := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 hqσ0) (by positivity)
  have hNQ0 : 0 ≤ (N₀.mul Q).eval a := ((N₀.mul Q).eval_pos ha0.le).le
  simp only [selectedModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hi | hi | hi | hi
  · -- the first frame column
    refine frame .frame1 (by simp [frameModes]) hi.symm ?_ ?_
    · have e : S.eig .frame1 = frameLam Φ.lam 1 β := by
        have := Φ.isNamed.eig_eq β hβ .frame1
        simpa [frameLam] using this
      rw [e]; exact (hϖ1 β s0).1
    · show _ ≤ colScale ν β Np (N₀.mul Q) (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
      rw [hi]
      show _ ≤ (N₀.mul Q).eval a * frameVarpi ν β (S.eig .frame1) Np * |S.pinCoeff .frame1|
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact le_mul_of_one_le_right hNQ0 (hone β s9 _)
  · -- the second frame column
    refine frame .frame2 (by simp [frameModes]) hi.symm ?_ ?_
    · have e : S.eig .frame2 = frameLam Φ.lam 2 β := by
        have := Φ.isNamed.eig_eq β hβ .frame2
        simpa [frameLam] using this
      rw [e]; exact (hϖ1 β s0).2.trans (Real.exp_le_exp.mpr (by norm_num))
    · show _ ≤ colScale ν β Np (N₀.mul Q) (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
      rw [hi]; exact le_of_eq rfl
  · -- the fast column
    have hθ : (N₀.mul Q).eval a * P ≤ θi := by
      show _ ≤ colScale ν β Np (N₀.mul Q) (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
      rw [hi]; exact le_of_eq rfl
    obtain ⟨g1, g2, g3⟩ := hG β hβ s2 hHyp
    rw [← hi] at g1 g2 g3
    have hq0 : 0 ≤ N₂.eval a * 2 + 1 := by positivity
    have hθf : N₂.eval a * P ≤ (N₂.eval a * 2 + 1) * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
    refine fin (q := N₂.eval a * 2 + 1) (σ := P) (K := kc) hP0.le hq0 (by rw [hQa]; nlinarith) hθ hkc1 hsc''
      (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨-, -, -, g4, g5⟩ := g1 x hx
      exact ⟨g4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθf hcp'.hμ0) hP0.le), g5.trans hθf⟩
    · have hx0 := hxpos hkc1 hsc'' hx
      obtain ⟨c1, c2, c3⟩ := hcube hx0
      rcases strip_or_hot hP0 hx with h | h
      · have h3 := g2 x hx0 h
        have h4 : P⁻¹ * (|deriv (S.chiU i) x| + |deriv (S.chiV i) x|) ≤ (N₂.eval a * 2 + 1) * P := by
          have := abs_nonneg (S.chiU i x)
          have := abs_nonneg (S.chiV i x)
          linarith
        rw [inv_mul_le_iff₀ hP0] at h4
        calc _ ≤ P * ((N₂.eval a * 2 + 1) * P) := h4
          _ = (N₂.eval a * 2 + 1) * P * P * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
      · obtain ⟨-, h4, h5⟩ := g3 x h
        have hexp : Real.exp (-(c₂ * P * (x - Dyn.cutPoint kc P))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (by linarith)))
        have h6 : N₂.eval a * P * P * Real.exp (-(c₂ * P * (x - Dyn.cutPoint kc P))) ≤ N₂.eval a * P * P :=
          mul_le_of_le_one_right (by positivity) hexp
        have h7 : |deriv (S.chiU i) x| ≤ (1 + x) ^ 3 := by
          have h8 := abs_nonneg (S.chiU i x)
          calc _ ≤ P ^ (-(6 : ℝ)) * (1 + x) ^ 3 := by linarith
            _ ≤ 1 * (1 + x) ^ 3 := mul_le_mul_of_nonneg_right (hPneg (by norm_num)) (by positivity)
            _ = _ := one_mul _
        have h8 : N₂.eval a * (1 + x) ≤ N₂.eval a * (1 + x) ^ 3 := mul_le_mul_of_nonneg_left c2 hN2.le
        have h9 : N₂.eval a * P * P ≤ N₂.eval a * P * P * (1 + x) ^ 3 := le_mul_of_one_le_right (by positivity) c1
        have hPP : 1 ≤ P * P := by nlinarith
        have hw : 0 ≤ (1 + x) ^ 3 := by positivity
        have h10 : (N₂.eval a + 1) * (1 + x) ^ 3 ≤ (N₂.eval a + 1) * (1 + x) ^ 3 * (P * P) :=
          le_mul_of_one_le_right (by positivity) hPP
        calc _ ≤ N₂.eval a * P * P * (1 + x) ^ 3 + (N₂.eval a + 1) * (1 + x) ^ 3 := by linarith
          _ ≤ N₂.eval a * P * P * (1 + x) ^ 3 + (N₂.eval a + 1) * (1 + x) ^ 3 * (P * P) := by linarith
          _ = _ := by ring
  · -- the amplitude column
    have hθ : (N₀.mul Q).eval a * (1 / P) ≤ θi := by
      show _ ≤ colScale ν β Np (N₀.mul Q) (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
      rw [hi, mul_one_div]; exact le_of_eq rfl
    obtain ⟨g1, g2, g3⟩ := hA β hβ s3
    have g4 := hT β hβ s4 i (by rw [hi]; simp [selectedModes])
    rw [← hi] at g1 g2 g3
    have hσ : 0 ≤ 1 / P := by positivity
    have hCK1 : 1 ≤ C.K := by linarith
    have hθa : N₃.eval a / P ≤ (N₃.eval a + N₄.eval a) * (1 / P) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hP0.le
    refine fin (q := N₃.eval a + N₄.eval a) (σ := 1 / P) (K := C.K) hσ (by linarith) (by rw [hQa]; nlinarith) hθ hCK1
      hsc' (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨-, -, g5, g6⟩ := g1 x hx
      exact ⟨g5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθa hcp'.hμ0) hP0.le), g6.trans hθa⟩
    · have hx0 := hxpos hCK1 hsc' hx
      obtain ⟨c1, c2, c3⟩ := hcube hx0
      rcases strip_or_hot hP0 hx with h | h
      · have h3 := g2 x hx0 h
        have h4 : P⁻¹ * (|deriv (S.chiU i) x| + |deriv (S.chiV i) x|) ≤ (N₃.eval a + N₄.eval a) * (1 / P) := by
          have := abs_nonneg (S.chiU i x)
          have := abs_nonneg (S.chiV i x)
          linarith
        rw [inv_mul_le_iff₀ hP0] at h4
        calc _ ≤ P * ((N₃.eval a + N₄.eval a) * (1 / P)) := h4
          _ = (N₃.eval a + N₄.eval a) * (1 / P) * P * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
      · obtain ⟨-, h4⟩ := g3 x h
        have heta : C.Kf * Real.log P ≤ Dyn.etaCoord P x := by
          unfold Dyn.cutPoint at h
          unfold Dyn.etaCoord
          have h5 : (C.K * Real.log P - innerC0) / P ≤ x - 1 := by linarith
          rw [div_le_iff₀ hP0] at h5
          have h6 : C.Kf * Real.log P ≤ C.K * Real.log P := mul_le_mul_of_nonneg_right (by rw [hCKf]; linarith) (by linarith)
          nlinarith
        have h5 := g4 x hx0 heta
        rw [hi] at h5
        have h6 : |deriv (S.chiU i) x| ≤ N₄.eval a / P * (1 + x) ^ 3 := by
          rw [hi]
          have e1 := abs_nonneg (S.chiU .amp x)
          have e2 := abs_nonneg (deriv (deriv (S.chiU .amp)) x)
          have e3 := abs_nonneg (Dyn.dilOp (S.chiU .amp) x)
          calc _ ≤ N₄.eval a / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := le_trans (by linarith) h5
            _ ≤ N₄.eval a / P * 1 * (1 + x) ^ 3 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPneg ?_) (by positivity)) (by positivity)
                rw [hCH, hCH0]; norm_num
            _ = _ := by ring
        have h7 : |deriv (S.chiV i) x| ≤ N₃.eval a / P * (1 + x) ^ 3 :=
          h4.trans (mul_le_mul_of_nonneg_left c3 (by positivity))
        have hw : 0 ≤ (N₃.eval a + N₄.eval a) * (1 / P) * (1 + x) ^ 3 := by positivity
        calc _ ≤ (N₃.eval a + N₄.eval a) * (1 / P) * (1 + x) ^ 3 := by
              have e : (N₃.eval a + N₄.eval a) * (1 / P) * (1 + x) ^ 3 =
                  N₄.eval a / P * (1 + x) ^ 3 + N₃.eval a / P * (1 + x) ^ 3 := by ring
              rw [e]; exact add_le_add h6 h7
          _ ≤ (N₃.eval a + N₄.eval a) * (1 / P) * (1 + x) ^ 3 * P := le_mul_of_one_le_right hw hP1
          _ = _ := by ring

end ThermoBlowup.ColumnNorms
