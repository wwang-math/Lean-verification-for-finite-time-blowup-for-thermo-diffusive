/-
Copyright (c) 2026. All rights reserved.

# Corollary `fimiv7:lambda2` for the constructed family (structure of the `λ_2` column)

* `refF0At`, `linOp_refCol`: `F₀ = (f, 0)` in `X²` and `𝓛F_a = 2aF_a + 2μF₀` on the operator domain;
* `refF0_prepared`: `F₀` is prepared with amplitude `N(a)P^{3/2}`, `‖F₀‖_{X²} ≤ N(a)P`;
* `shifted_column`: `ΠF − F = mS(z₀)F₀` when `TF = z₀F + mF₀` and `Π` is the rank-one Riesz projection
  of a disc containing `z₀`;
* **`fimiv7_lambda2_family`**: the corollary (paper lines 26820–26875) for the constructed family.
-/
import ThermoBlowup.FimiReduced
import ThermoBlowup.F0Family
import ThermoBlowup.F0FixedSpace
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.EdgeLayerFamily
import ThermoBlowup.CentralSp1
import ThermoBlowup.FrameNorms

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FimiTwo

open ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.FastCol

/-! ### The base fuel `F₀ = (f, 0)` -/

/-- The base fuel column `F₀ = (f_β, 0)` in `X²`. -/
noncomputable def refF0At (ν β a : ℝ) : H2Space a :=
  (R10.toLpOU a (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)), 0)

/-- **`𝓛F_a = 2aF_a + 2μF₀`** for the constructed family, in the operator domain. -/
theorem linOp_refCol :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∃ h : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp ⟨refColAt ν β (refA ν β), h⟩ =
          ((2 * refA ν β : ℝ) : ℂ) • refColAt ν β (refA ν β) +
            ((2 * refMu ν β : ℝ) : ℂ) • refF0At ν β (refA ν β) := by
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  refine ⟨βS, fun β hβ ν hν D => ?_⟩
  have hSt := hS β hβ ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha : 0 < refA ν β := D.ha
  have hf' : ∀ x, 0 < x → profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profF'; simp only [hx.le, ↓reduceIte]
  have hw' : ∀ x, 0 < x → profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have e1 : (refColAt ν β (refA ν β)).1 = hSt.cnFaU.toH ha :=
    toLpOU_eq_toH ha hSt.cnFaU fun x hx => by rw [hf' x hx]
  have e2 : (refColAt ν β (refA ν β)).2 = hSt.cnFaV.toH ha :=
    toLpOU_eq_toH ha hSt.cnFaV fun x hx => by rw [hw' x hx]
  have e3 : R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) = hSt.cnF.toH ha :=
    toLpOU_eq_toH ha hSt.cnF fun x hx => by unfold Dyn.profF; rw [abs_of_pos hx]
  have hmem : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · rw [e1]; exact hSt.cnFaU.mem_ouDomain ha
    · rw [e2]; exact hSt.cnFaV.mem_ouDomain ha
  refine ⟨hmem, ?_⟩
  have h := coupledOp_Fa ha D.hν1 D.hν2 hν0 hSt D.prof D.hμ_eq
    (fun x hx => by rw [D.hE_eq]; unfold profE; rw [max_eq_left hx.le])
    (fun x hx => by rw [D.hF_eq]; beta_reduce; unfold profE; rw [max_eq_left hx.le])
  have e4 : (⟨refColAt ν β (refA ν β), hmem⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨((hSt.cnFaU).toH ha, (hSt.cnFaV).toH ha), Submodule.mem_prod.mpr
        ⟨(hSt.cnFaU).mem_ouDomain ha, (hSt.cnFaV).mem_ouDomain ha⟩⟩ :=
    Subtype.ext (Prod.ext e1 e2)
  have e5 : refF0At ν β (refA ν β) = (hSt.cnF.toH ha, 0) := by
    unfold refF0At; rw [e3]
  have e6 : refColAt ν β (refA ν β) = (hSt.cnFaU.toH ha, hSt.cnFaV.toH ha) := Prod.ext e1 e2
  rw [e4]
  refine (show D.linOp _ = _ from h).trans ?_
  rw [e5, e6]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
/-- **`F₀` is a prepared source of amplitude `N(a)P^{3/2}`** and `‖F₀‖_{X²} ≤ N(a)P`
(Lemma `fimiv7:P32` for `F₀`): for `H ≥ 0`, `J ≥ 1`, `K ≥ 20(H + 1) + 6`. -/
theorem refF0_prepared {H J K : ℝ} (hH : 0 ≤ H) (hJ : 1 ≤ J) (hK : 20 * (H + 1) + 6 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ P : ℝ, P = Dyn.refP ν β →
      R10.PreparedLow P H J K (C * refA ν β * (P * √P)) (refF0At ν β (refA ν β)) ∧
      ‖refF0At ν β (refA ν β)‖ ≤ C * refA ν β * P := by
  obtain ⟨C0, hC0, β0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨βh, hhot⟩ := hot_profile_family canonColdFamily (B := H + 1) (by linarith)
  obtain ⟨βp, hpt⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨2 * C0 + 64, by linarith, max (max (max β0 βh) (max βp βC)) (max βZ βA),
    fun β hβ ν hν P hP => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hb0, hbh⟩, hbp, hbC⟩, hbZ, hbA⟩ := hβ
  obtain ⟨hi, -, hn⟩ := hF0 β hb0 ν hν
  obtain ⟨hα, hht⟩ := hhot β hbh ν hν
  obtain ⟨hfc, hfb⟩ := hpt β hbp ν hν
  have Fc := hC β hbC ν hν
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have Fa := hA β hbA ν hν _ hy hy0
  have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hP]; rfl
  have haa : (mZero canonK canonK' β ν).2.2.2.1 = refA ν β := rfl
  rw [hPst] at hn hht
  rw [haa] at hi hn
  have ha : 50000 ≤ refA ν β := Fc.ha
  have hPβ : β ≤ P := by rw [hP]; exact Fc.hPβ
  have hβ1 : 1 < β := Fc.hβ
  have hP8 : 10 ^ 8 ≤ P := by rw [hP]; exact Fc.hPb
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  obtain ⟨f, hf⟩ : ∃ f, f = asmF canonK canonK' β ν (mZero canonK canonK' β ν) := ⟨_, rfl⟩
  rw [← hf] at hi hn hht hfc hfb
  have hff : ∀ x, 0 ≤ x → Dyn.profF ν β x = f x := fun x hx => by
    unfold Dyn.profF; rw [abs_of_nonneg hx, hf]
  have hfP : ∀ x, 0 ≤ x → 0 < f x ∧ f x ≤ 4 * P * (1 + x) ^ 2 := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hfb x hx
    rw [hPst] at h2
    exact ⟨h1, h2⟩
  -- the function in `L²`
  have hcont : ContinuousOn (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) (Ici 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn (hfc.congr fun x hx => ?_)
    exact hff x hx
  have hmeas : AEStronglyMeasurable (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) (ouMeasure (refA ν β)) :=
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
      (ouMeasure_ac' _)
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hsq : ∀ x, 0 ≤ x → ‖((Dyn.profF ν β x : ℝ) : ℂ)‖ ^ 2 = f x ^ 2 := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hff x hx]
  have hint : Integrable (fun x => ‖((Dyn.profF ν β x : ℝ) : ℂ)‖ ^ 2) (ouMeasure (refA ν β)) := by
    refine CentralSp.integrable_ouMeasure_of_ouW_mul (fun x => sq_nonneg _) ?_
    refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    beta_reduce
    rw [hsq x (le_of_lt hx), ouW_eq_gw, mul_comm]
  have hmem : MemLp (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have hnorm : ‖R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ ≤
      (2 * C0 + 64) * refA ν β * P := by
    have h1 : ‖R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ ^ 2 =
        ∫ x in Ioi 0, f x ^ 2 * gw (refA ν β) x := by
      rw [norm_toLpOU_sq hmem, integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hsq x (le_of_lt hx), ouW_eq_gw, mul_comm]
    have h2 : ‖R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ =
        √(∫ x in Ioi 0, f x ^ 2 * gw (refA ν β) x) := by
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [h2]
    have h3 : √(∫ x in Ioi 0, f x ^ 2 * gw (refA ν β) x) ≤ C0 * (1 + refA ν β) * P :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hn
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hP0.le)
    have h4 : C0 * (1 + refA ν β) ≤ C0 * (2 * refA ν β) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    linarith
  -- the hot cut
  have hlogP : 0 < Real.log P := by
    have : 1 ≤ Real.log P := by
      have h1 := Real.log_le_log (by linarith) hPβ
      linarith [Fc.halog, (show refA ν β ≤ 3 * Real.log β from Fc.halog)]
    linarith
  have hcut : ∀ x, cutPoint K P ≤ x →
      aR β (mZero canonK canonK' β ν) + 20 * (H + 1) * Real.log P / P ≤ x := by
    intro x hx
    refine le_trans ?_ hx
    have h1 := Fa.hηR
    rw [hPst] at h1
    unfold cutZ at h1
    have h2 : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      field_simp; linarith
    rw [h2]
    unfold cutPoint
    have h3 : 1 + (6 * Real.log β - innerC0) / P + 20 * (H + 1) * Real.log P / P =
        1 + (6 * Real.log β + 20 * (H + 1) * Real.log P - innerC0) / P := by ring
    rw [h3]
    have h4 : Real.log β ≤ Real.log P := Real.log_le_log (by linarith) hPβ
    have h6 : (20 * (H + 1) + 6) * Real.log P ≤ K * Real.log P :=
      mul_le_mul_of_nonneg_right hK hlogP.le
    have h7 : (6 * Real.log β + 20 * (H + 1) * Real.log P - innerC0) / P ≤
        (K * Real.log P - innerC0) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * C0 + 64) * refA ν β * (P * √P) := ⟨_, rfl⟩
  have hN1 : 64 * P ≤ N := by
    rw [hN]
    have h1 : (64 : ℝ) * 1 ≤ (2 * C0 + 64) * refA ν β :=
      mul_le_mul (by linarith) ha1 zero_le_one (by linarith)
    have h2 : P * 1 ≤ P * √P := mul_le_mul_of_nonneg_left hsP1 hP0.le
    have := mul_le_mul h1 h2 (by linarith) (by positivity)
    linarith
  have hN0 : 0 < N := by linarith
  have hdiv : N / √P = (2 * C0 + 64) * refA ν β * P := by rw [hN]; field_simp
  rw [← hN]
  refine ⟨⟨⟨fun x => ((Dyn.profF ν β x : ℝ) : ℂ), fun _ => 0, hcont, continuousOn_const,
    R10.toLpOU_coeFn_of_memLp hmem, Lp.coeFn_zero _ _ _, fun x hx => ⟨?_, ?_⟩, fun x hx0 hx => ?_⟩,
    ?_, ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, hff x hx.1, abs_of_pos (hfP x hx.1).1]
    refine (hfP x hx.1).2.trans (le_trans ?_ hN1)
    have h1 : (1 + x) ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2] : 1 + x ≤ 4) 2
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * P)
    linarith
  · rw [norm_zero]; exact hN0.le
  · rw [Complex.norm_real, Real.norm_eq_abs, hff x hx0, abs_of_pos (hfP x hx0).1]
    obtain ⟨h1, -, -, -⟩ := hht x (hcut x hx)
    refine h1.trans ?_
    have hx1 : 1 ≤ 1 + x := by linarith
    have h2 : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1
        (mZero canonK canonK' β ν).2.2.1 / (mZero canonK canonK' β ν).2.2.2.1) ≤ (1 + x) ^ J :=
      Real.rpow_le_rpow_of_exponent_le hx1 (hα.trans (by linarith))
    have h3 : P ^ (-(H + 1)) ≤ N * P ^ (-H) := by
      have h4 : P ^ (-(H + 1)) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have h5 : 1 * P ^ (-H) ≤ N * P ^ (-H) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hP0.le _)
      linarith
    exact mul_le_mul h3 h2 (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg hN0.le (Real.rpow_nonneg hP0.le _))
  · show ‖R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ ≤ N / √P
    rw [hdiv]; exact hnorm
  · show ‖(0 : Lp ℂ 2 (ouMeasure (refA ν β)))‖ ≤ N / √P
    rw [norm_zero, hdiv]; positivity
  · show ‖((R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)), 0) : H2Space (refA ν β))‖ ≤ _
    rw [Prod.norm_def]
    refine max_le hnorm ?_
    show ‖(0 : Lp ℂ 2 (ouMeasure (refA ν β)))‖ ≤ _
    rw [norm_zero]; positivity

/-! ### The column `φ₂ = Π₂F_a` -/

/-- `N(a)μ√P ≤ ε` for all large `β`: `Ca^nμ√P ≤ ε`. -/
lemma mu_sqrt_small {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (n : ℕ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, C * refA ν β ^ n * (refMu ν β * √(Dyn.refP ν β)) ≤ ε := by
  obtain ⟨βC, hCf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * (16 * Real.exp 7) / ε := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨P₀, -, hP₀⟩ := exists_log_pow_le (C' ^ 2 * 3 ^ (2 * (n + 3))) (2 * (n + 3))
  refine ⟨max βC P₀, fun β hβ => ?_⟩
  have F := hCf β ((le_max_left _ _).trans hβ) ν hν
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  have hPβ : β ≤ P := by rw [hP]; exact F.hPβ
  have hβ1 : 1 < β := F.hβ
  have ha : 50000 ≤ refA ν β := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < refMu ν β := F.hmu
  have halog : refA ν β ≤ 3 * Real.log P := by
    have h1 : refA ν β ≤ 3 * Real.log β := F.halog
    have h2 := Real.log_le_log (by linarith) hPβ
    linarith
  have hμP : refMu ν β * P ≤ 16 * Real.exp 7 * refA ν β ^ 3 := by
    have h1 : refMu ν β * P ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - 1 / ν) := by
      rw [hP]; exact F.hmuP
    have h2 : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hβ1.le ?_
      have h3 : 1 ≤ 1 / ν := by
        rw [le_div_iff₀ (by linarith [hν.1])]; linarith [hν.2]
      linarith
    exact h1.trans (mul_le_of_le_one_right (by positivity) h2)
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have hss : √P * √P = P := Real.mul_self_sqrt hP0.le
  rw [← hP]
  -- reduce to `C'a^{n+3} ≤ √P`
  have h4 : C' * refA ν β ^ (n + 3) ≤ √P := by
    rw [Real.le_sqrt (by positivity) hP0.le]
    have h5 := hP₀ P ((le_max_right _ _).trans (hβ.trans hPβ))
    have h6 : (refA ν β ^ (n + 3)) ^ 2 ≤ ((3 * Real.log P) ^ (n + 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ha0.le halog _) 2
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg C')
    have e : C' ^ 2 * ((3 * Real.log P) ^ (n + 3)) ^ 2 =
        C' ^ 2 * 3 ^ (2 * (n + 3)) * Real.log P ^ (2 * (n + 3)) := by
      rw [← pow_mul, mul_pow, mul_comm (n + 3) 2]; ring
    rw [mul_pow]
    linarith
  have h8 : refMu ν β * √P * √P ≤ 16 * Real.exp 7 * refA ν β ^ 3 := by
    rw [mul_assoc, hss]; exact hμP
  have h9 : C * refA ν β ^ n * (refMu ν β * √P) * √P ≤ ε * √P := by
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ C * refA ν β ^ n)
    have h11 := mul_le_mul_of_nonneg_left h4 hε.le
    have e : ε * (C' * refA ν β ^ (n + 3)) =
        C * refA ν β ^ n * (16 * Real.exp 7 * refA ν β ^ 3) := by
      rw [hC', pow_add]; field_simp
    linarith
  exact le_of_mul_le_mul_right h9 hsP

open ThermoBlowup.SemigroupReal in
/-- **The shifted column.** Let `λ` be the only eigenvalue in the disc `|z − λ| ≤ r`, with a rank-one
Riesz projection `Π`, let `S(z)` be the holomorphic extension of `(z − T)⁻¹(I − Π)`, and let
`TF = z₀F + mF₀` with `|z₀ − λ| < r`. Then `(z₀ − T)S(z₀) = I − Π`, `ΠF` is an eigenvector for `λ` (or
zero), `ΠF − F = mS(z₀)F₀`, and every eigenrow `ψ` with `ψ(ΠF) = 1` has `ψ(F) = 1`. -/
theorem shifted_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Dm : Submodule ℂ E} {T : Dm →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T (nonEig T) R) (hU : IsOpen (nonEig T))
    (hRd : DifferentiableOn ℂ R (nonEig T)) (hcpt : ∀ z, IsCompactOperator (R z)) {lj z₀ m : ℂ}
    {r : ℝ} (hr : 0 < r) (hdisc : ∀ z, dist z lj ≤ r → z ≠ lj → z ∈ nonEig T) (hlj : lj ∉ nonEig T)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lj r : E →ₗ[ℂ] E)) = 1)
    (hz₀ : dist z₀ lj < r) {Sm : ℂ → E →L[ℂ] E}
    (c1 : ∀ z, dist z lj < r → z ≠ lj → Sm z = R z * (1 - rieszP R lj r))
    (c2 : ∀ g, ∃ h : Sm lj g ∈ Dm, lj • Sm lj g - T ⟨Sm lj g, h⟩ = g - rieszP R lj r g)
    (c4 : rieszP R lj r * Sm lj = 0) {F F0 : E} (hF : F ∈ Dm) (hTF : T ⟨F, hF⟩ = z₀ • F + m • F0) :
    (∀ g, ∃ h : Sm z₀ g ∈ Dm, z₀ • Sm z₀ g - T ⟨Sm z₀ g, h⟩ = g - rieszP R lj r g) ∧
    (∃ h : rieszP R lj r F ∈ Dm, T ⟨rieszP R lj r F, h⟩ = lj • rieszP R lj r F) ∧
    rieszP R lj r F - F = m • Sm z₀ F0 ∧
    ∀ ψ : E →L[ℂ] ℂ, (∀ w, ψ (T w) = lj * ψ w) → ψ (rieszP R lj r F) = 1 → ψ F = 1 := by
  have hS : sphere lj r ⊆ nonEig T := by
    intro w hw
    rw [mem_sphere] at hw
    refine hdisc w hw.le ?_
    rintro rfl
    rw [dist_self] at hw
    linarith
  have hd0 : dist lj lj < r := by rw [dist_self]; exact hr
  obtain ⟨hid, -, hcom, hm, hTc, hin, -⟩ := riesz_package H hU hRd hcpt hr hS
  have hRc : ContinuousOn R (sphere lj r) := hRd.continuousOn.mono hS
  -- `(z₀ − T)S(z₀) = I − Π`
  have k1 : ∀ g, ∃ h : Sm z₀ g ∈ Dm, z₀ • Sm z₀ g - T ⟨Sm z₀ g, h⟩ = g - rieszP R lj r g := by
    intro g
    by_cases hz : z₀ = lj
    · subst hz; exact c2 g
    · have h' := H.right z₀ (hdisc z₀ hz₀.le hz) (g - rieszP R lj r g)
      have e : Sm z₀ g = R z₀ (g - rieszP R lj r g) := by
        rw [c1 z₀ hz₀ hz]; rfl
      rw [e]; exact ⟨H.mem z₀ (hdisc z₀ hz₀.le hz) _, h'⟩
  -- `ΠS(z₀) = 0`
  have k2 : ∀ g, rieszP R lj r (Sm z₀ g) = 0 := by
    intro g
    by_cases hz : z₀ = lj
    · subst hz; rw [← mul_apply_eq_comp, c4, zero_apply]
    · rw [c1 z₀ hz₀ hz, ← mul_apply_eq_comp, ← mul_assoc,
        hcom z₀ (hdisc z₀ hz₀.le hz), mul_assoc, mul_sub, mul_one, hid, sub_self, mul_zero,
        zero_apply]
  refine ⟨k1, ?_, ?_, fun ψ hψ h1 => ?_⟩
  · -- `ΠF` is an eigenvector
    have h1 := hlj
    simp only [nonEig, mem_ofPred_eq, not_forall] at h1
    obtain ⟨φ, hφ, hφ0⟩ := h1
    obtain ⟨ψ, -, -, h3, -, -⟩ := FimiSpec.exists_row_of_rank_one H hU hRd hcpt hr hS hd0 hrank hφ0 hφ
    have e : rieszP R lj r F = ψ F • (φ : E) := h3 F
    refine ⟨hm F, ?_⟩
    have e2 : (⟨rieszP R lj r F, hm F⟩ : Dm) = ψ F • φ := Subtype.ext e
    rw [e2, map_smul, hφ, e, smul_comm]
  · -- the defect
    obtain ⟨h, hh⟩ := k1 F0
    obtain ⟨h2, hh2⟩ := hTc ⟨F, hF⟩
    obtain ⟨w, hw⟩ : ∃ w : Dm, w = ⟨F, hF⟩ - ⟨rieszP R lj r F, h2⟩ + m • ⟨Sm z₀ F0, h⟩ := ⟨_, rfl⟩
    have hwE : (w : E) = F - rieszP R lj r F + m • Sm z₀ F0 := by rw [hw]; rfl
    have hPw : rieszP R lj r w = 0 := by
      rw [hwE, map_add, map_sub, map_smul, k2, smul_zero, add_zero, ← mul_apply_eq_comp,
        hid, sub_self]
    have hTw : T w = z₀ • (w : E) := by
      have e1 : T ⟨Sm z₀ F0, h⟩ = z₀ • Sm z₀ F0 - (F0 - rieszP R lj r F0) := by
        rw [← hh]; abel
      rw [hw, map_add, map_sub, map_smul, hh2, hTF, e1, ← hw, hwE, map_add, map_smul, map_smul]
      module
    have hw0 : (w : E) = 0 := by
      by_cases hz : z₀ = lj
      · subst hz
        have := hin w z₀ hTw hd0
        rw [← this]; exact hPw
      · exact hdisc z₀ hz₀.le hz w hTw
    rw [hwE] at hw0
    have : rieszP R lj r F - F = m • Sm z₀ F0 - (F - rieszP R lj r F + m • Sm z₀ F0) := by abel
    rw [this, hw0, sub_zero]
  · rw [← FimiSpec.row_rieszP_in H hr.le hS hRc hψ hd0 F]; exact h1

set_option maxHeartbeats 1000000 in
/-- **Corollary `fimiv7:lambda2` for the constructed family** (structure of the `λ_2` column). For a
fixed `1 < ν⁻¹ < 1 + ε_*` let `λ_2(β)`, `λ_2/a → 2`, be the second frame eigenvalue: the only
eigenvalue in `|z − λ_2| ≤ a/8`, with the rank-one Riesz projection `Π_2`. For every admissible pin
weight and every observation width `M` there are `C, n` such that, with `N = Ca^n`, `P = P_*(a)`, for
all large `β` and every realization of `𝓛_β`:

* `|2a − λ_2| ≤ a/16`, and `S = (2a − 𝓛)⁻¹(I − Π_2)` (the holomorphic extension `S_2(z)` of
  `(z − 𝓛)⁻¹(I − Π_2)` at `z = 2a`) satisfies `(2a − 𝓛)Sg = (I − Π_2)g`;
* the column `φ_2 = Π_2F_a ≠ 0` is an eigenvector for `λ_2`, and it is the one normalized by
  `ψ_2(F_a) = 1` (`ψ_2𝓛 = λ_2ψ_2`, `ψ_2φ_2 = 1`);
* `ϱ_2 = φ_2 − F_a = −(I − Π_2)F_a = 2μS F_0`, `‖ϱ_2‖_{X²} ≤ NμP`,
  `‖Q_pϱ_2‖_{Y₀} + |ℓϱ_2| ≤ Nμ√P`;
* `|ℓφ_2 − 1| ≤ Nμ√P`, `χ_2 = φ_2 − (ℓφ_2)F_a` has `‖χ_2‖_{Y₀} ≤ Nμ√P`;
* with `k_2 = Pℓφ_2/(λ_2 + P)` and `Φ_2 = (φ_2 − k_2F_a, k_2)`: `‖Φ_2‖_𝒴 ≤ N`,
  `|k_2 − P/(λ_2 + P)| ≤ Nμ√P`;

and `λ_2k_2 = 2a(1 + o(1))`, `Nμ√P → 0`. -/
theorem fimiv7_lambda2_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lam₂ : ℝ → ℝ, Tendsto (fun β => lam₂ β / refA ν β) atTop (𝓝 2) ∧
        ∀ {M : ℝ}, 0 ≤ M → ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧
          Tendsto (fun β => C * refA ν β ^ n * (refMu ν β * √(Dyn.refP ν β))) atTop (𝓝 0) ∧
          (∀ ε > 0, ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ D : ProfileCoupledData ν β (refA ν β),
            ‖(lam₂ β : ℂ) * ((Dyn.refP ν β : ℂ) * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β)
                (rieszP D.res (lam₂ β : ℂ) (refA ν β / 8) (refColAt ν β (refA ν β))) /
                  ((lam₂ β : ℂ) + (Dyn.refP ν β : ℂ))) - ((2 * refA ν β : ℝ) : ℂ)‖ ≤
              ε * refA ν β) ∧
          ∃ β₀ : ℝ, ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
          ∀ D : ProfileCoupledData ν β (refA ν β),
            let a := refA ν β
            let P := Dyn.refP ν β
            let μ := refMu ν β
            let l₂ : ℂ := (lam₂ β : ℂ)
            let Pi := rieszP D.res l₂ (a / 8)
            let S := cauchyRes D.res l₂ (a / 8)
            let Fa := refColAt ν β a
            let F0 := refF0At ν β a
            let ell := R10.pinX D.ha ω P (profW' ν β)
            let Q := R10.pinProj D.ha ω P (profW' ν β) Fa
            let N := C * a ^ n
            l₂ ∉ nonEig D.linOp ∧ (∀ z, dist z l₂ ≤ a / 8 → z ≠ l₂ → z ∈ nonEig D.linOp) ∧
            Module.finrank ℂ (LinearMap.range (Pi : H2Space a →ₗ[ℂ] H2Space a)) = 1 ∧
            dist ((2 * a : ℝ) : ℂ) l₂ ≤ a / 16 ∧
            (∀ z, dist z l₂ < a / 8 → z ≠ l₂ → S z = D.res z * (1 - Pi)) ∧
            (∀ g, ∃ h : S ((2 * a : ℝ) : ℂ) g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
              ((2 * a : ℝ) : ℂ) • S ((2 * a : ℝ) : ℂ) g -
                D.linOp ⟨S ((2 * a : ℝ) : ℂ) g, h⟩ = g - Pi g) ∧
            ∃ φ₂ : (ouDomain D.ha).prod (ouDomain D.ha),
              (φ₂ : H2Space a) = Pi Fa ∧ (φ₂ : H2Space a) ≠ 0 ∧
              D.linOp φ₂ = l₂ • (φ₂ : H2Space a) ∧
              (∀ ψ : H2Space a →L[ℂ] ℂ, (∀ w, ψ (D.linOp w) = l₂ * ψ w) → ψ φ₂ = 1 → ψ Fa = 1) ∧
              (φ₂ : H2Space a) - Fa = -(Fa - Pi Fa) ∧
              (φ₂ : H2Space a) - Fa = ((2 * μ : ℝ) : ℂ) • S ((2 * a : ℝ) : ℂ) F0 ∧
              ‖(φ₂ : H2Space a) - Fa‖ ≤ N * (μ * P) ∧
              R10.y0Norm D.ha D.prof P M (Q ((φ₂ : H2Space a) - Fa)) +
                ‖ell ((φ₂ : H2Space a) - Fa)‖ ≤ N * (μ * √P) ∧
              ‖ell φ₂ - 1‖ ≤ N * (μ * √P) ∧
              R10.y0Norm D.ha D.prof P M ((φ₂ : H2Space a) - ell φ₂ • Fa) ≤ N * (μ * √P) ∧
              ∀ k₂ : ℂ, k₂ = (P : ℂ) * ell φ₂ / (l₂ + (P : ℂ)) →
                ‖k₂ - (P : ℂ) / (l₂ + (P : ℂ))‖ ≤ N * (μ * √P) ∧
                R10.y0C2Norm D.ha D.prof P M ((φ₂ : H2Space a) - k₂ • Fa, k₂, l₂ * k₂) ≤ N := by
  obtain ⟨ε_star, hε, hR⟩ := FimiRed.fimiv7_reduced_family hω
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lam, -, ht2, hred⟩ := hR hL1 hL2
  refine ⟨lam .frame2, ht2, fun {M} hM => ?_⟩
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  obtain ⟨C₁, d, β₁, hC₁, hd, h1⟩ := hred hM (le_refl (6 : ℝ)) (zero_le_two : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 146)
  obtain ⟨C₂, hC₂, β₂, h2⟩ := refF0_prepared (H := 6) (J := 2) (K := 146) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨β₃, h3⟩ := linOp_refCol
  obtain ⟨C₃, hC₃, β₄, h4⟩ := FrameCol.frame_norms_family hω.1.continuous hω.2.1 hω.2.2
    (H := 0) (J := 1) (Mo := M) (K := max 2900 M) le_rfl le_rfl
    (by rw [mul_zero, zero_add]; exact le_max_left _ _) (le_max_right _ _)
  obtain ⟨β₅, h5⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨β₆, h6⟩ := Metric.tendsto_atTop.mp ht2 (1 / 16) (by norm_num)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈d⌉₊ + 12 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * C₁ + 2) * C₂ * (20 * C₃) := ⟨_, rfl⟩
  have hC12 : 2 ≤ (2 * C₁ + 2) * C₂ := by
    have := mul_le_mul (by linarith : (2 : ℝ) ≤ 2 * C₁ + 2) hC₂ zero_le_one (by linarith)
    linarith
  have hCa : (2 * C₁ + 2) * C₂ ≤ C := by
    rw [hC]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCb : 20 * C₃ ≤ C := by
    rw [hC]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hC0 : 0 ≤ C := by linarith
  have hlim : Tendsto (fun β => C * refA ν β ^ n * (refMu ν β * √(Dyn.refP ν β))) atTop (𝓝 0) := by
    obtain ⟨βC, hCf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
    rw [Metric.tendsto_atTop]
    intro ε hε'
    obtain ⟨β₀, h0⟩ := mu_sqrt_small hνI hC0 (half_pos hε') n
    refine ⟨max β₀ βC, fun β hβ => ?_⟩
    have F := hCf β ((le_max_right _ _).trans hβ) ν hνI
    have ha0 : 0 < refA ν β := by linarith [(show 50000 ≤ refA ν β from F.ha)]
    have hμ0 : 0 < refMu ν β := F.hmu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith [h0 β ((le_max_left _ _).trans hβ)]
  obtain ⟨β₇, h7⟩ := mu_sqrt_small hνI hC0 (by norm_num : (0 : ℝ) < 1 / 2) n
  obtain ⟨βC, hCf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ βa)
    (max (max β₆ β₇) βC)) := ⟨_, rfl⟩
  -- the statement at one profile
  have main : ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
      ∀ D : ProfileCoupledData ν β (refA ν β),
        let a := refA ν β
        let P := Dyn.refP ν β
        let μ := refMu ν β
        let l₂ : ℂ := (lam .frame2 β : ℂ)
        let Pi := rieszP D.res l₂ (a / 8)
        let S := cauchyRes D.res l₂ (a / 8)
        let Fa := refColAt ν β a
        let F0 := refF0At ν β a
        let ell := R10.pinX D.ha ω P (profW' ν β)
        let Q := R10.pinProj D.ha ω P (profW' ν β) Fa
        let N := C * a ^ n
        l₂ ∉ nonEig D.linOp ∧ (∀ z, dist z l₂ ≤ a / 8 → z ≠ l₂ → z ∈ nonEig D.linOp) ∧
        Module.finrank ℂ (LinearMap.range (Pi : H2Space a →ₗ[ℂ] H2Space a)) = 1 ∧
        dist ((2 * a : ℝ) : ℂ) l₂ ≤ a / 16 ∧
        (∀ z, dist z l₂ < a / 8 → z ≠ l₂ → S z = D.res z * (1 - Pi)) ∧
        (∀ g, ∃ h : S ((2 * a : ℝ) : ℂ) g ∈ (ouDomain D.ha).prod (ouDomain D.ha),
          ((2 * a : ℝ) : ℂ) • S ((2 * a : ℝ) : ℂ) g -
            D.linOp ⟨S ((2 * a : ℝ) : ℂ) g, h⟩ = g - Pi g) ∧
        ∃ φ₂ : (ouDomain D.ha).prod (ouDomain D.ha),
          (φ₂ : H2Space a) = Pi Fa ∧ (φ₂ : H2Space a) ≠ 0 ∧
          D.linOp φ₂ = l₂ • (φ₂ : H2Space a) ∧
          (∀ ψ : H2Space a →L[ℂ] ℂ, (∀ w, ψ (D.linOp w) = l₂ * ψ w) → ψ φ₂ = 1 → ψ Fa = 1) ∧
          (φ₂ : H2Space a) - Fa = -(Fa - Pi Fa) ∧
          (φ₂ : H2Space a) - Fa = ((2 * μ : ℝ) : ℂ) • S ((2 * a : ℝ) : ℂ) F0 ∧
          ‖(φ₂ : H2Space a) - Fa‖ ≤ N * (μ * P) ∧
          R10.y0Norm D.ha D.prof P M (Q ((φ₂ : H2Space a) - Fa)) +
            ‖ell ((φ₂ : H2Space a) - Fa)‖ ≤ N * (μ * √P) ∧
          ‖ell φ₂ - 1‖ ≤ N * (μ * √P) ∧
          R10.y0Norm D.ha D.prof P M ((φ₂ : H2Space a) - ell φ₂ • Fa) ≤ N * (μ * √P) ∧
          ∀ k₂ : ℂ, k₂ = (P : ℂ) * ell φ₂ / (l₂ + (P : ℂ)) →
            ‖k₂ - (P : ℂ) / (l₂ + (P : ℂ))‖ ≤ N * (μ * √P) ∧
            R10.y0C2Norm D.ha D.prof P M ((φ₂ : H2Space a) - k₂ • Fa, k₂, l₂ * k₂) ≤ N := by
    intro β hβ
    rw [hβ₀] at hβ
    simp only [ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, ba⟩, ⟨b6, b7⟩, bC⟩ := hβ
    obtain ⟨hne, hD⟩ := h1 β b1
    refine ⟨hne, fun D => ?_⟩
    have Fc := hCf β bC ν hνI
    obtain ⟨-, hred2⟩ := hD D
    have hr2 := hred2 .frame2 (Or.inr rfl)
    dsimp only at hr2 ⊢
    obtain ⟨e1, e2, e3, e4, e5, -, e7, e8, e9⟩ := hr2
    obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
    obtain ⟨hprep, hF0n⟩ := h2 β b2 ν hνI P hP
    obtain ⟨hFdom, hLF⟩ := h3 β b3 ν hνI D
    obtain ⟨hFY, -⟩ := h4 β b4 ν hν.1 hν.2 D
    obtain ⟨-, -, hpin⟩ := h5 β b5 ν hνI D.ha
    obtain ⟨-, haP⟩ := hβa β ba ν hνI
    have h6' := h6 β b6
    have h7' := h7 β b7
    rw [← hP] at e9 hFY haP h7' ⊢
    have ha : 50000 ≤ refA ν β := Fc.ha
    have ha0 : 0 < refA ν β := by linarith
    have ha1 : 1 ≤ refA ν β := by linarith
    have hP0 : 0 < P := by linarith
    have hμ0 : 0 < refMu ν β := Fc.hmu
    have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
    have hss : √P * √P = P := Real.mul_self_sqrt hP0.le
    have hpinF : R10.pinX D.ha ω P (profW' ν β) (refColAt ν β (refA ν β)) = 1 := by
      have h := hpin (by rw [← hP]; exact hP0)
      rw [R10.pinX_eq_pinCLM hP0 hω.1.continuous hω.2.1
        (mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hFdom).2⟩)]
      subst hP; exact h
    obtain ⟨Fa, hFa⟩ : ∃ Fa, Fa = refColAt ν β (refA ν β) := ⟨_, rfl⟩
    obtain ⟨F0, hF0⟩ : ∃ F0, F0 = refF0At ν β (refA ν β) := ⟨_, rfl⟩
    rw [← hF0] at hprep hF0n
    have hFdom' : Fa ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by rw [hFa]; exact hFdom
    have hLF' : D.linOp ⟨Fa, hFdom'⟩ = ((2 * refA ν β : ℝ) : ℂ) • Fa +
        ((2 * refMu ν β : ℝ) : ℂ) • F0 := by
      subst hFa; subst hF0; exact hLF
    rw [← hFa] at hFY hpinF
    simp only [← hFa, ← hF0] at e9 ⊢
    -- the eigenvalue
    rw [Real.dist_eq] at h6'
    have hl2 : |lam .frame2 β - 2 * refA ν β| ≤ refA ν β / 16 := by
      have e : lam .frame2 β - 2 * refA ν β = (lam .frame2 β / refA ν β - 2) * refA ν β := by
        field_simp
      rw [e, abs_mul, abs_of_pos ha0]
      have := mul_le_mul_of_nonneg_right h6'.le ha0.le
      linarith
    obtain ⟨q1, q2⟩ := abs_le.mp hl2
    have hz₀ : dist ((2 * refA ν β : ℝ) : ℂ) (lam .frame2 β : ℂ) ≤ refA ν β / 16 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hl2
    obtain ⟨s1, ⟨s2, s2'⟩, s3, s4⟩ := shifted_column D.hres D.hres_open D.hres_diff D.hres_cpt
      (by positivity : 0 < refA ν β / 8) e2 e1 e3 (by linarith) e4 e5 e7 hFdom' hLF'
    obtain ⟨V, hV⟩ : ∃ V, V = cauchyRes D.res (lam .frame2 β : ℂ) (refA ν β / 8)
      ((2 * refA ν β : ℝ) : ℂ) F0 := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = rieszP D.res (lam .frame2 β : ℂ) (refA ν β / 8) Fa := ⟨_, rfl⟩
    rw [← hV, ← hφ] at s3
    obtain ⟨d1, -, -⟩ := e9 _ F0 hprep
    obtain ⟨hVf, hVo⟩ := d1 _ hz₀
    rw [← hV] at hVf hVo
    have hVn : ‖V‖ ≤ C₁ * refA ν β ^ d * (C₂ * refA ν β * P) := by
      rw [hV]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (e8 _ hz₀) hF0n (norm_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg ha0.le _)))
    -- powers of `a`
    have hrp : refA ν β ^ d ≤ refA ν β ^ ⌈d⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil d)
    have hrp0 : 0 ≤ refA ν β ^ d := Real.rpow_nonneg ha0.le _
    have hpw : ∀ {i k : ℕ}, i ≤ k → refA ν β ^ i ≤ refA ν β ^ k := fun h => pow_le_pow_right₀ ha1 h
    have hN1 : 2 * C₁ * C₂ * (refA ν β ^ d * refA ν β) ≤ C * refA ν β ^ n := by
      have r1 : refA ν β ^ d * refA ν β ≤ refA ν β ^ n := by
        have r2 := mul_le_mul_of_nonneg_right hrp ha0.le
        rw [← pow_succ] at r2
        exact r2.trans (hpw (by omega))
      have r3 : 2 * C₁ * C₂ ≤ C := by
        refine le_trans ?_ hCa
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact mul_le_mul r3 r1 (by positivity) hC0
    -- the defect
    have hZ1 : ‖φ - Fa‖ ≤ C * refA ν β ^ n * (refMu ν β * P) := by
      rw [s3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have r1 := mul_le_mul_of_nonneg_left hVn (by positivity : 0 ≤ 2 * refMu ν β)
      have r2 := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ refMu ν β * P)
      linarith
    have hFf : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain hFdom'
    have hϱf : R10.pairFormDomain D.ha (φ - Fa) := by rw [s3]; exact hVf.smul _
    have hZ2 : R10.y0Norm D.ha D.prof P M (R10.pinProj D.ha ω P (profW' ν β) Fa (φ - Fa)) +
        ‖R10.pinX D.ha ω P (profW' ν β) (φ - Fa)‖ ≤ C * refA ν β ^ n * (refMu ν β * √P) := by
      rw [s3, FimiRed.pinned_smul D.ha D.prof hP0 hω.1.continuous hω.2.1 hFf _ hVf,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have r1 := mul_le_mul_of_nonneg_left hVo (by positivity : 0 ≤ 2 * refMu ν β)
      have r2 := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ refMu ν β * √P)
      have e : 2 * refMu ν β * (C₁ * refA ν β ^ d / P * (C₂ * refA ν β * (P * √P))) =
          2 * C₁ * C₂ * (refA ν β ^ d * refA ν β) * (refMu ν β * √P) := by
        field_simp
      linarith
    have hYn := R10.y0Norm_nonneg D.ha D.prof P M (R10.pinProj D.ha ω P (profW' ν β) Fa (φ - Fa))
    -- the pin of `φ₂`
    have hφe : φ = Fa + (φ - Fa) := by abel
    have hell : R10.pinX D.ha ω P (profW' ν β) φ = 1 + R10.pinX D.ha ω P (profW' ν β) (φ - Fa) := by
      conv_lhs => rw [hφe]
      rw [R10.pinX_add hP0 hω.1.continuous hω.2.1 hFf.2 hϱf.2, hpinF]
    obtain ⟨e, he⟩ : ∃ e, e = R10.pinX D.ha ω P (profW' ν β) φ := ⟨_, rfl⟩
    have he1 : ‖e - 1‖ ≤ C * refA ν β ^ n * (refMu ν β * √P) := by
      rw [he, hell, add_sub_cancel_left]; linarith
    have hχ : φ - e • Fa = R10.pinProj D.ha ω P (profW' ν β) Fa (φ - Fa) := by
      rw [he, hell]; unfold R10.pinProj; rw [add_smul, one_smul]; abel
    have hχY : R10.y0Norm D.ha D.prof P M (φ - e • Fa) ≤
        C * refA ν β ^ n * (refMu ν β * √P) := by
      rw [hχ]; linarith [norm_nonneg (R10.pinX D.ha ω P (profW' ν β) (φ - Fa))]
    have hφ0 : φ ≠ 0 := by
      intro h0
      have h01 : e = 0 := by
        have := R10.pinX_smul (ha := D.ha) (w' := profW' ν β) hP0 hω.1.continuous hω.2.1 0 hFf.2
        rw [zero_smul, zero_mul] at this
        rw [he, h0]; exact this
      rw [h01, zero_sub, norm_neg, norm_one] at he1
      linarith
    obtain ⟨s5, s5'⟩ : ∃ h : φ ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp ⟨φ, h⟩ = (lam .frame2 β : ℂ) • φ := by subst hφ; exact ⟨s2, s2'⟩
    refine ⟨e1, e2, e3, hz₀, e4, s1, ⟨φ, s5⟩, hφ, hφ0, s5', fun ψ hψ h => ?_, ?_, ?_, hZ1, hZ2, ?_, ?_,
      fun k hk => ?_⟩
    · exact s4 ψ hψ (by rw [← hφ]; exact h)
    · show φ - Fa = -(Fa - rieszP D.res (lam .frame2 β : ℂ) (refA ν β / 8) Fa)
      rw [← hφ]; abel
    · show φ - Fa = _
      rw [s3, hV]
    · show ‖R10.pinX D.ha ω P (profW' ν β) φ - 1‖ ≤ _
      rw [← he]; exact he1
    · show R10.y0Norm D.ha D.prof P M (φ - R10.pinX D.ha ω P (profW' ν β) φ • Fa) ≤ _
      rw [← he]; exact hχY
    · -- the augmented column
      have hk' : k = (P : ℂ) * e / ((lam .frame2 β : ℂ) + (P : ℂ)) := by rw [hk, he]
      have hlP : 0 < lam .frame2 β + P := by linarith
      have hlPc : ((lam .frame2 β : ℂ) + (P : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hlP.ne'
      have hen : ‖e‖ ≤ 3 / 2 := by
        have := norm_add_le (e - 1) 1
        rw [sub_add_cancel, norm_one] at this
        linarith
      have r1 : k - (P : ℂ) / ((lam .frame2 β : ℂ) + (P : ℂ)) =
          ((P / (lam .frame2 β + P) : ℝ) : ℂ) * (e - 1) := by
        rw [hk']; push_cast; field_simp
      have r2 : k = ((P / (lam .frame2 β + P) : ℝ) : ℂ) * e := by
        rw [hk']; push_cast; field_simp
      have r3 : e - k = ((lam .frame2 β / (lam .frame2 β + P) : ℝ) : ℂ) * e := by
        rw [hk']; push_cast; field_simp; ring
      have r4 : P / (lam .frame2 β + P) ≤ 1 := (div_le_one hlP).mpr (by linarith)
      have r5 : 0 ≤ P / (lam .frame2 β + P) := by positivity
      have hl0 : 0 ≤ lam .frame2 β := by linarith
      have r6 : lam .frame2 β / (lam .frame2 β + P) ≤ 3 * refA ν β / P :=
        div_le_div₀ (by linarith) (by linarith) hP0 (by linarith)
      constructor
      · rw [r1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r5]
        exact (mul_le_of_le_one_left (norm_nonneg _) r4).trans he1
      · have hkn : ‖k‖ ≤ 3 / 2 := by
          rw [r2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r5]
          exact (mul_le_of_le_one_left (norm_nonneg _) r4).trans hen
        have hekn : ‖e - k‖ ≤ 3 * refA ν β / P * (3 / 2) := by
          rw [r3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul r6 hen (norm_nonneg _) (by positivity)
        have hlk : ‖(lam .frame2 β : ℂ) * k‖ ≤ 3 * refA ν β * (3 / 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
          exact mul_le_mul (by linarith) hkn (norm_nonneg _) (by positivity)
        have hW : φ - k • Fa = (φ - e • Fa) + (e - k) • Fa := by rw [sub_smul]; abel
        have hφf : R10.pairFormDomain D.ha φ := by rw [hφe]; exact hFf.add hϱf
        have t1 := R10.y0Norm_add_le (ha := D.ha) (Pr := D.prof) (P := P) (M := M) hP0
          (hφf.sub (hFf.smul e)) (hFf.smul (e - k))
        have t2 := R10.y0Norm_smul_le (ha := D.ha) (Pr := D.prof) (P := P) (M := M) hP0 (e - k) hFf
        have t3 := mul_le_mul hekn hFY (R10.y0Norm_nonneg D.ha D.prof P M Fa) (by positivity)
        have e3' : 3 * refA ν β / P * (3 / 2) * (C₃ * refA ν β ^ 11 * P) =
            9 / 2 * C₃ * refA ν β ^ 12 := by field_simp; ring
        unfold R10.y0C2Norm
        show R10.y0Norm D.ha D.prof P M (φ - k • Fa) + ‖k‖ + ‖(lam .frame2 β : ℂ) * k‖ ≤ _
        rw [hW]
        have t4 : refA ν β ≤ C₃ * refA ν β ^ 12 := by
          have := hpw (by norm_num : 1 ≤ 12)
          rw [pow_one] at this
          exact this.trans (le_mul_of_one_le_left (by positivity) hC₃)
        have t5 : 20 * C₃ * refA ν β ^ 12 ≤ C * refA ν β ^ n :=
          mul_le_mul hCb (hpw (by omega)) (by positivity) hC0
        linarith
  refine ⟨C, n, by linarith, hlim, fun ε hε' => ?_, β₀, main⟩
  -- `λ₂k₂ = 2a(1 + o(1))`
  obtain ⟨β₈, h8⟩ := mu_sqrt_small hνI hC0 (by positivity : 0 < ε / 9) n
  obtain ⟨β₉, h9⟩ := Metric.tendsto_atTop.mp ht2 (min (1 / 16) (ε / 3)) (by positivity)
  obtain ⟨β₁₀, h10⟩ := Metric.tendsto_atTop.mp (pow_div_scale hνI 1) (ε / 27) (by positivity)
  refine ⟨max (max β₀ β₈) (max (max β₉ β₁₀) (max βa βC)), fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b0, b8⟩, ⟨b9, b10⟩, ba, bC⟩ := hβ
  have hm := (main β b0).2 D
  dsimp only at hm
  obtain ⟨-, -, -, -, -, -, φ₂, hφ₂, -, -, -, -, -, -, -, he, -⟩ := hm
  have Fc := hCf β bC ν hνI
  have ha : 50000 ≤ refA ν β := Fc.ha
  have ha0 : 0 < refA ν β := by linarith
  obtain ⟨-, haP⟩ := hβa β ba ν hνI
  have r1 := h8 β b8
  have r2 := h9 β b9
  have r3 := h10 β b10
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hP] at he haP r1 r3 ⊢
  have hP0 : 0 < P := by linarith
  rw [Real.dist_eq] at r2
  rw [Real.dist_eq, sub_zero, pow_one, abs_of_pos (by positivity), div_lt_iff₀ hP0] at r3
  rw [← hφ₂]
  obtain ⟨e, hed⟩ : ∃ e, e = R10.pinX D.ha ω P (profW' ν β) (φ₂ : H2Space (refA ν β)) := ⟨_, rfl⟩
  rw [← hed] at he ⊢
  have hl2 : |lam .frame2 β - 2 * refA ν β| ≤ min (1 / 16) (ε / 3) * refA ν β := by
    have e : lam .frame2 β - 2 * refA ν β = (lam .frame2 β / refA ν β - 2) * refA ν β := by
      field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_right r2.le ha0.le
  have hl3 := hl2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha0.le)
  have hl4 := hl2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le)
  obtain ⟨q1, q2⟩ := abs_le.mp hl3
  obtain ⟨l, hl⟩ : ∃ l, l = lam .frame2 β := ⟨_, rfl⟩
  rw [← hl] at hl4 q1 q2 ⊢
  have hl0 : 0 < l := by linarith
  have hlP : 0 < l + P := by linarith
  have e1 : (l : ℂ) * ((P : ℂ) * e / ((l : ℂ) + (P : ℂ))) - ((2 * refA ν β : ℝ) : ℂ) =
      ((l * P / (l + P) : ℝ) : ℂ) * (e - 1) + ((l * P / (l + P) - 2 * refA ν β : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have x1 : l * P / (l + P) ≤ 3 * refA ν β := by
    rw [div_le_iff₀ hlP]
    have := mul_le_mul_of_nonneg_right (by linarith : l ≤ 3 * refA ν β) hP0.le
    have : 0 ≤ 3 * refA ν β * l := by positivity
    linarith
  have x2 : |l * P / (l + P) - 2 * refA ν β| ≤ |l - 2 * refA ν β| + 9 * refA ν β ^ 2 / P := by
    have e2 : l * P / (l + P) - 2 * refA ν β = (l - 2 * refA ν β) + -(l ^ 2 / (l + P)) := by
      field_simp; ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    refine div_le_div₀ (by positivity) ?_ hP0 (by linarith)
    have := pow_le_pow_left₀ hl0.le (by linarith : l ≤ 3 * refA ν β) 2
    linarith
  have x3 : 9 * refA ν β ^ 2 / P ≤ ε / 3 * refA ν β := by
    rw [div_le_iff₀ hP0]
    have := mul_le_mul_of_nonneg_left r3.le (by positivity : 0 ≤ 9 * refA ν β)
    linarith
  have x4 : l * P / (l + P) * ‖e - 1‖ ≤ 3 * refA ν β * (ε / 9) :=
    mul_le_mul x1 (he.trans r1) (norm_nonneg _) (by positivity)
  linarith

end ThermoBlowup.FimiTwo
