import ThermoBlowup.PreparedTransfer
import ThermoBlowup.ReserveFamily
import ThermoBlowup.ActualK8a
import ThermoBlowup.DynVI_5
import ThermoBlowup.DynPF6
import ThermoBlowup.FinalDom1
import ThermoBlowup.ModesColumns
import ThermoBlowup.Canon2a
import ThermoBlowup.DynCutSmall
import Batteries.Tactic.OpenPrivate

/-!
# Sources of the frozen convolutions at two nearby profiles

Bounds, for one time `t`, of a kernel at the output profile `s` applied to an input which is controlled at its own
profile `t`, `|a_t − a_s| ≤ 1`.

* `prep_near`, `op_prep`: prepared inputs with a physical envelope `P_t^B(1 + x)^m` (Lemma `mixedsourcev4:cuts`), for
  measurable functions;
* `burn_near`: burning inputs `C_{r,t}h_t` as burning sources of the profile `s`;
* `ord_env`: the ordinary norm of a polynomially bounded pair;
* `aesm_pair`, `prof_joint_meas`: measurability in time of the input vectors.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Conv

open ThermoBlowup.Dyn ThermoBlowup.Actual

open private profF_and_E_joint_ind_meas profEvalE_global_le sqrt_E_ratio_near x2Norm_le_of_poly_env
  memLp_ofReal_of_integrableOn_sq posPoly_le_const_oneAddPow from ThermoBlowup.DynVI_5

/-! ### Scales -/

/-- The scales of two nearby profiles. -/
lemma near_scales {as at' : ℝ} (h1 : 100 ≤ as) (h2 : 100 ≤ at') (hd : |at' - as| ≤ 1) :
    1 ≤ Pstar as ∧ 0 < Pstar at' ∧ Pstar as / Pstar at' ≤ 2 ∧ Pstar at' / Pstar as ≤ 2 ∧
      max 1 (Real.log 2) ≤ Real.log (Pstar as) ∧ max 1 (Real.log 2) ≤ Real.log (Pstar at') ∧
      Pstar as ≤ 4 * √as * Real.exp (as / 2) := by
  have hlog : ∀ a : ℝ, 100 ≤ a → max 1 (Real.log 2) ≤ Real.log (Pstar a) ∧ 1 ≤ Pstar a := fun a ha => by
    have h3 := (Pstar_scale (a := a) (by linarith)).1
    rw [one_mul] at h3
    have h4 : a / 2 ≤ Real.log (Pstar a) := (Real.le_log_iff_exp_le (Pstar_pos (by linarith))).mpr h3
    have h5 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    exact ⟨max_le (by linarith) (by linarith), (Real.one_le_exp (by linarith)).trans h3⟩
  exact ⟨(hlog as h1).2, Pstar_pos (by linarith), Dyn.VI.Pstar_div_le_two h1 h2 (by rw [abs_sub_comm]; exact hd),
    Dyn.VI.Pstar_div_le_two h2 h1 hd, (hlog as h1).1, (hlog at' h2).1, (Pstar_scale (by linarith)).2⟩

/-! ### Prepared inputs -/

/-- **Nearby transfer of a prepared source** with a physical envelope that contains a fixed power of `P_t`. -/
theorem prep_near {H J Kin Kout B K₀ : ℝ} {m n₀ : ℕ} (hH : 0 ≤ H) (hKin : 0 < Kin)
    (hKout : 8 * (Kin + |innerC0| + 1) ≤ Kout) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ {as at' : ℝ} {gu gv : ℝ → ℝ}, 100 ≤ as → 100 ≤ at' → |at' - as| ≤ 1 →
      Measurable gu → Measurable gv →
      PreparedBound at' (Pstar at') innerC0 H J Kin (K₀ * (1 + at') ^ n₀) gu gv →
      (∀ x, 0 ≤ x → |gu x| + |gv x| ≤ K₀ * (1 + at') ^ n₀ * Pstar at' ^ B * (1 + x) ^ m) →
      PreparedBound as (Pstar as) innerC0 H J Kout (C * (1 + as) ^ n) gu gv := by
  obtain ⟨Cg, mg, hCg, hmg, hG⟩ := gaussian_transfer (R := 2) (α := 1 / 2) (B := B) (q₀ := (m : ℝ)) (q := 0) (cP := 4)
    (K₀ := K₀) (m₀ := (n₀ : ℝ)) (by norm_num) (by norm_num) hB (Nat.cast_nonneg m) le_rfl (by norm_num) hK₀
    (Nat.cast_nonneg n₀)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max ⌈mg / 2⌉₊ n₀ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = √(2 * Cg) + 2 ^ H * (K₀ * 2 ^ n₀) + K₀ * 2 ^ n₀ := ⟨_, rfl⟩
  have h2H : (0 : ℝ) ≤ 2 ^ H := Real.rpow_nonneg (by norm_num) _
  have hT2 : 0 ≤ K₀ * 2 ^ n₀ := by positivity
  have hT1 : 0 ≤ 2 ^ H * (K₀ * 2 ^ n₀) := mul_nonneg h2H hT2
  have hT3 := Real.sqrt_nonneg (2 * Cg)
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  refine ⟨C, n, hC0, fun {as at' gu gv} has hat hd hgu hgv hpb henv => ?_⟩
  obtain ⟨hPs1, hPt0, hr1, hr2, hls, hlt, hsc⟩ := near_scales has hat hd
  have hPs0 : 0 < Pstar as := by linarith
  have hd' : |as - at'| ≤ 1 := by rw [abs_sub_comm]; exact hd
  obtain ⟨hI, hX, hcpt, htl⟩ := hpb
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = K₀ * (1 + at') ^ n₀ := ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have hKr : K₀ * (1 + at') ^ (n₀ : ℝ) = Kt := by rw [hKt, Real.rpow_natCast]
  rw [← hKt] at hX hcpt htl henv
  -- the norm
  have hsq : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x ≤ (K₀ * (1 + at') ^ (n₀ : ℝ) * Pstar at' ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos _ _).le
    have h1 : √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤ Kt * Pstar at' ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hPt0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hPt0), mul_comm]
      exact hX
    rw [hKr, ← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  obtain ⟨hIu, hIv, hleu, hlev⟩ := component_bounds hgu hgv hI
  have henvu : ∀ x, 0 ≤ x → |gu x| ≤ K₀ * (1 + at') ^ (n₀ : ℝ) * Pstar at' ^ B * (1 + x) ^ (m : ℝ) := fun x hx => by
    rw [hKr, Real.rpow_natCast]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (henv x hx)
  have henvv : ∀ x, 0 ≤ x → |gv x| ≤ K₀ * (1 + at') ^ (n₀ : ℝ) * Pstar at' ^ B * (1 + x) ^ (m : ℝ) := fun x hx => by
    rw [hKr, Real.rpow_natCast]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans (henv x hx)
  have e0 : ∀ f : ℝ → ℝ, (fun x => (1 + x) ^ (2 * (0 : ℝ)) * f x ^ 2 * gw as x) = fun x => f x ^ 2 * gw as x := fun f => by
    funext x; rw [mul_zero, Real.rpow_zero, one_mul]
  have hGu := hG (by linarith) hd' hPs1 hPt0 hr1 hr2 hsc hgu hIu (hleu.trans hsq) henvu
  have hGv := hG (by linarith) hd' hPs1 hPt0 hr1 hr2 hsc hgv hIv (hlev.trans hsq) henvv
  rw [e0] at hGu hGv
  have h1a : 1 ≤ 1 + as := by linarith
  have hpow1 : (1 + as) ^ (mg / 2) ≤ (1 + as) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1a ((Nat.le_ceil _).trans (by rw [hn]; exact_mod_cast le_max_left _ _))
  have hpow2 : (1 + as) ^ n₀ ≤ (1 + as) ^ n := pow_le_pow_right₀ h1a (by rw [hn]; exact le_max_right _ _)
  have hpn : 0 ≤ (1 + as) ^ n := by positivity
  have hKs : Kt ≤ K₀ * 2 ^ n₀ * (1 + as) ^ n := by
    have h1 : (1 + at') ^ n₀ ≤ (2 * (1 + as)) ^ n₀ := pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp hd).2]) _
    rw [mul_pow] at h1
    rw [hKt]
    calc K₀ * (1 + at') ^ n₀ ≤ K₀ * (2 ^ n₀ * (1 + as) ^ n₀) := mul_le_mul_of_nonneg_left h1 hK₀
      _ ≤ K₀ * (2 ^ n₀ * (1 + as) ^ n) := by gcongr
      _ = K₀ * 2 ^ n₀ * (1 + as) ^ n := by ring
  have hIs : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) :=
    IntegrableOn.congr_fun (hGu.1.add hGv.1) (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  refine ⟨hIs, ?_, fun x hx => ?_, fun x hx hcut => ?_⟩
  · have h1 : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x =
        (∫ x in Ioi 0, gu x ^ 2 * gw as x) + ∫ x in Ioi 0, gv x ^ 2 * gw as x := by
      rw [← integral_add hGu.1 hGv.1]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have h2 : Pstar as * ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x ≤ 2 * Cg * (1 + as) ^ mg := by
      have h3 : Pstar as * Pstar as ^ (-(2 * (1 / 2 : ℝ))) = 1 := by
        rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hPs0.ne']
      rw [h1]
      calc Pstar as * ((∫ x in Ioi 0, gu x ^ 2 * gw as x) + ∫ x in Ioi 0, gv x ^ 2 * gw as x)
          ≤ Pstar as * (Cg * (1 + as) ^ mg * Pstar as ^ (-(2 * (1 / 2 : ℝ))) +
              Cg * (1 + as) ^ mg * Pstar as ^ (-(2 * (1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (add_le_add hGu.2 hGv.2) hPs0.le
        _ = 2 * Cg * (1 + as) ^ mg * (Pstar as * Pstar as ^ (-(2 * (1 / 2 : ℝ)))) := by ring
        _ = 2 * Cg * (1 + as) ^ mg := by rw [h3, mul_one]
    rw [← Real.sqrt_mul hPs0.le]
    have h4 : √(2 * Cg * (1 + as) ^ mg) = √(2 * Cg) * (1 + as) ^ (mg / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((1 + as) ^ mg), ← Real.rpow_mul (by linarith)]
      congr 2; ring
    calc √(Pstar as * ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x) ≤ √(2 * Cg * (1 + as) ^ mg) := Real.sqrt_le_sqrt h2
      _ = √(2 * Cg) * (1 + as) ^ (mg / 2) := h4
      _ ≤ √(2 * Cg) * (1 + as) ^ n := mul_le_mul_of_nonneg_left hpow1 (Real.sqrt_nonneg _)
      _ ≤ C * (1 + as) ^ n := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hpn
  · refine (hcpt x hx).trans (hKs.trans (mul_le_mul_of_nonneg_right ?_ hpn))
    rw [hC]; linarith
  · have hcle := (log_cutoffs (c₀ := innerC0) (R := 2) (Kout := Kout) (by norm_num) hKin (by linarith) hPs0 hPt0 hr1 hr2 hls hlt).1
    have h1 := htl x hx (hcle.trans hcut)
    have h2 : Pstar as ^ H ≤ 2 ^ H * Pstar at' ^ H := by
      rw [← Real.mul_rpow (by norm_num) hPt0.le]
      exact Real.rpow_le_rpow hPs0.le ((div_le_iff₀ hPt0).mp hr1) hH
    have h3 : 0 ≤ (1 + x) ^ (-J) * |gu x| := mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    calc Pstar as ^ H * ((1 + x) ^ (-J) * |gu x|) ≤ 2 ^ H * Pstar at' ^ H * ((1 + x) ^ (-J) * |gu x|) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 ^ H * (Pstar at' ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
      _ ≤ 2 ^ H * (K₀ * 2 ^ n₀ * (1 + as) ^ n) := mul_le_mul_of_nonneg_left (h1.trans hKs) h2H
      _ = 2 ^ H * (K₀ * 2 ^ n₀) * (1 + as) ^ n := by ring
      _ ≤ C * (1 + as) ^ n := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hpn

/-- Real functions with a weighted square integral define classes. -/
lemma memLp_of_sq {a : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hi : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x : ℝ => (f x : ℂ)) 2 (ouMeasure a) := memLp_ofReal_of_integrableOn_sq hf.aestronglyMeasurable hi

/-- The prepared norm of functions in the prepared class. -/
lemma prep_norm_le {a P H J Kg N : ℝ} {gu gv : ℝ → ℝ} (hP : 0 < P) (hcut : 0 ≤ cutPoint Kg P)
    (h : PreparedBound a P innerC0 H J Kg N gu gv) :
    IsPrepFinite P J Kg gu gv ∧ prepFnNorm a P H J Kg gu gv ≤ 4 * N := by
  obtain ⟨-, hX, hcpt, htl⟩ := h
  have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP _
  have h1 : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ 2 * N := fun x hx => by
    have h2 := abs_le_vec (gu x) (gv x)
    have h3 := abs_le_vec (gv x) (gu x)
    rw [add_comm (gv x ^ 2)] at h3
    linarith [hcpt x hx]
  have h2 : ∀ x ≥ cutPoint Kg P, (1 + x) ^ (-J) * |gu x| ≤ N / P ^ H := fun x hx => by
    rw [le_div_iff₀ hPH, mul_comm]; exact htl x (hcut.trans hx) hx
  refine ⟨⟨⟨2 * N, h1⟩, ⟨N / P ^ H, h2⟩⟩, ?_⟩
  have h3 := prepNorm_le (a := a) (P := P) (H := H) (J := J) (Kc := Kg) (gu := gu) (gv := gv) hP.le
    (A := N / √P) (S := 2 * N) (T := N / P ^ H) (by rw [le_div_iff₀ (Real.sqrt_pos.mpr hP), mul_comm]; exact hX) h1 h2
  refine h3.trans (le_of_eq ?_)
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP).ne', mul_div_cancel₀ _ hPH.ne']; ring

/-- For large parameters the prepared cut lies in `(0, 2]`. -/
lemma cut_range {H J Kg : ℝ} (hH : 0 < H) (hKg : 0 < Kg) :
    ∃ A₀ : ℝ, 100 ≤ A₀ ∧ ∀ a, A₀ ≤ a → 0 < cutPoint Kg (Pstar a) ∧ cutPoint Kg (Pstar a) ≤ 2 ∧
      (5 : ℝ) ^ J ≤ Pstar a ^ H := by
  have h1 : Tendsto (fun P : ℝ => (Kg * Real.log P + |innerC0|) / P) atTop (𝓝 0) := by
    have h2 : Tendsto (fun P : ℝ => Real.log P / P) atTop (𝓝 0) := by
      have h3 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact h3
    have h4 : Tendsto (fun P : ℝ => |innerC0| / P) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h5 := (h2.const_mul Kg).add h4
    rw [mul_zero, add_zero] at h5
    refine h5.congr fun P => ?_
    ring
  have h6 : ∀ᶠ P : ℝ in atTop, (Kg * Real.log P + |innerC0|) / P < 1 ∧ (5 : ℝ) ^ J ≤ P ^ H ∧ 1 < P :=
    (h1.eventually (gt_mem_nhds one_pos)).and (((tendsto_rpow_atTop hH).eventually_ge_atTop _).and (eventually_gt_atTop 1))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp h6
  refine ⟨max 100 (2 * Real.log (max P₀ 1)), le_max_left _ _, fun a ha => ?_⟩
  have ha100 : 100 ≤ a := (le_max_left _ _).trans ha
  have h7 := (Pstar_scale (a := a) (by linarith)).1
  rw [one_mul] at h7
  have h8 : P₀ ≤ Pstar a := by
    refine (le_max_left P₀ 1).trans (le_trans ?_ h7)
    rw [← Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    linarith [(le_max_right (100 : ℝ) (2 * Real.log (max P₀ 1))).trans ha]
  obtain ⟨h9, h10, h11⟩ := hP₀ _ h8
  have hP0 : 0 < Pstar a := by linarith
  have hlog : 0 ≤ Real.log (Pstar a) := Real.log_nonneg h11.le
  rw [div_lt_one hP0] at h9
  unfold cutPoint
  have hnn : 0 ≤ Kg * Real.log (Pstar a) := by positivity
  refine ⟨?_, ?_, h10⟩
  · have h12 : -1 < (Kg * Real.log (Pstar a) - innerC0) / Pstar a := by
      rw [lt_div_iff₀ hP0]; linarith [neg_abs_le innerC0, le_abs_self innerC0]
    linarith
  · have h12 : (Kg * Real.log (Pstar a) - innerC0) / Pstar a ≤ 1 := by
      rw [div_le_one hP0]; linarith [neg_abs_le innerC0]
    linarith

/-- **A kernel on a measurable prepared source.** -/
theorem op_prep {H J : ℝ} (hH : 0 < H) (hJ : 0 ≤ J) {Kg : ℝ} (hKg : 0 < Kg) :
    ∃ A₀ : ℝ, 100 ≤ A₀ ∧ ∀ {a : ℝ}, A₀ ≤ a → ∀ {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
      (T : X2Space a →L[ℂ] 𝒴) {gu gv : ℝ → ℝ} {N : ℝ}, 0 ≤ N → Measurable gu → Measurable gv →
      PreparedBound a (Pstar a) innerC0 H J Kg N gu gv →
      ‖T (pairToX2 a gu gv)‖ ≤ ‖T.comp (BurnRows.embX a (Pstar a) H J Kg)‖ * ((2 + 2 ^ J) * (4 * N)) := by
  obtain ⟨A₀, hA₀, hcut⟩ := cut_range (J := J) hH hKg
  refine ⟨A₀, hA₀, fun {a} ha 𝒴 _ _ T gu gv N hN hgu hgv hpb => ?_⟩
  obtain ⟨hc0, hc2, h5⟩ := hcut a ha
  have ha0 : 0 < a := by linarith
  have hP1 : 1 ≤ Pstar a := by
    have h7 := (Pstar_scale (a := a) (by linarith)).1
    rw [one_mul] at h7
    exact (Real.one_le_exp (by linarith)).trans h7
  have hP0 : 0 < Pstar a := by linarith
  obtain ⟨hfin, hng⟩ := prep_norm_le hP0 hc0.le hpb
  obtain ⟨hIu, hIv, -, -⟩ := component_bounds hgu hgv hpb.1
  have hmu := memLp_of_sq hgu hIu
  have hmv := memLp_of_sq hgv hIv
  obtain ⟨gseq, hlim, hprep⟩ := PF.prepared_approx_of_isPrepFinite (H := H) ha0 hP1 hJ hc0 hc2 h5
    (g := pairToX2 a gu gv) (R10.toLpOU_coeFn_of_memLp hmu) (R10.toLpOU_coeFn_of_memLp hmv) hfin
  have h2J : (0 : ℝ) < 2 + 2 ^ J := by have := Real.rpow_pos_of_pos (two_pos (α := ℝ)) J; linarith
  have hn0 : 0 ≤ prepFnNorm a (Pstar a) H J Kg gu gv := by
    unfold prepFnNorm prepNorm
    refine add_nonneg (add_nonneg (by positivity) (Real.sSup_nonneg ?_)) (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.sSup_nonneg ?_))
    · rintro _ ⟨x, -, rfl⟩; positivity
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hc0.le.trans hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  have hb : ∀ n, ‖T (gseq n)‖ ≤ ‖T.comp (BurnRows.embX a (Pstar a) H J Kg)‖ * ((2 + 2 ^ J) * (4 * N)) := fun n => by
    obtain ⟨v, hv1, hv2⟩ := BurnRows.ofPreparedLow hP0 (mul_nonneg h2J.le hn0) (hprep n)
    rw [← hv1]
    show ‖(T.comp (BurnRows.embX a (Pstar a) H J Kg)) v‖ ≤ _
    refine ((T.comp (BurnRows.embX a (Pstar a) H J Kg)).le_opNorm v).trans ?_
    exact mul_le_mul_of_nonneg_left (hv2.trans (mul_le_mul_of_nonneg_left hng h2J.le)) (norm_nonneg _)
  exact le_of_tendsto' (((T.continuous.tendsto _).comp hlim).norm) hb

/-! ### Ordinary inputs -/

/-- The ordinary norm of a pair with a polynomial envelope. -/
theorem ord_env (m : ℕ) : ∃ Cm : ℝ, 0 < Cm ∧ ∀ {a M : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ a → 0 ≤ M → Measurable gu → Measurable gv →
    (∀ x, 0 ≤ x → |gu x| + |gv x| ≤ M * (1 + x) ^ m) →
    IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) ∧ IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) ∧
      ‖pairToX2 a gu gv‖ ≤ Cm * M := by
  obtain ⟨Cm, hCm, h⟩ := x2Norm_le_of_poly_env (m := m)
  refine ⟨Cm, hCm, fun {a M gu gv} ha hM hgu hgv henv => ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := h ha hM hgu hgv henv
  exact ⟨h2, h3, (Dyn.VI.norm_prod_toLpOU_le_x2Norm (memLp_of_sq hgu h2) (memLp_of_sq hgv h3)).trans h4⟩

/-! ### Burning inputs -/

/-- The class of `√E h` as the output of the burning source map. -/
lemma burnOp_toLpOU {ν β : ℝ}
    (hE : (Actual.prof canonK canonK' ν β).E = profE canonK canonK' β ν (mZero canonK canonK' β ν)) {h r : ℝ → ℝ}
    (hh : MemLp (fun x => (h x : ℂ)) 2 (ouMeasure (refA ν β))) (hr : MemLp (fun x => (r x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hrh : ∀ x, 0 < x → r x = √(profEvalE ν β x) * h x) :
    burnOp canonK canonK' ν β (R10.toLpOU (refA ν β) (fun x => (h x : ℂ))) =
      pairToX2 (refA ν β) (fun x => -(r x)) (fun x => ν⁻¹ * r x) := by
  obtain ⟨Hc, hHc⟩ : ∃ Hc, Hc = R10.toLpOU (refA ν β) (fun x => (h x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ Pr, Pr = Actual.prof canonK canonK' ν β := ⟨_, rfl⟩
  have hae_SE : ((Pr.SE.op Hc : HSpace (refA ν β)) : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] fun x => ((r x : ℝ) : ℂ) := by
    have h0 := R10.toLpOU_coeFn_of_memLp hh
    rw [← hHc] at h0
    filter_upwards [Pr.SE.op_ae Hc, h0, CentralCol.ae_pos_ouMeasure (refA ν β)] with x h1 h2 hx
    rw [h1, h2]
    have hEx : Pr.E x = profEvalE ν β x := by rw [hPr, hE, ← profEvalE_eq_profE hx.le]
    change ((√(Pr.E x) : ℝ) : ℂ) * (h x : ℂ) = _
    rw [hEx, hrh x hx, Complex.ofReal_mul]
  have hSE_eq : (Pr.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) Hc = R10.toLpOU (refA ν β) (fun x => (r x : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hr]
    exact Lp.ext (hae_SE.trans (MeasureTheory.MemLp.coeFn_toLp hr).symm)
  have h1 : burnOp canonK canonK' ν β Hc = (-((Pr.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) Hc),
      ((ν : ℂ)⁻¹) • ((Pr.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) Hc)) := by
    rw [hPr]; rfl
  rw [← hHc, h1, hSE_eq]
  refine Prod.ext ?_ ?_
  · have hneg : MemLp (fun x => ((-(r x) : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
      have h2 : (fun x => ((-(r x) : ℝ) : ℂ)) = -(fun x => (r x : ℂ)) := by funext x; simp
      rw [h2]; exact hr.neg
    show -(R10.toLpOU (refA ν β) (fun x => (r x : ℂ))) = R10.toLpOU (refA ν β) (fun x => ((-(r x) : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp hr, R10.toLpOU_eq_of_memLp hneg]
    exact Lp.ext ((Lp.coeFn_neg _).trans ((MeasureTheory.MemLp.coeFn_toLp hr).neg.trans
      ((MeasureTheory.MemLp.coeFn_toLp hneg).symm.mono fun x hx => by
        simp only [Pi.neg_apply, Complex.ofReal_neg] at hx ⊢; exact hx)))
  · have hsm : MemLp (fun x => ((ν⁻¹ * r x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
      have h2 : (fun x => ((ν⁻¹ * r x : ℝ) : ℂ)) = ((ν : ℂ)⁻¹) • (fun x => (r x : ℂ)) := by funext x; simp
      rw [h2]; exact hr.const_smul _
    show ((ν : ℂ)⁻¹) • (R10.toLpOU (refA ν β) (fun x => (r x : ℂ))) = R10.toLpOU (refA ν β) (fun x => ((ν⁻¹ * r x : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp hr, R10.toLpOU_eq_of_memLp hsm]
    refine Lp.ext ((Lp.coeFn_smul _ _).trans ?_)
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hr, MeasureTheory.MemLp.coeFn_toLp hsm] with x h2 h3
    rw [Pi.smul_apply, h2, h3, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]

/-- The profile of the named objects is the constructed profile. -/
lemma prof_E_eq {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) : ∃ β₁ : ℝ, ∀ β ≥ β₁,
    (Actual.prof canonK canonK' ν β).E = profE canonK canonK' β ν (mZero canonK canonK' β ν) := by
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family canonColdFamily hν1 hν2
  refine ⟨β_st, fun β hβ => ?_⟩
  obtain ⟨ha_s, hs2⟩ := hst β hβ
  obtain ⟨-, hcp, -⟩ := hs2 ha_s
  exact (prof_spec ⟨Canon.prof canonK canonK' ν β, hcp.1, hcp.2.1, fun x => congrFun hcp.2.2 x⟩).1

lemma continuous_profEvalE : ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
    Continuous (profEvalE ν β) ∧ Continuous (Dyn.profF ν β) := by
  obtain ⟨β₁, h1, h⟩ := Dyn.V.prof_physODE_and_smooth
  exact ⟨β₁, h1, fun ν hν β hβ => ⟨Real.continuous_exp.comp (h ν hν β hβ).2.2.continuous, (h ν hν β hβ).2.1.continuous⟩⟩

/-- **Burning inputs of a nearby profile are burning sources of the output profile**:
`C_{r,t}h = C_{r,s}g` with `‖g‖_{X_s} ≤ e^{700P_s|a_t − a_s|}N(a_s)`. -/
theorem burn_near {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {B K₀ : ℝ} {m n₀ : ℕ} (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ (C : ℝ) (n : ℕ) (β₁ : ℝ), 0 ≤ C ∧ ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |refA ν βt - refA ν βs| ≤ 1 → ∀ h : ℝ → ℝ, Measurable h →
      xNorm (refA ν βt) h ≤ K₀ * (1 + refA ν βt) ^ n₀ →
      (∀ x, 0 ≤ x → |h x| ≤ K₀ * (1 + refA ν βt) ^ n₀ * Dyn.refP ν βt ^ B * (1 + x) ^ m) →
      ∃ g : XSpace (refA ν βs),
        ‖g‖ ≤ Real.exp (700 * Dyn.refP ν βs * |refA ν βt - refA ν βs|) * (C * (1 + refA ν βs) ^ n) ∧
        burnOp canonK canonK' ν βs g =
          pairToX2 (refA ν βs) (fun x => -(√(profEvalE ν βt x) * h x)) (fun x => ν⁻¹ * (√(profEvalE ν βt x) * h x)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βEr, -, hEr⟩ := sqrt_E_ratio_near
  obtain ⟨βEg, -, hEg⟩ := profEvalE_global_le
  obtain ⟨βsm, -, hsm⟩ := continuous_profEvalE
  obtain ⟨βS, -, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βp, hp⟩ := prof_E_eq hν1 hν2
  obtain ⟨Cg, mg, hCg, hmg, hG⟩ := gaussian_transfer (R := 2) (α := 0) (B := B) (q₀ := (m : ℝ)) (q := 0) (cP := 4)
    (K₀ := K₀) (m₀ := (n₀ : ℝ)) (by norm_num) le_rfl hB (Nat.cast_nonneg m) le_rfl (by norm_num) hK₀ (Nat.cast_nonneg n₀)
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env m
  refine ⟨√Cg, ⌈mg / 2⌉₊, max (max (max βEr βEg) (max βsm βS)) βp, Real.sqrt_nonneg _,
    fun βs βt hs ht hd h hh hx henv => ?_⟩
  have hs1 : βEr ≤ βs := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hs
  have hs3 : βsm ≤ βs := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hs
  have hs4 : βS ≤ βs := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hs
  have hs5 : βp ≤ βs := (le_max_right _ _).trans hs
  have ht1 : βEr ≤ βt := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ht
  have ht2 : βEg ≤ βt := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ht
  have ht3 : βsm ≤ βt := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ht
  have ht4 : βS ≤ βt := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ht
  have hE := hp βs hs5
  have has : 100 ≤ refA ν βs := by linarith [(hS ν hν βs hs4).1]
  have hat : 100 ≤ refA ν βt := by linarith [(hS ν hν βt ht4).1]
  obtain ⟨a, ha⟩ : ∃ a, a = refA ν βs := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = refA ν βt := ⟨_, rfl⟩
  obtain ⟨hPs1, hPt0, hr1, hr2, -, -, hsc⟩ := near_scales has hat hd
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = K₀ * (1 + refA ν βt) ^ n₀ := ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have hKr : K₀ * (1 + refA ν βt) ^ (n₀ : ℝ) = Kt := by rw [hKt, Real.rpow_natCast]
  rw [← hKt] at hx henv
  have hPB : 0 ≤ Dyn.refP ν βt ^ B := Real.rpow_nonneg hPt0.le _
  have hEt : ∀ x, 0 < profEvalE ν βt x := fun x => Real.exp_pos _
  have hEs : ∀ x, 0 < profEvalE ν βs x := fun x => Real.exp_pos _
  -- the norm of `h` at `s`
  have hIt := (hEnv (a := refA ν βt) (M := Kt * Dyn.refP ν βt ^ B) (gu := h) (gv := fun _ => 0) (by linarith) (by positivity)
    hh measurable_const fun x hx0 => by rw [abs_zero, add_zero]; exact henv x hx0).1
  have hsq : ∫ x in Ioi 0, h x ^ 2 * gw (refA ν βt) x ≤ (K₀ * (1 + refA ν βt) ^ (n₀ : ℝ) * Pstar (refA ν βt) ^ (-(0 : ℝ))) ^ 2 := by
    have h0 : 0 ≤ ∫ x in Ioi 0, h x ^ 2 * gw (refA ν βt) x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    rw [neg_zero, Real.rpow_zero, mul_one, hKr, ← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have hGh := hG (by linarith) (by rw [abs_sub_comm]; exact hd) hPs1 hPt0 hr1 hr2 hsc hh hIt hsq fun x hx0 => by
    rw [hKr, Real.rpow_natCast]; exact henv x hx0
  have e0 : (fun x => (1 + x) ^ (2 * (0 : ℝ)) * h x ^ 2 * gw (refA ν βs) x) = fun x => h x ^ 2 * gw (refA ν βs) x := by
    funext x; rw [mul_zero, Real.rpow_zero, one_mul]
  rw [e0, mul_zero, neg_zero, Real.rpow_zero, mul_one] at hGh
  have mh := memLp_of_sq hh hGh.1
  have hnh : ‖R10.toLpOU (refA ν βs) (fun x => (h x : ℂ))‖ ≤ √Cg * (1 + refA ν βs) ^ ⌈mg / 2⌉₊ := by
    have h1 := Dyn.VI.norm_toLpOU_ofReal_sq mh
    have h2 : ‖R10.toLpOU (refA ν βs) (fun x => (h x : ℂ))‖ = √(∫ x in Ioi 0, h x ^ 2 * gw (refA ν βs) x) := by
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    have h1a : 1 ≤ 1 + refA ν βs := by linarith
    rw [h2]
    refine (Real.sqrt_le_sqrt hGh.2).trans ?_
    rw [Real.sqrt_mul hCg, Real.sqrt_eq_rpow ((1 + refA ν βs) ^ mg), ← Real.rpow_mul (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1a (by rw [show mg * (1 / 2) = mg / 2 by ring]; exact Nat.le_ceil _)
  -- the density at `s`
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (700 * Dyn.refP ν βs * |refA ν βt - refA ν βs|) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => √(profEvalE ν βt x) / √(profEvalE ν βs x) * h x := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (((Real.continuous_sqrt.comp (hsm ν hν βt ht3).1).measurable).div
      ((Real.continuous_sqrt.comp (hsm ν hν βs hs3).1).measurable)).mul hh
  have hgle : ∀ x, 0 < x → |g x| ≤ e * |h x| := fun x hx0 => by
    rw [hg]; dsimp only
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), he]
    exact mul_le_mul_of_nonneg_right (hEr ν hν βs βt hs1 ht1 hd x hx0.le) (abs_nonneg _)
  have hgi : IntegrableOn (fun x => g x ^ 2 * gw (refA ν βs) x) (Ioi 0) := by
    refine Integrable.mono' (hGh.1.const_mul (e ^ 2))
      ((hgm.pow_const 2).mul (continuous_gw _).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx0 => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (gw_pos _ _).le
    rw [← mul_pow, ← sq_abs (g x), ← sq_abs (e * h x), abs_mul, abs_of_pos he0]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgle x hx0) 2
  have mg' := memLp_of_sq hgm hgi
  have hrm : Measurable fun x => √(profEvalE ν βt x) * h x :=
    ((Real.continuous_sqrt.comp (hsm ν hν βt ht3).1).measurable).mul hh
  have mr : MemLp (fun x => ((√(profEvalE ν βt x) * h x : ℝ) : ℂ)) 2 (ouMeasure (refA ν βs)) := by
    refine memLp_of_sq hrm (hEnv (a := refA ν βs) (M := Real.exp (refA ν βt) * (Kt * Dyn.refP ν βt ^ B))
      (gu := fun x => √(profEvalE ν βt x) * h x) (gv := fun _ => 0) (by linarith) (by positivity) hrm measurable_const
      fun x hx0 => ?_).1
    rw [abs_zero, add_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul ?_ (henv x hx0) (abs_nonneg _) (Real.exp_pos _).le
    have h1 := Real.sqrt_le_sqrt (hEg ν hν βt ht2 x hx0)
    rwa [← Real.exp_half, show 2 * refA ν βt / 2 = refA ν βt by ring] at h1
  refine ⟨R10.toLpOU (refA ν βs) (fun x => (g x : ℂ)), ?_, ?_⟩
  · rw [← he]
    exact (Dyn.Final.toLpOU_le_of_abs_le mg' mh hgle).trans (mul_le_mul_of_nonneg_left hnh he0.le)
  · refine burnOp_toLpOU hE mg' mr fun x _ => ?_
    rw [hg]; dsimp only
    have h1 : √(profEvalE ν βs x) ≠ 0 := (Real.sqrt_pos.mpr (hEs x)).ne'
    field_simp

/-! ### The reaction difference -/

/-- The reaction part of `(𝓛_t − 𝓛_s)W`: `(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v`. -/
noncomputable def reactDiff (ν βs βt : ℝ) (Wu Wv : ℝ → ℝ) (x : ℝ) : ℝ :=
  (profEvalE ν βt x - profEvalE ν βs x) * Wu x +
    (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x

lemma measurable_reactDiff : ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
    ∀ Wu Wv : ℝ → ℝ, Measurable Wu → Measurable Wv → Measurable (reactDiff ν βs βt Wu Wv) := by
  obtain ⟨β₁, h1, h⟩ := continuous_profEvalE
  refine ⟨β₁, h1, fun ν hν βs βt hs ht Wu Wv hu hv => ?_⟩
  obtain ⟨e1, e2⟩ := h ν hν βs hs
  obtain ⟨e3, e4⟩ := h ν hν βt ht
  exact ((e3.measurable.sub e1.measurable).mul hu).add
    (((e3.measurable.mul e4.measurable).sub (e1.measurable.mul e2.measurable)).mul hv)

/-- **The reaction difference of two nearby profiles on a controlled field** (Theorem `reactbridgev5:near`) as a burning
source of the output profile. -/
theorem react_near {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {B : ℝ} {m : ℕ} (hB : 0 ≤ B) :
    ∃ (K C : ℝ) (n : ℕ) (β₁ : ℝ), 0 < K ∧ 0 < C ∧ ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |refA ν βt - refA ν βs| ≤ 1 → ∀ Wu Wv : ℝ → ℝ, Measurable Wu → Measurable Wv → ∀ L : ℝ, 0 ≤ L →
      (∀ x ∈ stripSet (Dyn.refP ν βt) K, |Wv x| ≤ L) →
      xNorm (refA ν βt) (fun x => √(profEvalE ν βt x) * Wu x) ≤ L →
      (∀ x, 0 ≤ x → |Wu x| + |Wv x| ≤ L * Dyn.refP ν βt ^ B * (1 + x) ^ m) →
      ∃ g : XSpace (refA ν βs),
        ‖g‖ ≤ C * (1 + refA ν βs) ^ n * |refA ν βt - refA ν βs| *
          Real.exp (C * (1 + refA ν βs) ^ n * Dyn.refP ν βs * |refA ν βt - refA ν βs|) * L ∧
        burnOp canonK canonK' ν βs g =
          pairToX2 (refA ν βs) (fun x => -(reactDiff ν βs βt Wu Wv x)) (fun x => ν⁻¹ * reactDiff ν βs βt Wu Wv x) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KH, NH, βN, hKH, -, hN⟩ := Dyn.V.reactbridgev5_near_of ν hν1 hν2 (B + 1) (by linarith)
  obtain ⟨Cm, hCm, hPh⟩ := physical_reserve_norm (m := (m : ℝ)) (Nat.cast_nonneg m)
  obtain ⟨CN, hCN, hNle⟩ := posPoly_le_const_oneAddPow NH
  obtain ⟨βEg, -, hEg⟩ := profEvalE_global_le
  obtain ⟨βsm, -, hsm⟩ := continuous_profEvalE
  obtain ⟨βmr, -, hmr⟩ := measurable_reactDiff
  obtain ⟨βS, -, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βL, -, hLip⟩ := Dyn.V.refA_log_lip
  obtain ⟨βp, hp⟩ := prof_E_eq hν1 hν2
  obtain ⟨Co, hCo, hEnv⟩ := ord_env m
  refine ⟨KH, CN * (2 + Cm), NH.deg, max (max (max βN βEg) (max βsm βmr)) (max (max βS βL) βp), hKH, by positivity,
    fun βs βt hs ht hd Wu Wv hu hv L hL h1 h2 h3 => ?_⟩
  have g1 : ∀ b, max (max (max βN βEg) (max βsm βmr)) (max (max βS βL) βp) ≤ b →
      βN ≤ b ∧ βEg ≤ b ∧ βsm ≤ b ∧ βmr ≤ b ∧ βS ≤ b ∧ βL ≤ b ∧ βp ≤ b := fun b hb => by
    simp only [max_le_iff] at hb; tauto
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := g1 βs hs
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := g1 βt ht
  have hE := hp βs s7
  have has : 100 ≤ refA ν βs := by linarith [(hS ν hν βs s5).1]
  have hat : 100 ≤ refA ν βt := by linarith [(hS ν hν βt t5).1]
  obtain ⟨hPs1, hPt0, -, -, -, -, -⟩ := near_scales has hat hd
  have hPt1 : 1 ≤ Dyn.refP ν βt := (near_scales hat has (by rw [abs_sub_comm]; exact hd)).1
  have hPt0' : 0 < Dyn.refP ν βt := by linarith
  have hPB : 0 ≤ Dyn.refP ν βt ^ B := Real.rpow_nonneg hPt0'.le _
  -- integrability of the field
  have hph := hPh (a := refA ν βt) (P := Dyn.refP ν βt) (A₀ := L) (B₀ := B) (by linarith) hPt0' hu hv fun x hx => by
    rw [Real.rpow_natCast]
    refine le_trans ?_ (h3 x hx)
    rw [Real.sqrt_le_left (by positivity), ← sq_abs (Wu x), ← sq_abs (Wv x)]
    nlinarith [mul_nonneg (abs_nonneg (Wu x)) (abs_nonneg (Wv x))]
  obtain ⟨iu, iv, -, -⟩ := component_bounds hu hv hph.1
  have ehalf : ∀ f : ℝ → ℝ, (fun x => f x ^ 2 * gwHalf (refA ν βt) x) = fun x => f x ^ 2 * gw (refA ν βt / 2) x := fun f => by
    funext x; rw [DynCold.gwHalf_eq_gw]
  have hsEm : Measurable fun x => √(profEvalE ν βt x) * Wu x :=
    ((Real.continuous_sqrt.comp (hsm ν hν βt t3).1).measurable).mul hu
  have iE : IntegrableOn (fun x => (√(profEvalE ν βt x) * Wu x) ^ 2 * gw (refA ν βt) x) (Ioi 0) := by
    refine (hEnv (a := refA ν βt) (M := Real.exp (refA ν βt) * (L * Dyn.refP ν βt ^ B))
      (gu := fun x => √(profEvalE ν βt x) * Wu x) (gv := fun _ => 0) (by linarith) (by positivity) hsEm measurable_const
      fun x hx0 => ?_).1
    rw [abs_zero, add_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul ?_ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h3 x hx0)) (abs_nonneg _) (Real.exp_pos _).le
    have k1 := Real.sqrt_le_sqrt (hEg ν hν βt t2 x hx0)
    rwa [← Real.exp_half, show 2 * refA ν βt / 2 = refA ν βt by ring] at k1
  obtain ⟨hHi, hHn⟩ := hN βs βt s1 t1 (by rw [abs_sub_comm]; exact hd) Wu Wv hu.aestronglyMeasurable hv.aestronglyMeasurable
    ⟨L, by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx⟩ iE (by rw [ehalf]; exact iu) (by rw [ehalf]; exact iv)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |Real.log βt - Real.log βs| := ⟨_, rfl⟩
  rw [← hδ] at hHn
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have hδa : δ ≤ |refA ν βt - refA ν βs| := by
    have k1 := ((hLip ν hν).2 βs βt s6 t6).1
    rw [← hδ] at k1; linarith
  -- the size of the field
  have hZ : reactBridgeZ ν βt (B + 1) KH Wu Wv ≤ (2 + Cm) * L := by
    have k1 : sSup ((fun x => |Wv x|) '' stripSet (Dyn.refP ν βt) KH) ≤ L :=
      Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx) hL
    have k2 : √(xTildeNorm (refA ν βt) Wu ^ 2 + xTildeNorm (refA ν βt) Wv ^ 2) ≤ Cm * L * Dyn.refP ν βt ^ B := by
      have k3 : ∀ f : ℝ → ℝ, xTildeNorm (refA ν βt) f ^ 2 = ∫ x in Ioi 0, f x ^ 2 * gw (refA ν βt / 2) x := fun f => by
        unfold xTildeNorm
        have k4 : 0 ≤ ∫ x in Ioi (0 : ℝ), f x ^ 2 * gwHalf (refA ν βt) x :=
          setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (by unfold gwHalf; exact (Real.exp_pos _).le)
        rw [Real.sq_sqrt k4, ehalf]
      rw [k3, k3, ← integral_add iu iv]
      refine le_trans (le_of_eq ?_) hph.2
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have k4 : Dyn.refP ν βt ^ (-(B + 1)) * Dyn.refP ν βt ^ B ≤ 1 := by
      rw [← Real.rpow_add hPt0', show -(B + 1) + B = -1 by ring, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hPt1
    have k5 : Dyn.refP ν βt ^ (-(B + 1)) * √(xTildeNorm (refA ν βt) Wu ^ 2 + xTildeNorm (refA ν βt) Wv ^ 2) ≤ Cm * L := by
      calc Dyn.refP ν βt ^ (-(B + 1)) * √(xTildeNorm (refA ν βt) Wu ^ 2 + xTildeNorm (refA ν βt) Wv ^ 2)
          ≤ Dyn.refP ν βt ^ (-(B + 1)) * (Cm * L * Dyn.refP ν βt ^ B) :=
            mul_le_mul_of_nonneg_left k2 (Real.rpow_nonneg hPt0'.le _)
        _ = Cm * L * (Dyn.refP ν βt ^ (-(B + 1)) * Dyn.refP ν βt ^ B) := by ring
        _ ≤ Cm * L * 1 := mul_le_mul_of_nonneg_left k4 (by positivity)
        _ = Cm * L := mul_one _
    have k6 : reactBridgeZ ν βt (B + 1) KH Wu Wv = sSup ((fun x => |Wv x|) '' stripSet (Dyn.refP ν βt) KH) +
        xNorm (refA ν βt) (fun x => √(profEvalE ν βt x) * Wu x) +
        Dyn.refP ν βt ^ (-(B + 1)) * √(xTildeNorm (refA ν βt) Wu ^ 2 + xTildeNorm (refA ν βt) Wv ^ 2) := rfl
    rw [k6]; linarith
  -- the class
  obtain ⟨Hts, hHts⟩ : ∃ Hts : ℝ → ℝ, Hts = fun x => (√(profEvalE ν βs x))⁻¹ * reactDiff ν βs βt Wu Wv x := ⟨_, rfl⟩
  have hHts' : (fun x => (√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x +
      (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) = Hts := hHts.symm
  rw [hHts'] at hHn
  have hHi' : IntegrableOn (fun x => Hts x ^ 2 * gw (refA ν βs) x) (Ioi 0) := by rw [hHts]; exact hHi
  have hrm := hmr ν hν βs βt s4 t4 Wu Wv hu hv
  have hHm : Measurable Hts := by
    rw [hHts]; exact ((Real.continuous_sqrt.comp (hsm ν hν βs s3).1).measurable).inv.mul hrm
  have mH := memLp_of_sq hHm hHi'
  have hsE : ∀ x, 0 < √(profEvalE ν βs x) := fun x => Real.sqrt_pos.mpr (Real.exp_pos _)
  have hrH : ∀ x, reactDiff ν βs βt Wu Wv x = √(profEvalE ν βs x) * Hts x := fun x => by
    rw [hHts]; dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (hsE x).ne', one_mul]
  have mr : MemLp (fun x => (reactDiff ν βs βt Wu Wv x : ℂ)) 2 (ouMeasure (refA ν βs)) := by
    refine memLp_of_sq hrm (Integrable.mono' (hHi'.const_mul (Real.exp (refA ν βs) ^ 2))
      ((hrm.pow_const 2).mul (continuous_gw _).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx0 => ?_)))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le), ← mul_assoc, hrH, mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (gw_pos _ _).le
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    have k1 := Real.sqrt_le_sqrt (hEg ν hν βs s2 x (le_of_lt hx0))
    rwa [← Real.exp_half, show 2 * refA ν βs / 2 = refA ν βs by ring] at k1
  refine ⟨R10.toLpOU (refA ν βs) (fun x => (Hts x : ℂ)), ?_, burnOp_toLpOU hE mH mr fun x _ => hrH x⟩
  have k1 : ‖R10.toLpOU (refA ν βs) (fun x => (Hts x : ℂ))‖ = xNorm (refA ν βs) Hts := by
    rw [xNorm, ← Dyn.VI.norm_toLpOU_ofReal_sq mH, Real.sqrt_sq (norm_nonneg _)]
  rw [k1]
  refine hHn.trans ?_
  obtain ⟨Na, hNa⟩ : ∃ Na, Na = NH.eval (refA ν βs) := ⟨_, rfl⟩
  rw [← hNa]
  have hNa0 : 0 ≤ Na := by rw [hNa]; exact NH.eval_nonneg (by linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + refA ν βs) ^ NH.deg := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  have hNa1 : Na ≤ CN * X := by rw [hNa, hX]; exact hNle _ (by linarith)
  have hNa2 : Na ≤ CN * (2 + Cm) * X := by
    refine hNa1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    nlinarith
  have hPs0 : 0 ≤ Dyn.refP ν βs := by
    have : 1 ≤ Dyn.refP ν βs := hPs1
    linarith
  rw [← hX]
  have hD0 : 0 ≤ |refA ν βt - refA ν βs| := abs_nonneg _
  have k2 : Real.exp (Na * Dyn.refP ν βs * δ) ≤
      Real.exp (CN * (2 + Cm) * X * Dyn.refP ν βs * |refA ν βt - refA ν βs|) :=
    Real.exp_le_exp.mpr (mul_le_mul (mul_le_mul_of_nonneg_right hNa2 hPs0) hδa hδ0 (by positivity))
  calc Na * δ * Real.exp (Na * Dyn.refP ν βs * δ) * reactBridgeZ ν βt (B + 1) KH Wu Wv
      ≤ Na * δ * Real.exp (Na * Dyn.refP ν βs * δ) * ((2 + Cm) * L) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
    _ ≤ CN * X * |refA ν βt - refA ν βs| *
          Real.exp (CN * (2 + Cm) * X * Dyn.refP ν βs * |refA ν βt - refA ν βs|) * ((2 + Cm) * L) := by
        gcongr
    _ = _ := by ring

/-! ### Measurability -/

/-- A jointly measurable family of functions in the Gaussian space is a measurable curve. -/
lemma aesm_toLpOU {a : ℝ} (ha : 0 < a) {E : Set ℝ} (hE : MeasurableSet E) {r : ℝ → ℝ → ℝ}
    (hr : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r)))
    (hi : ∀ t ∈ E, IntegrableOn (fun x => r t x ^ 2 * gw a x) (Ioi 0)) :
    AEStronglyMeasurable (fun t => R10.toLpOU a (fun x => (r t x : ℂ))) (volume.restrict E) := by
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ → ℝ → ℝ, r' = fun t x => (E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r) (t, x) := ⟨_, rfl⟩
  have h1 : ∀ n : ℕ, AEStronglyMeasurable (fun t => R10.toLpOU a (fun x => (r' t x : ℂ)))
      (volume.restrict (Icc (-(n : ℝ)) n)) := fun n => by
    refine PF.aestronglyMeasurable_toLpOU_of_measurable ha ?_ fun t _ => ?_
    · have h2 : Function.uncurry r' = (E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r) := by
        funext ⟨t, x⟩; rw [hr']; rfl
      rw [h2]; exact hr.indicator (measurableSet_Icc.prod measurableSet_Ioi)
    · by_cases ht : t ∈ E
      · refine (hi t ht).congr_fun (fun x hx => ?_) measurableSet_Ioi
        have h2 : r' t x = r t x := by
          rw [hr']; dsimp only; rw [Set.indicator_of_mem (Set.mk_mem_prod ht hx)]; rfl
        rw [h2]
      · have h2 : (fun x => r' t x ^ 2 * gw a x) = fun _ => 0 := by
          funext x
          have h3 : r' t x = 0 := by
            rw [hr']; dsimp only
            exact Set.indicator_of_notMem (show (t, x) ∉ E ×ˢ Ioi (0 : ℝ) from fun h => ht h.1) _
          rw [h3]; ring
        rw [h2]; exact integrableOn_zero
  have h2 : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have h3 := aestronglyMeasurable_iUnion_iff.mpr h1
  rw [h2, Measure.restrict_univ] at h3
  refine (h3.restrict (s := E)).congr ((ae_restrict_iff' hE).mpr (ae_of_all _ fun t ht => ?_))
  refine Modes.toLpOU_eq_of_pos fun x hx => ?_
  rw [hr']; dsimp only
  rw [Set.indicator_of_mem (Set.mk_mem_prod ht hx)]; rfl

lemma aesm_pair {a : ℝ} (ha : 0 < a) {E : Set ℝ} (hE : MeasurableSet E) {gu gv : ℝ → ℝ → ℝ}
    (hu : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry gu)))
    (hv : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry gv)))
    (hiu : ∀ t ∈ E, IntegrableOn (fun x => gu t x ^ 2 * gw a x) (Ioi 0))
    (hiv : ∀ t ∈ E, IntegrableOn (fun x => gv t x ^ 2 * gw a x) (Ioi 0)) :
    AEStronglyMeasurable (fun t => pairToX2 a (gu t) (gv t)) (volume.restrict E) :=
  (aesm_toLpOU ha hE hu hiu).prodMk (aesm_toLpOU ha hE hv hiv)

/-- Joint measurability of `E_{β(t)}(x)` and `f_{β(t)}(x)` along a measurable path of large parameters. -/
lemma prof_joint_meas {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βAs : ℝ, ∀ {b : ℝ → ℝ}, Measurable b → (∀ t, βAs ≤ b t) →
      Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (Dyn.profF ν (b p.1)) p.2) ∧
      Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (profEvalE ν (b p.1)) p.2) := by
  obtain ⟨βAs, hAs⟩ := profF_and_E_joint_ind_meas hν
  refine ⟨βAs, fun {b} hb hbl => ?_⟩
  have key : ∀ G : ℝ → ℝ → ℝ,
      (∀ n : ℕ, Measurable ((Icc βAs (βAs + n) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => G p.1 p.2))) →
      Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (G (b p.1)) p.2) := fun G hG => by
    have h1 : Measurable ((Ici βAs ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => G p.1 p.2)) := by
      refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.mpr fun p => ?_)
      by_cases hp : p ∈ Ici βAs ×ˢ Ioi (0 : ℝ)
      · obtain ⟨N, hN⟩ := exists_nat_ge (p.1 - βAs)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have hmem : p ∈ Icc βAs (βAs + n) ×ˢ Ioi (0 : ℝ) := ⟨⟨hp.1, by linarith⟩, hp.2⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem
          (show p ∉ Icc βAs (βAs + n) ×ˢ Ioi (0 : ℝ) from fun h => hp ⟨h.1.1, h.2⟩)]
    have h2 : Measurable fun p : ℝ × ℝ => (b p.1, p.2) := (hb.comp measurable_fst).prodMk measurable_snd
    have h3 : (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (G (b p.1)) p.2) =
        (Ici βAs ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => G p.1 p.2) ∘ fun p : ℝ × ℝ => (b p.1, p.2) := by
      funext p
      by_cases hp : p.2 ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hp, Function.comp_apply, Set.indicator_of_mem (Set.mk_mem_prod (hbl p.1) hp)]
      · rw [Set.indicator_of_notMem hp, Function.comp_apply, Set.indicator_of_notMem
          (show (b p.1, p.2) ∉ Ici βAs ×ˢ Ioi (0 : ℝ) from fun h => hp h.2)]
    rw [h3]; exact h1.comp h2
  exact ⟨key _ fun n => (hAs (s₀ := βAs) (s₁ := βAs + n) (β := fun t => t) continuousOn_id fun t ht => ht.1).1,
    key _ fun n => (hAs (s₀ := βAs) (s₁ := βAs + n) (β := fun t => t) continuousOn_id fun t ht => ht.1).2⟩

end ThermoBlowup.Conv
