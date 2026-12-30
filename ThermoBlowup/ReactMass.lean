/-
# The weighted reaction mass of the constructed family

`∫_0^∞ e^{-t²/2}(1 + t)²(1 + |ζ|) r dt ≤ N(a)P` (`ζ = c₀ + P(t - 1)`, `r = e^wf/ν`): the reaction is
negligible on the cold interval `[0, x_c]` ((H4)), bounded by `Q²F_m` on the inner strip
`[x_c, x(20)]` of width `O(a)/Q` ((H2)), exponentially decaying in `η` on `[x(20), 2]` ((H3)), and
`≤ 2e^{-Q/50}` beyond `2`. This is the reaction input of the parameter derivatives of the fluxes.
-/
import ThermoBlowup.FluxTailDeriv
import ThermoBlowup.DirectVariation

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `u e^{-u/100} ≤ 100` for `u ≥ 0`. -/
lemma mul_exp_neg_hundredth_le {u : ℝ} (_hu : 0 ≤ u) : u * exp (-(u / 100)) ≤ 100 := by
  have h1 := Real.add_one_le_exp (u / 100)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

set_option maxHeartbeats 40000000 in
/-- **The weighted reaction mass**: `∫_0^∞ e^{-t²/2}(1 + t)²(1 + |ζ|)r ≤ C a⁶ P`. -/
theorem react_weighted_mass (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun t => gw 1 t * ((1 + t) ^ 2 *
          (1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)|) * profR K K' ν β t)) (Ioi 0) ∧
      ∫ t in Ioi 0, gw 1 t * ((1 + t) ^ 2 *
          (1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)|) * profR K K' ν β t) ≤
        C * famA K K' ν β ^ 6 * Pstar (famA K K' ν β) := by
  have hM4i := integrableOn_poly4_gw
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  refine ⟨10 ^ 13 * (1 + C₂) + 10 ^ 8 * M4, by positivity, ?_⟩
  obtain ⟨β₁, hβ₁, hP⟩ := fam_point hF
  obtain ⟨β₅, hZ⟩ := mZero_spec hF
  obtain ⟨β₆, hA⟩ := asm_facts hF
  refine ⟨max (max β₁ β₂) (max β₅ β₆), fun β hβ ν hν => ?_⟩
  have hb1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb5 : β₅ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb6 : β₆ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hb5 ν hν
  have F := hA β hb6 ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, hH2, ⟨-, -, hH3c, hH3d⟩,
    hH4⟩ := hH β hb2 ν hν _ hy hy0
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set Q := asmP K K' β ν y ξm with hQdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set xc := 1 + (-(10 * log Q) - innerC0) / Q with hxcdef
  -- scales
  have hβ0 : 0 < β := F.hβ
  have ha5 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) h1a
  have hZ6 : 6 * 10 ^ 6 ≤ cutZ β := F.Z_ge
  have haZ : a ≤ cutZ β / 2 := F.a_le_half_Z
  have hC0 := innerC0_bounds
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := F.hbig
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ7 : 0 ≤ cutZ β ^ 7 := by positivity
  have hZ67 : cutZ β ^ 6 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hQβ : β / 2 ≤ Q := by
    have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
    linarith
  have ha6 : a ^ 6 ≤ cutZ β ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
  have ha6Q : a ^ 6 ≤ Q := by linarith
  have ha4 : a ≤ a ^ 4 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha2Q : 11 * a ^ 2 ≤ Q := by
    have e : a ^ 6 = a ^ 4 * a ^ 2 := by ring
    have : 11 * a ^ 2 ≤ a ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
    linarith
  have hQ1 : 1 ≤ Q := by nlinarith
  have hlogQ : log Q ≤ a := by
    have := Real.log_le_log hQ0 h1b
    rwa [Real.log_exp] at this
  have hlogQ3 : a / 3 ≤ log Q := by
    have := Real.log_le_log (exp_pos _) h1a
    rwa [Real.log_exp] at this
  -- the end `x_c` of the cold interval
  have h1xc : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
  have haxc : a * (1 - xc) ≤ 1 := by
    rw [h1xc, ← mul_div_assoc, div_le_one hQ0]
    have e1 : a * (10 * log Q + innerC0) ≤ a * (10 * a + 1) := by
      apply mul_le_mul_of_nonneg_left _ ha0; linarith [hC0.2]
    nlinarith
  have hxc1 : xc ≤ 1 := by
    have : 0 ≤ (10 * log Q + innerC0) / Q := div_nonneg (by linarith [hC0.1]) hQ0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := by nlinarith
  have hmxc : gw a xc ≤ 3 * exp (-(a / 2)) := gw_near_one ha0 haxc
  -- `E ≤ Q²/2`
  have hQsq : Q ^ 2 = 2 * exp (asmW K K' β ν y ξm) / ν := by
    rw [hQdef]; unfold asmP; rw [Real.sq_sqrt (by positivity)]
  have hEle : ∀ x, 0 ≤ x → exp (asmW K K' β ν y x) ≤ Q ^ 2 / 2 := by
    intro x hx
    have h1 : exp (asmW K K' β ν y x) ≤ exp (asmW K K' β ν y ξm) := exp_le_exp.mpr (hmax x hx)
    have h2 : exp (asmW K K' β ν y ξm) = ν * Q ^ 2 / 2 := by rw [hQsq]; field_simp
    have h3 : ν * Q ^ 2 ≤ 1 * Q ^ 2 := mul_le_mul_of_nonneg_right hν.2 (sq_nonneg Q)
    linarith
  -- `f ≤ F_m` on `(x_c, 2]`
  set Fm := (1 + C₂) * (1 + 10 * a) + 23 with hFm
  have hFm0 : 0 ≤ Fm := by rw [hFm]; positivity
  have hfmid : ∀ x, xc < x → x ≤ 2 → asmF K K' β ν y x ≤ Fm := by
    intro x hx1 hx2
    have hηlow : -(10 * log Q) < innerC0 + Q * (x - 1) := by
      have h1 : Q * (xc - 1) < Q * (x - 1) := mul_lt_mul_of_pos_left (by linarith) hQ0
      have e : Q * (xc - 1) = -(10 * log Q) - innerC0 := by rw [hxcdef]; field_simp; ring
      linarith
    have hxη : 1 + (innerC0 + Q * (x - 1) - innerC0) / Q = x := by field_simp; ring
    rcases le_or_gt (innerC0 + Q * (x - 1)) (10 * log Q) with hη1 | hη1
    · have habs : |innerC0 + Q * (x - 1)| ≤ 10 * log Q := abs_le.mpr ⟨by linarith, hη1⟩
      have h2 := hH2 _ habs
      have hmf : momF K K' β ν y Q (innerC0 + Q * (x - 1)) = asmF K K' β ν y x := by
        unfold momF; rw [hxη]
      rw [hmf] at h2
      have hth := innerTheta_le_one_add_abs (innerC0 + Q * (x - 1))
      have hd : asmF K K' β ν y x - innerTheta (innerC0 + Q * (x - 1)) ≤
          C₂ * a ^ 6 / Q * (1 + |innerC0 + Q * (x - 1)|) := by
        have h3 := abs_nonneg (momQ K K' β ν y Q (innerC0 + Q * (x - 1)) -
          innerQ (innerC0 + Q * (x - 1)))
        have h4 := le_abs_self (asmF K K' β ν y x - innerTheta (innerC0 + Q * (x - 1)))
        linarith
      have hc : C₂ * a ^ 6 / Q ≤ C₂ := by
        rw [div_le_iff₀ hQ0]; exact mul_le_mul_of_nonneg_left ha6Q hC₂.le
      have h1η : 0 ≤ 1 + |innerC0 + Q * (x - 1)| := by positivity
      have h3 : C₂ * a ^ 6 / Q * (1 + |innerC0 + Q * (x - 1)|) ≤
          C₂ * (1 + |innerC0 + Q * (x - 1)|) := mul_le_mul_of_nonneg_right hc h1η
      have h4 : 1 + |innerC0 + Q * (x - 1)| ≤ 1 + 10 * a := by linarith
      have h5 : (1 + C₂) * (1 + |innerC0 + Q * (x - 1)|) ≤ (1 + C₂) * (1 + 10 * a) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 : (1 + C₂) * (1 + |innerC0 + Q * (x - 1)|) =
          (1 + |innerC0 + Q * (x - 1)|) + C₂ * (1 + |innerC0 + Q * (x - 1)|) := by ring
      linarith
    · have h20 : 20 ≤ innerC0 + Q * (x - 1) := by linarith
      have h3 := hH3c x h20 hx2
      have h4 : exp (-((innerC0 + Q * (x - 1) - 20) / 50)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (innerC0 + Q * (x - 1) - 20) / 50 := by linarith
        linarith
      have h5 : 0 ≤ (1 + C₂) * (1 + 10 * a) := by positivity
      linarith
  -- the integrand
  set g := fun t => gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) *
    profR K K' ν β t) with hgdef
  show IntegrableOn g (Ioi 0) ∧ ∫ t in Ioi 0, g t ≤ (10 ^ 13 * (1 + C₂) + 10 ^ 8 * M4) * a ^ 6 * P
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hRb, -, -, -, hRc, -, -⟩ := hP β hb1 ν hν
  have hRb' : ∀ t, 0 ≤ t → 0 ≤ profR K K' ν β t := fun t ht => (hRb t ht).1
  have hgc : ContinuousOn g (Ici 0) := by
    have := hRc
    have hg1 : ContinuousOn (gw 1) (Ici 0) := (continuous_gw 1).continuousOn
    fun_prop
  have hg0 : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht => by
    have := gw_pos 1 t; have := hRb' t ht; positivity
  -- integrability
  have hPx : P ≤ 480 * a * Q := by
    have hea : exp (a / 2) ≤ 120 * Q := by
      have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
        rw [mul_assoc, ← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right h1e (exp_pos (a / 2)).le
      rw [e] at this; linarith
    have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc P ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ 4 * a * (120 * Q) := mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
      _ = 480 * a * Q := by ring
  have hζlin : ∀ t, 0 ≤ t → 1 + |innerC0 + P * (t - 1)| ≤ (9 / 4 + P) * (1 + t) := by
    intro t ht
    have h1 : |t - 1| ≤ 1 + t := by rw [abs_le]; constructor <;> linarith
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
    have h3 : |innerC0 + P * (t - 1)| ≤ 5 / 4 + P * (1 + t) := by
      calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + P * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + P * (1 + t) := add_le_add h2 (mul_le_mul_of_nonneg_left h1 hP0.le)
    nlinarith
  have hgI : IntegrableOn g (Ioi 0) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hRb2, -, -, -, -, -, -⟩ := hP β hb1 ν hν
    set KR := exp (2 * a) * (4 * a * exp a + 4) with hKR
    refine Integrable.mono' (hM4i.const_mul ((9 / 4 + P) * KR))
      ((hgc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (hg0 t ht0)]
    have hR1 : profR K K' ν β t ≤ KR * (1 + t) := by
      refine (hRb2 t ht0).2.trans ?_
      have hin : 4 * a * exp a + 4 + 4 * t ≤ (4 * a * exp a + 4) * (1 + t) := by
        have : 0 ≤ 4 * a * exp a * t := by positivity
        nlinarith
      calc exp (2 * famA K K' ν β) * (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t)
          = exp (2 * a) * (4 * a * exp a + 4 + 4 * t) := rfl
        _ ≤ exp (2 * a) * ((4 * a * exp a + 4) * (1 + t)) :=
            mul_le_mul_of_nonneg_left hin (exp_pos _).le
        _ = KR * (1 + t) := by rw [hKR]; ring
    have h1 := hζlin t ht0
    have hg1 := gw_pos 1 t
    have hR0 := hRb' t ht0
    have hKR0 : 0 ≤ KR := by positivity
    calc g t = gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β t) := rfl
      _ ≤ gw 1 t * ((1 + t) ^ 2 * ((9 / 4 + P) * (1 + t)) * (KR * (1 + t))) := by
          apply mul_le_mul_of_nonneg_left _ hg1.le
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hR1 hR0 (by positivity)
      _ = (9 / 4 + P) * KR * ((1 + t) ^ 4 * gw 1 t) := by ring
  refine ⟨hgI, ?_⟩
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  -- the cold interval: the reaction is negligible
  set Rc := 2 * C₂ * Q ^ 3 * exp (-(10 * log Q)) with hRcdef
  have hQk : ∀ k : ℕ, k ≤ 10 → Q ^ k * exp (-(10 * log Q)) ≤ 1 := by
    intro k hk
    have ek : Q ^ k = exp (k * log Q) := by
      rw [show (k : ℝ) * log Q = log (Q ^ k) by rw [Real.log_pow], Real.exp_log (by positivity)]
    rw [ek, ← Real.exp_add, Real.exp_le_one_iff]
    have : 0 ≤ log Q := Real.log_nonneg hQ1
    have hk' : (k : ℝ) ≤ 10 := by exact_mod_cast hk
    nlinarith
  have hRc0 : 0 ≤ Rc := by positivity
  have hRcold : ∀ t ∈ Icc 0 xc, profR K K' ν β t ≤ Rc := by
    intro t ht
    have hE := hH4 t ht
    obtain ⟨hfpos, hfle⟩ := h1i t ht
    have hf0 : asmF K K' β ν y t ≤ Q := by rw [h1g] at hfle; linarith
    show 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t ≤ Rc
    calc _ ≤ 2 * (C₂ * Q ^ 2 * exp (-(10 * log Q))) * Q :=
          mul_le_mul (mul_le_mul hν2 hE (exp_pos _).le (by norm_num)) hf0 hfpos.le (by positivity)
      _ = Rc := by rw [hRcdef]; ring
  have hgA : ∀ t ∈ Icc 0 xc, g t ≤ 3856 * C₂ * a := by
    intro t ht
    have ht0 := ht.1
    have ht1 : t ≤ 1 := ht.2.trans hxc1
    have hR := hRcold t ht
    have hR0 := hRb' t ht0
    have hg1 : gw 1 t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    have hζ : 1 + |innerC0 + P * (t - 1)| ≤ 9 / 4 + P := by
      have h1 : |t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      have h3 : |innerC0 + P * (t - 1)| ≤ |innerC0| + P * |t - 1| := by
        calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
          _ = |innerC0| + P * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
      have h4 := mul_le_mul_of_nonneg_left h1 hP0.le
      linarith
    have h1t : (1 + t) ^ 2 ≤ 4 := by nlinarith
    have hkey : (9 / 4 + P) * Rc ≤ 964 * C₂ * a := by
      have h1 : 9 / 4 + P ≤ 482 * a * Q := by nlinarith
      calc (9 / 4 + P) * Rc ≤ 482 * a * Q * Rc := mul_le_mul_of_nonneg_right h1 hRc0
        _ = 964 * C₂ * a * (Q ^ 4 * exp (-(10 * log Q))) := by rw [hRcdef]; ring
        _ ≤ 964 * C₂ * a * 1 :=
            mul_le_mul_of_nonneg_left (hQk 4 (by norm_num)) (by positivity)
        _ = 964 * C₂ * a := by ring
    have hgw0 := gw_pos 1 t
    calc g t = gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β t) := rfl
      _ ≤ 1 * (4 * (9 / 4 + P) * Rc) := by
          apply mul_le_mul hg1 _ (by positivity) zero_le_one
          exact mul_le_mul (mul_le_mul h1t hζ (by positivity) (by norm_num)) hR hR0 (by positivity)
      _ ≤ 3856 * C₂ * a := by nlinarith
  -- the inner strip `(x_c, x(20)]`
  set x20 := 1 + (20 - innerC0) / Q with hx20def
  have hx20_1 : 1 ≤ x20 := by
    have : 0 ≤ (20 - innerC0) / Q := div_nonneg (by linarith [hC0.2]) hQ0.le
    linarith
  have hQ22 : 22 ≤ Q := by
    have := Real.add_one_le_exp (a / 3)
    linarith [h1a]
  have hx20_2 : x20 ≤ 2 := by
    have : (20 - innerC0) / Q ≤ 1 := by
      rw [div_le_one hQ0]; linarith [hC0.1]
    linarith
  have hQx20 : Q * (x20 - 1) = 20 - innerC0 := by rw [hx20def]; field_simp; ring
  have hgB : ∀ t, xc < t → t ≤ x20 → g t ≤ 144000 * a ^ 2 * (Q ^ 2 * Fm) := by
    intro t ht1 ht2
    have ht0 : 0 ≤ t := by linarith
    have hR0 := hRb' t ht0
    have hg1 : gw 1 t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    have hR : profR K K' ν β t ≤ Q ^ 2 * Fm := by
      show 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t ≤ Q ^ 2 * Fm
      have hE := hEle t ht0
      have hf := hfmid t ht1 (ht2.trans hx20_2)
      have hfp := F.fpos t ht0
      calc _ ≤ 2 * (Q ^ 2 / 2) * Fm :=
            mul_le_mul (mul_le_mul hν2 hE (exp_pos _).le (by norm_num)) hf hfp.le (by positivity)
        _ = Q ^ 2 * Fm := by ring
    have ht1' : |t - 1| ≤ (10 * log Q + 22) / Q := by
      rw [abs_le]; constructor
      · have h1 : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
        have h2 : (10 * log Q + innerC0) / Q ≤ (10 * log Q + 22) / Q :=
          div_le_div_of_nonneg_right (by linarith [hC0.2]) hQ0.le
        have h3 : -((10 * log Q + 22) / Q) ≤ -(1 - xc) := by linarith
        linarith
      · have h1 : x20 - 1 = (20 - innerC0) / Q := by rw [hx20def]; ring
        have h2 : (20 - innerC0) / Q ≤ (10 * log Q + 22) / Q := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          have : 0 ≤ log Q := Real.log_nonneg hQ1
          linarith [hC0.1]
        linarith
    have hζ : 1 + |innerC0 + P * (t - 1)| ≤ 16000 * a ^ 2 := by
      have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      have h3 : |innerC0 + P * (t - 1)| ≤ |innerC0| + P * |t - 1| := by
        calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
          _ = |innerC0| + P * |t - 1| := by rw [abs_mul, abs_of_pos hP0]
      have h4 : P * |t - 1| ≤ 480 * a * (10 * a + 22) := by
        calc P * |t - 1| ≤ 480 * a * Q * ((10 * log Q + 22) / Q) :=
              mul_le_mul hPx ht1' (abs_nonneg _) (by positivity)
          _ = 480 * a * (10 * log Q + 22) := by field_simp
          _ ≤ 480 * a * (10 * a + 22) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith
    have h1t : (1 + t) ^ 2 ≤ 9 := by nlinarith
    calc g t = gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β t) := rfl
      _ ≤ 1 * (9 * (16000 * a ^ 2) * (Q ^ 2 * Fm)) := by
          apply mul_le_mul hg1 _ (by positivity) zero_le_one
          exact mul_le_mul (mul_le_mul h1t hζ (by positivity) (by norm_num)) hR hR0 (by positivity)
      _ = 144000 * a ^ 2 * (Q ^ 2 * Fm) := by ring
  -- the hot side of the strip `[x(20), 2]`
  have hgC : ∀ t ∈ Icc x20 2, g t ≤ 12213000 * a * Q ^ 2 * exp (-(Q / 100) * (t - x20)) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hR0 := hRb' t ht0
    have hg1 : gw 1 t ≤ 1 := by
      unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    set u := Q * (t - x20) with hu
    have hu0 : 0 ≤ u := mul_nonneg hQ0.le (by linarith [ht.1])
    have hη : innerC0 + Q * (t - 1) = 20 + u := by
      rw [hu]; linear_combination hQx20
    have hR : profR K K' ν β t ≤ 23 * Q ^ 2 * exp (-(u / 50)) := by
      show 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t ≤ _
      have hE := hEle t ht0
      have h20 : 20 ≤ innerC0 + Q * (t - 1) := by rw [hη]; linarith
      have hf := hH3c t h20 ht.2
      rw [hη, show 20 + u - 20 = u by ring] at hf
      have hfp := F.fpos t ht0
      calc _ ≤ 2 * (Q ^ 2 / 2) * (23 * exp (-(u / 50))) :=
            mul_le_mul (mul_le_mul hν2 hE (exp_pos _).le (by norm_num)) hf hfp.le (by positivity)
        _ = 23 * Q ^ 2 * exp (-(u / 50)) := by ring
    have hζ : 1 + |innerC0 + P * (t - 1)| ≤ 11000 * a + 480 * a * u := by
      have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
      have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
      have h3 : |innerC0 + P * (t - 1)| ≤ |innerC0| + P * (t - 1) := by
        calc _ ≤ |innerC0| + |P * (t - 1)| := abs_add_le _ _
          _ = |innerC0| + P * (t - 1) := by rw [abs_mul, abs_of_pos hP0, abs_of_nonneg ht1]
      have h4 : P * (t - 1) ≤ 480 * a * (u + 22) := by
        have h5 : Q * (t - 1) = u + 20 - innerC0 := by linarith
        calc P * (t - 1) ≤ 480 * a * Q * (t - 1) := mul_le_mul_of_nonneg_right hPx ht1
          _ = 480 * a * (u + 20 - innerC0) := by rw [mul_assoc, h5]
          _ ≤ 480 * a * (u + 22) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hC0.1]
      nlinarith
    have hexp : exp (-(u / 50)) ≤ exp (-(u / 100)) := exp_le_exp.mpr (by linarith)
    have hue : u * exp (-(u / 50)) ≤ 100 * exp (-(u / 100)) := by
      have h1 := mul_exp_neg_hundredth_le hu0
      have e : exp (-(u / 50)) = exp (-(u / 100)) * exp (-(u / 100)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc u * exp (-(u / 50)) = u * exp (-(u / 100)) * exp (-(u / 100)) := by rw [e]; ring
        _ ≤ 100 * exp (-(u / 100)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    have hcomb : (1 + |innerC0 + P * (t - 1)|) * exp (-(u / 50)) ≤ 59000 * a * exp (-(u / 100)) := by
      calc (1 + |innerC0 + P * (t - 1)|) * exp (-(u / 50))
          ≤ (11000 * a + 480 * a * u) * exp (-(u / 50)) :=
            mul_le_mul_of_nonneg_right hζ (exp_pos _).le
        _ = 11000 * a * exp (-(u / 50)) + 480 * a * (u * exp (-(u / 50))) := by ring
        _ ≤ 11000 * a * exp (-(u / 100)) + 480 * a * (100 * exp (-(u / 100))) := by
            apply add_le_add (mul_le_mul_of_nonneg_left hexp (by positivity))
              (mul_le_mul_of_nonneg_left hue (by positivity))
        _ = 59000 * a * exp (-(u / 100)) := by ring
    have h1t : (1 + t) ^ 2 ≤ 9 := by nlinarith [ht.2]
    have heq : exp (-(u / 100)) = exp (-(Q / 100) * (t - x20)) := by rw [hu]; ring_nf
    calc g t = gw 1 t * ((1 + t) ^ 2 * ((1 + |innerC0 + P * (t - 1)|) * profR K K' ν β t)) := by
          simp only [hgdef]; ring
      _ ≤ 1 * (9 * ((1 + |innerC0 + P * (t - 1)|) * (23 * Q ^ 2 * exp (-(u / 50))))) := by
          apply mul_le_mul hg1 _ (by positivity) zero_le_one
          exact mul_le_mul h1t (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
            (by norm_num)
      _ = 207 * Q ^ 2 * ((1 + |innerC0 + P * (t - 1)|) * exp (-(u / 50))) := by ring
      _ ≤ 207 * Q ^ 2 * (59000 * a * exp (-(u / 100))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 12213000 * a * Q ^ 2 * exp (-(Q / 100) * (t - x20)) := by rw [heq]; ring
  -- beyond `2`
  have hgD : ∀ t, 2 < t → g t ≤ 2 * exp (-(Q / 50)) * (9 / 4 + P) * ((1 + t) ^ 4 * gw 1 t) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hR0 := hRb' t ht0
    have hR : profR K K' ν β t ≤ 2 * exp (-(Q / 50)) := by
      show 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t ≤ _
      have h := hH3d t ht.le
      have h1 : exp (-(Q / 50)) / (1 + t) ≤ exp (-(Q / 50)) :=
        div_le_self (exp_pos _).le (by linarith)
      calc 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t
          = 1 / ν * (exp (asmW K K' β ν y t) * asmF K K' β ν y t) := by ring
        _ ≤ 2 * exp (-(Q / 50)) := by
            apply mul_le_mul hν2 (h.trans h1) _ (by norm_num)
            exact mul_nonneg (exp_pos _).le (F.fpos t ht0).le
    have hζ := hζlin t ht0
    have h34 : (1 + t) ^ 3 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hg0 := gw_pos 1 t
    calc g t = gw 1 t * ((1 + t) ^ 2 * (1 + |innerC0 + P * (t - 1)|) * profR K K' ν β t) := rfl
      _ ≤ gw 1 t * ((1 + t) ^ 2 * ((9 / 4 + P) * (1 + t)) * (2 * exp (-(Q / 50)))) := by
          apply mul_le_mul_of_nonneg_left _ hg0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hζ (by positivity)) hR hR0 (by positivity)
      _ = 2 * exp (-(Q / 50)) * (9 / 4 + P) * ((1 + t) ^ 3 * gw 1 t) := by ring
      _ ≤ 2 * exp (-(Q / 50)) * (9 / 4 + P) * ((1 + t) ^ 4 * gw 1 t) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34 hg0.le) (by positivity)
  -- the integrals over the four pieces
  have hxcx20 : xc ≤ x20 := by linarith
  have hgii : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable g volume u v := by
    intro u v hu huv
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hgc.mono fun t ht => le_trans hu ht.1
  have hxc0' : 0 ≤ xc := by linarith
  have hIA : ∫ t in (0 : ℝ)..xc, g t ≤ 3856 * C₂ * a := by
    have h1 : ∀ t ∈ uIoc 0 xc, ‖g t‖ ≤ 3856 * C₂ * a := by
      intro t ht
      rw [uIoc_of_le hxc0'] at ht
      rw [Real.norm_of_nonneg (hg0 t ht.1.le)]
      exact hgA t ⟨ht.1.le, ht.2⟩
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [sub_zero, abs_of_nonneg hxc0'] at h2
    have h3 := le_trans (le_abs_self _) (le_of_eq_of_le (Real.norm_eq_abs _).symm h2)
    have h4 : 3856 * C₂ * a * xc ≤ 3856 * C₂ * a * 1 :=
      mul_le_mul_of_nonneg_left hxc1 (by positivity)
    linarith
  have hIB : ∫ t in xc..x20, g t ≤ 144000 * a ^ 2 * (Q ^ 2 * Fm) * ((20 + 10 * a) / Q) := by
    have h1 : ∀ t ∈ uIoc xc x20, ‖g t‖ ≤ 144000 * a ^ 2 * (Q ^ 2 * Fm) := by
      intro t ht
      rw [uIoc_of_le hxcx20] at ht
      rw [Real.norm_of_nonneg (hg0 t (by linarith [ht.1]))]
      exact hgB t ht.1 ht.2
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x20 - xc)] at h2
    have h3 := le_trans (le_abs_self _) (le_of_eq_of_le (Real.norm_eq_abs _).symm h2)
    have hw : x20 - xc ≤ (20 + 10 * a) / Q := by
      have e : x20 - xc = (20 + 10 * log Q) / Q := by rw [hx20def, hxcdef]; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hQ0.le
      linarith
    have h4 : 144000 * a ^ 2 * (Q ^ 2 * Fm) * (x20 - xc) ≤
        144000 * a ^ 2 * (Q ^ 2 * Fm) * ((20 + 10 * a) / Q) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    linarith
  have hIC : ∫ t in x20..2, g t ≤ 12213000 * a * Q ^ 2 * (100 / Q) := by
    have h1 : ∫ t in x20..2, g t ≤
        ∫ t in x20..2, 12213000 * a * Q ^ 2 * exp (-(Q / 100) * (t - x20)) :=
      intervalIntegral.integral_mono_on hx20_2 (hgii x20 2 (by linarith) hx20_2)
        ((continuous_const.mul (by fun_prop : Continuous fun t : ℝ =>
          exp (-(Q / 100) * (t - x20)))).intervalIntegrable x20 2) hgC
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := integral_exp_decay_le (κ := Q / 100) (x₀ := x20) (x₁ := 2) (by positivity)
    have h3 : 1 / (Q / 100) = 100 / Q := by field_simp
    rw [h3] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hID : ∫ t in Ioi 2, g t ≤ 2 * exp (-(Q / 50)) * (9 / 4 + P) * M4 := by
    have hIg2 : IntegrableOn g (Ioi 2) := hgI.mono_set (Ioi_subset_Ioi (by norm_num))
    have hM2 : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * gw 1 t) (Ioi 2) :=
      hM4i.mono_set (Ioi_subset_Ioi (by norm_num))
    have h1 := setIntegral_mono_on hIg2 (hM2.const_mul (2 * exp (-(Q / 50)) * (9 / 4 + P)))
      measurableSet_Ioi (fun t ht => hgD t ht)
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine setIntegral_mono_set hM4i ?_ (ae_of_all _ (Ioi_subset_Ioi (by norm_num)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  have hsplit1 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := 2) hgI
    (hgI.mono_set (Ioi_subset_Ioi (by norm_num)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hgii 0 xc le_rfl hxc0')
    (hgii xc x20 hxc0' hxcx20)
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals (hgii 0 x20 le_rfl (by linarith))
    (hgii x20 2 (by linarith) hx20_2)
  -- the final arithmetic
  have hQP : Q ≤ 120 * a ^ 2 * P := by
    calc Q = Q * exp (-(a / 2)) * exp (a / 2) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 120 * a ^ 2 * exp (a / 2) := mul_le_mul_of_nonneg_right h1f (exp_pos _).le
      _ ≤ 120 * a ^ 2 * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFma : Fm ≤ 34 * (1 + C₂) * a := by rw [hFm]; nlinarith
  have hQe : Q * exp (-(Q / 50)) ≤ 50 := by
    have h1 := Real.add_one_le_exp (Q / 50)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  have hDterm : 2 * exp (-(Q / 50)) * (9 / 4 + P) * M4 ≤ 48005 * a * M4 := by
    apply mul_le_mul_of_nonneg_right _ hM40
    have h1 : exp (-(Q / 50)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h2 : exp (-(Q / 50)) * P ≤ 480 * a * 50 := by
      calc exp (-(Q / 50)) * P ≤ exp (-(Q / 50)) * (480 * a * Q) :=
            mul_le_mul_of_nonneg_left hPx (exp_pos _).le
        _ = 480 * a * (Q * exp (-(Q / 50))) := by ring
        _ ≤ 480 * a * 50 := mul_le_mul_of_nonneg_left hQe (by positivity)
    nlinarith
  have ha2 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha3 : a ^ 3 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha1' : a ≤ a ^ 6 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
  have hBterm : 144000 * a ^ 2 * (Q ^ 2 * Fm) * ((20 + 10 * a) / Q) ≤
      2 * 10 ^ 10 * (1 + C₂) * (a ^ 6 * P) := by
    have e : 144000 * a ^ 2 * (Q ^ 2 * Fm) * ((20 + 10 * a) / Q) =
        144000 * a ^ 2 * (Q * Fm) * (20 + 10 * a) := by field_simp
    rw [e]
    have h1 : 20 + 10 * a ≤ 30 * a := by linarith
    have h2 : Q * Fm ≤ (120 * a ^ 2 * P) * (34 * (1 + C₂) * a) :=
      mul_le_mul hQP hFma hFm0 (by positivity)
    calc 144000 * a ^ 2 * (Q * Fm) * (20 + 10 * a)
        ≤ 144000 * a ^ 2 * ((120 * a ^ 2 * P) * (34 * (1 + C₂) * a)) * (30 * a) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 (by positivity)
            (by positivity)
      _ = 17625600000 * (1 + C₂) * (a ^ 6 * P) := by ring
      _ ≤ 2 * 10 ^ 10 * (1 + C₂) * (a ^ 6 * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
  have hCterm : 12213000 * a * Q ^ 2 * (100 / Q) ≤ 2 * 10 ^ 11 * (a ^ 6 * P) := by
    have e : 12213000 * a * Q ^ 2 * (100 / Q) = 1221300000 * a * Q := by field_simp; norm_num
    rw [e]
    calc 1221300000 * a * Q ≤ 1221300000 * a * (120 * a ^ 2 * P) :=
          mul_le_mul_of_nonneg_left hQP (by positivity)
      _ = 146556000000 * (a ^ 3 * P) := by ring
      _ ≤ 2 * 10 ^ 11 * (a ^ 6 * P) := by
          apply mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right ha3 hP0.le) (by positivity)
            (by norm_num)
  have hAterm : 3856 * C₂ * a ≤ 3856 * C₂ * (a ^ 6 * P) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have hDterm' : 48005 * a * M4 ≤ 48005 * M4 * (a ^ 6 * P) := by
    have : a ≤ a ^ 6 * P := by nlinarith
    nlinarith
  have hfin : ∫ t in Ioi 0, g t ≤ 3856 * C₂ * a +
      144000 * a ^ 2 * (Q ^ 2 * Fm) * ((20 + 10 * a) / Q) +
      12213000 * a * Q ^ 2 * (100 / Q) + 2 * exp (-(Q / 50)) * (9 / 4 + P) * M4 := by
    rw [← hsplit1, ← hsplit3, ← hsplit2]
    linarith
  have haP : 0 ≤ a ^ 6 * P := by positivity
  calc ∫ t in Ioi 0, g t ≤ _ := hfin
    _ ≤ 3856 * C₂ * (a ^ 6 * P) + 2 * 10 ^ 10 * (1 + C₂) * (a ^ 6 * P) +
        2 * 10 ^ 11 * (a ^ 6 * P) + 48005 * M4 * (a ^ 6 * P) := by linarith
    _ ≤ (10 ^ 13 * (1 + C₂) + 10 ^ 8 * M4) * a ^ 6 * P := by nlinarith

end ThermoBlowup
