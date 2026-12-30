/-
# Lemma `pinmodesv4:F0` for the constructed family

For the profile at the matching zero (`a`, `P = P_*(a)`, the fuel `f`) and the fixed Gaussian
weight `m = e^{-ax²/2}` on `(0, ∞)`:

* the fuel envelope (`AsmFacts.f_envelope`): `f ≤ P` on `[0, 1]` (cold: `f = βνU ≤ 2β ≤ P`;
  middle: `f ≤ ϑ(-Z) + 1 ≤ Z + 2`), and `f ≤ 4(1 + x)^{1/4}` on `[1, ∞)` (middle: `ϑ(ζ) ≤ 9/4` for
  `ζ ≥ c₀`; hot: `f ≤ A ≤ 1` on `(R, 2]`, `f ≤ (x/2)^{μ/a} ≤ (1 + x)^{1/4}` beyond, as `4μ ≤ a`);
* with the sharp fuel parameter bound `|ḟ| ≤ 10000(1 + Ẑ₁ + max(0, ζ))f` (`param_fuel_sharp`;
  the dot is `β∂_β`), `|ḟ| ≤ 80000(2 + Ẑ₁)P(1 + x)²` and `f ≤ 4P(1 + x)²`;
* hence equation `pinmodesv4:F0bound`: `‖F₀‖_X + ‖Ḟ₀‖_X ≤ C(1 + a)P` with
  `C = 5·10⁵(∫_0^∞(1 + x)⁴e^{-x²/2})^{1/2}`, where `Ḟ₀ = (ḟ, 0)` is the pointwise parameter
  derivative, which is measurable as a limit of difference quotients.

The paper's qualitative statement that `β ↦ F₀` is `C¹` in the fixed Gaussian space (dominated
convergence) is not part of this file.
-/
import ThermoBlowup.ParamSharp
import ThermoBlowup.ReserveFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 1000000 in
/-- **The fuel envelope**: `f ≤ P_b` on `[0, 1]` and `f ≤ 4(1 + x)^{1/4}` on `[1, ∞)`. -/
lemma f_envelope (F : AsmFacts K K' β ν y) {x : ℝ} (hx : 0 ≤ x) :
    (x ≤ 1 → asmF K K' β ν y x ≤ Pstar y.2.2.2.1) ∧
      (1 ≤ x → asmF K K' β ν y x ≤ 4 * (1 + x) ^ ((1 : ℝ) / 4)) := by
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hPZ := F.hPZ
  have hb := F.hβ
  have hb2 := F.beta_le_Pb
  have hZ := F.Z_ge
  have hc := innerC0_bounds
  have hν1 : ν ≤ 1 := F.hν.2
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have h14 : 1 ≤ (1 + x) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  rcases le_or_gt x (aEll β y) with hℓ | hℓ
  · obtain ⟨hfe, -, hU0, hU2, -⟩ := F.cold x ⟨hx, hℓ⟩
    refine ⟨fun _ => ?_, fun h1 => absurd h1 (not_le.mpr (by linarith [F.hℓ1]))⟩
    rw [hfe]
    have : β * ν * (cPiece K K' β ν y).1 x ≤ β * 1 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hν1 hb.le) hU2 hU0.le (by positivity)
    linarith
  · rcases le_or_gt x (aR β y) with hR | hR
    · -- the middle interval
      have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
        rw [div_self hPb.ne', sub_self, abs_zero]; have := F.hε0; positivity
      obtain ⟨hf, -⟩ := F.mid_compare hPb hρ hℓ hR
      obtain ⟨hεZ, -⟩ := F.eps_tiny
      have hsmall : 10 ^ 30 * asmEps K K' β ν * cutZ β ≤ 1 := by linarith
      have hf' := (abs_le.mp hf).2
      have hηZ : -cutZ β ≤ innerC0 + Pstar y.2.2.2.1 * (x - 1) := by
        have h := F.hηℓ
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hℓ.le 1) hPb.le
        linarith
      constructor
      · intro _
        have h1 := innerTheta_strictAnti.antitone hηZ
        have h2 := innerTheta_le_one_add_abs (-cutZ β)
        rw [abs_neg, abs_of_pos (by linarith)] at h2
        linarith
      · intro hx1
        have hη : -(5 / 4 : ℝ) ≤ innerC0 + Pstar y.2.2.2.1 * (x - 1) := by
          have := mul_nonneg hPb.le (by linarith : (0 : ℝ) ≤ x - 1); linarith [hc.1]
        have h1 := innerTheta_strictAnti.antitone hη
        have h2 := innerTheta_le_one_add_abs (-(5 / 4 : ℝ))
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at h2
        linarith
    · -- the hot region
      have hx1 : 1 ≤ x := by linarith [F.hR1]
      obtain ⟨hA0, hA6⟩ := F.hA
      have hb7 : (10 : ℝ) ^ 7 ≤ β := by
        have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
        linarith [F.hbig]
      have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
        have h3 : (10 : ℝ) ^ 21 ≤ β ^ 3 := by
          calc (10 : ℝ) ^ 21 = ((10 : ℝ) ^ 7) ^ 3 := by norm_num
            _ ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hb7 3
        have : 6 / β ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hfle : asmF K K' β ν y x ≤ (1 + x) ^ ((1 : ℝ) / 4) := by
        rcases le_or_gt x 2 with h2 | h2
        · have h := F.hotf12 x ⟨hR, h2⟩
          have he : exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have := mul_nonneg hPb.le (by linarith : (0 : ℝ) ≤ x - aR β y)
            linarith
          have : hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (x - aR β y) / 20)) ≤ 1 * 1 :=
            mul_le_mul hA1 he (exp_pos _).le (by norm_num)
          linarith
        · have h := F.hotf2 x h2.le
          obtain ⟨hμ0, hμ4⟩ := F.hμ
          have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
          have he : exp (-(Pstar y.2.2.2.1 / 25)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; have := hPb.le; linarith
          have hexp : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 / 4 := by
            rw [div_le_iff₀ ha0]; linarith
          have hx2 : (1 : ℝ) ≤ x / 2 := by linarith
          have hr1 : (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ (x / 2) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hx2 hexp
          have hr2 : (x / 2) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          have hpow0 : 0 ≤ (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) :=
            Real.rpow_nonneg (by linarith) _
          have : hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
              (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤
              1 * 1 * (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA1 he (exp_pos _).le (by norm_num)) hpow0
          linarith
      exact ⟨fun h => absurd h (not_le.mpr (by linarith [F.hR1])), fun _ => by linarith⟩

end AsmFacts

/-- `(1 + x)⁴e^{-x²/2}` is integrable on `(0, ∞)`. -/
lemma integrableOn_poly4_gw : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw 1 x) (Ioi 0) := by
  have h := integrableOn_poly_gw' (r := 4) (b := 1) (by norm_num) (by norm_num)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have e : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  simp only [e]

set_option maxHeartbeats 4000000 in
/-- **Lemma `pinmodesv4:F0`, equation `pinmodesv4:F0bound`, for the constructed family**: there is
an absolute constant `C` such that for all sufficiently large `β₀`, uniformly in `ν ∈ [1/2, 1]`,
`F₀ = (f, 0)` and its parameter derivative `Ḟ₀ = (β∂_βf, 0)` lie in `X = L²(e^{-ax²/2}dx)` on
`(0, ∞)` and `‖F₀‖_X + ‖Ḟ₀‖_X ≤ C(1 + a)P`. -/
theorem F0_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun x => asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 *
        gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0) ∧
      IntegrableOn (fun x => (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
        gw (mZero K K' β₀ ν).2.2.2.1 x) (Ioi 0) ∧
      √(∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw (mZero K K' β₀ ν).2.2.2.1 x) +
        √(∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
        C * (1 + (mZero K K' β₀ ν).2.2.2.1) * Pstar (mZero K K' β₀ ν).2.2.2.1 := by
  have hMi := integrableOn_poly4_gw
  set M := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  have hsM := Real.sqrt_nonneg M
  refine ⟨500000 * √M, by positivity, ?_⟩
  obtain ⟨βS, hS⟩ := param_fuel_sharp hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βS (max βZ βA), fun β₀ hβ₀ ν hν => ?_⟩
  have hβS : βS ≤ β₀ := le_trans (le_max_left _ _) hβ₀
  have hβZ : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have hFa : ∀ β ≥ β₀, AsmFacts K K' β ν (mZero K K' β ν) := fun β hβ => by
    obtain ⟨hy, hy0⟩ := hZ β (hβZ.trans hβ) ν hν
    exact hA β (hβA.trans hβ) ν hν _ hy hy0
  have F := hFa β₀ le_rfl
  have hb0 : 0 < β₀ := F.hβ
  have ha1 : 1 ≤ (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.ha]
  have hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.hPb]
  have hc := innerC0_bounds
  -- `2 + Ẑ₁ ≤ 6(1 + a)`
  have hZa : 2 + cutZ (β₀ * exp (1 / 24)) ≤ 6 * (1 + (mZero K K' β₀ ν).2.2.2.1) := by
    have e : cutZ (β₀ * exp (1 / 24)) = 6 * log β₀ + 1 / 4 := by
      unfold cutZ; rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]; ring
    have h1 := (abs_le.mp F.haβ).1
    have h2 := F.loglog_le
    rw [e]; linarith
  have hZ0 : 0 ≤ cutZ (β₀ * exp (1 / 24)) := by
    have e : cutZ (β₀ * exp (1 / 24)) = cutZ β₀ + 1 / 4 := by
      unfold cutZ; rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp]; ring
    rw [e]; linarith [F.Z_ge]
  set a := (mZero K K' β₀ ν).2.2.2.1 with ha
  set P := Pstar a with hP
  set Z₁ := cutZ (β₀ * exp (1 / 24)) with hZ₁
  have hP0 : 0 < P := by linarith
  -- continuity in `x`
  have hcont : ∀ β ≥ β₀, ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x) (Ioi 0) :=
    fun β hβ x hx => ((hFa β hβ).ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
  -- the pointwise bounds
  have hgw : ∀ x, gw a x ≤ gw 1 x := fun x => by
    unfold gw; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha1 (sq_nonneg x)
    linarith
  have hfb : ∀ x, 0 < x → asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x ≤
      (4 * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hf0 := (F.fpos x hx.le).le
    obtain ⟨e1, e2⟩ := F.f_envelope hx.le
    have e1' : x ≤ 1 → asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ P := e1
    clear e1
    have hfP : asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ 4 * P * (1 + x) ^ 2 := by
      rcases le_total x 1 with h | h
      · have := e1' h
        have h2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      · have h3 := e2 h
        have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at h4
        have h5 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
        nlinarith
    have hsq : asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 ≤ (4 * P) ^ 2 * (1 + x) ^ 4 := by
      have := pow_le_pow_left₀ hf0 hfP 2
      calc asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 ≤ (4 * P * (1 + x) ^ 2) ^ 2 := this
        _ = (4 * P) ^ 2 * (1 + x) ^ 4 := by ring
    calc asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x
        ≤ (4 * P) ^ 2 * (1 + x) ^ 4 * gw 1 x :=
          mul_le_mul hsq (hgw x) (gw_pos a x).le (by positivity)
      _ = (4 * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring
  have hdb : ∀ x, 0 < x →
      (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x ≤
        (80000 * (2 + Z₁) * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    obtain ⟨fd, hfd, hfdb⟩ := hS β₀ hβS ν hν x hx.le
    rw [hfd.deriv]
    have hf0 := (F.fpos x hx.le).le
    obtain ⟨e1, e2⟩ := F.f_envelope hx.le
    have e1' : x ≤ 1 → asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ P := e1
    clear e1
    have hfdb' : |β₀ * fd| ≤ 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) x := hfdb
    have hD : |β₀ * fd| ≤ 80000 * (2 + Z₁) * P * (1 + x) ^ 2 := by
      rcases le_total x 1 with h | h
      · have hm : max 0 (innerC0 + P * (x - 1)) ≤ 1 := by
          refine max_le zero_le_one ?_
          have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ P) (by linarith : x - 1 ≤ 0)
          linarith
        have hf := e1' h
        have h1 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) ≤ 10000 * (2 + Z₁) := by
          linarith
        have h2 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ 10000 * (2 + Z₁) * P :=
          mul_le_mul h1 hf hf0 (by positivity)
        have h3 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
        have h4 : 0 ≤ (2 + Z₁) * P := by positivity
        nlinarith
      · have hm : max 0 (innerC0 + P * (x - 1)) ≤ P * (1 + x) := by
          refine max_le (by positivity) ?_
          nlinarith
        have h3 := e2 h
        have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at h4
        have hf : asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤ 4 * (1 + x) := by linarith
        have h5 : 1 + Z₁ + max 0 (innerC0 + P * (x - 1)) ≤ 2 * (2 + Z₁) * P * (1 + x) := by
          have h6 : 1 + Z₁ ≤ (2 + Z₁) * P * (1 + x) := by
            have : (2 + Z₁) * 1 ≤ (2 + Z₁) * (P * (1 + x)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
            linarith
          have h7 : P * (1 + x) ≤ (2 + Z₁) * P * (1 + x) := by
            have : 1 * (P * (1 + x)) ≤ (2 + Z₁) * (P * (1 + x)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          linarith
        have h8 : 10000 * (1 + Z₁ + max 0 (innerC0 + P * (x - 1))) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) x ≤
            10000 * (2 * (2 + Z₁) * P * (1 + x)) * (4 * (1 + x)) :=
          mul_le_mul (by linarith) hf hf0 (by positivity)
        have e : 10000 * (2 * (2 + Z₁) * P * (1 + x)) * (4 * (1 + x)) =
            80000 * (2 + Z₁) * P * (1 + x) ^ 2 := by ring
        linarith
    have hsq : (β₀ * fd) ^ 2 ≤ (80000 * (2 + Z₁) * P) ^ 2 * (1 + x) ^ 4 := by
      have h1 : (β₀ * fd) ^ 2 = |β₀ * fd| ^ 2 := (sq_abs _).symm
      rw [h1]
      have := pow_le_pow_left₀ (abs_nonneg _) hD 2
      calc |β₀ * fd| ^ 2 ≤ (80000 * (2 + Z₁) * P * (1 + x) ^ 2) ^ 2 := this
        _ = (80000 * (2 + Z₁) * P) ^ 2 * (1 + x) ^ 4 := by ring
    calc (β₀ * fd) ^ 2 * gw a x ≤ (80000 * (2 + Z₁) * P) ^ 2 * (1 + x) ^ 4 * gw 1 x :=
          mul_le_mul hsq (hgw x) (gw_pos a x).le (by positivity)
      _ = (80000 * (2 + Z₁) * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring
  -- measurability
  have hfmeas : AEStronglyMeasurable (fun x => asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) :=
    (((hcont β₀ le_rfl).pow 2).mul (continuous_gw a).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hDmeas : AEStronglyMeasurable
      (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀)
      (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) x => β₀ * ((1 / ((n : ℝ) + 1))⁻¹ *
        (asmF K K' (β₀ + 1 / ((n : ℝ) + 1)) ν (mZero K K' (β₀ + 1 / ((n : ℝ) + 1)) ν) x -
          asmF K K' β₀ ν (mZero K K' β₀ ν) x))) (fun n => ?_) ?_
    · have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h1 := hcont (β₀ + 1 / ((n : ℝ) + 1)) (by linarith)
      have h0 := hcont β₀ le_rfl
      exact (continuousOn_const.mul (continuousOn_const.mul (h1.sub h0))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨fd, hfd, -⟩ := hS β₀ hβS ν hν x (le_of_lt hx)
      rw [hfd.deriv]
      have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n => by
            simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
      have h := (hfd.tendsto_slope_zero.comp hseq).const_mul β₀
      refine h.congr fun n => ?_
      simp only [Function.comp, smul_eq_mul]
  -- integrability and the integrals
  have hI1 : IntegrableOn (fun x => asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' (hMi.const_mul ((4 * P) ^ 2)) hfmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hfb x hx
  have hDmeas2 : AEStronglyMeasurable
      (fun x => (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) :=
    (hDmeas.pow 2).mul ((continuous_gw a).aestronglyMeasurable)
  have hI2 : IntegrableOn
      (fun x => (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x)
      (Ioi 0) := by
    refine Integrable.mono' (hMi.const_mul ((80000 * (2 + Z₁) * P) ^ 2)) hDmeas2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hdb x hx
  refine ⟨hI1, hI2, ?_⟩
  have hJ1 : ∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x ≤ (4 * P) ^ 2 * M := by
    calc ∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x
        ≤ ∫ x in Ioi 0, (4 * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on hI1 (hMi.const_mul _) measurableSet_Ioi hfb
      _ = (4 * P) ^ 2 * M := integral_const_mul _ _
  have hJ2 : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
      gw a x ≤ (80000 * (2 + Z₁) * P) ^ 2 * M := by
    calc ∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw a x
        ≤ ∫ x in Ioi 0, (80000 * (2 + Z₁) * P) ^ 2 * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on hI2 (hMi.const_mul _) measurableSet_Ioi hdb
      _ = (80000 * (2 + Z₁) * P) ^ 2 * M := integral_const_mul _ _
  have hs1 : √(∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw a x) ≤ 4 * P * √M := by
    calc _ ≤ √((4 * P) ^ 2 * M) := Real.sqrt_le_sqrt hJ1
      _ = 4 * P * √M := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs2 : √(∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
      gw a x) ≤ 80000 * (2 + Z₁) * P * √M := by
    calc _ ≤ √((80000 * (2 + Z₁) * P) ^ 2 * M) := Real.sqrt_le_sqrt hJ2
      _ = 80000 * (2 + Z₁) * P * √M := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hfin : 4 * P * √M + 80000 * (2 + Z₁) * P * √M ≤ 500000 * √M * (1 + a) * P := by
    have h1 : 4 + 80000 * (2 + Z₁) ≤ 500000 * (1 + a) := by linarith
    have h2 : 0 ≤ P * √M := by positivity
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  linarith

end ThermoBlowup
