/-
# The Gaussian closeness of the rescaled fuel (Lemma `centralprojv4:profile`, `(centralprojv4:close)`)

For the constructed family, with `F = f/(βν)` (so `F(0) = 1`) and `X = L²((0, ∞), e^{-ax²/2}dx)`:
`‖F - 1‖_X + ‖F'‖_X ≤ C a⁸ P^{-1/2}`.

* On the cold interval `[0, x_c]`: `m_νf' = ∫_0^x m_ν(r - μf/ν)` with `|r - μf/ν| ≤ (E + μ)β`
  ((H1), (H4)), so `|F'|, |F - 1| ≤ 2xe^{ax²/(2ν)}(E + μ)`; after squaring and multiplying by
  `m = e^{-ax²/2}` the exponential is `e^{ax²(1/ν - 1/2)} ≤ e^{a/ν}e^{-a/2}`, and
  `(E + μ)e^{a/(2ν)} ≤ N(a)` (`μe^{a/(2ν)} ≤ 10⁵a⁶·14400`, `E ≤ CQ⁻⁸`), `e^{-a/2} ≤ 57600a³/P`.
* Beyond `x_c` (`x_c ≥ 1/2`, `m(x_c) ≤ 3e^{-a/2}`): `m(x) ≤ 3m(x_c)e^{1}e^{-x²/2}`,
  `|F - 1| ≤ 1 + x` by the envelope `0 < F ≤ (1 + x)^{1/4}`, and `|F'| ≤ 600a(1 + x)` from
  `|xf'| ≤ 30P(1 + x)` and `P ≤ (a + 4)β`.
-/
import ThermoBlowup.CoreFamily

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- Splitting `∫_0^∞ G` at `s ≤ 1`, with integrability from the two regional bounds. -/
lemma split_integrable {G : ℝ → ℝ} {s Bc T : ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi 0))) (hG0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ G x)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hBc : 0 ≤ Bc) (hT : 0 ≤ T)
    (hc : ∀ x ∈ Ioc 0 s, G x ≤ Bc) (ht : ∀ x ∈ Ioi s, G x ≤ T * ((1 + x) ^ 4 * gw 1 x)) :
    IntegrableOn G (Ioi 0) ∧
      ∫ x in Ioi 0, G x ≤ Bc + T * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
  have hMi := integrableOn_poly4_gw
  have hmaj : ∀ x ∈ Ioi (0 : ℝ), G x ≤ (2 * Bc + T) * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hw0 : 0 ≤ (1 + x) ^ 4 * gw 1 x := by have := gw_pos 1 x; positivity
    rcases le_or_gt x s with h | h
    · have h1 := hc x ⟨hx0, h⟩
      have hg : 1 / 2 ≤ gw 1 x := by
        unfold gw
        have hx1 : x ^ 2 ≤ 1 := by nlinarith
        have := Real.add_one_le_exp (-(1 * x ^ 2) / 2)
        linarith
      have h4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
      have h5 : 1 / 2 ≤ (1 + x) ^ 4 * gw 1 x := by nlinarith [gw_pos 1 x]
      have h6 : Bc ≤ 2 * Bc * ((1 + x) ^ 4 * gw 1 x) := by nlinarith
      nlinarith
    · have h1 := ht x h
      nlinarith
  have hI : IntegrableOn G (Ioi 0) := by
    refine Integrable.mono' (hMi.const_mul (2 * Bc + T)) hG ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hG0 x hx)]
    exact hmaj x hx
  exact ⟨hI, Ioi_split_bound hI hs0 hs1 hBc hT hc ht⟩

/-- The squared cold bound: `u²m ≤ 4B²·57600a³/P` from `|u| ≤ 2xe^{ax²/(2ν)}D`. -/
lemma cold_sq_bound {a ν x D u B P : ℝ} (ha : 1 ≤ a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD : 0 ≤ D)
    (hu : |u| ≤ 2 * x * exp (a / ν * x ^ 2 / 2) * D) (hDe : D * exp (a / (2 * ν)) ≤ B)
    (hea : exp (-(a / 2)) ≤ 57600 * a ^ 3 / P) (_hP : 0 < P) :
    u ^ 2 * gw a x ≤ 4 * B ^ 2 * (57600 * a ^ 3 / P) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have h1 : u ^ 2 ≤ (2 * x * exp (a / ν * x ^ 2 / 2) * D) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h2 : exp (a / ν * x ^ 2 / 2) ^ 2 * gw a x ≤ exp (a / (2 * ν)) ^ 2 * exp (-(a / 2)) := by
    unfold gw
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply exp_le_exp.mpr
    push_cast
    have hk : a / 2 ≤ a / ν := by
      rw [div_le_div_iff₀ (by norm_num) hν0]; nlinarith [hν.2]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have e : a / (2 * ν) = a / ν / 2 := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx2)]
  have hB0 : 0 ≤ B := le_trans (by positivity) hDe
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  calc u ^ 2 * gw a x ≤ (2 * x * exp (a / ν * x ^ 2 / 2) * D) ^ 2 * gw a x :=
        mul_le_mul_of_nonneg_right h1 (gw_pos a x).le
    _ = 4 * x ^ 2 * D ^ 2 * (exp (a / ν * x ^ 2 / 2) ^ 2 * gw a x) := by ring
    _ ≤ 4 * 1 * D ^ 2 * (exp (a / (2 * ν)) ^ 2 * exp (-(a / 2))) := by
        apply mul_le_mul _ h2 (by have := gw_pos a x; positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right hx2 (sq_nonneg D)
        nlinarith
    _ = 4 * (D * exp (a / (2 * ν))) ^ 2 * exp (-(a / 2)) := by ring
    _ ≤ 4 * B ^ 2 * (57600 * a ^ 3 / P) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDe 2)
          (by norm_num)) hea (exp_pos _).le (by positivity)

set_option maxHeartbeats 80000000 in
/-- **The Gaussian closeness `(centralprojv4:close)` for the constructed family**:
`‖F - 1‖_X + ‖F'‖_X ≤ C a⁸ P^{-1/2}` with `F = f/(βν)`, `F' = f'/(βν)`,
`‖g‖_X² = ∫_0^∞ g²e^{-ax²/2}` (with the integrability of both integrands). -/
theorem gauss_close_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ > 0, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun x => (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 *
        gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
      IntegrableOn (fun x => (asmF' K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
        gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (asmF K K' β ν (mZero K K' β ν) x / (β * ν) - 1) ^ 2 *
          gw (mZero K K' β ν).2.2.2.1 x) +
        √(∫ x in Ioi 0, (asmF' K K' β ν (mZero K K' β ν) x / (β * ν)) ^ 2 *
          gw (mZero K K' β ν).2.2.2.1 x) ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 8 / √(Pstar (mZero K K' β ν).2.2.2.1) := by
  have hMi := integrableOn_poly4_gw
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨C₁, -, βa, hFa⟩ := Fa_family hF
  obtain ⟨βe, hβe, henv⟩ := core_envelope_family hF
  set Kμ := 10 ^ 5 * 14400 + 14400 * C₂ with hKμ
  set Ktot := 4 * 57600 * Kμ ^ 2 + 360000 * 9 * 57600 * M4 with hKtot
  have hKtot0 : 0 ≤ Ktot := by positivity
  refine ⟨2 * √Ktot, by positivity, max (max (max β₂ βZ) (max βA βp)) (max βa βe),
    lt_of_lt_of_le hβe (le_trans (le_max_right _ _) (le_max_right _ _)), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max β₂ βZ) (max βA βp)) (max βa βe)
  have hm2 := le_max_right (max (max β₂ βZ) (max βA βp)) (max βa βe)
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hbZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hbA : βA ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hbp : βp ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hba : βa ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hbe : βe ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have F := hA β hbA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, -, -, hH4⟩ :=
    hH β hb2 ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrf⟩ := hP β hbp ν hν
  obtain ⟨hpt, -, -⟩ := hFa β hba ν hν
  obtain ⟨hfc, henvx⟩ := henv β hbe ν hν
  have hrf' : ∀ x, 0 ≤ x → gw ((mZero K K' β ν).2.2.2.1 / ν) x *
      asmF' K K' β ν (mZero K K' β ν) x =
      ∫ t in (0 : ℝ)..x, gw ((mZero K K' β ν).2.2.2.1 / ν) t *
        (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) t) * asmF K K' β ν (mZero K K' β ν) t -
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 *
            asmF K K' β ν (mZero K K' β ν) t / ν) := hrf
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
  -- the scales `e^{-a/2} ≤ 57600a³/P`, `P ≤ (a + 4)β`
  have hea : exp (a / 2) ≤ 120 * Q := by
    have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h1e (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hPQ : P ≤ 480 * a * Q := by
    calc P ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ 4 * a * (120 * Q) := by
          apply mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
      _ = 480 * a * Q := by ring
  have hean : exp (-(a / 2)) ≤ 57600 * a ^ 3 / P := by
    have h1 : exp (-(a / 2)) ≤ 120 * a ^ 2 / Q := by
      rw [le_div_iff₀ hQ0]; linarith
    have h2 : 120 * a ^ 2 / Q ≤ 57600 * a ^ 3 / P := by
      rw [div_le_div_iff₀ hQ0 hP0]
      have := mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ 120 * a ^ 2)
      nlinarith
    linarith
  have hPβ : P ≤ (a + 4) * β := by
    have := F.hPβ
    have h := (abs_le.mp this).2
    linarith
  -- the cold source
  set E₀ := C₂ * Q ^ 2 * exp (-(10 * log Q)) with hE₀
  have hE00 : 0 ≤ E₀ := by positivity
  have hμ0 : 0 ≤ μ := le_trans (div_nonneg (Real.rpow_pos_of_pos hQ0 _).le (by norm_num)) h1c
  have hμe := mu_exp_le hQ0 hν h1e h1d
  have hE0e : E₀ * exp (a / (2 * ν)) ≤ 14400 * C₂ := by
    have h1 : exp (a / (2 * ν)) ≤ exp a := by
      apply exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]; nlinarith [hν.1]
    have h2 : exp a ≤ 14400 * Q ^ 2 := by
      have e : exp a = exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [e]
      have := pow_le_pow_left₀ (exp_pos _).le hea 2
      nlinarith
    have h3 : Q ^ 4 * exp (-(10 * log Q)) ≤ 1 := by
      have e4 : Q ^ 4 = exp (4 * log Q) := by
        rw [show (4 : ℝ) * log Q = log (Q ^ 4) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [e4, ← Real.exp_add, Real.exp_le_one_iff]
      have : 0 ≤ log Q := by linarith
      linarith
    calc E₀ * exp (a / (2 * ν)) ≤ E₀ * (14400 * Q ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hE00
      _ = 14400 * C₂ * (Q ^ 4 * exp (-(10 * log Q))) := by rw [hE₀]; ring
      _ ≤ 14400 * C₂ * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 14400 * C₂ := mul_one _
  have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
  have hDB : (E₀ + μ) * exp (a / (2 * ν)) ≤ Kμ * a ^ 6 := by
    have h1 : (E₀ + μ) * exp (a / (2 * ν)) = E₀ * exp (a / (2 * ν)) + μ * exp (a / (2 * ν)) := by
      ring
    have h2 : 14400 * C₂ ≤ 14400 * C₂ * a ^ 6 := le_mul_of_one_le_right (by positivity) ha6
    rw [h1, hKμ]; nlinarith
  have hsrc : ∀ t ∈ Icc 0 xc, |1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t -
      μ * asmF K K' β ν y t / ν| ≤ (E₀ + μ) * β := by
    intro t ht
    obtain ⟨hft0, hft⟩ := h1i t ht
    rw [h1g] at hft
    have hE := hH4 t ht
    have hEp := exp_pos (asmW K K' β ν y t)
    have hfν : asmF K K' β ν y t / ν ≤ β := by rw [div_le_iff₀ hν0]; linarith
    have hfν0 : 0 ≤ asmF K K' β ν y t / ν := by positivity
    have e : 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t - μ * asmF K K' β ν y t / ν =
        (exp (asmW K K' β ν y t) - μ) * (asmF K K' β ν y t / ν) := by ring
    rw [e, abs_mul, abs_of_nonneg hfν0]
    have h1 : |exp (asmW K K' β ν y t) - μ| ≤ E₀ + μ := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul h1 hfν (by positivity) (by positivity)
  have hb : 0 < a / ν := by positivity
  -- `|f'(t)| ≤ e^{at²/(2ν)}(E₀ + μ)βt` on the cold interval
  have hf'b : ∀ t ∈ Icc 0 xc, |asmF' K K' β ν y t| ≤
      exp (a / ν * t ^ 2 / 2) * ((E₀ + μ) * β * t) := by
    intro t ht
    have hrep := hrf' t ht.1
    have hf' : asmF' K K' β ν y t = exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s -
          μ * asmF K K' β ν y s / ν) := by
      rw [← hrep, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
    have hI : |∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
        asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)| ≤ (E₀ + μ) * β * t := by
      have h1 : ∀ s ∈ uIoc 0 t, ‖gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
          asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)‖ ≤ (E₀ + μ) * β := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 xc := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hg0 := gw_pos (a / ν) s
        have hg1 : gw (a / ν) s ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]
          have : 0 ≤ a / ν * s ^ 2 := by positivity
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        calc _ ≤ 1 * ((E₀ + μ) * β) := mul_le_mul hg1 (hsrc s hsI) (abs_nonneg _) zero_le_one
          _ = (E₀ + μ) * β := one_mul _
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h2
      exact h2
    rw [hf', abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left hI (exp_pos _).le
  -- `|f(x) - βν| ≤ e^{ax²/(2ν)}(E₀ + μ)βx²` on the cold interval
  have hfb : ∀ x ∈ Icc 0 xc, |asmF K K' β ν y x - β * ν| ≤
      exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) * x := by
    intro x hx
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (asmF K K' β ν y) (asmF' K K' β ν y t) t := by
      intro t ht; rw [uIcc_of_le hx.1] at ht; exact (F.ode t ht.1).1
    have hc : ContinuousOn (asmF' K K' β ν y) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact fun t ht => (F.ode t ht.1).2.1.continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hbound : ∀ t ∈ uIoc 0 x, ‖asmF' K K' β ν y t‖ ≤
        exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) := by
      intro t ht; rw [uIoc_of_le hx.1] at ht
      rw [Real.norm_eq_abs]
      refine (hf'b t ⟨ht.1.le, ht.2.trans hx.2⟩).trans ?_
      have h1 : exp (a / ν * t ^ 2 / 2) ≤ exp (a / ν * x ^ 2 / 2) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) hb.le
        linarith
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        (by have := ht.1.le; positivity) (exp_pos _).le
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hFTC, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, h1g] at h2
    exact h2
  have hβν : 0 < β * ν := by positivity
  -- the regional bounds of the two integrands
  have hP1' : 0 < P := hP0
  set Bc := 4 * (Kμ * a ^ 6) ^ 2 * (57600 * a ^ 3 / P) with hBc
  set T := 360000 * 9 * 57600 * a ^ 5 / P with hT
  have hBc0 : 0 ≤ Bc := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hxc1' : xc ≤ 1 := hxc1
  have hgt : ∀ x ∈ Ioi xc, gw a x ≤ 9 * (57600 * a ^ 3 / P) * gw 1 x := by
    intro x hx
    have h1 := gw_edge_tail_le ha1 (by linarith) hxc1 (le_of_lt hx)
    have h2 : gw a xc ≤ 3 * (57600 * a ^ 3 / P) := hmxc.trans (by linarith)
    have := gw_pos 1 x
    nlinarith [mul_le_mul_of_nonneg_right h2 (gw_pos 1 x).le]
  have hcold1 : ∀ x ∈ Ioc 0 xc, (asmF K K' β ν y x / (β * ν) - 1) ^ 2 * gw a x ≤ Bc := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := ⟨hx.1.le, hx.2⟩
    have hu : |asmF K K' β ν y x / (β * ν) - 1| ≤ 2 * x * exp (a / ν * x ^ 2 / 2) * (E₀ + μ) := by
      have e : asmF K K' β ν y x / (β * ν) - 1 = (asmF K K' β ν y x - β * ν) / (β * ν) := by
        field_simp
      rw [e, abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
      have h1 := hfb x hxI
      have hx1 : x ≤ 1 := hx.2.trans hxc1
      have h2 : exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) * x ≤
          exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) * 1 :=
        mul_le_mul_of_nonneg_left hx1 (by have := hx.1.le; positivity)
      have h3 : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
      have h4 : 0 ≤ exp (a / ν * x ^ 2 / 2) * (E₀ + μ) * x := by have := hx.1.le; positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      nlinarith
    exact cold_sq_bound ha1 hν hx.1.le (hx.2.trans hxc1) (by positivity) hu hDB hean hP0
  have hcold2 : ∀ x ∈ Ioc 0 xc, (asmF' K K' β ν y x / (β * ν)) ^ 2 * gw a x ≤ Bc := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := ⟨hx.1.le, hx.2⟩
    have hu : |asmF' K K' β ν y x / (β * ν)| ≤ 2 * x * exp (a / ν * x ^ 2 / 2) * (E₀ + μ) := by
      rw [abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
      have h1 := hf'b x hxI
      have h3 : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
      have h4 : 0 ≤ exp (a / ν * x ^ 2 / 2) * (E₀ + μ) * x := by have := hx.1.le; positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      nlinarith
    exact cold_sq_bound ha1 hν hx.1.le (hx.2.trans hxc1) (by positivity) hu hDB hean hP0
  have hhot1 : ∀ x ∈ Ioi xc, (asmF K K' β ν y x / (β * ν) - 1) ^ 2 * gw a x ≤
      T * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
    obtain ⟨hF0, hF1⟩ := henvx x hx0
    have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hu : |asmF K K' β ν y x / (β * ν) - 1| ≤ 1 + x := by
      rw [abs_le]; constructor <;> linarith
    have hu2 : (asmF K K' β ν y x / (β * ν) - 1) ^ 2 ≤ (1 + x) ^ 4 := by
      have h1 : (asmF K K' β ν y x / (β * ν) - 1) ^ 2 ≤ (1 + x) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hg := hgt x hx
    have hT' : 9 * (57600 * a ^ 3 / P) ≤ T := by
      rw [hT, mul_div_assoc', div_le_div_iff_of_pos_right hP0]
      have h5 : a ^ 3 ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
      nlinarith
    calc (asmF K K' β ν y x / (β * ν) - 1) ^ 2 * gw a x
        ≤ (1 + x) ^ 4 * (9 * (57600 * a ^ 3 / P) * gw 1 x) :=
          mul_le_mul hu2 hg (gw_pos a x).le (by positivity)
      _ ≤ (1 + x) ^ 4 * (T * gw 1 x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT' (gw_pos 1 x).le)
            (by positivity)
      _ = T * ((1 + x) ^ 4 * gw 1 x) := by ring
  have hhot2 : ∀ x ∈ Ioi xc, (asmF' K K' β ν y x / (β * ν)) ^ 2 * gw a x ≤
      T * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hx12 : 1 / 2 ≤ x := le_trans hxc0 (le_of_lt hx)
    have hx0 : 0 < x := by linarith
    have hxf := (hpt x hx0.le).1
    have hf' : |asmF' K K' β ν y x| ≤ 60 * P * (1 + x) := by
      rw [abs_mul, abs_of_pos hx0] at hxf
      have h1 : (1 / 2) * |asmF' K K' β ν y x| ≤ x * |asmF' K K' β ν y x| :=
        mul_le_mul_of_nonneg_right hx12 (abs_nonneg _)
      linarith
    have hu : |asmF' K K' β ν y x / (β * ν)| ≤ 600 * a * (1 + x) := by
      rw [abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
      have h3 : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
      have h4 : 60 * P * (1 + x) ≤ 60 * ((a + 4) * β) * (1 + x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPβ (by norm_num)) (by linarith)
      have h5 : 60 * ((a + 4) * β) * (1 + x) ≤ 600 * a * (1 + x) * (β * (1 / 2)) := by
        have : 0 ≤ β * (1 + x) := by positivity
        nlinarith
      have h6 : 600 * a * (1 + x) * (β * (1 / 2)) ≤ 600 * a * (1 + x) * (β * ν) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hu2 : (asmF' K K' β ν y x / (β * ν)) ^ 2 ≤ 360000 * a ^ 2 * (1 + x) ^ 4 := by
      have h1 : (asmF' K K' β ν y x / (β * ν)) ^ 2 ≤ (600 * a * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : (600 * a * (1 + x)) ^ 2 = 360000 * a ^ 2 * (1 + x) ^ 2 := by ring
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 360000 * a ^ 2)
      linarith
    have hg := hgt x hx
    have hT' : 360000 * a ^ 2 * (9 * (57600 * a ^ 3 / P)) = T := by
      rw [hT]; field_simp
    calc (asmF' K K' β ν y x / (β * ν)) ^ 2 * gw a x
        ≤ 360000 * a ^ 2 * (1 + x) ^ 4 * (9 * (57600 * a ^ 3 / P) * gw 1 x) :=
          mul_le_mul hu2 hg (gw_pos a x).le (by positivity)
      _ = (360000 * a ^ 2 * (9 * (57600 * a ^ 3 / P))) * ((1 + x) ^ 4 * gw 1 x) := by ring
      _ = T * ((1 + x) ^ 4 * gw 1 x) := by rw [hT']
  -- measurability
  have hcf : ContinuousOn (asmF K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
  have hcf' : ContinuousOn (asmF' K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.1.continuousAt.continuousWithinAt
  have hcg : Continuous (gw a) := continuous_gw a
  have hm1 : AEStronglyMeasurable (fun x => (asmF K K' β ν y x / (β * ν) - 1) ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi
  have hm2 : AEStronglyMeasurable (fun x => (asmF' K K' β ν y x / (β * ν)) ^ 2 * gw a x)
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi
  obtain ⟨hI1, hJ1⟩ := split_integrable hm1 (fun x _ => by have := gw_pos a x; positivity)
    (by linarith) hxc1 hBc0 hT0 hcold1 hhot1
  obtain ⟨hI2, hJ2⟩ := split_integrable hm2 (fun x _ => by have := gw_pos a x; positivity)
    (by linarith) hxc1 hBc0 hT0 hcold2 hhot2
  refine ⟨hI1, hI2, ?_⟩
  -- the final arithmetic
  have hPne : P ≠ 0 := hP0.ne'
  have hfin : Bc + T * M4 ≤ Ktot * a ^ 16 / P := by
    have h15 : a ^ 15 ≤ a ^ 16 := pow_le_pow_right₀ ha1 (by norm_num)
    have h5 : a ^ 5 ≤ a ^ 16 := pow_le_pow_right₀ ha1 (by norm_num)
    have e1 : Bc + T * M4 =
        (4 * 57600 * Kμ ^ 2 * a ^ 15 + 360000 * 9 * 57600 * M4 * a ^ 5) / P := by
      rw [hBc, hT]; field_simp
    have e2 : Ktot * a ^ 16 / P =
        (4 * 57600 * Kμ ^ 2 * a ^ 16 + 360000 * 9 * 57600 * M4 * a ^ 16) / P := by
      rw [hKtot]; ring
    rw [e1, e2]
    apply (div_le_div_iff_of_pos_right hP0).mpr
    have h1 := mul_le_mul_of_nonneg_left h15 (by positivity : (0 : ℝ) ≤ 4 * 57600 * Kμ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 360000 * 9 * 57600 * M4)
    linarith
  have hs : √(Ktot * a ^ 16 / P) = √Ktot * a ^ 8 / √P := by
    rw [Real.sqrt_div (by positivity) P, Real.sqrt_mul hKtot0,
      show a ^ 16 = (a ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc √(∫ x in Ioi 0, (asmF K K' β ν y x / (β * ν) - 1) ^ 2 * gw a x) +
        √(∫ x in Ioi 0, (asmF' K K' β ν y x / (β * ν)) ^ 2 * gw a x)
      ≤ √(Ktot * a ^ 16 / P) + √(Ktot * a ^ 16 / P) :=
        add_le_add (Real.sqrt_le_sqrt (hJ1.trans hfin)) (Real.sqrt_le_sqrt (hJ2.trans hfin))
    _ = 2 * √Ktot * a ^ 8 / √P := by rw [hs]; ring

/-- **The exact reaction mass `(centralprojv4:mass)` for the constructed family**: from the vanishing
total thermal flux `∫_0^∞ m(2a - r) = 0` (`total_flux_zero`), `∫_0^∞ rm = 2aM_a` and
`‖√r h₀‖_X = √(2a)` with `h₀ = M_a^{-1/2}`, `r = e^wf/ν`. -/
theorem reaction_mass_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun x => profR K K' ν β x * gw (famA K K' ν β) x) (Ioi 0) ∧
      ∫ x in Ioi 0, profR K K' ν β x * gw (famA K K' ν β) x =
        2 * famA K K' ν β * ∫ x in Ioi 0, gw (famA K K' ν β) x ∧
      √(∫ x in Ioi 0, (√(profR K K' ν β x) *
          (∫ y in Ioi 0, gw (famA K K' ν β) y) ^ (-(1 / 2 : ℝ))) ^ 2 * gw (famA K K' ν β) x) =
        √(2 * famA K K' ν β) := by
  obtain ⟨βz, hZ⟩ := total_flux_zero hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  refine ⟨max βz βp, fun β hβ ν hν => ?_⟩
  obtain ⟨hI, hz, -, -⟩ := hZ β (le_trans (le_max_left _ _) hβ) ν hν
  obtain ⟨ha5, -, -, -, -, -, -, -, -, -, -, -, hRb, -, -, -, -, -, -⟩ :=
    hP β (le_trans (le_max_right _ _) hβ) ν hν
  set A := famA K K' ν β with hAdef
  set R := profR K K' ν β with hRdef
  have hA0 : 0 < A := by linarith
  have hg := integrableOn_gw hA0
  have e1 : (fun x => R x * gw A x) = fun x => 2 * A * gw A x - gw A x * (2 * A - R x) := by
    funext x; ring
  have hRI : IntegrableOn (fun x => R x * gw A x) (Ioi 0) := by
    rw [e1]; exact (hg.const_mul (2 * A)).sub hI
  have hmass : ∫ x in Ioi 0, R x * gw A x = 2 * A * ∫ x in Ioi 0, gw A x := by
    rw [e1, integral_sub (hg.const_mul (2 * A)) hI, hz, integral_const_mul, sub_zero]
  refine ⟨hRI, hmass, ?_⟩
  set M := ∫ y in Ioi 0, gw A y with hM
  have hM0 : 0 < M := integral_gw_pos hA0
  have hpow : (M ^ (-(1 / 2 : ℝ))) ^ 2 = M⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hM0.le]; norm_num; exact rpow_neg_one M
  have e : ∫ x in Ioi 0, (√(R x) * M ^ (-(1 / 2 : ℝ))) ^ 2 * gw A x =
      ∫ x in Ioi 0, M⁻¹ * (R x * gw A x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mul_pow, sq_sqrt (hRb x (le_of_lt hx)).1, hpow]; ring
  rw [e, integral_const_mul, hmass]
  congr 1
  field_simp

end ThermoBlowup
