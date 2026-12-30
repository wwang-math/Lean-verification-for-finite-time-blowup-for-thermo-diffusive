/-
# Lemma `extcutv4:relative`, IV: the extended hot interval

On `R ≤ x ≤ 2`, `Z ≤ ζ`, with `d = P_b(x - R) ≤ L` (`L ≥ 1`) and
`Ω = e₁ + 3/P_b + ϑ(Z) + a/P_b` (`e₁ = 10²⁹εZ`), the hot facts `|w'| ≤ 3/x` and
`|-f'/f - ρ_r| ≤ 6/x` give (`hot_rel`), all bounds being at most `1000L²Ω`:

* `|w'/P_b - |ϑ'(ζ)|| ≤ 3/P_b + ϑ(Z)` (both are small), hence by integration from `R`
  `|w - w_* + ϑ(ζ)| ≤ e₁ + (3/P_b + ϑ(Z))L`;
* `q̄ = e^w/(νP_b²) = e^{w - w_*}/2` with `|w - w_*| ≤ Y = e₁ + (3/P_b + ϑ(Z))L + ϑ(Z)`, so the
  large Riccati root satisfies `|ρ_r - P_b/√2| ≤ 2a + 3P_bY + a/P_b` and
  `|-f'/f - P_b/√2| ≤ 3a + 3P_bY + 6`;
* the ideal logarithmic slope satisfies `|thw/ϑ - 1/√2| ≤ ϑ ≤ ϑ(Z)`, so the logarithmic slope of
  `f/ϑ(ζ)` is at most `3a + 3P_bY + 6 + P_bϑ(Z)`; integrating from `R`, where `f/ϑ = 1 + O(e₁)`,
  gives `|f/ϑ(ζ) - 1| ≤ 63L²Ω`;
* the slope ratio `f'/(P_bϑ') = (−f'/(P_bf))·(f/ϑ)/(thw/ϑ)` is `1 + O(L²Ω)`.
-/
import ThermoBlowup.RelCold

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

set_option maxHeartbeats 16000000 in
/-- **`extcutv4:relative` on the extended hot interval** `R ≤ x ≤ 2`. -/
theorem hot_rel (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ L : ℝ}
    (hR : aR β y ≤ ξ) (hξ2 : ξ ≤ 2) (hL : 1 ≤ L) (hd : Pstar y.2.2.2.1 * (ξ - aR β y) ≤ L)
    (hsm : 1000 * L ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
      innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) ≤ 1) :
    |asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      1000 * L ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
        innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) ∧
    |asmF K K' β ν y ξ / innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1| ≤
      1000 * L ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
        innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) ∧
    |asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1| ≤
      1000 * L ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
        innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      1000 * L ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
        innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) := by
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 := F.hν
  have ha := F.ha
  have hZ := F.Z_ge
  have hR1 := F.hR1
  have hPZ := F.hPZ
  have haZ := F.a_le_half_Z
  have hε0 := F.hε0
  obtain ⟨hμ0, hμa⟩ := F.hμ
  obtain ⟨M1, M2, M3, M4⟩ := F.mid_rel_closed G (by linarith [F.hℓ1]) le_rfl
  rw [F.hηR] at M1 M2 M3 M4
  set a := y.2.2.2.1 with hadef
  set Pb := Pstar a with hPbdef
  set R := aR β y with hRdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set Z := cutZ β with hZdef
  set e₁ := 10 ^ 29 * asmEps K K' β ν * Z with he₁
  set θZ := innerTheta Z with hθZdef
  set Ω := e₁ + 3 / Pb + θZ + a / Pb with hΩ
  have hηR' : innerC0 + Pb * (R - 1) = Z := F.hηR
  have hθZ0 : 0 < θZ := innerTheta_pos Z
  have hθZ1 : θZ ≤ 1 := innerTheta_le_one (by linarith)
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; positivity
  have ha0 : 0 < a := by linarith
  have hP3 : 0 ≤ 3 / Pb := by positivity
  have haP : 0 ≤ a / Pb := by positivity
  have hΩ0 : 0 ≤ Ω := by rw [hΩ]; positivity
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hΩL : Ω ≤ L * Ω := le_mul_of_one_le_left hΩ0 hL
  have hLΩL2 : L * Ω ≤ L ^ 2 * Ω := mul_le_mul_of_nonneg_right hL2 hΩ0
  have hsm' : L ^ 2 * Ω ≤ 1 / 1000 := by linarith
  have haPb : a ≤ Pb := by linarith
  have hPb1 : 1 ≤ Pb := by linarith
  -- the geometry
  have hζ : ∀ τ, innerC0 + Pb * (τ - 1) = Z + Pb * (τ - R) := by
    intro τ
    have e : innerC0 + Pb * (τ - 1) = (innerC0 + Pb * (R - 1)) + Pb * (τ - R) := by ring
    rw [e, hηR']
  have hθle : ∀ τ, R ≤ τ → innerTheta (innerC0 + Pb * (τ - 1)) ≤ θZ := by
    intro τ hτ
    apply innerTheta_strictAnti.antitone
    rw [hζ]; have := mul_nonneg hPb.le (by linarith : (0 : ℝ) ≤ τ - R); linarith
  have hthwle : ∀ τ, R ≤ τ → thw (innerC0 + Pb * (τ - 1)) ≤ θZ :=
    fun τ hτ => (thw_le_theta _).trans (hθle τ hτ)
  -- (H4) for `τ > R`
  have hH4 : ∀ τ, R < τ → |asmW' K K' β ν y τ / Pb - thw (innerC0 + Pb * (τ - 1))| ≤
      3 / Pb + θZ := by
    intro τ hτ
    have h1 := G.hotW' τ hτ
    have hτ1 : 1 ≤ τ := by linarith
    have h2 : |asmW' K K' β ν y τ| ≤ 3 := h1.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
    have h3 : |asmW' K K' β ν y τ / Pb| ≤ 3 / Pb := by
      rw [abs_div, abs_of_pos hPb]; exact div_le_div_of_nonneg_right h2 hPb.le
    have h4 := hthwle τ hτ.le
    have h5 := thw_pos (innerC0 + Pb * (τ - 1))
    rw [abs_le] at h3 ⊢; constructor <;> linarith [h3.1, h3.2]
  -- (H1) the temperature value
  have hψ : ∀ s ∈ Icc R ξ, HasDerivAt (fun s => asmW K K' β ν y s - log (ν * Pb ^ 2 / 2) +
      innerTheta (innerC0 + Pb * (s - 1)))
      (asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1))) s := by
    intro s hs
    have hode := (F.ode s (by linarith [hs.1])).2.2.1
    have haff : HasDerivAt (fun s => innerC0 + Pb * (s - 1)) Pb s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul Pb |>.const_add innerC0
    have hθ := (hasDerivAt_innerTheta' (innerC0 + Pb * (s - 1))).comp s haff
    refine ((hode.sub_const _).add hθ).congr_deriv ?_
    ring
  have hH1 : ∀ τ ∈ Icc R ξ, |asmW K K' β ν y τ - log (ν * Pb ^ 2 / 2) +
      innerTheta (innerC0 + Pb * (τ - 1))| ≤ e₁ + (3 / Pb + θZ) * L := by
    intro τ hτ
    have hb : ∀ s ∈ Ioo R τ, |asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1))| ≤
        Pb * (3 / Pb + θZ) := by
      intro s hs
      have := hH4 s hs.1
      have e : asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1)) =
          Pb * (asmW' K K' β ν y s / Pb - thw (innerC0 + Pb * (s - 1))) := by field_simp
      rw [e, abs_mul, abs_of_pos hPb]; exact mul_le_mul_of_nonneg_left this hPb.le
    have h := abs_sub_le_of_hasDerivAt_Ioo hτ.1 (fun s hs => hψ s ⟨hs.1, hs.2.trans hτ.2⟩) hb
    simp only [hηR'] at h
    have hdτ : Pb * (τ - R) ≤ L :=
      (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hPb.le).trans hd
    have h2 : Pb * (3 / Pb + θZ) * (τ - R) ≤ (3 / Pb + θZ) * L := by
      have e : Pb * (3 / Pb + θZ) * (τ - R) = (3 / Pb + θZ) * (Pb * (τ - R)) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hdτ (by positivity)
    have := abs_sub_abs_le_abs_sub
      (asmW K K' β ν y τ - log (ν * Pb ^ 2 / 2) + innerTheta (innerC0 + Pb * (τ - 1)))
      (asmW K K' β ν y R - log (ν * Pb ^ 2 / 2) + innerTheta Z)
    linarith
  -- the Riccati comparison
  set Y := e₁ + (3 / Pb + θZ) * L + θZ with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hY1 : Y ≤ 3 * (L * Ω) := by
    have h1 : (3 / Pb + θZ) * L ≤ Ω * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hYs : Y ≤ 1 / 100 := by nlinarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsq2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hi2a : 7 / 10 ≤ 1 / √2 := by
    rw [le_div_iff₀ hs2]; have := sqrt_two_le; linarith
  have hi2b : 1 / √2 ≤ 1 := by
    rw [div_le_one hs2]
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have hRic : ∀ τ, R < τ → τ ≤ ξ →
      |-asmF' K K' β ν y τ / asmF K K' β ν y τ - Pb * (1 / √2)| ≤ 3 * a + 3 * Pb * Y + 6 := by
    intro τ hτ hτξ
    have hric := G.hotRic τ hτ
    have hτ1 : 1 ≤ τ := by linarith
    have h6 : 6 / τ ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hψτ := hH1 τ ⟨hτ.le, hτξ⟩
    have hθτ := hθle τ hτ.le
    have hθτ0 := innerTheta_pos (innerC0 + Pb * (τ - 1))
    set m := asmW K K' β ν y τ - log (ν * Pb ^ 2 / 2) with hm
    have hm1 : |m| ≤ Y := by
      have e : m = (asmW K K' β ν y τ - log (ν * Pb ^ 2 / 2) +
          innerTheta (innerC0 + Pb * (τ - 1))) - innerTheta (innerC0 + Pb * (τ - 1)) := by
        rw [hm]; ring
      rw [e]
      have := abs_sub (asmW K K' β ν y τ - log (ν * Pb ^ 2 / 2) +
          innerTheta (innerC0 + Pb * (τ - 1))) (innerTheta (innerC0 + Pb * (τ - 1)))
      rw [abs_of_pos hθτ0] at this
      rw [hY]; linarith
    have hexpm : |exp m - 1| ≤ 3 * Y :=
      (abs_exp_sub_one_le_three (by linarith)).trans (by linarith)
    have hEw : exp (asmW K K' β ν y τ) = ν * Pb ^ 2 / 2 * exp m := by
      rw [hm, exp_sub, exp_log (by positivity)]; field_simp
    set X := (exp (asmW K K' β ν y τ) - μ) / ν with hX
    have hXd : |X - Pb ^ 2 / 2| ≤ 3 / 2 * Pb ^ 2 * Y + a / 2 := by
      have e : X - Pb ^ 2 / 2 = Pb ^ 2 / 2 * (exp m - 1) - μ / ν := by
        rw [hX, hEw]; field_simp; try ring
      rw [e]
      have h1 : |Pb ^ 2 / 2 * (exp m - 1)| ≤ 3 / 2 * Pb ^ 2 * Y := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left hexpm (by positivity : (0 : ℝ) ≤ Pb ^ 2 / 2)
        linarith
      have h2 : |μ / ν| ≤ a / 2 := by
        rw [abs_div, abs_of_pos hμ0, abs_of_pos hν0, div_le_iff₀ hν0]; nlinarith [hν1.1]
      have := abs_sub (Pb ^ 2 / 2 * (exp m - 1)) (μ / ν)
      linarith
    have hX0 : 0 ≤ X := by
      have h1 := (abs_le.mp hXd).1
      have h2 : a / 2 ≤ Pb ^ 2 / 4 := by nlinarith
      have h3 : 3 / 2 * Pb ^ 2 * Y ≤ Pb ^ 2 / 4 := by nlinarith [sq_nonneg Pb]
      linarith
    set c := a * τ / (2 * ν) with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hc2 : c ≤ 2 * a := by
      rw [hc, div_le_iff₀ (by positivity)]; nlinarith [hν1.1]
    have hrho : rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ = -c + √(c ^ 2 + X) := by
      simp only [rhoR, Qf]
      rw [hc, hX]
      congr 1
      · ring
      · congr 1; ring
    have hsq1 : √X ≤ √(c ^ 2 + X) := Real.sqrt_le_sqrt (by nlinarith)
    have hsq2' : √(c ^ 2 + X) ≤ c + √X := by
      rw [show c + √X = √((c + √X) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have := Real.sq_sqrt hX0
      nlinarith [Real.sqrt_nonneg X]
    have hρX : |rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ - √X| ≤ c := by
      rw [hrho, abs_le]; constructor <;> linarith
    set s2 := Pb * (1 / √2) with hs2def
    have hs2pos : 0 < s2 := by positivity
    have hs2sq : s2 ^ 2 = Pb ^ 2 / 2 := by rw [hs2def, mul_pow, hsq2]; ring
    have hXs2 : |√X - s2| ≤ |X - Pb ^ 2 / 2| / s2 := by
      have e : (√X - s2) * (√X + s2) = X - Pb ^ 2 / 2 := by
        have := Real.sq_sqrt hX0
        linear_combination this - hs2sq
      have hpos : s2 ≤ √X + s2 := by linarith [Real.sqrt_nonneg X]
      rw [le_div_iff₀ hs2pos]
      calc |√X - s2| * s2 ≤ |√X - s2| * (√X + s2) :=
            mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
        _ = |X - Pb ^ 2 / 2| := by
            rw [← e, abs_mul, abs_of_nonneg (by linarith [Real.sqrt_nonneg X] : 0 ≤ √X + s2)]
    have hinv : |X - Pb ^ 2 / 2| / s2 ≤ 3 * Pb * Y + a := by
      rw [div_le_iff₀ hs2pos]
      have h1 : 7 / 10 * Pb ≤ s2 := by rw [hs2def]; nlinarith
      have h2 : 3 / 2 * Pb ^ 2 * Y + a / 2 ≤ (3 * Pb * Y + a) * (7 / 10 * Pb) := by
        nlinarith
      have h3 : (3 * Pb * Y + a) * (7 / 10 * Pb) ≤ (3 * Pb * Y + a) * s2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have e : -asmF' K K' β ν y τ / asmF K K' β ν y τ - Pb * (1 / √2) =
        (-asmF' K K' β ν y τ / asmF K K' β ν y τ -
          rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ) +
        (rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ - √X) + (√X - s2) := by
      rw [hs2def]; ring
    rw [e]
    have := abs_add_le ((-asmF' K K' β ν y τ / asmF K K' β ν y τ -
          rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ) +
        (rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ - √X)) (√X - s2)
    have := abs_add_le (-asmF' K K' β ν y τ / asmF K K' β ν y τ -
          rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ)
        (rhoR ν a μ (fun t => exp (asmW K K' β ν y t)) τ - √X)
    linarith
  -- (H2) the fuel value
  have hg : ∀ s ∈ Icc R ξ, HasDerivAt (fun s => log (asmF K K' β ν y s) -
      log (innerTheta (innerC0 + Pb * (s - 1))))
      (asmF' K K' β ν y s / asmF K K' β ν y s +
        Pb * thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1))) s := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h1 := ((F.ode s hs0).1).log (F.fpos s hs0).ne'
    have haff : HasDerivAt (fun s => innerC0 + Pb * (s - 1)) Pb s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul Pb |>.const_add innerC0
    have h2 := ((hasDerivAt_innerTheta' (innerC0 + Pb * (s - 1))).comp s haff).log
      (show (innerTheta ∘ fun s => innerC0 + Pb * (s - 1)) s ≠ 0 from (innerTheta_pos _).ne')
    refine (h1.sub h2).congr_deriv ?_
    simp only [Function.comp]
    ring
  set Gg := 2 * e₁ + ((3 * a + 6) / Pb + 3 * Y + θZ) * L with hGg
  have hGg1 : Gg ≤ 21 * (L ^ 2 * Ω) := by
    have h1 : (3 * a + 6) / Pb ≤ 9 * (a / Pb) := by
      rw [div_le_iff₀ hPb]
      have : a / Pb * Pb = a := by field_simp
      nlinarith
    have h2 : ((3 * a + 6) / Pb + 3 * Y + θZ) * L ≤ (10 * Ω + 9 * (L * Ω)) * L :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (10 * Ω + 9 * (L * Ω)) * L = 10 * (L * Ω) + 9 * (L ^ 2 * Ω) := by ring
    nlinarith
  have hH2g : |log (asmF K K' β ν y ξ) - log (innerTheta (innerC0 + Pb * (ξ - 1)))| ≤ Gg := by
    have hb : ∀ s ∈ Ioo R ξ, |asmF' K K' β ν y s / asmF K K' β ν y s +
        Pb * thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1))| ≤
        3 * a + 3 * Pb * Y + 6 + Pb * θZ := by
      intro s hs
      have h1 := hRic s hs.1 hs.2.le
      have h2 := hot_thw_ratio (hθle s hs.1.le |>.trans hθZ1)
      have h3 := hθle s hs.1.le
      have e : asmF' K K' β ν y s / asmF K K' β ν y s +
          Pb * thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1)) =
          -(-asmF' K K' β ν y s / asmF K K' β ν y s - Pb * (1 / √2)) +
            Pb * (thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1)) -
              1 / √2) := by ring
      rw [e]
      have h4 : |Pb * (thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1)) -
          1 / √2)| ≤ Pb * θZ := by
        rw [abs_mul, abs_of_pos hPb]; exact mul_le_mul_of_nonneg_left (h2.trans h3) hPb.le
      have := abs_add_le (-(-asmF' K K' β ν y s / asmF K K' β ν y s - Pb * (1 / √2)))
        (Pb * (thw (innerC0 + Pb * (s - 1)) / innerTheta (innerC0 + Pb * (s - 1)) - 1 / √2))
      rw [abs_neg] at this
      linarith
    have h := abs_sub_le_of_hasDerivAt_Ioo hR hg hb
    simp only [hηR'] at h
    have hgR : |log (asmF K K' β ν y R) - log θZ| ≤ 2 * e₁ := by
      have hfR := F.fpos R (by linarith)
      rw [← Real.log_div hfR.ne' hθZ0.ne']
      exact (abs_log_le_two_mul (by linarith)).trans (by linarith)
    have hdξ : (3 * a + 3 * Pb * Y + 6 + Pb * θZ) * (ξ - R) ≤
        ((3 * a + 6) / Pb + 3 * Y + θZ) * L := by
      have e : (3 * a + 3 * Pb * Y + 6 + Pb * θZ) * (ξ - R) =
          ((3 * a + 6) / Pb + 3 * Y + θZ) * (Pb * (ξ - R)) := by field_simp; try ring
      rw [e]; exact mul_le_mul_of_nonneg_left hd (by positivity)
    have := abs_sub_abs_le_abs_sub
      (log (asmF K K' β ν y ξ) - log (innerTheta (innerC0 + Pb * (ξ - 1))))
      (log (asmF K K' β ν y R) - log θZ)
    rw [hGg]; linarith
  have hθξ0 := innerTheta_pos (innerC0 + Pb * (ξ - 1))
  have hfξ := F.fpos ξ (by linarith)
  have hH2 : |asmF K K' β ν y ξ / innerTheta (innerC0 + Pb * (ξ - 1)) - 1| ≤ 3 * Gg := by
    have e : asmF K K' β ν y ξ / innerTheta (innerC0 + Pb * (ξ - 1)) =
        exp (log (asmF K K' β ν y ξ) - log (innerTheta (innerC0 + Pb * (ξ - 1)))) := by
      rw [exp_sub, exp_log hfξ, exp_log hθξ0]
    rw [e]
    exact (abs_exp_sub_one_le_three (by nlinarith)).trans (by linarith)
  -- (H3) the slope ratio
  have hH3 : |asmF' K K' β ν y ξ / (Pb * -thw (innerC0 + Pb * (ξ - 1))) - 1| ≤
      4 * ((3 * a + 6) / Pb + 3 * Y) + 2 * (3 * Gg) + 2 * θZ := by
    rcases hR.lt_or_eq with hR' | hR'
    · have hthw0 := thw_pos (innerC0 + Pb * (ξ - 1))
      set u := -asmF' K K' β ν y ξ / (Pb * asmF K K' β ν y ξ) with hu
      set v := asmF K K' β ν y ξ / innerTheta (innerC0 + Pb * (ξ - 1)) with hv
      set w := thw (innerC0 + Pb * (ξ - 1)) / innerTheta (innerC0 + Pb * (ξ - 1)) with hw
      have hU : |u - 1 / √2| ≤ (3 * a + 6) / Pb + 3 * Y := by
        have e : u - 1 / √2 = (-asmF' K K' β ν y ξ / asmF K K' β ν y ξ - Pb * (1 / √2)) / Pb := by
          rw [hu]; field_simp; try ring
        rw [e, abs_div, abs_of_pos hPb, div_le_iff₀ hPb]
        have := hRic ξ hR' le_rfl
        have e2 : ((3 * a + 6) / Pb + 3 * Y) * Pb = 3 * a + 3 * Pb * Y + 6 := by
          field_simp; try ring
        linarith
      have hV : |v - 1| ≤ 3 * Gg := hH2
      have hW : |w - 1 / √2| ≤ θZ := (hot_thw_ratio ((hθle ξ hR).trans hθZ1)).trans (hθle ξ hR)
      have hw0 : 1 / 2 ≤ w := by
        have := (abs_le.mp hW).1; nlinarith
      have hr : asmF' K K' β ν y ξ / (Pb * -thw (innerC0 + Pb * (ξ - 1))) = u * v / w := by
        rw [hu, hv, hw]; field_simp
      rw [hr]
      have e : u * v / w - 1 = ((u - 1 / √2) * v + 1 / √2 * (v - 1) + (1 / √2 - w)) / w := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < w), div_le_iff₀ (by linarith)]
      have hv2 : |v| ≤ 2 := by
        have := abs_sub_abs_le_abs_sub v 1; rw [abs_one] at this; nlinarith
      have h1 : |(u - 1 / √2) * v| ≤ ((3 * a + 6) / Pb + 3 * Y) * 2 := by
        rw [abs_mul]; exact mul_le_mul hU hv2 (abs_nonneg _) (by positivity)
      have h2 : |1 / √2 * (v - 1)| ≤ 3 * Gg := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul hi2b hV (abs_nonneg _) zero_le_one).trans (by linarith)
      have h3 : |1 / √2 - w| ≤ θZ := by rw [abs_sub_comm]; exact hW
      have h4 := abs_add_le ((u - 1 / √2) * v + 1 / √2 * (v - 1)) (1 / √2 - w)
      have h5 := abs_add_le ((u - 1 / √2) * v) (1 / √2 * (v - 1))
      have h6 : 0 ≤ 4 * ((3 * a + 6) / Pb + 3 * Y) + 2 * (3 * Gg) + 2 * θZ := by positivity
      nlinarith
    · rw [← hR']
      rw [hηR']
      have h6 : 0 ≤ 4 * ((3 * a + 6) / Pb + 3 * Y) + 2 * (3 * Gg) + 2 * θZ := by positivity
      have h7 : 0 ≤ ((3 * a + 6) / Pb + 3 * Y + θZ) * L :=
        mul_nonneg (by positivity) (by linarith)
      have : e₁ ≤ 2 * (3 * Gg) := by rw [hGg]; linarith
      have h8 : 0 ≤ 4 * ((3 * a + 6) / Pb + 3 * Y) := by positivity
      linarith
  -- (H4) at `ξ`
  have hH4ξ : |asmW' K K' β ν y ξ / Pb - thw (innerC0 + Pb * (ξ - 1))| ≤ Ω := by
    rcases hR.lt_or_eq with hR' | hR'
    · have := hH4 ξ hR'; rw [hΩ]; linarith
    · rw [← hR', hηR']; rw [hΩ]; linarith
  -- the final bounds
  have hH1ξ := hH1 ξ ⟨hR, le_rfl⟩
  have hU1 : (3 * a + 6) / Pb + 3 * Y ≤ 18 * (L * Ω) := by
    have h1 : (3 * a + 6) / Pb ≤ 9 * (a / Pb) := by
      rw [div_le_iff₀ hPb]
      have : a / Pb * Pb = a := by field_simp
      nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (3 / Pb + θZ) * L ≤ Ω * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end AsmFacts

end ThermoBlowup
