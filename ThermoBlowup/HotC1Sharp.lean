/-
# Lemma `hotv3:construction`, `hotv3:rhoparameter` with the paper's constant

`hot_region_C1` bounds the parameter derivative of the fuel log-slope by `1009PZH/x`. The paper's
bound `|ρ_j| ≤ CP/x` (no factor `Z`) is what makes `|∂_j log r| ≤ C[Z + P log(x/R)]`, hence the
global `|ṙ| ≤ C(1 + |η|)r` of Theorem `assemblev3:theorem`. Here the fuel constant is estimated
without the crude `Z`: `15P|ȧ|/a + 15P|Ṙ| ≤ 30P|ȧ|` (`P|Ṙ| ≤ (Z + |c₀|)|ȧ|`), `96P C_W/ν ≤ 960PH`,
`3|μ̇|/a ≤ 3PH`, and the temperature contribution `96P C_τ̇/ν ≤ 192·10¹⁰PZb_*H ≤ PH`
(`Zb_* ≤ 10⁻²⁰`, `HotReg.small_Zb`).
-/
import ThermoBlowup.HotC1Edge

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

set_option maxHeartbeats 4000000 in
/-- **The sharp fuel constant**: `C_ρ̇⁰ + 6P²C_τ̇/(νP/16) ≤ 1000PH`. -/
lemma hot_cand_rho_sharp {ν a₀ P₀ A₀ Z c₀ a' RD μ' lD CW lam' s' : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (ha : 1 ≤ a₀) (haP : a₀ ≤ P₀) (hA : 0 < A₀) (hZ : 1 ≤ Z) (hc₀ : |c₀| ≤ Z)
    (hZP : 2 * Z ≤ P₀) (hRD : |RD| ≤ (Z + |c₀|) * |a'| / P₀)
    (hlD : |lD| ≤ (Z + 2) * (|lam'| + |s'|))
    (hCW0 : 0 ≤ CW) (hCW : CW ≤ 5 * (|a'| + |μ'| + |lam'| + |s'|))
    (hb : P₀ ^ 2 * A₀ / a₀ ≤ 1 / (8 * 10 ^ 20)) (hZb : Z * (P₀ ^ 2 * A₀ / a₀) ≤ 1 / 10 ^ 20) :
    candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' +
        6 * P₀ ^ 2 * candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀))
          (6 * P₀ ^ 2) (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' RD μ' lD / (ν * (P₀ / 16)) ≤
      1000 * P₀ * (|a'| + |μ'| + |lam'| + |s'|) := by
  obtain ⟨-, hCτ, -⟩ := hot_cand_consts (c₀ := c₀) (lD := lD) (CW := CW) (lam' := lam')
    (s' := s') hν1 hν2 ha haP hA hZ hc₀ hRD hlD hCW0 hCW hb
  have hν : 0 < ν := by linarith
  have ha0 : 0 < a₀ := by linarith
  have hP0 : 0 < P₀ := by linarith
  have hP1 : 1 ≤ P₀ := by linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = |a'| + |μ'| + |lam'| + |s'| := ⟨_, rfl⟩
  rw [← hH] at hCτ hCW ⊢
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have ha'H : |a'| ≤ H := by rw [hH]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hμ'H : |μ'| ≤ H := by rw [hH]; linarith [abs_nonneg a', abs_nonneg lam', abs_nonneg s']
  have hPH : H ≤ P₀ * H := le_mul_of_one_le_left hH0 hP1
  -- the first constant
  have hC0 : candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a' RD μ' ≤
      993 * P₀ * H := by
    unfold candCρ0
    have e1 : (|a'| + a₀ * |RD|) * (5 * P₀) / (ν * (a₀ / (3 * ν))) =
        15 * P₀ * |a'| / a₀ + 15 * (P₀ * |RD|) := by field_simp; ring
    have e2 : 6 * P₀ ^ 2 * CW / (ν * (P₀ / 16)) = 96 * P₀ * CW / ν := by field_simp; ring
    have e3 : |μ'| / (ν * (a₀ / (3 * ν))) = 3 * |μ'| / a₀ := by field_simp
    rw [e1, e2, e3]
    have t1 : 15 * P₀ * |a'| / a₀ ≤ 15 * P₀ * H := by
      rw [div_le_iff₀ ha0]
      have h1 : 15 * P₀ * |a'| ≤ 15 * P₀ * H := mul_le_mul_of_nonneg_left ha'H (by positivity)
      have h2 : 15 * P₀ * H ≤ 15 * P₀ * H * a₀ := le_mul_of_one_le_right (by positivity) ha
      linarith
    have t2 : P₀ * |RD| ≤ P₀ * H := by
      have h1 : P₀ * |RD| ≤ P₀ * ((Z + |c₀|) * |a'| / P₀) := mul_le_mul_of_nonneg_left hRD hP0.le
      have h2 : P₀ * ((Z + |c₀|) * |a'| / P₀) = (Z + |c₀|) * |a'| := by field_simp
      have h3 : (Z + |c₀|) * |a'| ≤ P₀ * H :=
        mul_le_mul (by linarith) ha'H (abs_nonneg _) hP0.le
      linarith
    have t3 : 96 * P₀ * CW / ν ≤ 960 * P₀ * H := by
      rw [div_le_iff₀ hν]
      have h1 : 96 * P₀ * CW ≤ 96 * P₀ * (5 * H) := mul_le_mul_of_nonneg_left hCW (by positivity)
      have h2 : 0 ≤ P₀ * H := by positivity
      have h3 : 960 * (P₀ * H) * (1 / 2) ≤ 960 * (P₀ * H) * ν :=
        mul_le_mul_of_nonneg_left hν1 (by positivity)
      linarith
    have t4 : 3 * |μ'| / a₀ ≤ 3 * P₀ * H := by
      rw [div_le_iff₀ ha0]
      have h2 : 3 * P₀ * H ≤ 3 * P₀ * H * a₀ := le_mul_of_one_le_right (by positivity) ha
      linarith
    linarith
  -- the temperature contribution
  set Cτ := candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀))
    (6 * P₀ ^ 2) (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' RD μ' lD with hCτdef
  have e : 6 * P₀ ^ 2 * Cτ / (ν * (P₀ / 16)) = 96 * P₀ * Cτ / ν := by field_simp; ring
  rw [e]
  have h1 : 96 * P₀ * Cτ / ν ≤ 7 * P₀ * H := by
    rw [div_le_iff₀ hν]
    have h2 : 96 * P₀ * Cτ ≤ 96 * P₀ * (10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H) :=
      mul_le_mul_of_nonneg_left hCτ (by positivity)
    have h3 : 10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H ≤ 1 / 10 ^ 10 * H := by
      have h4 : 10 ^ 10 * (Z * (P₀ ^ 2 * A₀ / a₀)) ≤ 10 ^ 10 * (1 / 10 ^ 20) :=
        mul_le_mul_of_nonneg_left hZb (by norm_num)
      have e5 : 10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H = 10 ^ 10 * (Z * (P₀ ^ 2 * A₀ / a₀)) * H := by
        ring
      rw [e5]
      exact mul_le_mul_of_nonneg_right (by linarith) hH0
    have h5 : 96 * P₀ * (10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H) ≤ 96 * P₀ * (1 / 10 ^ 10 * H) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : 0 ≤ P₀ * H := by positivity
    have h7 : 7 * P₀ * H * (1 / 2) ≤ 7 * P₀ * H * ν := mul_le_mul_of_nonneg_left hν1 (by positivity)
    linarith
  linarith

set_option maxHeartbeats 32000000 in
/-- **The parameter derivatives of the hot half-line with the sharp fuel bound**
(`hotv3:rhoparameter` as in the paper): the same as `hot_region_C1`, with
`|∂ρ| ≤ 1000PH/x` (no factor `Z`): in the fuel constant `C_ρ̇⁰` the shift of the edge enters
as `P|Ṙ| ≤ (Z + |c₀|)|ȧ| ≤ P|ȧ|`, and the temperature contribution is `≤ CPZb_*H ≤ PH`. -/
theorem hot_region_C1_sharp {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ ρD τD : ℝ → ℝ,
      UDeriv (Ici (0 : ℝ))
        (fun y t => (hotR c₀ β (a t₀) + y) ^ 2 * hotTauY (a t) (V' t) (hotR c₀ β (a t)) y)
        (fun y => (hotR c₀ β (a t₀) + y) ^ 2 * τD y) t₀ ∧
      UDeriv (Ici (0 : ℝ))
        (fun y t => (hotR c₀ β (a t₀) + y) * hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y)
        (fun y => (hotR c₀ β (a t₀) + y) * ρD y) t₀ ∧
      (∀ y ≥ (0 : ℝ), (hotR c₀ β (a t₀) + y) ^ 2 * |τD y| ≤
        10 ^ 10 * cutZ β * (Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / a t₀) *
          (|a'| + |μ'| + |lam'| + |s'|)) ∧
      (∀ y ≥ (0 : ℝ), (hotR c₀ β (a t₀) + y) * |ρD y| ≤
        1000 * Pstar (a t₀) * (|a'| + |μ'| + |lam'| + |s'|)) ∧
      HotCand ν (1 / ν) (a t₀) (hotR c₀ β (a t₀)) (μ t₀) (log (hotA β (lam t₀) (s t₀))) a'
        (hotRD c₀ β (a t₀) a') μ' (hotAD β (lam t₀) (s t₀) lam' s' / hotA β (lam t₀) (s t₀))
        (hotWY (a t₀) (hotR c₀ β (a t₀)) (hotwp ν (a t₀) β (lam t₀) (s t₀)))
        (fun y => hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
          (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
            hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0))
        (hotRhoY (F t₀) (F' t₀) (hotR c₀ β (a t₀))) (hotTauY (a t₀) (V' t₀) (hotR c₀ β (a t₀)))
        ρD τD ∧
      (∀ y ≥ (0 : ℝ), |hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
          (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
            hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0)| ≤
        5 * (|a'| + |μ'| + |lam'| + |s'|)) := by
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hlam0 : 0 < lam t₀ := by have := (abs_le.mp hlam).1; linarith
  -- derivatives of the data
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hAd := hasDerivAt_hotA_curve (β := β) hl hs
  have hld := hAd.log hA0.ne'
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t := hreg.mono fun t ht => by
    obtain ⟨-, -, h, -⟩ := ht.facts; linarith
  have hR1e : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t) := hreg.mono fun t ht => by
    obtain ⟨-, -, -, -, h, -⟩ := ht.facts; exact h
  have hW := ud_freeW (c₀ := c₀) (β := β) hν0 ha ha1 hl hs hlam0 hR1e
  set WD : ℝ → ℝ := fun y => hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
    (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
      hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0) with hWDdef
  have hWDc : ContinuousOn WD (Ici 0) :=
    hW.continuousOn (ha1.mono fun t ht => (continuous_hotWY (by linarith) _ _).continuousOn)
  set CW := |hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s'| + 2 * |a'| +
    8 * |hotRD c₀ β (a t₀) a'| with hCWdef
  have hCW0 : 0 ≤ CW := by rw [hCWdef]; positivity
  have hCWb : ∀ y ≥ (0 : ℝ), |WD y| ≤ CW := fun y hy => abs_freeWD_le (by linarith) hR1 hy
  -- the derivative candidates
  have hS0' := hS0
  obtain ⟨hsys0, hfR0, hwR0, -, -, -, -, hfpos0, -⟩ := hS0'
  have hT0 := hotTwo_of_sys hν0 ha0 ha0 hR1 hR1 hsys0 hfR0 hwR0 hfpos0 hsys0 hfR0 hwR0 hfpos0
  obtain ⟨hcK, hcτ, hcr⟩ := hot_cand_bounds hreg0 hS0
  obtain ⟨hyρ, -, -, hyE, -⟩ := hot_y_bounds hreg0 hS0
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨-, -, hκc⟩ := hot_kappa hν1 hν2 ha0 (by linarith : 11 / 12 * a t₀ ≤ a t₀) hP0 hA0 hsm
  obtain ⟨ρD, τD, hC, hρDb, hτDb⟩ := hot_cand_exists hT0 hWDc hCWb
    (k₁ := Pstar (a t₀) / 16) (k₂ := a t₀ / (3 * ν)) (Cρ := 5 * Pstar (a t₀))
    (δτ := 11 * (Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / a t₀))
    (CE := 6 * Pstar (a t₀) ^ 2)
    (Cr := 2 * 10 ^ 6 * Pstar (a t₀) ^ 2 * hotA β (lam t₀) (s t₀) / ν) (Λ := Pstar (a t₀))
    (aD := a') (RD := hotRD c₀ β (a t₀) a') (μD := μ')
    (lD := hotAD β (lam t₀) (s t₀) lam' s' / hotA β (lam t₀) (s t₀))
    (by positivity) (by positivity) hP0 (by positivity) (by positivity) (by positivity)
    (by positivity) hcK hyρ hcτ (fun y hy => (hyE y hy).2) hcr hκc
  set P₀ := Pstar (a t₀) with hP₀def
  set A₀ := hotA β (lam t₀) (s t₀) with hA₀def
  set R₀ := hotR c₀ β (a t₀) with hR₀def
  set a₀ := a t₀ with ha₀def
  set Cτd := candCτ ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (11 * (P₀ ^ 2 * A₀ / a₀)) (6 * P₀ ^ 2)
    (2 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν) P₀ CW a' (hotRD c₀ β a₀ a') μ'
    (hotAD β (lam t₀) (s t₀) lam' s' / A₀) with hCτddef
  set Cρd := candCρ0 ν a₀ (P₀ / 16) (a₀ / (3 * ν)) (5 * P₀) (6 * P₀ ^ 2) CW a'
    (hotRD c₀ β a₀ a') μ' + 6 * P₀ ^ 2 * Cτd / (ν * (P₀ / 16)) with hCρddef
  have hCτd0 : 0 ≤ Cτd := by rw [hCτddef]; unfold candCτ candCρ0; positivity
  have hCρd0 : 0 ≤ Cρd := by rw [hCρddef]; unfold candCρ0; positivity
  -- the paper's constants
  have hZ : cutZ β = 6 * log β := rfl
  have hZ1 : 1 ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hc₀Z : |c₀| ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have haa : a₀ * 1 ≤ a₀ * (1000 * a₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have haP : a₀ ≤ P₀ := by linarith
  have hP4 : 4 ≤ P₀ := by linarith
  have hRD : |hotRD c₀ β a₀ a'| ≤ (cutZ β + |c₀|) * |a'| / P₀ := by
    have h := abs_hotRD_le (c₀ := c₀) (β := β) (a' := a') (by linarith) hP4
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ cutZ β)] at h
  have hlD : |hotAD β (lam t₀) (s t₀) lam' s' / A₀| ≤ (cutZ β + 2) * (|lam'| + |s'|) := by
    rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have := abs_hotAD_le (β := β) (lam' := lam') (s' := s') hlam hsab (by linarith)
    linarith
  have hAZ : hotA β (lam t₀) (s t₀) * (cutZ β + 2) ≤ 1 := by
    have h1 : P₀ ^ 2 * A₀ ≤ a₀ / (8 * 10 ^ 20) := by
      have := (div_le_iff₀ ha0).mp hsm
      linarith
    have h2 : cutZ β + 2 ≤ 8 * a₀ := by rw [hZ]; linarith
    have h3 : A₀ * (cutZ β + 2) ≤ A₀ * (8 * a₀) := mul_le_mul_of_nonneg_left h2 hA0.le
    have h4 : A₀ * (8 * a₀) * P₀ ^ 2 ≤ 1 * P₀ ^ 2 := by
      have h5 : A₀ * (8 * a₀) * P₀ ^ 2 = 8 * a₀ * (P₀ ^ 2 * A₀) := by ring
      rw [h5]
      have h6 : 8 * a₀ * (P₀ ^ 2 * A₀) ≤ 8 * a₀ * (a₀ / (8 * 10 ^ 20)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h7 : 8 * a₀ * (a₀ / (8 * 10 ^ 20)) = a₀ ^ 2 / 10 ^ 20 := by ring
      have h8 : a₀ ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ ha0.le haP 2
      have h9 : a₀ ^ 2 / 10 ^ 20 ≤ a₀ ^ 2 := div_le_self (by positivity) (by norm_num)
      linarith
    have h10 : A₀ * (8 * a₀) ≤ 1 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  have hCW5 : CW ≤ 5 * (|a'| + |μ'| + |lam'| + |s'|) := by
    have h1 := abs_hotwpD_le (β := β) (a := a₀) (a' := a') (lam' := lam') (s' := s')
      (by linarith) hP4 hlam hsab (by linarith) hAZ
    have h2 : 8 * |hotRD c₀ β a₀ a'| ≤ |a'| := by
      have h3 : 8 * ((cutZ β + |c₀|) * |a'| / P₀) ≤ |a'| := by
        rw [mul_div_assoc', div_le_iff₀ hP0]
        have h4 : 8 * (cutZ β + |c₀|) ≤ P₀ := by
          have h5 : 8 * (cutZ β + |c₀|) ≤ 56 * a₀ := by rw [hZ]; linarith [abs_nonneg C₀]
          have h6 : 56 * a₀ ≤ a₀ * (1000 * a₀) := by nlinarith
          linarith
        nlinarith [abs_nonneg a']
      linarith
    rw [hCWdef]
    linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  obtain ⟨-, hCτb, hCρb⟩ := hot_cand_consts (c₀ := c₀) (lD := hotAD β (lam t₀) (s t₀) lam' s' / A₀)
    (CW := CW) hν1 hν2 (by linarith) haP hA0 hZ1 hc₀Z hRD hlD hCW0 hCW5 hsm
  have hZb0 : cutZ β * (P₀ ^ 2 * A₀ / a₀) ≤ 1 / 10 ^ 20 := hreg0.small_Zb
  have hZP : 2 * cutZ β ≤ P₀ := by
    have h1 : a₀ * 12 ≤ a₀ * (1000 * a₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    rw [hZ]; linarith
  have hCρs := hot_cand_rho_sharp (c₀ := c₀) (lD := hotAD β (lam t₀) (s t₀) lam' s' / A₀)
    (CW := CW) hν1 hν2 (by linarith) haP hA0 hZ1 hc₀Z hZP hRD hlD hCW0 hCW5 hsm hZb0
  -- the step constants
  set K₀ := |a'| + |hotRD c₀ β a₀ a'| + |μ'| + |hotAD β (lam t₀) (s t₀) lam' s' / A₀| + CW + 5
    with hK₀def
  have hK₀ : 0 ≤ K₀ := by rw [hK₀def]; positivity
  set Kc := hotKK ν a₀ P₀ A₀ K₀ with hKcdef
  set MGc := hotMG ν a₀ P₀ Kc Cρd with hMGcdef
  set MAc := hotMA ν a₀ P₀ A₀ Kc Cτd MGc with hMAcdef
  have hKc0 : 0 ≤ Kc := by rw [hKcdef]; unfold hotKK hotMA0 hotMG0; positivity
  have hMGc0 : 0 ≤ MGc := by rw [hMGcdef]; unfold hotMG; positivity
  have hMAc0 : 0 ≤ MAc := by rw [hMAcdef]; unfold hotMA; positivity
  set M := 2 * MAc + (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) + 1 with hMdef
  have hMpos : 0 ≤ 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32)) := by positivity
  have hM : 1 ≤ M := by rw [hMdef]; linarith
  -- the main estimate
  have hmain : ∀ c > 0, ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Ici (0 : ℝ),
      (R₀ + y) ^ 2 * |hotTauY (a t) (V' t) (hotR c₀ β (a t)) y - hotTauY a₀ (V' t₀) R₀ y -
        (t - t₀) * τD y| ≤ c * |t - t₀| ∧
      (R₀ + y) * |hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y - hotRhoY (F t₀) (F' t₀) R₀ y -
        (t - t₀) * ρD y| ≤ c * |t - t₀| := by
    intro c hc
    set e := min 1 (c / M) with hedef
    have he : 0 < e := lt_min one_pos (div_pos hc (by linarith))
    have heM : e * M ≤ c := by
      have h1 : e ≤ c / M := min_le_right _ _
      rwa [le_div_iff₀ (by linarith)] at h1
    set η := min e (min (P₀ / 32 / 2 / (Cρd + 1)) (a₀ / (16 * ν) / 2 / (Cρd + 1))) with hηdef
    have hη : 0 < η := lt_min he (lt_min (by positivity) (by positivity))
    have hcl_a := Metric.tendsto_nhds.mp ha.continuousAt.tendsto (a₀ / 12) (by positivity)
    have hcl_R := Metric.tendsto_nhds.mp hRd.continuousAt.tendsto (1 / 12) (by norm_num)
    have hcl_P := Metric.tendsto_nhds.mp hPd.continuousAt.tendsto (P₀ / 2) (by positivity)
    have hcl_A := Metric.tendsto_nhds.mp hAd.continuousAt.tendsto A₀ hA0
    filter_upwards [hreg, hsol, hcl_a, hcl_R, hcl_P, hcl_A, diff_le_of_hasDerivAt ha,
      diff_le_of_hasDerivAt hRd, diff_le_of_hasDerivAt hμ, diff_le_of_hasDerivAt hld, hW 1 one_pos,
      rem_le_of_hasDerivAt ha he, rem_le_of_hasDerivAt hRd he, rem_le_of_hasDerivAt hμ he,
      rem_le_of_hasDerivAt hld he, hW e he, Metric.ball_mem_nhds t₀ hη] with t hrt hst hat hRt hPt
      hAt hda hdR hdμ hdl hdW hea heR heμ hel heW hball
    rw [Real.dist_eq] at hat hRt hPt hAt
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hδη : |t - t₀| ≤ η := hball.le
    have hδe : |t - t₀| ≤ e := hδη.trans (min_le_left _ _)
    have hδk : |t - t₀| * Cρd ≤ P₀ / 32 / 2 ∧ |t - t₀| * Cρd ≤ a₀ / (16 * ν) / 2 := by
      have h1 : |t - t₀| ≤ P₀ / 32 / 2 / (Cρd + 1) :=
        hδη.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |t - t₀| ≤ a₀ / (16 * ν) / 2 / (Cρd + 1) :=
        hδη.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by linarith)] at h1 h2
      constructor <;> nlinarith [abs_nonneg (t - t₀)]
    have hd0 := abs_nonneg (t - t₀)
    -- closeness
    have hPt' := abs_lt.mp hPt
    have hAt' := abs_lt.mp hAt
    -- differences `≤ K₀|δ|`
    have hK1 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ K₀ → (x + 1) * |t - t₀| ≤ K₀ * |t - t₀| :=
      fun x _ h => mul_le_mul_of_nonneg_right h hd0
    have hn1 := abs_nonneg a'
    have hn2 := abs_nonneg (hotRD c₀ β a₀ a')
    have hn3 := abs_nonneg μ'
    have hn4 := abs_nonneg (hotAD β (lam t₀) (s t₀) lam' s' / A₀)
    have hka : |a'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkR : |hotRD c₀ β a₀ a'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkμ : |μ'| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkl : |hotAD β (lam t₀) (s t₀) lam' s' / A₀| + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hkW : CW + 1 ≤ K₀ := by
      rw [hK₀def]; linarith
    have hΔW : ∀ y ≥ (0 : ℝ), |hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y -
        hotWY a₀ R₀ (hotwp ν a₀ β (lam t₀) (s t₀)) y| ≤ K₀ * |t - t₀| := by
      intro y hy
      have h1 := hdW y hy
      have h2 : |(t - t₀) * WD y| ≤ CW * |t - t₀| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCWb y hy) hd0
      have h3 := abs_add_le (Wfree (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t))
          (hotR c₀ β (a t) + y) - Wfree (a t₀) (hotR c₀ β (a t₀))
          (hotwp ν (a t₀) β (lam t₀) (s t₀)) (hotR c₀ β (a t₀) + y) - (t - t₀) * WD y)
        ((t - t₀) * WD y)
      rw [sub_add_cancel] at h3
      have h4 := hK1 CW hCW0 hkW
      unfold hotWY
      linarith
    have hstep := hot_step hrt hst hreg0 hS0 hC hCρd0 hCτd0 hρDb hτDb hat.le hRt.le
      (by linarith) (by linarith) (by linarith) (δ := t - t₀) (K₀ := K₀) (e := e) hK₀ he.le hδe
      ((hda).trans (hK1 _ (abs_nonneg _) hka)) ((hdR).trans (hK1 _ (abs_nonneg _) hkR))
      ((hdμ).trans (hK1 _ (abs_nonneg _) hkμ)) ((hdl).trans (hK1 _ (abs_nonneg _) hkl)) hΔW
      hea heR heμ hel heW hδk.1 hδk.2
    intro y hy
    obtain ⟨h1, h2⟩ := hstep y hy
    constructor
    · refine h1.trans ?_
      have e1 : 2 * (e * |t - t₀| * MAc) = e * (2 * MAc) * |t - t₀| := by ring
      rw [e1]
      apply mul_le_mul_of_nonneg_right _ hd0
      have h3 : 2 * MAc ≤ M := by rw [hMdef]; linarith
      have : e * (2 * MAc) ≤ e * M := mul_le_mul_of_nonneg_left h3 he.le
      linarith
    · refine h2.trans ?_
      have e1 : e * |t - t₀| * MGc + 2 * (96 * P₀ ^ 2) * (2 * (e * |t - t₀| * MAc)) /
          (ν * (P₀ / 32)) = e * (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) *
            |t - t₀| := by field_simp
      rw [e1]
      apply mul_le_mul_of_nonneg_right _ hd0
      have : e * (MGc + 2 * (96 * P₀ ^ 2) * (2 * MAc) / (ν * (P₀ / 32))) ≤ e * M :=
        mul_le_mul_of_nonneg_left (by rw [hMdef]; linarith) he.le
      linarith
  refine ⟨ρD, τD, ?_, ?_, ?_, ?_, hC, fun y hy => (hCWb y hy).trans hCW5⟩
  · intro c hc
    filter_upwards [hmain c hc] with t ht y hy
    have e1 : (R₀ + y) ^ 2 * hotTauY (a t) (V' t) (hotR c₀ β (a t)) y -
        (R₀ + y) ^ 2 * hotTauY a₀ (V' t₀) R₀ y - (t - t₀) * ((R₀ + y) ^ 2 * τD y) =
        (R₀ + y) ^ 2 * (hotTauY (a t) (V' t) (hotR c₀ β (a t)) y - hotTauY a₀ (V' t₀) R₀ y -
          (t - t₀) * τD y) := by ring
    rw [e1, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (ht y hy).1
  · intro c hc
    filter_upwards [hmain c hc] with t ht y hy
    have hy0 : (0 : ℝ) ≤ y := hy
    have e1 : (R₀ + y) * hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y -
        (R₀ + y) * hotRhoY (F t₀) (F' t₀) R₀ y - (t - t₀) * ((R₀ + y) * ρD y) =
        (R₀ + y) * (hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y - hotRhoY (F t₀) (F' t₀) R₀ y -
          (t - t₀) * ρD y) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by linarith)]
    exact (ht y hy).2
  · intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := mul_le_mul_of_nonneg_left (hτDb y hy) (by positivity : (0 : ℝ) ≤ (R₀ + y) ^ 2)
    have e1 : (R₀ + y) ^ 2 * (Cτd / (R₀ + y) ^ 2) = Cτd := by field_simp
    rw [e1] at h1
    exact h1.trans hCτb
  · intro y hy
    have hx : 0 < R₀ + y := by linarith
    have h1 := mul_le_mul_of_nonneg_left (hρDb y hy) hx.le
    have e1 : (R₀ + y) * (Cρd / (R₀ + y)) = Cρd := by field_simp
    rw [e1] at h1
    exact h1.trans hCρs

end ThermoBlowup
