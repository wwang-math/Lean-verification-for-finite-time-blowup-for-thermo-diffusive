/-
# The hot half-line along curves of parameters, VIII: the edge outputs

Step 7 of the proof of Lemma `hotv3:construction`:

> The identity `Pp₊ = v_a(R) + ω'(R)`, Step 5, and `hotv3:Mills` give `hotv3:edgetemperature`
> [`|∂_jp₊| ≤ C/P`] ... these imply `hotv3:edgefuel` [`|∂_j(u₊ - √q₊ + ε₊)| ≤ C/P`].

Here `v_a(R) = -(2/R)Φ(1/(aR²))` is differentiated along the curve (`hasDerivAt_vA_curve`), and
`p₊ = (v_a(R) + τ(0))/P` (`hot_edge_temperature_C1`). The fuel output is written through the
exact edge identity `u₊ - √q₊ + ε₊ = √(ε₊² + q₊ - δ_μ) - √q₊ + σ(R)/P` and Step 6
(`hot_edge_fuel_C1`).
-/
import ThermoBlowup.HotC1Sigma

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The derivative of `v_a(R) = -(2/R)Φ(1/(aR²))` along a curve. -/
noncomputable def vAD (a₀ R₀ a' R' : ℝ) : ℝ :=
  2 * R' / R₀ ^ 2 * hotPhi (1 / (a₀ * R₀ ^ 2)) +
    -(2 / R₀) * (hotPhiD (1 / (a₀ * R₀ ^ 2)) *
      (-(a' / (a₀ ^ 2 * R₀ ^ 2)) - 2 * R' / (a₀ * R₀ ^ 3)))

lemma hasDerivAt_vA_curve {a R : ℝ → ℝ} {t₀ a' R' : ℝ} (ha : HasDerivAt a a' t₀)
    (hR : HasDerivAt R R' t₀) (ha0 : 0 < a t₀) (hR0 : 0 < R t₀) :
    HasDerivAt (fun t => vA (a t) (R t)) (vAD (a t₀) (R t₀) a' R') t₀ := by
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < a t ∧ 0 < R t :=
    (ha.continuousAt.eventually (lt_mem_nhds ha0)).and
      (hR.continuousAt.eventually (lt_mem_nhds hR0))
  have heq : (fun t => -(2 / R t) * hotPhi (1 / (a t * R t ^ 2))) =ᶠ[𝓝 t₀]
      fun t => vA (a t) (R t) := by
    filter_upwards [hev] with t ht
    rw [vA_eq_phi ht.1 ht.2]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hε : 0 < 1 / (a t₀ * R t₀ ^ 2) := by positivity
  have hR2 : HasDerivAt (fun t => R t ^ 2) (↑2 * R t₀ ^ (2 - 1) * R') t₀ := hR.fun_pow 2
  have hεd : HasDerivAt (fun t => 1 / (a t * R t ^ 2))
      (-(a' / (a t₀ ^ 2 * R t₀ ^ 2)) - 2 * R' / (a t₀ * R t₀ ^ 3)) t₀ := by
    have := (hasDerivAt_const t₀ (1 : ℝ)).fun_div (ha.fun_mul hR2) (by positivity)
    refine this.congr_deriv ?_
    field_simp; ring
  have hφ := (hasDerivAt_hotPhi hε).comp t₀ hεd
  have h2R : HasDerivAt (fun t => -(2 / R t)) (2 * R' / R t₀ ^ 2) t₀ := by
    have := ((hasDerivAt_const t₀ (2 : ℝ)).fun_div hR hR0.ne').fun_neg
    refine this.congr_deriv ?_
    field_simp
    ring
  refine (h2R.fun_mul hφ).congr_deriv ?_
  rw [Function.comp_apply]
  unfold vAD
  ring

lemma abs_vAD_le {a₀ R₀ a' R' : ℝ} (ha : 1 ≤ a₀) (hR : 1 ≤ R₀) :
    |vAD a₀ R₀ a' R'| ≤ 2 * |a'| + 6 * |R'| := by
  have ha0 : 0 < a₀ := by linarith
  have hR0 : 0 < R₀ := by linarith
  have hε : 0 ≤ 1 / (a₀ * R₀ ^ 2) := by positivity
  have hΦ0 : 0 ≤ hotPhi (1 / (a₀ * R₀ ^ 2)) := phiM_nonneg 0 _
  have hΦ1 := hotPhi_le_one hε
  have hΦD := abs_hotPhiD_le hε
  unfold vAD
  have hR2 : 1 ≤ R₀ ^ 2 := by nlinarith
  have hR3 : 1 ≤ R₀ ^ 3 := by nlinarith
  have ha2 : 1 ≤ a₀ ^ 2 := by nlinarith
  have t1 : |2 * R' / R₀ ^ 2 * hotPhi (1 / (a₀ * R₀ ^ 2))| ≤ 2 * |R'| := by
    rw [abs_mul, abs_of_nonneg hΦ0, abs_div, abs_mul, abs_two,
      abs_of_pos (by positivity : (0 : ℝ) < R₀ ^ 2)]
    have h1 : 2 * |R'| / R₀ ^ 2 ≤ 2 * |R'| := div_le_self (by positivity) hR2
    have h2 : 2 * |R'| / R₀ ^ 2 * hotPhi (1 / (a₀ * R₀ ^ 2)) ≤ 2 * |R'| / R₀ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hΦ1 (by positivity)
    linarith
  have t2 : |-(2 / R₀) * (hotPhiD (1 / (a₀ * R₀ ^ 2)) *
      (-(a' / (a₀ ^ 2 * R₀ ^ 2)) - 2 * R' / (a₀ * R₀ ^ 3)))| ≤ 2 * |a'| + 4 * |R'| := by
    rw [abs_mul, abs_neg, abs_mul, abs_div, abs_two, abs_of_pos hR0]
    have h1 : |-(a' / (a₀ ^ 2 * R₀ ^ 2)) - 2 * R' / (a₀ * R₀ ^ 3)| ≤ |a'| + 2 * |R'| := by
      have h2 := abs_sub (-(a' / (a₀ ^ 2 * R₀ ^ 2))) (2 * R' / (a₀ * R₀ ^ 3))
      rw [abs_neg] at h2
      have h3 : |a' / (a₀ ^ 2 * R₀ ^ 2)| ≤ |a'| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < a₀ ^ 2 * R₀ ^ 2)]
        exact div_le_self (abs_nonneg _) (by nlinarith)
      have h4 : |2 * R' / (a₀ * R₀ ^ 3)| ≤ 2 * |R'| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < a₀ * R₀ ^ 3), abs_mul, abs_two]
        exact div_le_self (by positivity) (by nlinarith)
      linarith
    have h5 : 2 / R₀ ≤ 2 := div_le_self (by norm_num) hR
    calc 2 / R₀ * (|hotPhiD (1 / (a₀ * R₀ ^ 2))| *
          |-(a' / (a₀ ^ 2 * R₀ ^ 2)) - 2 * R' / (a₀ * R₀ ^ 3)|) ≤
          2 * (1 * (|a'| + 2 * |R'|)) :=
        mul_le_mul h5 (mul_le_mul hΦD h1 (abs_nonneg _) (by norm_num)) (by positivity)
          (by norm_num)
      _ = 2 * |a'| + 4 * |R'| := by ring
  have := abs_add_le (2 * R' / R₀ ^ 2 * hotPhi (1 / (a₀ * R₀ ^ 2)))
    (-(2 / R₀) * (hotPhiD (1 / (a₀ * R₀ ^ 2)) *
      (-(a' / (a₀ ^ 2 * R₀ ^ 2)) - 2 * R' / (a₀ * R₀ ^ 3))))
  linarith

/-- `|Ṙ| ≤ a|Ṙ| ≤ |a'|` in the regime. -/
lemma HotReg.RD_le {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) (a' : ℝ) :
    a * |hotRD c₀ β a a'| ≤ |a'| ∧ |hotRD c₀ β a a'| ≤ |a'| := by
  obtain ⟨-, -, ha5, hP2, -, -, -, -, -, -, -, -⟩ := h.facts
  have h' := h
  obtain ⟨hβ, -, haβ, -, -, -, -, -, -⟩ := h'
  have ha0 : 0 < a := by linarith
  have haa : a * 1 ≤ a * (1000 * a) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hP0 : 0 < Pstar a := by linarith
  have hZ : cutZ β = 6 * log β := rfl
  have hRDb := abs_hotRD_le (c₀ := c₀) (β := β) (a := a) (a' := a') (by linarith) (by linarith)
  rw [abs_of_nonneg (by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀] : (0 : ℝ) ≤ cutZ β)]
    at hRDb
  have hZP : a * (cutZ β + |c₀|) ≤ Pstar a := by
    have h5 : cutZ β + |c₀| ≤ 7 * a := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
    have h6 : a * (cutZ β + |c₀|) ≤ a * (7 * a) := mul_le_mul_of_nonneg_left h5 ha0.le
    nlinarith
  have h1 : a * |hotRD c₀ β a a'| ≤ |a'| := by
    have h2 : a * |hotRD c₀ β a a'| ≤ a * ((cutZ β + |c₀|) * |a'| / Pstar a) :=
      mul_le_mul_of_nonneg_left hRDb ha0.le
    have h3 : a * ((cutZ β + |c₀|) * |a'| / Pstar a) ≤ |a'| := by
      rw [mul_div_assoc', div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_right hZP (abs_nonneg a')
      linarith
    linarith
  refine ⟨h1, ?_⟩
  have : |hotRD c₀ β a a'| ≤ a * |hotRD c₀ β a a'| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  linarith

set_option maxHeartbeats 16000000 in
/-- **`hotv3:edgetemperature`, derivative part**: along every curve in the regime,
`p₊ = w'(R)/P` is differentiable with `|∂p₊| ≤ 11H/P`. -/
theorem hot_edge_temperature_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ pD : ℝ, HasDerivAt (fun t => V' t (hotR c₀ β (a t)) / Pstar (a t)) pD t₀ ∧
      |pD| ≤ 11 * (|a'| + |μ'| + |lam'| + |s'|) / Pstar (a t₀) := by
  obtain ⟨ρD, τD, hUτ, -, hτDb, -, -, -⟩ := hot_region_C1 ha hμ hl hs hreg hsol
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hZb := hreg0.small_Zb
  obtain ⟨-, hRD⟩ := hreg0.RD_le a'
  have hreg0' := hreg0
  obtain ⟨hβ, -, -, -, -, -, -, -, -⟩ := hreg0'
  have ha0 : 0 < a t₀ := by linarith
  have hR0 : 0 < hotR c₀ β (a t₀) := by linarith
  have haa : a t₀ * 1 ≤ a t₀ * (1000 * a t₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hP0 : 0 < Pstar (a t₀) := by linarith
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have hvA := hasDerivAt_vA_curve ha hRd ha0 hR0
  -- `τ(0)`
  have hτ0 : HasDerivAt (fun t => hotTauY (a t) (V' t) (hotR c₀ β (a t)) 0) (τD 0) t₀ := by
    have h1 := (hUτ.hasDerivAt (x := 0) (Set.mem_Ici.2 le_rfl)).const_mul
      (1 / (hotR c₀ β (a t₀) + 0) ^ 2)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · show hotTauY (a t) (V' t) (hotR c₀ β (a t)) 0 =
        1 / (hotR c₀ β (a t₀) + 0) ^ 2 * ((hotR c₀ β (a t₀) + 0) ^ 2 *
          hotTauY (a t) (V' t) (hotR c₀ β (a t)) 0)
      field_simp
    · field_simp
  have hw : HasDerivAt (fun t => V' t (hotR c₀ β (a t)))
      (vAD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') + τD 0) t₀ := by
    refine (hvA.fun_add hτ0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show V' t (hotR c₀ β (a t)) = vA (a t) (hotR c₀ β (a t)) +
      (V' t (hotR c₀ β (a t) + 0) - vA (a t) (hotR c₀ β (a t) + 0))
    rw [add_zero]; ring
  refine ⟨_, hw.fun_div hPd hP0.ne', ?_⟩
  -- the bound
  have hw0 : |V' t₀ (hotR c₀ β (a t₀))| ≤ 2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := hS0
    rw [le_div_iff₀ hP0] at h1
    rw [div_lt_iff₀ hP0] at h2
    have e : -(2 / Pstar (a t₀)) * Pstar (a t₀) = -2 := by field_simp
    rw [abs_le]; constructor <;> linarith
  set P₀ := Pstar (a t₀) with hP₀def
  set H := |a'| + |μ'| + |lam'| + |s'| with hHdef
  have hH : |a'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hvAb := abs_vAD_le (a' := a') (R' := hotRD c₀ β (a t₀) a') (by linarith : 1 ≤ a t₀) hR1
  have hτD0 : |τD 0| ≤ H := by
    have h1 := hτDb 0 le_rfl
    have h2 : 1 ≤ (hotR c₀ β (a t₀) + 0) ^ 2 := by rw [add_zero]; nlinarith
    have h3 : |τD 0| ≤ (hotR c₀ β (a t₀) + 0) ^ 2 * |τD 0| := le_mul_of_one_le_left (abs_nonneg _) h2
    have h4 : 10 ^ 10 * cutZ β * (P₀ ^ 2 * hotA β (lam t₀) (s t₀) / a t₀) * H ≤ H := by
      have h5 : 10 ^ 10 * (cutZ β * (P₀ ^ 2 * hotA β (lam t₀) (s t₀) / a t₀)) ≤ 1 := by
        have : (10 : ℝ) ^ 10 * (1 / 10 ^ 20) ≤ 1 := by norm_num
        have h6 := mul_le_mul_of_nonneg_left hZb (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
        linarith
      have e : 10 ^ 10 * cutZ β * (P₀ ^ 2 * hotA β (lam t₀) (s t₀) / a t₀) * H =
          10 ^ 10 * (cutZ β * (P₀ ^ 2 * hotA β (lam t₀) (s t₀) / a t₀)) * H := by ring
      rw [e]; exact mul_le_of_le_one_left (by rw [hHdef]; positivity) h5
    linarith
  have hPDb : |PstarD (a t₀) * a'| ≤ P₀ * |a'| := by
    rw [abs_mul, abs_of_pos (PstarD_pos ha0)]
    exact mul_le_mul_of_nonneg_right (PstarD_le (by linarith) (by linarith)) (abs_nonneg _)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < P₀ ^ 2), div_le_div_iff₀ (by positivity) hP0]
  have h1 := abs_sub ((vAD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') + τD 0) * P₀)
    (V' t₀ (hotR c₀ β (a t₀)) * (PstarD (a t₀) * a'))
  rw [abs_mul, abs_mul, abs_of_pos hP0] at h1
  have h2 := abs_add_le (vAD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a')) (τD 0)
  have h3 : |vAD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') + τD 0| ≤ 9 * H := by
    linarith
  have h4 : |V' t₀ (hotR c₀ β (a t₀))| * |PstarD (a t₀) * a'| ≤ 2 * (P₀ * H) :=
    mul_le_mul hw0 (hPDb.trans (mul_le_mul_of_nonneg_left hH hP0.le)) (abs_nonneg _) (by norm_num)
  have h5 : |vAD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') + τD 0| * P₀ ≤ 9 * H * P₀ :=
    mul_le_mul_of_nonneg_right h3 hP0.le
  have e : 11 * H * P₀ ^ 2 = (9 * H * P₀ + 2 * (P₀ * H)) * P₀ := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) hP0.le

/-! ### The edge fuel -/

/-- The derivative of `q₊ = λ²e^{-A}/2` along a curve. -/
noncomputable def hotqD (β lam s lam' s' : ℝ) : ℝ :=
  lam * lam' * exp (-hotA β lam s) - lam ^ 2 * exp (-hotA β lam s) * hotAD β lam s lam' s' / 2

lemma hasDerivAt_hotq_curve {β : ℝ} {lam s : ℝ → ℝ} {t₀ lam' s' : ℝ}
    (hl : HasDerivAt lam lam' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t => hotq β (lam t) (s t)) (hotqD β (lam t₀) (s t₀) lam' s') t₀ := by
  have hA := hasDerivAt_hotA_curve (β := β) hl hs
  have h := ((hl.fun_pow 2).fun_mul hA.fun_neg.exp).div_const 2
  unfold hotq
  refine h.congr_deriv ?_
  unfold hotqD
  norm_num
  ring

lemma abs_hotqD_le {β lam s lam' s' : ℝ} (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1)
    (hZ : 0 ≤ cutZ β) (hAZ : hotA β lam s * (cutZ β + 2) ≤ 1) :
    |hotqD β lam s lam' s'| ≤ 2 * (|lam'| + |s'|) := by
  have hA0 : 0 < hotA β lam s := innerTheta_pos _
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have hE : exp (-hotA β lam s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hE0 : 0 < exp (-hotA β lam s) := exp_pos _
  have hAD := abs_hotAD_le (β := β) (lam' := lam') (s' := s') hlam hs hZ
  have hAD' : |hotAD β lam s lam' s'| ≤ |lam'| + |s'| := by
    have := mul_le_mul_of_nonneg_right hAZ (by positivity : (0 : ℝ) ≤ |lam'| + |s'|)
    linarith
  unfold hotqD
  have h1 : |lam * lam' * exp (-hotA β lam s)| ≤ 11 / 10 * |lam'| := by
    rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hE0]
    have h2 : lam * |lam'| * exp (-hotA β lam s) ≤ lam * |lam'| * 1 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h3 : lam * |lam'| ≤ 11 / 10 * |lam'| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have h2 : |lam ^ 2 * exp (-hotA β lam s) * hotAD β lam s lam' s' / 2| ≤
      7 / 10 * (|lam'| + |s'|) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < lam ^ 2),
      abs_of_pos hE0, abs_two]
    have hl2 : lam ^ 2 ≤ 121 / 100 := by nlinarith
    have h3 : lam ^ 2 * exp (-hotA β lam s) ≤ 121 / 100 := by
      have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ lam ^ 2)
      linarith
    have h4 : lam ^ 2 * exp (-hotA β lam s) * |hotAD β lam s lam' s'| ≤
        121 / 100 * (|lam'| + |s'|) :=
      mul_le_mul h3 hAD' (abs_nonneg _) (by norm_num)
    linarith [abs_nonneg lam', abs_nonneg s']
  have := abs_sub (lam * lam' * exp (-hotA β lam s))
    (lam ^ 2 * exp (-hotA β lam s) * hotAD β lam s lam' s' / 2)
  linarith [abs_nonneg lam', abs_nonneg s']

lemma abs_edge_epsD_le {a₀ R₀ ν P₀ a' RD PD : ℝ} (ha : 50000 ≤ a₀) (hR1 : 1 ≤ R₀)
    (hR2 : R₀ ≤ 11 / 10) (hν : 1 / 2 ≤ ν) (hP : 0 < P₀) (hPD : |PD| ≤ P₀ * |a'|)
    (haRD : a₀ * |RD| ≤ |a'|) :
    |((a' * R₀ + a₀ * RD) * (2 * ν * P₀) - a₀ * R₀ * (2 * ν * PD)) / (2 * ν * P₀) ^ 2| ≤
      2 * a₀ * |a'| / P₀ := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a₀ := by linarith
  have hR0 : 0 < R₀ := by linarith
  have e : ((a' * R₀ + a₀ * RD) * (2 * ν * P₀) - a₀ * R₀ * (2 * ν * PD)) / (2 * ν * P₀) ^ 2 =
      ((a' * R₀ + a₀ * RD) * P₀ - a₀ * R₀ * PD) / (2 * ν * P₀ ^ 2) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ν * P₀ ^ 2),
    div_le_div_iff₀ (by positivity) hP]
  have h1 : |(a' * R₀ + a₀ * RD) * P₀ - a₀ * R₀ * PD| ≤ (21 / 10 + 11 / 10 * a₀) * |a'| * P₀ := by
    have h2 := abs_sub ((a' * R₀ + a₀ * RD) * P₀) (a₀ * R₀ * PD)
    have h3 : |(a' * R₀ + a₀ * RD) * P₀| ≤ 21 / 10 * |a'| * P₀ := by
      rw [abs_mul, abs_of_pos hP]
      have h4 := abs_add_le (a' * R₀) (a₀ * RD)
      rw [abs_mul, abs_mul, abs_of_pos hR0, abs_of_pos ha0] at h4
      have h5 : |a'| * R₀ ≤ |a'| * (11 / 10) := mul_le_mul_of_nonneg_left hR2 (abs_nonneg _)
      have h6 : |a' * R₀ + a₀ * RD| ≤ 21 / 10 * |a'| := by linarith
      exact mul_le_mul_of_nonneg_right h6 hP.le
    have h7 : |a₀ * R₀ * PD| ≤ 11 / 10 * a₀ * |a'| * P₀ := by
      rw [abs_mul, abs_mul, abs_of_pos hR0, abs_of_pos ha0]
      have h8 : a₀ * R₀ ≤ a₀ * (11 / 10) := mul_le_mul_of_nonneg_left hR2 ha0.le
      have h9 : a₀ * R₀ * |PD| ≤ a₀ * (11 / 10) * (P₀ * |a'|) :=
        mul_le_mul h8 hPD (abs_nonneg _) (by positivity)
      linarith
    linarith
  have h10 : (21 / 10 + 11 / 10 * a₀) * |a'| ≤ 2 * a₀ * |a'| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h11 : |(a' * R₀ + a₀ * RD) * P₀ - a₀ * R₀ * PD| * P₀ ≤
      (21 / 10 + 11 / 10 * a₀) * |a'| * P₀ * P₀ := mul_le_mul_of_nonneg_right h1 hP.le
  have h12 : (21 / 10 + 11 / 10 * a₀) * |a'| * P₀ * P₀ ≤ 2 * a₀ * |a'| * (2 * ν * P₀ ^ 2) := by
    have e1 : 2 * a₀ * |a'| * (2 * ν * P₀ ^ 2) = (2 * a₀ * |a'|) * P₀ ^ 2 * (2 * ν) := by ring
    have e2 : (21 / 10 + 11 / 10 * a₀) * |a'| * P₀ * P₀ =
        ((21 / 10 + 11 / 10 * a₀) * |a'|) * P₀ ^ 2 := by ring
    rw [e1, e2]
    have h14 : ((21 / 10 + 11 / 10 * a₀) * |a'|) * P₀ ^ 2 ≤ (2 * a₀ * |a'|) * P₀ ^ 2 :=
      mul_le_mul_of_nonneg_right h10 (by positivity)
    have h15 : (2 * a₀ * |a'|) * P₀ ^ 2 ≤ (2 * a₀ * |a'|) * P₀ ^ 2 * (2 * ν) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  linarith

lemma abs_deltaD_le {a₀ μ₀ ν P₀ a' μ' PD H : ℝ} (ha : 50000 ≤ a₀) (hμ0 : 0 ≤ μ₀)
    (hμa : 4 * μ₀ ≤ a₀) (hν : 1 / 2 ≤ ν) (hP : 0 < P₀) (hPD : |PD| ≤ P₀ * |a'|)
    (hH1 : |a'| ≤ H) (hH2 : |μ'| ≤ H) :
    |μ' / (ν * P₀ ^ 2) - 2 * μ₀ * PD / (ν * P₀ ^ 3)| ≤ 2 * a₀ * H / P₀ ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hH : 0 ≤ H := (abs_nonneg _).trans hH1
  have e : μ' / (ν * P₀ ^ 2) - 2 * μ₀ * PD / (ν * P₀ ^ 3) =
      (μ' * P₀ - 2 * μ₀ * PD) / (ν * P₀ ^ 3) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ν * P₀ ^ 3),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |μ' * P₀ - 2 * μ₀ * PD| ≤ (1 + a₀ / 2) * H * P₀ := by
    have h2 := abs_sub (μ' * P₀) (2 * μ₀ * PD)
    rw [abs_mul, abs_of_pos hP, abs_mul, abs_mul, abs_two, abs_of_nonneg hμ0] at h2
    have h3 : |μ'| * P₀ ≤ H * P₀ := mul_le_mul_of_nonneg_right hH2 hP.le
    have h4 : 2 * μ₀ * |PD| ≤ 2 * μ₀ * (P₀ * H) :=
      mul_le_mul_of_nonneg_left (hPD.trans (mul_le_mul_of_nonneg_left hH1 hP.le)) (by positivity)
    have h5 : 2 * μ₀ * (P₀ * H) ≤ a₀ / 2 * (P₀ * H) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : (1 + a₀ / 2) * H * P₀ = H * P₀ + a₀ / 2 * (P₀ * H) := by ring
    rw [e2]
    linarith
  have h6 : |μ' * P₀ - 2 * μ₀ * PD| * P₀ ^ 2 ≤ (1 + a₀ / 2) * H * P₀ * P₀ ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h7 : (1 + a₀ / 2) * H * P₀ * P₀ ^ 2 ≤ 2 * a₀ * H * (ν * P₀ ^ 3) := by
    have e1 : (1 + a₀ / 2) * H * P₀ * P₀ ^ 2 = (1 + a₀ / 2) * (H * P₀ ^ 3) := by ring
    have e2 : 2 * a₀ * H * (ν * P₀ ^ 3) = (2 * a₀ * ν) * (H * P₀ ^ 3) := by ring
    rw [e1, e2]
    have h8 : 1 + a₀ / 2 ≤ 2 * a₀ * ν := by nlinarith
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  linarith

set_option maxHeartbeats 4000000 in
/-- The square-root part of the edge fuel identity. -/
lemma sqrt_edge_bound {ε q δ εD qD δD P a H : ℝ} (hq : 27 / 250 ≤ q) (hP : 0 < P) (ha : 1 ≤ a)
    (haP : 1000 * a ^ 2 ≤ P) (hε0 : 0 ≤ ε) (hε : ε ≤ 11 / 10 * a / P) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ a / P ^ 2) (hεD : |εD| ≤ 2 * a * H / P) (hqD : |qD| ≤ 2 * H)
    (hδD : |δD| ≤ 2 * a * H / P ^ 2) :
    |(2 * ε * εD + qD - δD) / (2 * √(ε ^ 2 + q - δ)) - qD / (2 * √q)| ≤ H / P := by
  have hH : 0 ≤ H := by linarith [abs_nonneg qD]
  have ha0 : 0 < a := by linarith
  set u := a ^ 2 / P with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [hu, div_le_iff₀ hP]; linarith
  have haPu : a / P ≤ u := by
    rw [hu]; apply div_le_div_of_nonneg_right _ hP.le; nlinarith
  set w := H / P with hw
  have hw0 : 0 ≤ w := by positivity
  have hP1 : 1 ≤ P := by nlinarith
  -- the pieces in terms of `u` and `w`
  have hεu : ε ≤ 11 / 10 * (a / P) := by rw [mul_div_assoc'] ; exact hε
  have hεD' : |εD| ≤ 2 * a * w := by rw [hw, mul_div_assoc'] ; exact hεD
  have hδD' : |δD| ≤ 2 * u * w := by
    have h1 : 2 * a * H / P ^ 2 = 2 * (a / P) * w := by rw [hw]; field_simp
    rw [h1] at hδD
    have h2 : 2 * (a / P) * w ≤ 2 * u * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  have hδP : δ ≤ u / P := by
    have h1 : a / P ^ 2 = (a / P) / P := by field_simp
    rw [h1] at hδ
    have h2 : (a / P) / P ≤ u / P := div_le_div_of_nonneg_right haPu hP.le
    linarith
  have hε2 : ε ^ 2 ≤ 121 / 100 * u / P := by
    have h1 : ε ^ 2 ≤ (11 / 10 * (a / P)) ^ 2 := pow_le_pow_left₀ hε0 hεu 2
    have h2 : (11 / 10 * (a / P)) ^ 2 = 121 / 100 * u / P := by rw [hu]; field_simp; ring
    linarith
  have hδ1 : δ ≤ 1 / 1000 := by
    have h1 : u / P ≤ u := div_le_self hu0 hP1
    linarith
  -- square roots
  set X := ε ^ 2 + q - δ with hX
  have hX9 : 9 / 100 ≤ X := by rw [hX]; linarith [sq_nonneg ε]
  have hsX : 3 / 10 ≤ √X := by
    rw [show (3 / 10 : ℝ) = √((3 / 10) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by linarith)
  have hsq : 3 / 10 ≤ √q := by
    rw [show (3 / 10 : ℝ) = √((3 / 10) ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by linarith)
  have hXs : √X ^ 2 = X := sq_sqrt (by linarith)
  have hqs : √q ^ 2 = q := sq_sqrt (by linarith)
  -- the decomposition
  have e : (2 * ε * εD + qD - δD) / (2 * √X) - qD / (2 * √q) =
      (2 * ε * εD - δD) / (2 * √X) + qD * (√q - √X) / (2 * √X * √q) := by
    field_simp; ring
  rw [e]
  have hdiff : |√q - √X| ≤ (δ + ε ^ 2) / (6 / 10) := by
    have h1 : (√q - √X) * (√q + √X) = δ - ε ^ 2 := by
      have : (√q - √X) * (√q + √X) = √q ^ 2 - √X ^ 2 := by ring
      rw [this, hXs, hqs, hX]; ring
    have h2 : |√q - √X| * (√q + √X) = |δ - ε ^ 2| := by
      rw [← h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √q + √X)]
    have h3 : |δ - ε ^ 2| ≤ δ + ε ^ 2 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg ε]
    rw [le_div_iff₀ (by norm_num)]
    have h4 : |√q - √X| * (6 / 10) ≤ |√q - √X| * (√q + √X) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hA1 : |(2 * ε * εD - δD) / (2 * √X)| ≤ 11 * u * w := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * √X), div_le_iff₀ (by linarith)]
    have h1 := abs_sub (2 * ε * εD) δD
    have h2 : |2 * ε * εD| ≤ 2 * (11 / 10 * (a / P)) * (2 * a * w) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hε0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hεu (by norm_num)) hεD' (abs_nonneg _)
        (by positivity)
    have h3 : 2 * (11 / 10 * (a / P)) * (2 * a * w) = 22 / 5 * u * w := by
      rw [hu]; field_simp; ring
    have h4 : 11 * u * w * (2 * (3 / 10)) ≤ 11 * u * w * (2 * √X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [mul_nonneg hu0 hw0]
  have hA2 : |qD * (√q - √X) / (2 * √X * √q)| ≤ 41 * u * w := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * √X * √q),
      div_le_iff₀ (by positivity)]
    have h1 : δ + ε ^ 2 ≤ 221 / 100 * u / P := by
      have : u / P + 121 / 100 * u / P = 221 / 100 * u / P := by ring
      linarith
    have h2 : |√q - √X| ≤ 221 / 100 * u / P / (6 / 10) :=
      hdiff.trans (div_le_div_of_nonneg_right h1 (by norm_num))
    have h3 : |qD| * |√q - √X| ≤ (2 * H) * (221 / 100 * u / P / (6 / 10)) :=
      mul_le_mul hqD h2 (abs_nonneg _) (by positivity)
    have h4 : (2 * H) * (221 / 100 * u / P / (6 / 10)) = 221 / 30 * u * w := by
      rw [hw]; field_simp; ring
    have h5 : 2 * (3 / 10) * (3 / 10) ≤ 2 * √X * √q := by
      have := mul_le_mul hsX hsq (by norm_num) (by linarith)
      linarith
    have h6 : 41 * u * w * (2 * (3 / 10) * (3 / 10)) ≤ 41 * u * w * (2 * √X * √q) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith [mul_nonneg hu0 hw0]
  have h := abs_add_le ((2 * ε * εD - δD) / (2 * √X)) (qD * (√q - √X) / (2 * √X * √q))
  have h1 : 52 * u * w ≤ w := by
    have := mul_le_mul_of_nonneg_right hu1 hw0
    linarith
  linarith

set_option maxHeartbeats 16000000 in
/-- **`hotv3:edgefuel`, derivative part**: along every curve in the regime,
`u₊ - √q₊ + ε₊` is differentiable with `|∂(u₊ - √q₊ + ε₊)| ≤ 2·10⁹H/P`. -/
theorem hot_edge_fuel_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ uD : ℝ, HasDerivAt (fun t =>
        -F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
          √(hotq β (lam t) (s t)) + a t * hotR c₀ β (a t) / (2 * ν * Pstar (a t))) uD t₀ ∧
      |uD| ≤ 2 * 10 ^ 9 * (|a'| + |μ'| + |lam'| + |s'|) / Pstar (a t₀) := by
  obtain ⟨σD, hσ, hσD⟩ := hot_region_sigma ha hμ hl hs hreg hsol 0 le_rfl
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hZb := hreg0.small_Zb
  obtain ⟨haRD, hRD⟩ := hreg0.RD_le a'
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hR0 : 0 < hotR c₀ β (a t₀) := by linarith
  have haa : a t₀ * 1 ≤ a t₀ * (1000 * a t₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hP0 : 0 < Pstar (a t₀) := by linarith
  have hZ : cutZ β = 6 * log β := rfl
  have hZ0 : 0 ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have hqd := hasDerivAt_hotq_curve (β := β) hl hs
  obtain ⟨hq1, hq2⟩ := hotq_bounds (β := β) (by linarith [abs_nonneg C₀, abs_nonneg c₀]) hlam hsab
  have he : (27 / 10 : ℝ) < exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hq0 : 27 / 250 ≤ hotq β (lam t₀) (s t₀) := by linarith
  -- the derivatives
  have hε := (ha.fun_mul hRd).fun_div (hPd.const_mul (2 * ν)) (by positivity)
  have hδ : HasDerivAt (fun t => μ t / (ν * Pstar (a t) ^ 2))
      (μ' / (ν * Pstar (a t₀) ^ 2) - 2 * μ t₀ * (PstarD (a t₀) * a') / (ν * Pstar (a t₀) ^ 3))
      t₀ := by
    have h := hμ.fun_div ((hPd.fun_pow 2).const_mul ν) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hX0 : 0 < (a t₀ * hotR c₀ β (a t₀) / (2 * ν * Pstar (a t₀))) ^ 2 +
      hotq β (lam t₀) (s t₀) - μ t₀ / (ν * Pstar (a t₀) ^ 2) := by
    have h1 : μ t₀ / (ν * Pstar (a t₀) ^ 2) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 ≤ Pstar (a t₀) ^ 2 := by nlinarith
      have h3 : 1 / 2 * 1 ≤ ν * Pstar (a t₀) ^ 2 := mul_le_mul hν1 h2 (by norm_num) hν0.le
      nlinarith
    nlinarith [sq_nonneg (a t₀ * hotR c₀ β (a t₀) / (2 * ν * Pstar (a t₀)))]
  have hS := ((hε.fun_pow 2).fun_add hqd |>.fun_sub hδ).sqrt hX0.ne'
  have hSq := hqd.sqrt (by linarith : hotq β (lam t₀) (s t₀) ≠ 0)
  have hσP := hσ.fun_div hPd hP0.ne'
  have hG := (hS.fun_sub hSq).fun_add hσP
  -- the pieces
  set P₀ := Pstar (a t₀) with hP₀def
  set R₀ := hotR c₀ β (a t₀) with hR₀def
  set a₀ := a t₀ with ha₀def
  set q₀ := hotq β (lam t₀) (s t₀) with hq₀def
  set PD := PstarD a₀ * a' with hPDdef
  set RD := hotRD c₀ β a₀ a' with hRDdef
  set H := |a'| + |μ'| + |lam'| + |s'| with hHdef
  have hH1 : |a'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hH2 : |μ'| ≤ H := by rw [hHdef]; linarith [abs_nonneg a', abs_nonneg lam', abs_nonneg s']
  have hH3 : |lam'| + |s'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg a']
  have hPD : |PD| ≤ P₀ * |a'| := by
    rw [hPDdef, abs_mul, abs_of_pos (PstarD_pos ha0)]
    exact mul_le_mul_of_nonneg_right (PstarD_le (by linarith) (by linarith)) (abs_nonneg _)
  set ε₀ := a₀ * R₀ / (2 * ν * P₀) with hε₀def
  set δ₀ := μ t₀ / (ν * P₀ ^ 2) with hδ₀def
  set εD := ((a' * R₀ + a₀ * RD) * (2 * ν * P₀) - a₀ * R₀ * (2 * ν * PD)) / (2 * ν * P₀) ^ 2
    with hεDdef
  set δD := μ' / (ν * P₀ ^ 2) - 2 * μ t₀ * PD / (ν * P₀ ^ 3) with hδDdef
  set qD := hotqD β (lam t₀) (s t₀) lam' s' with hqDdef
  -- bounds on the pieces
  have hε0 : 0 ≤ ε₀ := by rw [hε₀def]; positivity
  have hεb : ε₀ ≤ 11 / 10 * a₀ / P₀ := by
    rw [hε₀def, div_le_div_iff₀ (by positivity) hP0]
    have h1 : a₀ * R₀ ≤ 11 / 10 * a₀ := by nlinarith
    have h2 : 11 / 10 * a₀ * P₀ ≤ 11 / 10 * a₀ * (2 * ν * P₀) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0.le (by linarith)) (by positivity)
    have h3 : a₀ * R₀ * P₀ ≤ 11 / 10 * a₀ * P₀ := mul_le_mul_of_nonneg_right h1 hP0.le
    linarith
  have hδ0 : 0 ≤ δ₀ := by rw [hδ₀def]; positivity
  have hδb : δ₀ ≤ a₀ / P₀ ^ 2 := by
    rw [hδ₀def, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : μ t₀ ≤ a₀ * ν := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ P₀ ^ 2)
    linarith
  have hεD : |εD| ≤ 2 * a₀ * H / P₀ := by
    have h1 := abs_edge_epsD_le ha5 hR1 hR2 hν1 hP0 hPD haRD (a' := a') (RD := RD)
    have h2 : 2 * a₀ * |a'| / P₀ ≤ 2 * a₀ * H / P₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH1 (by positivity)) hP0.le
    exact h1.trans h2
  have hAZ : hotA β (lam t₀) (s t₀) * (cutZ β + 2) ≤ 1 := by
    have h1 : hotA β (lam t₀) (s t₀) ≤ P₀ ^ 2 * hotA β (lam t₀) (s t₀) / a₀ := by
      rw [le_div_iff₀ ha0]
      have h2 : a₀ ≤ P₀ ^ 2 := by nlinarith
      nlinarith
    have h3 : cutZ β * hotA β (lam t₀) (s t₀) ≤ 1 / 10 ^ 20 := by
      have := mul_le_mul_of_nonneg_left h1 hZ0
      linarith
    nlinarith
  have hqD : |qD| ≤ 2 * H := by
    have := abs_hotqD_le (β := β) (lam' := lam') (s' := s') hlam hsab hZ0 hAZ
    linarith
  have hδD : |δD| ≤ 2 * a₀ * H / P₀ ^ 2 :=
    abs_deltaD_le ha5 hμ0.le hμa hν1 hP0 hPD hH1 hH2
  have hsq := sqrt_edge_bound hq0 hP0 (by linarith) hP2 hε0 hεb hδ0 hδb hεD hqD hδD
  -- the identity
  have heq : (fun t => -F' t (hotR c₀ β (a t)) / (Pstar (a t) * F t (hotR c₀ β (a t))) -
        √(hotq β (lam t) (s t)) + a t * hotR c₀ β (a t) / (2 * ν * Pstar (a t))) =ᶠ[𝓝 t₀]
      fun t => (√((a t * hotR c₀ β (a t) / (2 * ν * Pstar (a t))) ^ 2 + hotq β (lam t) (s t) -
          μ t / (ν * Pstar (a t) ^ 2)) - √(hotq β (lam t) (s t))) +
        (hotRhoY (F t) (F' t) (hotR c₀ β (a t)) 0 -
          rhoR ν (a t) (μ t) (fun x => exp (V t x)) (hotR c₀ β (a t) + 0)) / Pstar (a t) := by
    filter_upwards [hsol] with t ht
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := ht
    simp only [hotRhoY, add_zero]
    rw [h11]
    ring
  refine ⟨_, hG.congr_of_eventuallyEq heq, ?_⟩
  -- the bound
  have hσ0 : |hotRhoY (F t₀) (F' t₀) R₀ 0 -
      rhoR ν a₀ (μ t₀) (fun x => exp (V t₀ x)) (R₀ + 0)| ≤ 6 := by
    obtain ⟨-, -, -, -, h5, -⟩ := hS0
    have h := h5 (R₀ + 0) (by linarith)
    simp only [hotRhoY]
    have h2 : 6 / (R₀ + 0) ≤ 6 := by rw [add_zero]; exact div_le_self (by norm_num) hR1
    linarith
  have hσD' : |σD| / P₀ ≤ 10 ^ 9 * H / P₀ := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have h1 : 10 ^ 9 * H / (R₀ + 0) ≤ 10 ^ 9 * H := by
      rw [add_zero]; exact div_le_self (by positivity) hR1
    linarith
  set σ₀ := hotRhoY (F t₀) (F' t₀) R₀ 0 - rhoR ν a₀ (μ t₀) (fun x => exp (V t₀ x)) (R₀ + 0)
    with hσ₀def
  have hσterm : |(σD * P₀ - σ₀ * PD) / P₀ ^ 2| ≤ (10 ^ 9 + 6) * H / P₀ := by
    have e : (σD * P₀ - σ₀ * PD) / P₀ ^ 2 = σD / P₀ - σ₀ * (PD / P₀) / P₀ := by
      field_simp
    rw [e]
    have h1 := abs_sub (σD / P₀) (σ₀ * (PD / P₀) / P₀)
    have h2 : |σD / P₀| ≤ 10 ^ 9 * H / P₀ := by rw [abs_div, abs_of_pos hP0]; exact hσD'
    have h3 : |σ₀ * (PD / P₀) / P₀| ≤ 6 * H / P₀ := by
      rw [abs_div, abs_of_pos hP0]
      apply div_le_div_of_nonneg_right _ hP0.le
      rw [abs_mul, abs_div, abs_of_pos hP0]
      have h4 : |PD| / P₀ ≤ H := by
        rw [div_le_iff₀ hP0]
        have := mul_le_mul_of_nonneg_left hH1 hP0.le
        linarith
      exact mul_le_mul hσ0 h4 (by positivity) (by norm_num)
    have e2 : (10 ^ 9 + 6) * H / P₀ = 10 ^ 9 * H / P₀ + 6 * H / P₀ := by ring
    linarith
  have hfin : |(↑2 * ε₀ ^ (2 - 1) * εD + qD - δD) / (2 * √(ε₀ ^ 2 + q₀ - δ₀)) -
      qD / (2 * √q₀)| ≤ H / P₀ := by
    have e : (↑2 : ℝ) * ε₀ ^ (2 - 1) * εD = 2 * ε₀ * εD := by norm_num
    rw [e]; exact hsq
  have h1 := abs_add_le ((↑2 * ε₀ ^ (2 - 1) * εD + qD - δD) / (2 * √(ε₀ ^ 2 + q₀ - δ₀)) -
      qD / (2 * √q₀)) ((σD * P₀ - σ₀ * PD) / P₀ ^ 2)
  have e3 : 2 * 10 ^ 9 * H / P₀ = H / P₀ + (10 ^ 9 + 6) * H / P₀ + (10 ^ 9 - 7) * H / P₀ := by
    ring
  have h4 : 0 ≤ (10 ^ 9 - 7) * H / P₀ := by
    apply div_nonneg _ hP0.le
    apply mul_nonneg (by norm_num)
    rw [hHdef]; positivity
  linarith

/-! ### The centroid -/

/-- A uniformly differentiable family with a weight `w ≥ 1` gives the unweighted family. -/
lemma UDeriv.of_weight {ι : Type*} {s : Set ι} {f : ι → ℝ → ℝ} {f' w : ι → ℝ} {r₀ : ℝ}
    (h : UDeriv s (fun x r => w x * f x r) (fun x => w x * f' x) r₀) (hw : ∀ x ∈ s, 1 ≤ w x) :
    UDeriv s f f' r₀ := by
  intro c hc
  filter_upwards [h c hc] with r hr x hx
  have h1 := hr x hx
  have e : w x * f x r - w x * f x r₀ - (r - r₀) * (w x * f' x) =
      w x * (f x r - f x r₀ - (r - r₀) * f' x) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith [hw x hx])] at h1
  have h2 : |f x r - f x r₀ - (r - r₀) * f' x| ≤ w x * |f x r - f x r₀ - (r - r₀) * f' x| :=
    le_mul_of_one_le_left (abs_nonneg _) (hw x hx)
  linarith

/-- Multiplication by a bounded function of the index. -/
lemma UDeriv.mul_index {ι : Type*} {s : Set ι} {f : ι → ℝ → ℝ} {f' k : ι → ℝ} {r₀ K : ℝ}
    (h : UDeriv s f f' r₀) (hK : 0 < K) (hk : ∀ x ∈ s, |k x| ≤ K) :
    UDeriv s (fun x r => k x * f x r) (fun x => k x * f' x) r₀ := by
  intro c hc
  filter_upwards [h (c / K) (by positivity)] with r hr x hx
  have h1 := hr x hx
  have e : k x * f x r - k x * f x r₀ - (r - r₀) * (k x * f' x) =
      k x * (f x r - f x r₀ - (r - r₀) * f' x) := by ring
  rw [e, abs_mul]
  calc |k x| * |f x r - f x r₀ - (r - r₀) * f' x| ≤ K * (c / K * |r - r₀|) :=
        mul_le_mul (hk x hx) h1 (abs_nonneg _) hK.le
    _ = c * |r - r₀| := by field_simp

/-- **Differentiation along a moving index**: if `f(x, t)` is uniformly differentiable in `t`
with a derivative `f'` continuous at `ℓ(t₀)`, and `f(·, t₀)` is differentiable at `ℓ(t₀)`, then
`t ↦ f(ℓ(t), t)` is differentiable with derivative `f'(ℓ(t₀)) + ∂ₓf(ℓ(t₀), t₀)ℓ'`. -/
lemma UDeriv.hasDerivAt_curve {s : Set ℝ} {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {t₀ : ℝ}
    {ℓ : ℝ → ℝ} {ℓ' g₀ : ℝ} (h : UDeriv s f f' t₀) (hℓ : HasDerivAt ℓ ℓ' t₀)
    (hℓs : ∀ᶠ t in 𝓝 t₀, ℓ t ∈ s) (hf' : ContinuousWithinAt f' s (ℓ t₀))
    (hg : HasDerivAt (fun y => f y t₀) g₀ (ℓ t₀)) :
    HasDerivAt (fun t => f (ℓ t) t) (f' (ℓ t₀) + g₀ * ℓ') t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  have e1 := h (c / 3) hc3
  have hT : Tendsto (fun t => f' (ℓ t)) (𝓝 t₀) (𝓝 (f' (ℓ t₀))) :=
    hf'.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hℓ.continuousAt.tendsto, hℓs⟩)
  have e2 : ∀ᶠ t in 𝓝 t₀, |f' (ℓ t) - f' (ℓ t₀)| < c / 3 := by
    have := Metric.tendsto_nhds.1 hT (c / 3) hc3
    filter_upwards [this] with t ht
    rwa [Real.dist_eq] at ht
  have hcomp := hg.comp t₀ hℓ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hcomp
  have e3 := hcomp hc3
  filter_upwards [e1, e2, e3, hℓs] with t h1 h2 h3 h4
  have h1' := h1 (ℓ t) h4
  simp only [Real.norm_eq_abs, smul_eq_mul, Function.comp_apply] at h3 ⊢
  have e : f (ℓ t) t - f (ℓ t₀) t₀ - (t - t₀) * (f' (ℓ t₀) + g₀ * ℓ') =
      (f (ℓ t) t - f (ℓ t) t₀ - (t - t₀) * f' (ℓ t)) + (t - t₀) * (f' (ℓ t) - f' (ℓ t₀)) +
      (f (ℓ t) t₀ - f (ℓ t₀) t₀ - (t - t₀) * (g₀ * ℓ')) := by ring
  rw [e]
  have h5 : |(t - t₀) * (f' (ℓ t) - f' (ℓ t₀))| ≤ c / 3 * |t - t₀| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  have h6 := abs_add_le ((f (ℓ t) t - f (ℓ t) t₀ - (t - t₀) * f' (ℓ t)) +
    (t - t₀) * (f' (ℓ t) - f' (ℓ t₀))) (f (ℓ t) t₀ - f (ℓ t₀) t₀ - (t - t₀) * (g₀ * ℓ'))
  have h7 := abs_add_le (f (ℓ t) t - f (ℓ t) t₀ - (t - t₀) * f' (ℓ t))
    ((t - t₀) * (f' (ℓ t) - f' (ℓ t₀)))
  linarith

lemma integral_exp_neg_le {κ L : ℝ} (hκ : 0 < κ) :
    ∫ y in (0 : ℝ)..L, exp (-(κ * y)) ≤ 1 / κ := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun y => -exp (-(κ * y)) / κ) (exp (-(κ * y))) y := by
    intro y _
    have h := ((((hasDerivAt_id' y).const_mul κ).fun_neg).exp.fun_neg).div_const κ
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => exp (-(κ * y))).intervalIntegrable _ _)]
  have h1 : 0 < exp (-(κ * L)) / κ := div_pos (exp_pos _) hκ
  have e : -exp (-(κ * L)) / κ - -exp (-(κ * 0)) / κ = 1 / κ - exp (-(κ * L)) / κ := by
    simp only [mul_zero, neg_zero, exp_zero]; ring
  rw [e]; linarith

lemma integral_mul_exp_neg_le {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∫ y in (0 : ℝ)..L, y * exp (-(κ * y)) ≤ 1 / κ ^ 2 := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt (fun y => -(y / κ + 1 / κ ^ 2) * exp (-(κ * y)))
      (y * exp (-(κ * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -(y / κ + 1 / κ ^ 2)) (-(1 / κ)) y :=
      (((hasDerivAt_id' y).div_const κ).add_const (1 / κ ^ 2)).neg
    have h2 := ((hasDerivAt_id' y).const_mul κ).fun_neg.exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => y * exp (-(κ * y))).intervalIntegrable _ _)]
  have h1 : 0 ≤ (L / κ + 1 / κ ^ 2) * exp (-(κ * L)) := by positivity
  have e : -(L / κ + 1 / κ ^ 2) * exp (-(κ * L)) - -(0 / κ + 1 / κ ^ 2) * exp (-(κ * 0)) =
      1 / κ ^ 2 - (L / κ + 1 / κ ^ 2) * exp (-(κ * L)) := by
    simp only [mul_zero, neg_zero, exp_zero, zero_div, zero_add]; ring
  rw [e]; linarith

/-- The integral of the reaction derivative: `|∫₀^ℓ g| ≤ 2.43·10⁶PAZH` when
`|g(y)| ≤ 6P²Ae^{-Py/20}((Z + 8)H + 1009PZHy)`. -/
lemma centroid_deriv_int_le {g : ℝ → ℝ} {P A Z H ℓ : ℝ} (hP : 0 < P) (hA : 0 ≤ A)
    (hZ : 160 ≤ Z) (hH : 0 ≤ H) (hℓ0 : 0 ≤ ℓ) (hg : ContinuousOn g (Icc 0 ℓ))
    (hgb : ∀ y ∈ Icc 0 ℓ, |g y| ≤
      6 * P ^ 2 * A * exp (-(P / 20 * y)) * ((Z + 8) * H + 1009 * P * Z * H * y)) :
    |∫ y in (0 : ℝ)..ℓ, g y| ≤ 2430000 * P * A * Z * H := by
  have hκ : 0 < P / 20 := by positivity
  have hc1 : Continuous fun y : ℝ => exp (-(P / 20 * y)) := by fun_prop
  have hc2 : Continuous fun y : ℝ => y * exp (-(P / 20 * y)) := by fun_prop
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := g) (μ := volume) hℓ0
  have h2 : ∫ y in (0 : ℝ)..ℓ, |g y| ≤ ∫ y in (0 : ℝ)..ℓ,
      (6 * P ^ 2 * A * ((Z + 8) * H) * exp (-(P / 20 * y)) +
        6 * P ^ 2 * A * (1009 * P * Z * H) * (y * exp (-(P / 20 * y)))) := by
    refine intervalIntegral.integral_mono_on hℓ0 (hg.abs.intervalIntegrable_of_Icc hℓ0)
      (((hc1.const_mul _).add (hc2.const_mul _)).intervalIntegrable _ _) fun y hy => ?_
    have := hgb y hy
    have e : 6 * P ^ 2 * A * exp (-(P / 20 * y)) * ((Z + 8) * H + 1009 * P * Z * H * y) =
        6 * P ^ 2 * A * ((Z + 8) * H) * exp (-(P / 20 * y)) +
          6 * P ^ 2 * A * (1009 * P * Z * H) * (y * exp (-(P / 20 * y))) := by ring
    linarith
  rw [intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  have h3 := integral_exp_neg_le (L := ℓ) hκ
  have h4 := integral_mul_exp_neg_le hκ hℓ0
  have h5 : 6 * P ^ 2 * A * ((Z + 8) * H) * ∫ y in (0 : ℝ)..ℓ, exp (-(P / 20 * y)) ≤
      6 * P ^ 2 * A * ((Z + 8) * H) * (1 / (P / 20)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : 6 * P ^ 2 * A * (1009 * P * Z * H) * ∫ y in (0 : ℝ)..ℓ, y * exp (-(P / 20 * y)) ≤
      6 * P ^ 2 * A * (1009 * P * Z * H) * (1 / (P / 20) ^ 2) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have e1 : 6 * P ^ 2 * A * ((Z + 8) * H) * (1 / (P / 20)) = 120 * P * A * ((Z + 8) * H) := by
    field_simp; ring
  have e2 : 6 * P ^ 2 * A * (1009 * P * Z * H) * (1 / (P / 20) ^ 2) = 2421600 * P * A * Z * H := by
    field_simp; ring
  have h7 : 120 * P * A * ((Z + 8) * H) ≤ 8400 * P * A * Z * H := by
    have : 0 ≤ P * A * H := by positivity
    nlinarith
  linarith

/-- The centroid integral in the `y` coordinate. -/
lemma centroid_y_form {R : ℝ} {h r : ℝ → ℝ} (hR : R ≤ 2) (hr : ContinuousOn r (Icc 0 (2 - R)))
    (hh : ∀ y ∈ Icc 0 (2 - R), h (R + y) = (R + y - 1) * r y) :
    ∫ x in R..2, h x =
      (R - 1) * (∫ y in (0 : ℝ)..(2 - R), r y) + ∫ y in (0 : ℝ)..(2 - R), y * r y := by
  have h1 := intervalIntegral.integral_comp_add_left h R (a := 0) (b := 2 - R)
  rw [add_zero, show R + (2 - R) = 2 by ring] at h1
  rw [← h1]
  have hl : 0 ≤ 2 - R := by linarith
  rw [intervalIntegral.integral_congr (g := fun y => (R - 1) * r y + y * r y) (fun y hy => by
    rw [uIcc_of_le hl] at hy
    simp only
    rw [hh y hy]; ring)]
  rw [intervalIntegral.integral_add (f := fun y => (R - 1) * r y) (g := fun y => y * r y)
    ((hr.intervalIntegrable_of_Icc hl).const_mul _)
    (((continuousOn_id' _).mul hr).intervalIntegrable_of_Icc hl),
    intervalIntegral.integral_const_mul]

/-- The reaction `e^wf` along the hot half-line. -/
lemma hot_reaction_le {ν a μ c₀ β lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (h : HotRegionSol ν a μ c₀ β lam s f f' w w') (hR1 : 1 ≤ hotR c₀ β a)
    (hR2 : hotR c₀ β a ≤ 11 / 10) (hA1 : hotA β lam s ≤ 1) (hμa : 4 * μ ≤ a) (hμ0 : 0 < μ)
    (ha : 0 < a) :
    (∀ y ∈ Icc (0 : ℝ) 2, 0 < exp (w (hotR c₀ β a + y)) * f (hotR c₀ β a + y) ∧
      exp (w (hotR c₀ β a + y)) * f (hotR c₀ β a + y) ≤ 12 * Pstar a ^ 2) ∧
    (∀ y ∈ Icc (0 : ℝ) (2 - hotR c₀ β a), exp (w (hotR c₀ β a + y)) * f (hotR c₀ β a + y) ≤
      6 * Pstar a ^ 2 * hotA β lam s * exp (-(Pstar a / 20 * y))) := by
  obtain ⟨-, -, -, -, -, -, hE, hfpos, hnear, hfar, -⟩ := h
  have hA0 : 0 < hotA β lam s := innerTheta_pos _
  have hE' : ∀ y ≥ (0 : ℝ), exp (w (hotR c₀ β a + y)) ≤ 6 * Pstar a ^ 2 := by
    intro y hy
    have h1 := (hE (hotR c₀ β a + y) (by linarith)).2
    have h2 : 6 * Pstar a ^ 2 / (hotR c₀ β a + y) ^ 2 ≤ 6 * Pstar a ^ 2 :=
      div_le_self (by positivity) (by nlinarith)
    linarith
  refine ⟨fun y hy => ⟨mul_pos (exp_pos _) (hfpos _ (by linarith [hy.1])), ?_⟩, fun y hy => ?_⟩
  · have hf2 : f (hotR c₀ β a + y) ≤ 2 := by
      rcases le_or_gt (hotR c₀ β a + y) 2 with hx | hx
      · have h1 := hnear (hotR c₀ β a + y) ⟨by linarith [hy.1], hx⟩
        have h2 : exp (-(Pstar a * (hotR c₀ β a + y - hotR c₀ β a) / 20)) ≤ 1 := by
          rw [exp_le_one_iff]
          have := hy.1
          have : 0 ≤ Pstar a := (Pstar_pos ha).le
          have : 0 ≤ Pstar a * (hotR c₀ β a + y - hotR c₀ β a) := by nlinarith
          linarith
        have h3 : hotA β lam s * exp (-(Pstar a * (hotR c₀ β a + y - hotR c₀ β a) / 20)) ≤ 1 := by
          have := mul_le_mul hA1 h2 (exp_pos _).le zero_le_one
          linarith
        linarith
      · have h1 := hfar (hotR c₀ β a + y) hx.le
        have h2 : exp (-(Pstar a / 25)) ≤ 1 := by
          rw [exp_le_one_iff]; have := Pstar_pos ha; linarith
        have h3 : ((hotR c₀ β a + y) / 2) ^ (μ / a) ≤ (hotR c₀ β a + y) / 2 := by
          have h4 : ((hotR c₀ β a + y) / 2) ^ (μ / a) ≤ ((hotR c₀ β a + y) / 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by
              rw [div_le_one ha]; linarith)
          rwa [Real.rpow_one] at h4
        have h5 : hotA β lam s * exp (-(Pstar a / 25)) ≤ 1 := by
          have := mul_le_mul hA1 h2 (exp_pos _).le zero_le_one
          linarith
        have h6 : hotA β lam s * exp (-(Pstar a / 25)) * ((hotR c₀ β a + y) / 2) ^ (μ / a) ≤
            1 * ((hotR c₀ β a + y) / 2) :=
          mul_le_mul h5 h3 (by positivity) zero_le_one
        linarith [hy.2]
    have h1 := hE' y hy.1
    have h2 := mul_le_mul h1 hf2 (hfpos _ (by linarith [hy.1])).le (by positivity)
    linarith
  · have hx : hotR c₀ β a + y ∈ Icc (hotR c₀ β a) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := hnear _ hx
    have e : -(Pstar a * (hotR c₀ β a + y - hotR c₀ β a) / 20) = -(Pstar a / 20 * y) := by ring
    rw [e] at h1
    have h2 := hE' y hy.1
    have h3 := mul_le_mul h2 h1 (hfpos _ hx.1).le (by positivity)
    linarith

/-- The final arithmetic of the centroid bound. -/
lemma centroid_final_bound {ν RD I₁ J₁ J₂ e R₀ ℓ₀ P A Z H : ℝ} (hν : 1 / 2 ≤ ν) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hRD : |RD| ≤ 2 * Z * H / P) (hI0 : 0 ≤ I₁)
    (hI : I₁ ≤ 120 * P * A) (hJ₁ : |J₁| ≤ 2430000 * P * A * Z * H)
    (hJ₂ : |J₂| ≤ 2430000 * P * A * Z * H) (he0 : 0 ≤ e) (he : e ≤ 6 * P ^ 2 * A)
    (hR0 : 0 ≤ R₀ - 1) (hR1 : R₀ - 1 ≤ 1 / 10) (hℓ0 : 0 ≤ ℓ₀) (hℓ1 : ℓ₀ ≤ 1) :
    |1 / ν * ((RD * I₁ + (R₀ - 1) * (J₁ + e * -RD)) + (J₂ + ℓ₀ * e * -RD))| ≤
      10 ^ 7 * Z * P * A * H := by
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  set B := P * A * Z * H with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : |RD| * I₁ ≤ 240 * B := by
    have h2 : |RD| * I₁ ≤ 2 * Z * H / P * (120 * P * A) :=
      mul_le_mul hRD hI hI0 (by positivity)
    have e1 : 2 * Z * H / P * (120 * P * A) = 240 * (Z * H * A) := by field_simp; ring
    have h3 : Z * H * A ≤ B := by
      rw [hB]
      have : Z * H * A * 1 ≤ Z * H * A * P := mul_le_mul_of_nonneg_left hP (by positivity)
      nlinarith
    linarith
  have h4 : e * |RD| ≤ 12 * B := by
    have h5 : e * |RD| ≤ 6 * P ^ 2 * A * (2 * Z * H / P) :=
      mul_le_mul he hRD (abs_nonneg _) (by positivity)
    have e1 : 6 * P ^ 2 * A * (2 * Z * H / P) = 12 * B := by rw [hB]; field_simp; ring
    linarith
  have h6 : |(R₀ - 1) * (J₁ + e * -RD)| ≤ 1 / 10 * (2430012 * B) := by
    rw [abs_mul, abs_of_nonneg hR0]
    have h7 : |J₁ + e * -RD| ≤ 2430012 * B := by
      have := abs_add_le J₁ (e * -RD)
      rw [abs_mul, abs_neg, abs_of_nonneg he0] at this
      rw [hB] at h4 ⊢; linarith
    exact mul_le_mul hR1 h7 (abs_nonneg _) (by norm_num)
  have h8 : |J₂ + ℓ₀ * e * -RD| ≤ 2430012 * B := by
    have := abs_add_le J₂ (ℓ₀ * e * -RD)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg he0, abs_of_nonneg hℓ0] at this
    have h9 : ℓ₀ * e * |RD| ≤ e * |RD| := by
      have := mul_le_mul_of_nonneg_right hℓ1 (by positivity : 0 ≤ e * |RD|)
      linarith
    rw [hB] at h4 ⊢; linarith
  have h10 : |RD * I₁| ≤ 240 * B := by rw [abs_mul, abs_of_nonneg hI0]; exact h1
  have h11 := abs_add_le (RD * I₁) ((R₀ - 1) * (J₁ + e * -RD))
  have h12 := abs_add_le (RD * I₁ + (R₀ - 1) * (J₁ + e * -RD)) (J₂ + ℓ₀ * e * -RD)
  rw [abs_mul, abs_div, abs_one, abs_of_pos hν0]
  have h13 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have h14 : |RD * I₁ + (R₀ - 1) * (J₁ + e * -RD) + (J₂ + ℓ₀ * e * -RD)| ≤ 2673264 * B := by
    linarith
  have e2 : 10 ^ 7 * Z * P * A * H = 10 ^ 7 * B := by rw [hB]; ring
  rw [e2]
  calc 1 / ν * |RD * I₁ + (R₀ - 1) * (J₁ + e * -RD) + (J₂ + ℓ₀ * e * -RD)| ≤
        2 * (2673264 * B) := mul_le_mul h13 h14 (abs_nonneg _) (by norm_num)
    _ ≤ 10 ^ 7 * B := by nlinarith

set_option maxHeartbeats 64000000 in
/-- **`hotv3:centroid`**: along every curve `t ↦ (a, μ, λ, s)` differentiable at `t₀` in the
regime, the hot contribution to the centroid `H₊ = L∫_R^2(x - 1)e^wf dx` (`L = 1/ν`) of every
family of hot solutions is differentiable at `t₀`, with `|∂H₊| ≤ 10⁷ZPAH`,
`H = |a'| + |μ'| + |λ'| + |s'|`. -/
theorem hot_centroid_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∃ HD : ℝ, HasDerivAt (fun t => 1 / ν * ∫ x in hotR c₀ β (a t)..2,
        (x - 1) * exp (V t x) * F t x) HD t₀ ∧
      |HD| ≤ 10 ^ 7 * cutZ β * Pstar (a t₀) * hotA β (lam t₀) (s t₀) *
        (|a'| + |μ'| + |lam'| + |s'|) := by
  obtain ⟨ρD, τD, hUτ, hUρ, hτDb, hρDb, hC, hWDb⟩ := hot_region_C1 ha hμ hl hs hreg hsol
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hZb := hreg0.small_Zb
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hlam0 : 0 < lam t₀ := by have := (abs_le.mp hlam).1; linarith
  have haa : a t₀ * 1 ≤ a t₀ * (1000 * a t₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hP0 : 0 < Pstar (a t₀) := by linarith
  have hZ : cutZ β = 6 * log β := rfl
  have hZ0 : 360000 ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hAd := hasDerivAt_hotA_curve (β := β) hl hs
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t := hreg.mono fun t ht => by
    obtain ⟨-, -, h, -⟩ := ht.facts; linarith
  have hR1e : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t) := hreg.mono fun t ht => by
    obtain ⟨-, -, -, -, h, -⟩ := ht.facts; exact h
  have hW := ud_freeW (c₀ := c₀) (β := β) hν0 ha ha1 hl hs hlam0 hR1e
  -- the system near `t₀`
  have hsysE : ∀ᶠ t in 𝓝 t₀, (∀ u ≥ (0 : ℝ), V t (hotR c₀ β (a t) + u) =
      hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) u +
        ∫ v in (0 : ℝ)..u, hotTauY (a t) (V' t) (hotR c₀ β (a t)) v) ∧
      (∀ u ≥ (0 : ℝ), F t (hotR c₀ β (a t) + u) = exp (log (hotA β (lam t) (s t)) -
        ∫ v in (0 : ℝ)..u, hotRhoY (F t) (F' t) (hotR c₀ β (a t)) v)) ∧
      ContinuousOn (hotTauY (a t) (V' t) (hotR c₀ β (a t))) (Ici 0) ∧
      ContinuousOn (hotRhoY (F t) (F' t) (hotR c₀ β (a t))) (Ici 0) := by
    filter_upwards [hreg, hsol] with t hrt hst
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    obtain ⟨hsys, hfR, hwR, -, -, -, -, hfpos, -⟩ := hst
    obtain ⟨e1, e2, d1, d2⟩ := hot_y_system hν0 (by linarith) hsys hfR hwR hfpos
    exact ⟨e1, e2, continuousOn_of_hasDerivAt_Ici d2, continuousOn_of_hasDerivAt_Ici d1⟩
  -- the exponent `Φ = W + ∫τ + log A - ∫ρ`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ → ℝ, Φ = fun y t =>
      hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y +
        (∫ u in (0 : ℝ)..y, hotTauY (a t) (V' t) (hotR c₀ β (a t)) u) +
        (log (hotA β (lam t) (s t)) -
          ∫ u in (0 : ℝ)..y, hotRhoY (F t) (F' t) (hotR c₀ β (a t)) u) := ⟨_, rfl⟩
  have hΦexp : ∀ᶠ t in 𝓝 t₀, ∀ y ≥ (0 : ℝ),
      exp (Φ y t) = exp (V t (hotR c₀ β (a t) + y)) * F t (hotR c₀ β (a t) + y) := by
    filter_upwards [hsysE] with t ht y hy
    rw [ht.1 y hy, ht.2.1 y hy, hΦdef, ← exp_add]
  have hΦc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun y => Φ y t) (Icc 0 2) := by
    filter_upwards [hsysE, hreg] with t ht hrt
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    have hu : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 2)
      (f := hotTauY (a t) (V' t) (hotR c₀ β (a t)))
      (by rw [hu]; exact (ht.2.2.1.mono Icc_subset_Ici_self).integrableOn_Icc)
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 2)
      (f := hotRhoY (F t) (F' t) (hotR c₀ β (a t)))
      (by rw [hu]; exact (ht.2.2.2.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [hu] at h1 h2
    rw [hΦdef]
    exact (((continuous_hotWY (by linarith) _ _).continuousOn.add h1).add
      (continuousOn_const.sub h2))
  -- names
  set a₀ := a t₀ with ha₀def
  set R₀ := hotR c₀ β a₀ with hR₀def
  set P₀ := Pstar a₀ with hP₀def
  set A₀ := hotA β (lam t₀) (s t₀) with hA₀def
  set RD := hotRD c₀ β a₀ a' with hRDdef
  set AD := hotAD β (lam t₀) (s t₀) lam' s' with hADdef
  set H := |a'| + |μ'| + |lam'| + |s'| with hHdef
  set Z := cutZ β with hZdef
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have ha'H : |a'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hls : |lam'| + |s'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg a']
  set WD : ℝ → ℝ := fun y => hotwpD β a₀ (lam t₀) (s t₀) a' lam' s' +
    (hotGD a₀ R₀ a' RD y - hotGD a₀ R₀ a' RD 0) with hWDdef
  -- `|τD| ≤ H`, `|ρD| ≤ 1009PZH`
  have hτD1 : ∀ u ≥ (0 : ℝ), |τD u| ≤ H := by
    intro u hu
    have h1 := hτDb u hu
    have h2 : 10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H ≤ H := by
      have h3 : 10 ^ 10 * (Z * (P₀ ^ 2 * A₀ / a₀)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hZb (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
        have h4 : (10 : ℝ) ^ 10 * (1 / 10 ^ 20) ≤ 1 := by norm_num
        linarith
      have e : 10 ^ 10 * Z * (P₀ ^ 2 * A₀ / a₀) * H = 10 ^ 10 * (Z * (P₀ ^ 2 * A₀ / a₀)) * H := by
        ring
      rw [e]; exact mul_le_of_le_one_left hH0 h3
    have h5 : |τD u| ≤ (R₀ + u) ^ 2 * |τD u| :=
      le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
    linarith
  have hρD1 : ∀ u ≥ (0 : ℝ), |ρD u| ≤ 1009 * P₀ * Z * H := by
    intro u hu
    have h1 := hρDb u hu
    have h5 : |ρD u| ≤ (R₀ + u) * |ρD u| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    linarith
  have hcτD : ContinuousOn τD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hτD
  have hcρD : ContinuousOn ρD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hρD
  have hAD : |AD / A₀| ≤ (Z + 2) * H := by
    rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have h1 := abs_hotAD_le (β := β) (lam' := lam') (s' := s') hlam hsab (by linarith)
    have h2 : A₀ * (Z + 2) * (|lam'| + |s'|) ≤ A₀ * (Z + 2) * H :=
      mul_le_mul_of_nonneg_left hls (by positivity)
    linarith
  -- the derivative of the exponent
  obtain ⟨ΦD, hΦDdef⟩ : ∃ ΦD : ℝ → ℝ, ΦD = fun y => WD y + (∫ u in (0 : ℝ)..y, τD u) +
      (AD / A₀ - ∫ u in (0 : ℝ)..y, ρD u) := ⟨_, rfl⟩
  have hΦDb : ∀ y ∈ Icc (0 : ℝ) 2,
      |ΦD y| ≤ (Z + 7) * H + H * y + 1009 * P₀ * Z * H * y := by
    intro y hy
    rw [hΦDdef]
    have h1 : |WD y| ≤ 5 * H := hWDb y hy.1
    have h2 : |∫ u in (0 : ℝ)..y, τD u| ≤ H * y := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := H)
        (f := τD) (fun u hu => by
          rw [uIoc_of_le hy.1] at hu
          rw [Real.norm_eq_abs]; exact hτD1 u hu.1.le)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at this
    have h3 : |∫ u in (0 : ℝ)..y, ρD u| ≤ 1009 * P₀ * Z * H * y := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
        (C := 1009 * P₀ * Z * H) (f := ρD) (fun u hu => by
          rw [uIoc_of_le hy.1] at hu
          rw [Real.norm_eq_abs]; exact hρD1 u hu.1.le)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at this
    have h4 := abs_add_le (WD y + ∫ u in (0 : ℝ)..y, τD u) (AD / A₀ - ∫ u in (0 : ℝ)..y, ρD u)
    have h5 := abs_add_le (WD y) (∫ u in (0 : ℝ)..y, τD u)
    have h6 := abs_sub (AD / A₀) (∫ u in (0 : ℝ)..y, ρD u)
    linarith
  -- uniform differentiability of the exponent on `[0, 2]`
  have hτw := UDeriv.of_weight (w := fun y => (R₀ + y) ^ 2)
    (f := fun y t => hotTauY (a t) (V' t) (hotR c₀ β (a t)) y) hUτ
    (fun y hy => by have : (0 : ℝ) ≤ y := hy; nlinarith)
  have hρw := UDeriv.of_weight (w := fun y => R₀ + y)
    (f := fun y t => hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y) hUρ
    (fun y hy => by have : (0 : ℝ) ≤ y := hy; linarith)
  have hτI := UDeriv.integral zero_le_two (hτw.mono Icc_subset_Ici_self)
    (hsysE.mono fun t ht => ht.2.2.1.mono Icc_subset_Ici_self) (hcτD.mono Icc_subset_Ici_self)
  have hρI := UDeriv.integral zero_le_two (hρw.mono Icc_subset_Ici_self)
    (hsysE.mono fun t ht => ht.2.2.2.mono Icc_subset_Ici_self) (hcρD.mono Icc_subset_Ici_self)
  have hlA := UDeriv.of_hasDerivAt (s := Icc (0 : ℝ) 2) (hAd.log hA0.ne')
  have hΦU : UDeriv (Icc (0 : ℝ) 2) Φ ΦD t₀ := by
    have h := ((hW.mono Icc_subset_Ici_self).add hτI).add (hlA.sub hρI)
    rw [hΦdef, hΦDdef]
    exact h
  -- the reaction `r = e^Φ`
  have hPc : ∀ᶠ t in 𝓝 t₀, Pstar (a t) < P₀ + 1 :=
    hPd.continuousAt.tendsto.eventually (gt_mem_nhds (by linarith))
  have hΦM : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ Icc (0 : ℝ) 2, Φ y t ≤ log (12 * (P₀ + 1) ^ 2) := by
    filter_upwards [hΦexp, hreg, hsol, hPc] with t he hrt hst hpt y hy
    obtain ⟨-, -, h5, -, h1, h2, -, h3, h6, h4, -, -⟩ := hrt.facts
    obtain ⟨-, hb⟩ := (hot_reaction_le hst h1 h2 h3 h4 h6 (by linarith)).1 y hy
    rw [← he y hy.1] at hb
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Pstar (a t) ^ 2 ≤ (P₀ + 1) ^ 2 := by
      have := Pstar_pos (by linarith : 0 < a t)
      nlinarith
    linarith
  set KΦ := (Z + 9) * H + 2018 * P₀ * Z * H + 12 * (P₀ + 1) ^ 2 with hKΦ
  have hKΦ0 : 0 ≤ KΦ := by rw [hKΦ]; positivity
  have hr := hΦU.expComp hKΦ0 hΦM (fun y hy => by
      have h1 := hΦDb y hy
      have h2 : H * y ≤ H * 2 := mul_le_mul_of_nonneg_left hy.2 hH0
      have h3 : 1009 * P₀ * Z * H * y ≤ 1009 * P₀ * Z * H * 2 :=
        mul_le_mul_of_nonneg_left hy.2 (by positivity)
      have h4 : 0 ≤ 12 * (P₀ + 1) ^ 2 := by positivity
      rw [hKΦ]; linarith)
    (by rw [exp_log (by positivity), hKΦ]; have : 0 ≤ (Z + 9) * H + 2018 * P₀ * Z * H := by
          positivity
        linarith)
  have hrc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun y => exp (Φ y t)) (Icc 0 2) :=
    hΦc.mono fun t ht => ht.rexp
  have hr'c : ContinuousOn (fun y => exp (Φ y t₀) * ΦD y) (Icc 0 2) := hr.continuousOn hrc
  have hry := hr.mul_index (k := fun y => y) (K := 2) two_pos
    (fun y hy => by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
  have hryc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun y => y * exp (Φ y t)) (Icc 0 2) :=
    hrc.mono fun t ht => (continuousOn_id' _).mul ht
  have hry'c : ContinuousOn (fun y => y * (exp (Φ y t₀) * ΦD y)) (Icc 0 2) :=
    (continuousOn_id' _).mul hr'c
  have hG1 := UDeriv.integral zero_le_two hr hrc hr'c
  have hG2 := UDeriv.integral zero_le_two hry hryc hry'c
  -- the moving upper limit `ℓ = 2 - R`
  have hℓ : HasDerivAt (fun t => 2 - hotR c₀ β (a t)) (-RD) t₀ := hRd.const_sub 2
  have hℓs : ∀ᶠ t in 𝓝 t₀, 2 - hotR c₀ β (a t) ∈ Icc (0 : ℝ) 2 := by
    filter_upwards [hreg] with t hrt
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hrt.facts
    exact ⟨by linarith, by linarith⟩
  have hℓ0 : 2 - R₀ ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hu2 : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
  have hrc0 : ContinuousOn (fun y => exp (Φ y t₀)) (Icc 0 2) := hrc.self_of_nhds
  have hcw1 : ContinuousWithinAt (fun x => ∫ u in (0 : ℝ)..x, exp (Φ u t₀) * ΦD u) (Icc 0 2)
      (2 - R₀) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 2)
      (f := fun u => exp (Φ u t₀) * ΦD u) (by rw [hu2]; exact hr'c.integrableOn_Icc)
    rw [hu2] at this
    exact this _ (Ioo_subset_Icc_self hℓ0)
  have hcw2 : ContinuousWithinAt (fun x => ∫ u in (0 : ℝ)..x, u * (exp (Φ u t₀) * ΦD u))
      (Icc 0 2) (2 - R₀) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 2)
      (f := fun u => u * (exp (Φ u t₀) * ΦD u)) (by rw [hu2]; exact hry'c.integrableOn_Icc)
    rw [hu2] at this
    exact this _ (Ioo_subset_Icc_self hℓ0)
  have hg1 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, exp (Φ u t₀)) (exp (Φ (2 - R₀) t₀))
      (2 - R₀) :=
    intervalIntegral.integral_hasDerivAt_right
      ((hrc0.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      (hrc0.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo _ hℓ0)
      (hrc0.continuousAt (Icc_mem_nhds hℓ0.1 hℓ0.2))
  have hryc0 : ContinuousOn (fun y => y * exp (Φ y t₀)) (Icc 0 2) := hryc.self_of_nhds
  have hg2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, u * exp (Φ u t₀))
      ((2 - R₀) * exp (Φ (2 - R₀) t₀)) (2 - R₀) :=
    intervalIntegral.integral_hasDerivAt_right
      ((hryc0.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      (hryc0.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo _ hℓ0)
      (hryc0.continuousAt (Icc_mem_nhds hℓ0.1 hℓ0.2))
  have hD1 : HasDerivAt (fun t => ∫ y in (0 : ℝ)..(2 - hotR c₀ β (a t)), exp (Φ y t))
      ((∫ u in (0 : ℝ)..(2 - R₀), exp (Φ u t₀) * ΦD u) + exp (Φ (2 - R₀) t₀) * -RD) t₀ :=
    hG1.hasDerivAt_curve hℓ hℓs hcw1 hg1
  have hD2 : HasDerivAt (fun t => ∫ y in (0 : ℝ)..(2 - hotR c₀ β (a t)), y * exp (Φ y t))
      ((∫ u in (0 : ℝ)..(2 - R₀), u * (exp (Φ u t₀) * ΦD u)) +
        (2 - R₀) * exp (Φ (2 - R₀) t₀) * -RD) t₀ :=
    hG2.hasDerivAt_curve hℓ hℓs hcw2 hg2
  have hHd := (((hRd.sub_const 1).mul hD1).add hD2).const_mul (1 / ν)
  -- the identity
  have heq : (fun t => 1 / ν * ∫ x in hotR c₀ β (a t)..2, (x - 1) * exp (V t x) * F t x) =ᶠ[𝓝 t₀]
      fun t => 1 / ν * ((hotR c₀ β (a t) - 1) *
          (∫ y in (0 : ℝ)..(2 - hotR c₀ β (a t)), exp (Φ y t)) +
        ∫ y in (0 : ℝ)..(2 - hotR c₀ β (a t)), y * exp (Φ y t)) := by
    filter_upwards [hreg, hΦexp, hrc] with t hrt he hct
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hrt.facts
    rw [centroid_y_form (h := fun x => (x - 1) * exp (V t x) * F t x) (by linarith)
      (hct.mono (Icc_subset_Icc le_rfl (by linarith))) (fun y hy => by
        show (hotR c₀ β (a t) + y - 1) * exp (V t (hotR c₀ β (a t) + y)) *
          F t (hotR c₀ β (a t) + y) = (hotR c₀ β (a t) + y - 1) * exp (Φ y t)
        rw [he y hy.1]; ring)]
  refine ⟨_, hHd.congr_of_eventuallyEq heq, ?_⟩
  -- the bound
  have hreac := hot_reaction_le hS0 hR1 hR2 hA1 hμa hμ0 ha0
  have hrb : ∀ y ∈ Icc (0 : ℝ) (2 - R₀), 0 < exp (Φ y t₀) ∧
      exp (Φ y t₀) ≤ 6 * P₀ ^ 2 * A₀ * exp (-(P₀ / 20 * y)) := by
    intro y hy
    rw [hΦexp.self_of_nhds y hy.1]
    exact ⟨(hreac.1 y ⟨hy.1, by linarith [hy.2]⟩).1, hreac.2 y hy⟩
  have hRDb : |RD| ≤ 2 * Z * H / P₀ := by
    have h := abs_hotRD_le (c₀ := c₀) (β := β) (a := a₀) (a' := a') (by linarith) (by linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ cutZ β)] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ hP0.le
    have h1 : |c₀| ≤ Z := by show |c₀| ≤ 6 * log β; linarith [abs_nonneg C₀]
    have h2 : (Z + |c₀|) * |a'| ≤ (2 * Z) * H :=
      mul_le_mul (by linarith) ha'H (abs_nonneg _) (by linarith)
    linarith
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..(2 - R₀), exp (Φ u t₀) :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => (exp_pos _).le
  have hI : ∫ u in (0 : ℝ)..(2 - R₀), exp (Φ u t₀) ≤ 120 * P₀ * A₀ := by
    have h1 : ∫ u in (0 : ℝ)..(2 - R₀), exp (Φ u t₀) ≤
        ∫ u in (0 : ℝ)..(2 - R₀), 6 * P₀ ^ 2 * A₀ * exp (-(P₀ / 20 * u)) :=
      intervalIntegral.integral_mono_on (by linarith)
        ((hrc0.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          (by linarith))
        ((by fun_prop : Continuous fun u : ℝ => 6 * P₀ ^ 2 * A₀ * exp (-(P₀ / 20 * u))).intervalIntegrable _ _)
        fun u hu => (hrb u hu).2
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := integral_exp_neg_le (L := 2 - R₀) (by positivity : 0 < P₀ / 20)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * P₀ ^ 2 * A₀)
    have e : 6 * P₀ ^ 2 * A₀ * (1 / (P₀ / 20)) = 120 * P₀ * A₀ := by field_simp; ring
    linarith
  have hgb : ∀ y ∈ Icc (0 : ℝ) (2 - R₀), |exp (Φ y t₀) * ΦD y| ≤
      6 * P₀ ^ 2 * A₀ * exp (-(P₀ / 20 * y)) * ((Z + 8) * H + 1009 * P₀ * Z * H * y) := by
    intro y hy
    obtain ⟨hp, hb⟩ := hrb y hy
    have h1 := hΦDb y ⟨hy.1, by linarith [hy.2]⟩
    have h2 : H * y ≤ H := by
      have := mul_le_mul_of_nonneg_left (by linarith [hy.2] : y ≤ 1) hH0
      linarith
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul hb (by linarith) (abs_nonneg _) (by positivity)
  have hJ1 := centroid_deriv_int_le hP0 hA0.le (by linarith) hH0 (by linarith)
    (hr'c.mono (Icc_subset_Icc le_rfl (by linarith))) hgb
  have hJ2 := centroid_deriv_int_le (g := fun y => y * (exp (Φ y t₀) * ΦD y)) (P := P₀)
    (A := A₀) (Z := Z) (H := H) (ℓ := 2 - R₀) hP0 hA0.le
    (by linarith) hH0 (by linarith) (hry'c.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun y hy => by
      have h1 := hgb y hy
      show |y * (exp (Φ y t₀) * ΦD y)| ≤ _
      rw [abs_mul, abs_of_nonneg hy.1]
      have h2 : y * |exp (Φ y t₀) * ΦD y| ≤ 1 * |exp (Φ y t₀) * ΦD y| :=
        mul_le_mul_of_nonneg_right (by linarith [hy.2]) (abs_nonneg _)
      linarith)
  have hℓm : 2 - R₀ ∈ Icc (0 : ℝ) (2 - R₀) := ⟨by linarith, le_rfl⟩
  obtain ⟨he0, he1⟩ := hrb _ hℓm
  have he : exp (Φ (2 - R₀) t₀) ≤ 6 * P₀ ^ 2 * A₀ := by
    have h1 : exp (-(P₀ / 20 * (2 - R₀))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ P₀ / 20 * (2 - R₀) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * P₀ ^ 2 * A₀)
    linarith
  have hfin := centroid_final_bound (ν := ν) (RD := RD) (R₀ := R₀) (ℓ₀ := 2 - R₀) hν1
    (by nlinarith) hA0.le (by linarith) hH0 hRDb hI0 hI hJ1 hJ2 he0.le he (by linarith)
    (by linarith) (by linarith) (by linarith)
  exact hfin

end ThermoBlowup
