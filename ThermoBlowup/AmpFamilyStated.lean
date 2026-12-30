/-
Copyright (c) 2026. All rights reserved.

# Lemma `ampv4:family` as stated for the constructed family

The core estimates of `AmpGCore.lean` on the wider core `0 ≤ x ≤ c/√a` (any fixed `c ≥ 1`):
on `at² ≤ 2c²` the Gaussian factor is `≤ e^{2c²}` and, for large `a`, the core smallness
absorbs it. Hence `|G_u(x) - βν| ≤ (β + 1)x²/16` on `[0, c/√a]`, and equation `ampv4:core`
holds for every fixed `c₀ > 0`. With the operator identities and the norm bounds this gives
Lemma `ampv4:family` as one statement.
-/
import ThermoBlowup.AmpGCore
import ThermoBlowup.AmpNormal

open MeasureTheory Set Filter Topology Metric Real

namespace ThermoBlowup

variable {c : ℝ}


section CoreAbstract

/-- On the core `at² ≤ 2` with `ν ≥ 1/2`: `e^{at²/(2ν)} ≤ e²`. -/
lemma core_exp_le_c {a ν t : ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a) (hat : a * t ^ 2 ≤ 2 * c ^ 2) :
    Real.exp (a / ν * t ^ 2 / 2) ≤ Real.exp (2 * c ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hν0 : 0 < ν := by linarith
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg c) (by linarith : (0 : ℝ) ≤ ν - 1 / 2)]

/-- **The fuel gradient on the core** from the flux identity:
`|f'(t)| ≤ e²t(R + mF/ν)`. -/
lemma core_fprime_le_c {a ν μ R F m t : ℝ} {f f' r : ℝ → ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hat : a * t ^ 2 ≤ 2 * c ^ 2)
    (hflux : gw (a / ν) t * f' t = ∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν))
    (hr : ∀ s ∈ Icc 0 t, |r s| ≤ R) (hf : ∀ s ∈ Icc 0 t, |f s| ≤ F) (hμ : |μ| ≤ m)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hm : 0 ≤ m) :
    |f' t| ≤ Real.exp (2 * c ^ 2) * t * (R + m * F / ν) := by
  have hν0 : 0 < ν := by linarith
  have haν : 0 ≤ a / ν := div_nonneg ha hν0.le
  have hint : |∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν)| ≤ (R + m * F / ν) * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := R + m * F / ν) (f := fun s => gw (a / ν) s * (r s - μ * f s / ν)) (fun s hs => by
        rw [uIoc_of_le ht] at hs
        have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
        have h1 : |r s - μ * f s / ν| ≤ R + m * F / ν := by
          refine (abs_sub _ _).trans (add_le_add (hr s hs') ?_)
          rw [abs_div, abs_mul, abs_of_pos hν0]
          exact div_le_div_of_nonneg_right (mul_le_mul hμ (hf s hs') (abs_nonneg _) hm) hν0.le
        calc gw (a / ν) s * |r s - μ * f s / ν| ≤ 1 * (R + m * F / ν) :=
              mul_le_mul (gw_le_one' haν s) h1 (abs_nonneg _) zero_le_one
          _ = R + m * F / ν := one_mul _)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h
  have hg := gw_pos (a / ν) t
  have hinv : gw (a / ν) t * Real.exp (a / ν * t ^ 2 / 2) = 1 := by
    unfold gw; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hf't : f' t = Real.exp (a / ν * t ^ 2 / 2) *
      ∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν) := by
    rw [← hflux, ← mul_assoc, mul_comm (Real.exp _), hinv, one_mul]
  rw [hf't, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he := core_exp_le_c hν1 ha hat
  have hpos : 0 ≤ R + m * F / ν := by positivity
  calc Real.exp (a / ν * t ^ 2 / 2) * |∫ s in (0 : ℝ)..t, gw (a / ν) s * (r s - μ * f s / ν)|
      ≤ Real.exp (2 * c ^ 2) * ((R + m * F / ν) * t) := mul_le_mul he hint (abs_nonneg _) (by positivity)
    _ = Real.exp (2 * c ^ 2) * t * (R + m * F / ν) := by ring

/-- **The parameter derivative of the fuel gradient on the core**: the formula of
`flux_f_param_deriv` is at most `t·K` with `K = e²((R + 2mF) + (R + 2mF + R' + 2(m'F + mF')))`. -/
lemma core_dfprime_le_c {a ν μ a' μ' R R' F F' m m' t : ℝ} {f f' r rd fd : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hat : a * t ^ 2 ≤ 2 * c ^ 2) (hf't : |f' t| ≤ Real.exp (2 * c ^ 2) * t * (R + m * F / ν))
    (hr : ∀ s ∈ Icc 0 t, |r s| ≤ R) (hrd : ∀ s ∈ Icc 0 t, |rd s| ≤ R')
    (hf : ∀ s ∈ Icc 0 t, |f s| ≤ F) (hfd : ∀ s ∈ Icc 0 t, |fd s| ≤ F')
    (hμ : |μ| ≤ m) (hμ' : |μ'| ≤ m') (ha' : |a'| ≤ 1)
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (hF : 0 ≤ F) (hF' : 0 ≤ F') (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    |a' / ν * t ^ 2 / 2 * f' t + Real.exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν))| ≤
      t * (Real.exp (2 * c ^ 2) * (R + 2 * m * F) + Real.exp (2 * c ^ 2) * (R + 2 * m * F + R' +
        2 * (m' * F + m * F'))) := by
  have hν0 : 0 < ν := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have haν : 0 ≤ a / ν := div_nonneg ha hν0.le
  have hmF : m * F / ν ≤ 2 * m * F := by
    rw [div_le_iff₀ hν0]; nlinarith [mul_nonneg hm hF]
  -- the first term
  have h1 : |a' / ν * t ^ 2 / 2 * f' t| ≤ t * (Real.exp (2 * c ^ 2) * (R + 2 * m * F)) := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have e1 : |a' / ν * t ^ 2 / 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hν0, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a'| / ν ≤ 2 := by
        rw [div_le_iff₀ hν0]; linarith
      have : |a'| / ν * t ^ 2 ≤ 2 := by
        calc |a'| / ν * t ^ 2 ≤ 2 * 1 := mul_le_mul this ht2 (sq_nonneg _) (by norm_num)
          _ = 2 := by ring
      linarith
    rw [abs_mul]
    have hfb : |f' t| ≤ Real.exp (2 * c ^ 2) * t * (R + 2 * m * F) :=
      hf't.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc |a' / ν * t ^ 2 / 2| * |f' t| ≤ 1 * (Real.exp (2 * c ^ 2) * t * (R + 2 * m * F)) :=
          mul_le_mul e1 hfb (abs_nonneg _) zero_le_one
      _ = t * (Real.exp (2 * c ^ 2) * (R + 2 * m * F)) := by ring
  -- the integrand
  have hI : ∀ s ∈ Icc 0 t, |gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
      (rd s - (μ' * f s + μ * fd s) / ν))| ≤ R + 2 * m * F + R' + 2 * (m' * F + m * F') := by
    intro s hs
    rw [abs_mul, abs_of_pos (gw_pos _ _)]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have e1 : |a' / ν * s ^ 2 / 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hν0, abs_of_nonneg (sq_nonneg s),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a'| / ν ≤ 2 := by
        rw [div_le_iff₀ hν0]; linarith
      have : |a'| / ν * s ^ 2 ≤ 2 := by
        calc |a'| / ν * s ^ 2 ≤ 2 * 1 := mul_le_mul this hs2 (sq_nonneg _) (by norm_num)
          _ = 2 := by ring
      linarith
    have e2 : |r s - μ * f s / ν| ≤ R + 2 * m * F := by
      refine (abs_sub _ _).trans (add_le_add (hr s hs) ?_)
      rw [abs_div, abs_mul, abs_of_pos hν0]
      calc |μ| * |f s| / ν ≤ m * F / ν :=
            div_le_div_of_nonneg_right (mul_le_mul hμ (hf s hs) (abs_nonneg _) hm) hν0.le
        _ ≤ 2 * m * F := hmF
    have e3 : |(μ' * f s + μ * fd s) / ν| ≤ 2 * (m' * F + m * F') := by
      rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0]
      have : |μ' * f s + μ * fd s| ≤ m' * F + m * F' := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hμ' (hf s hs) (abs_nonneg _) hm')
          (mul_le_mul hμ (hfd s hs) (abs_nonneg _) hm)
      nlinarith [mul_nonneg hm' hF, mul_nonneg hm hF']
    have e4 : |-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
        (rd s - (μ' * f s + μ * fd s) / ν)| ≤ R + 2 * m * F + R' + 2 * (m' * F + m * F') := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg]
      have := mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
      have := (abs_sub (rd s) ((μ' * f s + μ * fd s) / ν)).trans (add_le_add (hrd s hs) e3)
      linarith
    calc gw (a / ν) s * |-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν)| ≤ 1 * (R + 2 * m * F + R' + 2 * (m' * F + m * F')) :=
          mul_le_mul (gw_le_one' haν s) e4 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := R + 2 * m * F + R' + 2 * (m' * F + m * F')) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]; exact hI s ⟨hs.1.le, hs.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hint
  have h2 : |Real.exp (a / ν * t ^ 2 / 2) * ∫ s in (0 : ℝ)..t, gw (a / ν) s *
      (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) + (rd s - (μ' * f s + μ * fd s) / ν))| ≤
      t * (Real.exp (2 * c ^ 2) * (R + 2 * m * F + R' + 2 * (m' * F + m * F'))) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (a / ν * t ^ 2 / 2) * |∫ s in (0 : ℝ)..t, gw (a / ν) s *
          (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) + (rd s - (μ' * f s + μ * fd s) / ν))|
        ≤ Real.exp (2 * c ^ 2) * ((R + 2 * m * F + R' + 2 * (m' * F + m * F')) * t) :=
          mul_le_mul (core_exp_le_c hν1 ha hat) hint (abs_nonneg _) (by positivity)
      _ = t * (Real.exp (2 * c ^ 2) * (R + 2 * m * F + R' + 2 * (m' * F + m * F'))) := by ring
  calc _ ≤ |a' / ν * t ^ 2 / 2 * f' t| + |Real.exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (-(a' / ν * s ^ 2 / 2) * (r s - μ * f s / ν) +
          (rd s - (μ' * f s + μ * fd s) / ν))| := abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add h1 h2
        linarith

end CoreAbstract


section CoreSmall

/-- **The smallness on the core**: for fixed `ν < 1` and large `a`,
`e²·250000(1/P + μP) ≤ 1/16` whenever `√a e^{a/2} ≤ P ≤ 4√a e^{a/2}` and
`0 ≤ μ ≤ 12a^{3/2}e^{-a/(2ν)}` (`μP ≤ 48a²e^{-(1/(2ν) - 1/2)a}`). -/
lemma core_small_c {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a ≥ A, ∀ P μ : ℝ, Real.sqrt a * Real.exp (a / 2) ≤ P →
      P ≤ 4 * Real.sqrt a * Real.exp (a / 2) → 0 ≤ μ →
      μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) →
      Real.exp (2 * c ^ 2) * 250000 * (1 / P + μ * P) ≤ 1 / 16 := by
  have hν0 : 0 < ν := by linarith
  set κ := 1 / (2 * ν) - 1 / 2 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  set δ₀ := 1 / (32 * (Real.exp (2 * c ^ 2) * 250000)) with hδ₀
  have hδ0 : 0 < δ₀ := by positivity
  refine ⟨max 1 (max (2 / δ₀) (288 / (κ ^ 3 * δ₀))), le_max_left _ _, fun a ha P μ hPl hPu hμ0 hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ha
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have ha0 : 0 < a := by linarith
  have hsa : 1 ≤ Real.sqrt a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPl
  -- `1/P ≤ δ₀`
  have h1 : 1 / P ≤ δ₀ := by
    have he : a / 2 + 1 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    have hPa : a / 2 + 1 ≤ P := by nlinarith
    rw [div_le_iff₀ hP0]
    have : 2 / δ₀ ≤ a := ha2
    rw [div_le_iff₀ hδ0] at this
    nlinarith
  -- `μP ≤ δ₀`
  have h2 : μ * P ≤ δ₀ := by
    have hμP : μ * P ≤ 48 * a ^ 2 * Real.exp (-(κ * a)) := by
      calc μ * P ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
            (4 * Real.sqrt a * Real.exp (a / 2)) := mul_le_mul hμ hPu hP0.le (by positivity)
        _ = 48 * a * (Real.sqrt a * Real.sqrt a) * (Real.exp (-(a / (2 * ν))) *
            Real.exp (a / 2)) := by ring
        _ = 48 * a ^ 2 * Real.exp (-(κ * a)) := by
            rw [hsq, ← Real.exp_add, hκ]; congr 1 <;> ring
    have hexp : (κ * a) ^ 3 / 6 ≤ Real.exp (κ * a) := by
      have := Real.pow_div_factorial_le_exp (κ * a) (by positivity) 3
      simpa [Nat.factorial] using this
    have hE : Real.exp (-(κ * a)) ≤ 6 / (κ * a) ^ 3 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : 48 * a ^ 2 * Real.exp (-(κ * a)) ≤ 288 / (κ ^ 3 * a) := by
      calc 48 * a ^ 2 * Real.exp (-(κ * a)) ≤ 48 * a ^ 2 * (6 / (κ * a) ^ 3) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 288 / (κ ^ 3 * a) := by field_simp; ring
    have h4 : 288 / (κ ^ 3 * a) ≤ δ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have : 288 / (κ ^ 3 * δ₀) ≤ a := ha3
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    linarith
  have : Real.exp (2 * c ^ 2) * 250000 * (1 / P + μ * P) ≤ Real.exp (2 * c ^ 2) * 250000 * (2 * δ₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : Real.exp (2 * c ^ 2) * 250000 * (2 * δ₀) = 1 / 16 := by rw [hδ₀]; field_simp; ring
  linarith

end CoreSmall


section CoreTheorem

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **The parameter derivative of the fuel gradient on the core** for the constructed family:
for all large `b` and `0 ≤ t ≤ 1/2` with `a(b)t² ≤ 2`, `|∂_βf'(b, t)| ≤ t/16`. -/
theorem core_dfprime_family_c (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ b ≥ β₁, ∀ t, 0 ≤ t → t ≤ 1 / 2 → famA K K' ν b * t ^ 2 ≤ 2 * c ^ 2 →
      |deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b| ≤ t / 16 ∧
      |asmF' K K' b ν (mZero K K' b ν) t| ≤ t / 16 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βC, hC⟩ := core_facts hF
  obtain ⟨βP, -, hP⟩ := fam_point hF
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  obtain ⟨A, hA1, hsmall⟩ := core_small_c (c := c) hν1 hν2
  refine ⟨max (max βC βP) (max βf (Real.exp A)), fun b hb t ht0 ht1 hat => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨⟨hbC, hbP⟩, hbf, hbA⟩ := hb
  obtain ⟨ha400, hlog, -, hb1, hPlo, hPhi, hM0, hμ, hA', hM', -, hcore⟩ := hC b hbC ν hνI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hflux⟩ := hP b hbP ν hνI
  set a := famA K K' ν b with hadef
  set P := Pstar a with hPdef
  set μ := famMu K K' ν b with hμdef
  have ha0 : 0 ≤ a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  have haA : A ≤ a := by
    have : Real.log (Real.exp A) ≤ Real.log b := Real.log_le_log (Real.exp_pos _) hbA
    rw [Real.log_exp] at this; linarith
  have hK := hsmall a haA P μ hPlo hPhi hM0.le hμ
  -- the core bounds on `[0, t]`
  have hsub : ∀ s ∈ Icc (0 : ℝ) t, s ∈ Icc (0 : ℝ) (1 / 2) := fun s hs => ⟨hs.1, hs.2.trans ht1⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) t, |profR K K' ν b s| ≤ 8 / P := fun s hs => (hcore s (hsub s hs)).2.1
  have hf : ∀ s ∈ Icc (0 : ℝ) t, |profF K K' ν b s| ≤ 2 * P := fun s hs => (hcore s (hsub s hs)).1
  have hrd : ∀ s ∈ Icc (0 : ℝ) t, |deriv (fun β => profR K K' ν β s) b| ≤ 244800 / P :=
    fun s hs => (hcore s (hsub s hs)).2.2.1
  have hfd : ∀ s ∈ Icc (0 : ℝ) t, |deriv (fun β => profF K K' ν β s) b| ≤ 60000 * P :=
    fun s hs => (hcore s (hsub s hs)).2.2.2.1
  have hμa : |μ| ≤ μ := le_of_eq (abs_of_pos hM0)
  have hf't := core_fprime_le_c (f' := fun s => asmF' K K' b ν (mZero K K' b ν) s)
    (r := profR K K' ν b) (f := profF K K' ν b) hν1 ha0 ht0 hat (hflux t ht0) hr hf hμa
    (by positivity) (by positivity) hM0.le
  have hderiv := (hf'd b hbf ν hνI t ht0).deriv
  have hd := core_dfprime_le_c (f' := fun s => asmF' K K' b ν (mZero K K' b ν) s)
    (r := profR K K' ν b) (f := profF K K' ν b) (rd := fun s => deriv (fun β => profR K K' ν β s) b)
    (fd := fun s => deriv (fun β => profF K K' ν β s) b) (a' := deriv (famA K K' ν) b)
    (μ' := deriv (famMu K K' ν) b) (m' := 5 * μ) (R' := 244800 / P) (F' := 60000 * P)
    hν1 hν2.le ha0 ht0 (by linarith) hat hf't hr hrd hf hfd hμa hM' hA'
    (by positivity) (by positivity) (by positivity) (by positivity) hM0.le (by positivity)
  have hKb : Real.exp (2 * c ^ 2) * (8 / P + 2 * μ * (2 * P)) + Real.exp (2 * c ^ 2) * (8 / P + 2 * μ * (2 * P) +
      244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) ≤ 1 / 16 := by
    have e : Real.exp (2 * c ^ 2) * (8 / P + 2 * μ * (2 * P)) + Real.exp (2 * c ^ 2) * (8 / P + 2 * μ * (2 * P) +
        244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) =
        Real.exp (2 * c ^ 2) * (244816 * (1 / P) + 120028 * (μ * P)) := by ring
    rw [e]
    have h1 : Real.exp (2 * c ^ 2) * (244816 * (1 / P) + 120028 * (μ * P)) ≤
        Real.exp (2 * c ^ 2) * 250000 * (1 / P + μ * P) := by
      have : 0 ≤ 1 / P := by positivity
      have : 0 ≤ μ * P := by positivity
      nlinarith [Real.exp_pos (2 * c ^ 2)]
    linarith
  constructor
  · rw [hderiv]
    refine hd.trans ?_
    have := mul_le_mul_of_nonneg_left hKb ht0
    linarith
  · refine hf't.trans ?_
    have h1 : 8 / P + μ * (2 * P) / ν ≤ 8 / P + 2 * μ * (2 * P) := by
      have : μ * (2 * P) / ν ≤ 2 * μ * (2 * P) := by
        rw [div_le_iff₀ hν0]; nlinarith [mul_pos hM0 hP0]
      linarith
    have h2 : Real.exp (2 * c ^ 2) * (8 / P + μ * (2 * P) / ν) ≤ 1 / 16 := by
      have : 0 ≤ Real.exp (2 * c ^ 2) * (8 / P + 2 * μ * (2 * P) +
          244800 / P + 2 * (5 * μ * (2 * P) + μ * (60000 * P))) := by positivity
      nlinarith [Real.exp_pos (2 * c ^ 2)]
    have := mul_le_mul_of_nonneg_left h2 ht0
    nlinarith

set_option maxHeartbeats 16000000 in
/-- **The fuel component of `G` on the core**: for all large `β₀` and `0 ≤ x ≤ 1/√a`,
`|G_u(x) - β₀ν| ≤ β₀ν/2`, where `G_u = β₀∂_βf - (β₀a'/(2a))xf'`. -/
theorem ampv4_G_core_c (hc : 1 ≤ c) (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ x ∈ Icc (0 : ℝ) (c / Real.sqrt (famA K K' ν β₀)),
      |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) - β₀ * ν| ≤ (β₀ + 1) * x ^ 2 / 16 ∧
      |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) - β₀ * ν| ≤ β₀ * ν / 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βC, hC⟩ := core_facts hF
  obtain ⟨βP, -, hP⟩ := fam_point hF
  obtain ⟨βS, hSt⟩ := steady_profile_family hF
  obtain ⟨βD, hD⟩ := core_dfprime_family_c (c := c) hF hν1 hν2
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  set βs := max (max βC βP) (max βS (max βD βf)) with hβs
  refine ⟨max (βs + 2) (Real.exp (400 * c ^ 2)), fun β₀ hβ₀' x hx => ?_⟩
  have hβ₀ : βs + 2 ≤ β₀ := le_trans (le_max_left _ _) hβ₀'
  have hβexp : Real.exp (400 * c ^ 2) ≤ β₀ := le_trans (le_max_right _ _) hβ₀'
  have hge : ∀ b, βs ≤ b → βC ≤ b ∧ βP ≤ b ∧ βS ≤ b ∧ βD ≤ b ∧ βf ≤ b := by
    intro b hb
    simp only [hβs, max_le_iff] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hball : ∀ b ∈ ball β₀ 1, βs ≤ b := by
    intro b hb
    rw [mem_ball, Real.dist_eq, abs_lt] at hb
    linarith
  have hb₀ : β₀ ∈ ball β₀ 1 := mem_ball_self one_pos
  obtain ⟨hgC, hgP, hgS, hgD, hgf⟩ := hge β₀ (hball β₀ hb₀)
  obtain ⟨ha400, hlogβ, -, hβ1, -, -, -, -, -, -, -, -⟩ := hC β₀ hgC ν hνI
  obtain ⟨-, -, -, hAl, hAu, -, -, -, -, -, hFd, -⟩ := hP β₀ hgP ν hνI
  set a₀ := famA K K' ν β₀ with ha₀def
  have ha₀0 : 0 < a₀ := by linarith
  have hc0 : 0 ≤ c := by linarith
  have ha₀c : 400 * c ^ 2 ≤ a₀ := by
    have h1 : Real.log (Real.exp (400 * c ^ 2)) ≤ Real.log β₀ :=
      Real.log_le_log (Real.exp_pos _) hβexp
    rw [Real.log_exp] at h1
    linarith
  have hsa : 20 * c ≤ Real.sqrt a₀ := by
    rw [show 20 * c = Real.sqrt ((20 * c) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsa0 : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀0
  have hx0 : 0 ≤ x := hx.1
  have hxX : x ≤ c / Real.sqrt a₀ := hx.2
  have hx1 : x ≤ 1 / 20 := hxX.trans (by
    rw [div_le_div_iff₀ hsa0 (by norm_num)]; linarith)
  have hax : a₀ * x ^ 2 ≤ c ^ 2 := by
    have h1 : x * Real.sqrt a₀ ≤ c := by
      rw [le_div_iff₀ hsa0] at hxX; linarith
    have h2 : (x * Real.sqrt a₀) ^ 2 ≤ c ^ 2 := by
      have : 0 ≤ x * Real.sqrt a₀ := by positivity
      exact pow_le_pow_left₀ this h1 2
    rw [mul_pow, Real.sq_sqrt ha₀0.le] at h2
    linarith
  -- `a(b) ≤ a₀ + 1` on the ball
  have haball : ∀ b ∈ ball β₀ 1, famA K K' ν b ≤ a₀ + 1 := by
    intro b hb
    have h := sub_le_of_deriv_le (g := famA K K' ν) (gd := deriv (famA K K' ν)) (B := 1) one_pos
      (fun b' hb' => (hP b' (hge b' (hball b' hb')).2.1 ν hνI).2.2.1)
      (fun b' hb' => by
        obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hC b' (hge b' (hball b' hb')).1 ν hνI
        exact h9) hb
    rw [mem_ball, Real.dist_eq] at hb
    have := (abs_le.mp h).2
    nlinarith
  have hfam0 : ∀ b ∈ ball β₀ 1, 0 ≤ famA K K' ν b := fun b hb => by
    obtain ⟨h1, -⟩ := hC b (hge b (hball b hb)).1 ν hνI
    linarith
  have hcoreb : ∀ b ∈ ball β₀ 1, ∀ t ∈ Icc (0 : ℝ) x, famA K K' ν b * t ^ 2 ≤ 2 * c ^ 2 := by
    intro b hb t ht
    have h1 := haball b hb
    have h2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have h3 := hfam0 b hb
    have h4 : famA K K' ν b * t ^ 2 ≤ (a₀ + 1) * x ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
    have h5 : x ^ 2 ≤ c ^ 2 := by
      have : x ^ 2 ≤ a₀ * x ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      linarith
    nlinarith
  -- the gradient difference on the ball
  have hgrad : ∀ b ∈ ball β₀ 1, ∀ t ∈ Icc (0 : ℝ) x,
      |asmF' K K' b ν (mZero K K' b ν) t - asmF' K K' β₀ ν (mZero K K' β₀ ν) t| ≤
        x / 16 * |b - β₀| := by
    intro b hb t ht
    have hbound : ∀ b' ∈ ball β₀ 1,
        |deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b'| ≤ x / 16 := by
      intro b' hb'
      have := (hD b' (hge b' (hball b' hb')).2.2.2.1 t ht.1 (by linarith [ht.2])
        (hcoreb b' hb' t ht)).1
      linarith [ht.2]
    have hderiv : ∀ b' ∈ ball β₀ 1, HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) t)
        (deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) b') b' := fun b' hb' =>
      (hf'd b' (hge b' (hball b' hb')).2.2.2.2 ν hνI t ht.1).differentiableAt.hasDerivAt
    exact sub_le_of_deriv_le (g := fun β => asmF' K K' β ν (mZero K K' β ν) t) one_pos hderiv
      hbound hb
  -- `f(b, x) - f(b, 0) = ∫_0^x f'(b, t)dt`
  have hint : ∀ b ∈ ball β₀ 1, IntervalIntegrable (fun t => asmF' K K' b ν (mZero K K' b ν) t)
      volume 0 x := by
    intro b hb
    have hSb := hSt b (hge b (hball b hb)).2.2.1 ν hνI
    exact (hSb.continuousOn_f'.mono (by rw [uIcc_of_le hx0]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc : ∀ b ∈ ball β₀ 1, asmF K K' b ν (mZero K K' b ν) x -
      asmF K K' b ν (mZero K K' b ν) 0 = ∫ t in (0 : ℝ)..x, asmF' K K' b ν (mZero K K' b ν) t := by
    intro b hb
    have hSb := hSt b (hge b (hball b hb)).2.2.1 ν hνI
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hSb.hasDerivAt_f ?_)
      (hint b hb)).symm
    rw [uIcc_of_le hx0] at ht; exact ht.1
  have hlip : ∀ b ∈ ball β₀ 1, ‖(asmF K K' b ν (mZero K K' b ν) x - asmF K K' b ν (mZero K K' b ν) 0) -
      (asmF K K' β₀ ν (mZero K K' β₀ ν) x - asmF K K' β₀ ν (mZero K K' β₀ ν) 0)‖ ≤
      x ^ 2 / 16 * ‖b - β₀‖ := by
    intro b hb
    rw [hftc b hb, hftc β₀ hb₀, ← intervalIntegral.integral_sub (hint b hb) (hint β₀ hb₀)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (C := x / 16 * |b - β₀|) (f := fun t => asmF' K K' b ν (mZero K K' b ν) t -
        asmF' K K' β₀ ν (mZero K K' β₀ ν) t) (fun t ht => by
        rw [uIoc_of_le hx0] at ht
        rw [Real.norm_eq_abs]; exact hgrad b hb t ⟨ht.1.le, ht.2⟩)
    rw [sub_zero, abs_of_nonneg hx0] at h
    rw [Real.norm_eq_abs (b - β₀)]
    calc _ ≤ x / 16 * |b - β₀| * x := h
      _ = x ^ 2 / 16 * |b - β₀| := by ring
  -- the derivative at `β₀`
  have hdx := (hFd x hx0).1
  have hd0 := (hFd 0 le_rfl).1
  have hh : HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x - asmF K K' β ν (mZero K K' β ν) 0)
      (deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ -
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) 0) β₀) β₀ := hdx.sub hd0
  have hle := hh.le_of_lip' (by positivity)
    (Filter.mem_of_superset (Metric.ball_mem_nhds β₀ one_pos) fun b hb => hlip b hb)
  have h0 : deriv (fun β => asmF K K' β ν (mZero K K' β ν) 0) β₀ = ν := by
    have heq : (fun β => asmF K K' β ν (mZero K K' β ν) 0) =ᶠ[𝓝 β₀] fun β => β * ν := by
      filter_upwards [Metric.ball_mem_nhds β₀ one_pos] with b hb
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hf0, -⟩ := hC b (hge b (hball b hb)).1 ν hνI
      exact hf0
    rw [heq.deriv_eq]
    have : HasDerivAt (fun β : ℝ => β * ν) (1 * ν) β₀ := (hasDerivAt_id β₀).mul_const ν
    rw [this.deriv, one_mul]
  rw [h0, Real.norm_eq_abs] at hle
  -- the gradient at `β₀`
  have hf'x := (hD β₀ hgD x hx0 (by linarith) (by nlinarith)).2
  -- the coefficient `c = β₀a'/(2a)`
  have hc0 : 0 ≤ β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) := by
    apply div_nonneg (by linarith) (by positivity)
  have hc1 : β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hβν : 1 / 2 ≤ β₀ * ν := by nlinarith
  have hmain : |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
      β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) -
      β₀ * ν| ≤ β₀ * (x ^ 2 / 16) + 1 * (x * (x / 16)) := by
    calc |β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) -
          β₀ * ν|
        = |β₀ * (deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ - ν) +
            β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) * -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)| := by
          congr 1; ring
      _ ≤ β₀ * (x ^ 2 / 16) + 1 * (x * (x / 16)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < β₀)]
            exact mul_le_mul_of_nonneg_left hle (by linarith)
          · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hx0]
            exact mul_le_mul hc1 (mul_le_mul_of_nonneg_left hf'x hx0) (by positivity) zero_le_one
  refine ⟨hmain.trans (le_of_eq (by ring)), hmain.trans ?_⟩
  have hx2 : x ^ 2 ≤ 1 / 400 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hx2 (by linarith : (0 : ℝ) ≤ β₀),
    mul_le_mul_of_nonneg_left hν1 (by linarith : (0 : ℝ) ≤ β₀)]

end CoreTheorem

section FamilyStated

variable {K K' : ℝ → ℝ → ℝ}

/-- The fuel component of the family column `G = βṠ + (βȧ/(2a))F_a` as a function. -/
noncomputable def famGu (K K' : ℝ → ℝ → ℝ) (ν β₀ x : ℝ) : ℝ :=
  β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
    β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
      -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)

/-- **Equation `ampv4:core` for every fixed `c₀ > 0`**:
`sup_{0 ≤ x ≤ c₀/√a}|G_u(x)/(βν) - 1| → 0` as `β → ∞`. -/
theorem ampv4_core_general (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∀ c₀ > 0, ∀ ε > 0, ∃ β₁ : ℝ, ∀ β₀ ≥ β₁,
      ∀ x ∈ Icc (0 : ℝ) (c₀ / Real.sqrt (famA K K' ν β₀)),
        |famGu K K' ν β₀ x / (β₀ * ν) - 1| ≤ ε := by
  intro c₀ hc₀ ε hε
  have hc1 : (1 : ℝ) ≤ max c₀ 1 := le_max_right _ _
  have hcc : c₀ ≤ max c₀ 1 := le_max_left _ _
  obtain ⟨β₂, h2⟩ := ampv4_G_core_c (c := max c₀ 1) hc1 hF hν1 hν2
  obtain ⟨βC, hC⟩ := core_facts hF
  refine ⟨max (max β₂ βC) (Real.exp ((max c₀ 1) ^ 2 / (4 * ε))), fun β₀ hβ₀ x hx => ?_⟩
  have hβ₂ : β₂ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβC : βC ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have hβe : Real.exp ((max c₀ 1) ^ 2 / (4 * ε)) ≤ β₀ := le_trans (le_max_right _ _) hβ₀
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨ha400, hlog, -, hβ1, -⟩ := hC β₀ hβC ν hνI
  have ha0 : 0 < famA K K' ν β₀ := by linarith
  have hsa0 : 0 < Real.sqrt (famA K K' ν β₀) := Real.sqrt_pos.mpr ha0
  have hxc : x ≤ max c₀ 1 / Real.sqrt (famA K K' ν β₀) :=
    hx.2.trans (div_le_div_of_nonneg_right hcc hsa0.le)
  have hmain := (h2 β₀ hβ₂ x ⟨hx.1, hxc⟩).1
  have haε : (max c₀ 1) ^ 2 / (4 * ε) ≤ famA K K' ν β₀ := by
    have h1 : Real.log (Real.exp ((max c₀ 1) ^ 2 / (4 * ε))) ≤ Real.log β₀ :=
      Real.log_le_log (Real.exp_pos _) hβe
    rw [Real.log_exp] at h1
    linarith
  have hx2 : x ^ 2 ≤ 4 * ε := by
    have h1 : x * Real.sqrt (famA K K' ν β₀) ≤ max c₀ 1 := by
      rw [le_div_iff₀ hsa0] at hxc; linarith
    have h2 : (x * Real.sqrt (famA K K' ν β₀)) ^ 2 ≤ (max c₀ 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx.1 hsa0.le) h1 2
    rw [mul_pow, Real.sq_sqrt ha0.le] at h2
    have h3 : (max c₀ 1) ^ 2 ≤ 4 * ε * famA K K' ν β₀ := by
      rw [div_le_iff₀ (by positivity)] at haε; linarith
    have h4 : x ^ 2 * famA K K' ν β₀ ≤ 4 * ε * famA K K' ν β₀ := by linarith
    exact le_of_mul_le_mul_right h4 ha0
  have hβν : 0 < β₀ * ν := by positivity
  rw [div_sub_one hβν.ne', abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
  have e1 : β₀ / 2 ≤ β₀ * ν := by nlinarith
  have e2 : (β₀ + 1) / 4 ≤ β₀ * ν := by linarith
  calc |famGu K K' ν β₀ x - β₀ * ν| ≤ (β₀ + 1) * x ^ 2 / 16 := hmain
    _ ≤ (β₀ + 1) * (4 * ε) / 16 := by
        have : 0 ≤ β₀ + 1 := by linarith
        have := mul_le_mul_of_nonneg_left hx2 this
        linarith
    _ = ε * ((β₀ + 1) / 4) := by ring
    _ ≤ ε * (β₀ * ν) := mul_le_mul_of_nonneg_left e2 hε.le

set_option maxHeartbeats 8000000 in
/-- **Lemma `ampv4:family` for the constructed family, as stated**: for all large `β₀` the dilation
column `F_a = (-xf', -xw' - 2)` and the family column `G = β₀Ṡ + (β₀ȧ/(2a))F_a` lie in the
domain of `𝓛`, with `𝓛F_a = 2aF_a + 2μF₀`, `𝓛G = γF₀`, `|γ| ≤ 6μ`; `G_u` is the function
`famGu` (a.e.), `G_u(0) = β₀ν`, `cβ₀a^{-1/4} ≤ ‖G‖ ≤ K_G(a + 1)²β₀`; and for each fixed
`c₀ > 0`, `sup_{0 ≤ x ≤ c₀/√a}|G_u(x)/(βν) - 1| → 0`. -/
theorem ampv4_family_stated (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ KG : ℝ, 0 ≤ KG ∧ ∃ β₁ : ℝ, (∀ β₀ ≥ β₁,
      ∃ (ha : 0 < famA K K' ν β₀)
        (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν))),
        0 < famMu K K' ν β₀ ∧
        |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
          deriv (famMu K K' ν) β₀)| ≤ 6 * famMu K K' ν β₀ ∧
        famGu K K' ν β₀ 0 = β₀ * ν ∧
        ∀ P : CoupledProfile, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
          (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
          P.μ = famMu K K' ν β₀ →
          ∃ (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (G : (ouDomain ha).prod (ouDomain ha)),
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
                  Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩ =
              (2 * famA K K' ν β₀ : ℂ) • (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
                (2 * famMu K K' ν β₀ : ℂ) • (hS.cnF.toH ha, 0) ∧
            (G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀))) =
              (β₀ : ℂ) • (hfd.toLp _, hwd.toLp _) +
                ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) •
                  (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) G =
              ((β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
                deriv (famMu K K' ν) β₀) : ℝ) : ℂ) • (hS.cnF.toH ha, 0) ∧
            (((G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
                Lp ℂ 2 (ouMeasure (famA K K' ν β₀))).1 : ℝ → ℂ)
              =ᵐ[ouMeasure (famA K K' ν β₀)] fun x => ((famGu K K' ν β₀ x : ℝ) : ℂ)) ∧
            ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖ ≤
              KG * (famA K K' ν β₀ + 1) ^ 2 * β₀ ∧
            β₀ * ν / 2 * Real.sqrt (1 / Real.sqrt (famA K K' ν β₀) * Real.exp (-(1 / 2))) ≤
              ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
                Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖) ∧
      ∀ c₀ > 0, ∀ ε > 0, ∃ β₂ : ℝ, ∀ β₀ ≥ β₂,
        ∀ x ∈ Icc (0 : ℝ) (c₀ / Real.sqrt (famA K K' ν β₀)),
          |famGu K K' ν β₀ x / (β₀ * ν) - 1| ≤ ε := by
  obtain ⟨KG, hKG, βU, hU⟩ := ampv4_family_G_upper hF hν1 hν2
  obtain ⟨βL, hL⟩ := ampv4_family_G_lower hF hν1 hν2
  obtain ⟨βK, hK⟩ := ampv4_family_column hF hν1 hν2
  obtain ⟨β₀c, hcore⟩ := ampv4_G_core_c (c := 1) le_rfl hF hν1 hν2
  refine ⟨KG, hKG, max (max βU βL) (max βK β₀c), fun β₀ hβ₀ => ?_,
    ampv4_core_general hF hν1 hν2⟩
  have hβU : βU ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβL : βL ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have hβK : βK ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβc : β₀c ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  obtain ⟨ha, hS, -, hM0, hγ, hcol⟩ := hL β₀ hβL
  obtain ⟨haK, hSK, -, -, -, -, -, hcolK⟩ := hK β₀ hβK
  have hG0 : famGu K K' ν β₀ 0 = β₀ * ν := by
    have h := (hcore β₀ hβc 0 ⟨le_rfl, by positivity⟩).1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div] at h
    have := abs_nonpos_iff.mp h
    unfold famGu
    linarith
  refine ⟨ha, hS, hM0, hγ, hG0, fun P hPE hPF hPμ => ?_⟩
  obtain ⟨hfd, hwd, G, hGeq, hLG, hlow⟩ := hcol P hPE hPF hPμ
  obtain ⟨hfdK, hwdK, hDK, -, hLFa⟩ := hcolK P hPE hPF hPμ
  refine ⟨hfd, hwd, G, hLFa, hGeq, hLG, ?_, ?_, hlow⟩
  · -- the fuel component of `G` is `famGu`
    set a := famA K K' ν β₀ with hadef
    set cc := β₀ * deriv (famA K K' ν) β₀ / (2 * a) with hcdef
    rw [hGeq]
    simp only [Prod.fst_add, Prod.smul_fst]
    filter_upwards [Lp.coeFn_add ((β₀ : ℂ) • hfd.toLp _) ((cc : ℂ) • hS.cnFaU.toH ha),
      Lp.coeFn_smul (β₀ : ℂ) (hfd.toLp _), Lp.coeFn_smul (cc : ℂ) (hS.cnFaU.toH ha),
      hfd.coeFn_toLp, (memLp_complex (hS.cnFaU.memLp0 ha)).coeFn_toLp] with x e2 e3 e4 e5 e6
    rw [e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5]
    have e6' : ((hS.cnFaU.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        ((-(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) : ℝ) : ℂ) := e6
    rw [e6', smul_eq_mul, smul_eq_mul]
    unfold famGu
    rw [← hadef, ← hcdef]
    push_cast; ring
  · -- the upper bound
    have h := hU β₀ hβU ha hS hfd hwd
    rw [hGeq]
    exact h

end FamilyStated

end ThermoBlowup
