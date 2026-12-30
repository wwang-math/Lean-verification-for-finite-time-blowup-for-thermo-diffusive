/-
# The residue of the scalar fuel pole on the common space (Theorem `fuelv4:theorem`)

* The norm of the rank-one residue (equation `fuelv4:residue-norm`):
  `‖P_f‖_{X→X} = ‖h‖‖f‖/|⟨h, f⟩|`; for the profile `h = fm_ν/m`, `⟨h, f⟩ = ‖f‖²_{X_ν}` and
  `‖h‖² ≤ ‖f‖²_{X_ν}` (as `m_ν ≤ m`), so `‖P_f‖² ≤ ‖f‖²_X/‖f‖²_{X_ν}`.
* The uniform bound under the profile bounds (`fuelv4:core-input`): `f ≥ βν/2` on `[0, a^{-1/2}]`
  (the cold core estimate) gives `‖f‖²_{X_ν} ≥ (βν)²/(4e√a)`, and the envelope
  `f ≤ βν(1 + x)^{1/4}` gives `‖f‖²_X ≤ (βν)²N/√a` after the substitution `y = √ax`, with
  `N = ∫_0^∞(1 + y)⁴e^{-y²/2}`. Hence `‖P_f‖ ≤ √(12N)` uniformly in large `β` and
  `ν ∈ [1/2, 1]`, and the regular part of Theorem `fuelcommonv4:resolvent` satisfies
  `‖R_m(z)‖ ≤ 12(1 + √(12N))/(a + |z|)` uniformly in the constructed family.
-/
import ThermoBlowup.FuelCommonFamily

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### The norm of the rank-one residue -/

section RankOne

variable {a : ℝ}

lemma norm_commonProj_le (hvec F : Lp ℂ 2 (ouMeasure a)) :
    ‖commonProj hvec F‖ ≤ ‖hvec‖ * ‖F‖ / ‖inner ℂ hvec F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [commonProj_apply, norm_smul, norm_div]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) hvec g
  rcases eq_or_ne ‖inner ℂ hvec F‖ 0 with h0 | h0
  · rw [h0]; simp
  · have hp : 0 < ‖inner ℂ hvec F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    calc ‖inner ℂ hvec g‖ * ‖F‖ ≤ (‖hvec‖ * ‖g‖) * ‖F‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖hvec‖ * ‖F‖ * ‖g‖ := by ring

/-- **The norm of the residue** (equation `fuelv4:residue-norm`): for `h ≠ 0`,
`‖P_f‖ = ‖h‖‖F‖/|⟨h, F⟩|`. -/
theorem norm_commonProj (hvec F : Lp ℂ 2 (ouMeasure a)) (hh : hvec ≠ 0) :
    ‖commonProj hvec F‖ = ‖hvec‖ * ‖F‖ / ‖inner ℂ hvec F‖ := by
  refine le_antisymm (norm_commonProj_le hvec F) ?_
  have hn : 0 < ‖hvec‖ := norm_pos_iff.mpr hh
  rcases eq_or_ne ‖inner ℂ hvec F‖ 0 with h0 | h0
  · rw [h0, div_zero]; exact norm_nonneg _
  have hp : 0 < ‖inner ℂ hvec F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h1 := (commonProj hvec F).le_opNorm hvec
  rw [commonProj_apply, norm_smul, norm_div, inner_self_complex, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hp] at h1
  rw [div_le_iff₀ hp]
  have h2 : ‖hvec‖ * (‖hvec‖ * ‖F‖) ≤ ‖hvec‖ * (‖commonProj hvec F‖ * ‖inner ℂ hvec F‖) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 hn

end RankOne

/-! ### The residue for a classical profile -/

section Profile

variable {a ν : ℝ} {f f₁ f₂ : ℝ → ℝ}

/-- `‖f‖²_X = ∫_0^∞ f²m`. -/
lemma norm_toH_sq (ha : 0 < a) (h : ClassicalNeumann f f₁ f₂) :
    ‖h.toH ha‖ ^ 2 = ∫ x in Ioi 0, ouW a x * (f x * f x) := by
  have := inner_self_complex (h.toH ha)
  rw [ClassicalNeumann.toH, inner_toLp_real (h.memLp0 ha) (h.memLp0 ha)] at this
  exact_mod_cast this.symm

/-- `‖fm_ν/m‖²_X ≤ ‖f‖²_{X_ν}` (as `m_ν ≤ m`). -/
lemma norm_nullH_sq_le (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (h : ClassicalNeumann f f₁ f₂) :
    ‖nullH ha hν1 hν2 h‖ ^ 2 ≤ ∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) := by
  have hν0 : 0 < ν := by linarith
  have hm := memLp_nullFun ha hν0 hν2 h
  have hnorm : ‖nullH ha hν1 hν2 h‖ ^ 2 =
      ∫ x in Ioi 0, ouW a x * (nullFun a ν f x * nullFun a ν f x) := by
    have := inner_self_complex (nullH ha hν1 hν2 h)
    rw [nullH, inner_toLp_real hm hm] at this
    exact_mod_cast this.symm
  rw [hnorm]
  have hb : 0 < a / ν := div_pos ha hν0
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    (integrableOn_ouW_mul_of_memLp hb (h.memLp0 hb) (h.memLp0 hb)) (ae_of_all _ fun x => ?_)
  · show (0 : ℝ) ≤ ouW a x * (nullFun a ν f x * nullFun a ν f x)
    have := ouW_pos a x
    have := mul_self_nonneg (nullFun a ν f x)
    positivity
  · show ouW a x * (nullFun a ν f x * nullFun a ν f x) ≤ ouW (a / ν) x * (f x * f x)
    rw [← mul_assoc, ouW_mul_nullFun hν0]
    have hr := nullFun_ratio_le ha.le hν0 hν2 x
    have hr0 : 0 ≤ exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2) := by positivity
    have e : nullFun a ν f x = f x * (exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)) := by
      unfold nullFun; ring
    rw [e]
    have hw := ouW_pos (a / ν) x
    have hff := mul_self_nonneg (f x)
    have : f x * ouW (a / ν) x * (f x * (exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2))) =
        (ouW (a / ν) x * (f x * f x)) * (exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)) := by
      ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hr

/-- **`‖P_f‖² ≤ ‖f‖²_X/‖f‖²_{X_ν}`** for the residue of a positive classical profile. -/
theorem norm_commonProj_profile_sq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (h : ClassicalNeumann f f₁ f₂) (hpos : ∀ x, 0 < x → 0 < f x) :
    ‖commonProj (nullH ha hν1 hν2 h) (h.toH ha)‖ ^ 2 ≤
      (∫ x in Ioi 0, ouW a x * (f x * f x)) / ∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) := by
  have hI := integral_f_sq_pos ha hν1 h hpos
  have hP := norm_commonProj_le (nullH ha hν1 hν2 h) (h.toH ha)
  rw [inner_nullH_toH, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI] at hP
  have h1 := norm_nullH_sq_le ha hν1 hν2 h
  rw [← norm_toH_sq ha h]
  set I := ∫ x in Ioi 0, ouW (a / ν) x * (f x * f x)
  have hP0 : 0 ≤ ‖commonProj (nullH ha hν1 hν2 h) (h.toH ha)‖ := norm_nonneg _
  calc ‖commonProj (nullH ha hν1 hν2 h) (h.toH ha)‖ ^ 2 ≤
        (‖nullH ha hν1 hν2 h‖ * ‖h.toH ha‖ / I) ^ 2 := pow_le_pow_left₀ hP0 hP 2
    _ = ‖nullH ha hν1 hν2 h‖ ^ 2 * ‖h.toH ha‖ ^ 2 / I ^ 2 := by ring
    _ ≤ I * ‖h.toH ha‖ ^ 2 / I ^ 2 := by gcongr
    _ = ‖h.toH ha‖ ^ 2 / I := by field_simp

end Profile

/-! ### The uniform bound for the constructed family -/

variable {K K' : ℝ → ℝ → ℝ}

/-- The Gaussian moment `N = ∫_0^∞ (1 + y)⁴e^{-y²/2}`. -/
noncomputable def resN : ℝ := ∫ y in Ioi 0, (1 + y) ^ 4 * gw 1 y

lemma resN_nonneg : 0 ≤ resN :=
  setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hy]) 4) (gw_pos 1 y).le

set_option maxHeartbeats 4000000 in
/-- **The uniform residue bound** (Theorem `fuelv4:theorem`, from `fuelv4:core-input`): for every
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, `‖P_f‖_{X→X} ≤ √(12N)` for the fuel profile at
the matching zero. -/
theorem residue_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
      (ha : 0 < (mZero K K' β ν).2.2.2.1) {f₁ f₂ : ℝ → ℝ}
      (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν)) f₁ f₂),
      ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤ √(12 * resN) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βe, -, henv⟩ := core_envelope_family hF
  obtain ⟨C₂, hC₂, βc, -, hcold⟩ := core_cold_estimate hF
  refine ⟨max (max (max βZ βA) (max βe βc)) (max (48 * C₂ + 1) (exp 4)), ?_⟩
  intro β hβ ν hν ha f₁ f₂ hcn
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβZ, hβA⟩, hβe, hβc⟩, hβC, hβ4⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨-, ha1, hcold'⟩ := hcold β hβc ν hν
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos 4) hβ4
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 := hν.1
  have hν2 := hν.2
  have ha50 : 50000 ≤ (mZero K K' β ν).2.2.2.1 := F.ha
  have hpos : ∀ x, 0 < x → 0 < asmF K K' β ν (mZero K K' β ν) x := fun x hx => F.fpos x hx.le
  have hsq := norm_commonProj_profile_sq ha hν.1 hν.2 hcn hpos
  -- abbreviations
  have hsa : 0 < √(mZero K K' β ν).2.2.2.1 := Real.sqrt_pos.mpr ha
  have hβν : 0 < β * ν := by positivity
  -- the envelope: `f ≤ βν(1 + x)`
  have henv' : ∀ x, 0 ≤ x → asmF K K' β ν (mZero K K' β ν) x ≤ β * ν * (1 + x) := by
    intro x hx
    have h2 := ((henv β hβe ν hν).2 x hx).2
    rw [div_le_iff₀ hβν] at h2
    have h3 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + x := Real.rpow_one _
    nlinarith
  -- the upper bound `‖f‖²_X ≤ (βν)²N/√a`
  have hup : ∫ x in Ioi 0, ouW (mZero K K' β ν).2.2.2.1 x *
      (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) ≤
      (√(mZero K K' β ν).2.2.2.1)⁻¹ * ((β * ν) ^ 2 * resN) := by
    rw [integral_Ioi_rescale ha]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsa.le)
    rw [resN, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_)
      (integrableOn_poly4_gw.const_mul _) ?_
    · show (0 : ℝ) ≤ _
      have := ouW_pos (mZero K K' β ν).2.2.2.1 (y / √(mZero K K' β ν).2.2.2.1)
      have := mul_self_nonneg (asmF K K' β ν (mZero K K' β ν) (y / √(mZero K K' β ν).2.2.2.1))
      positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
      have hy0 : 0 < y := hy
      set a := (mZero K K' β ν).2.2.2.1 with hadef
      have hw : ouW a (y / √a) = gw 1 y := by
        unfold ouW gw
        congr 1
        rw [div_pow, Real.sq_sqrt ha.le]
        field_simp
      beta_reduce
      rw [hw]
      have hya : y / √a ≤ y := div_le_self hy0.le (by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by linarith))
      have hya0 : 0 ≤ y / √a := div_nonneg hy0.le hsa.le
      have hf0 : 0 < asmF K K' β ν (mZero K K' β ν) (y / √a) := by
        have := F.fpos (y / √a) hya0
        exact this
      have hfle := henv' (y / √a) hya0
      have h1 : asmF K K' β ν (mZero K K' β ν) (y / √a) ≤ β * ν * (1 + y) :=
        hfle.trans (mul_le_mul_of_nonneg_left (by linarith) hβν.le)
      have h2 : asmF K K' β ν (mZero K K' β ν) (y / √a) * asmF K K' β ν (mZero K K' β ν) (y / √a)
          ≤ (β * ν) ^ 2 * (1 + y) ^ 4 := by
        have h3 : (1 + y) ^ 2 ≤ (1 + y) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : asmF K K' β ν (mZero K K' β ν) (y / √a) * asmF K K' β ν (mZero K K' β ν) (y / √a)
            ≤ (β * ν * (1 + y)) * (β * ν * (1 + y)) := mul_le_mul h1 h1 hf0.le (by positivity)
        nlinarith
      have hg := gw_pos 1 y
      calc gw 1 y * (asmF K K' β ν (mZero K K' β ν) (y / √a) *
            asmF K K' β ν (mZero K K' β ν) (y / √a)) ≤ gw 1 y * ((β * ν) ^ 2 * (1 + y) ^ 4) :=
            mul_le_mul_of_nonneg_left h2 hg.le
        _ = (β * ν) ^ 2 * ((1 + y) ^ 4 * gw 1 y) := by ring
  -- the lower bound `‖f‖²_{X_ν} ≥ (βν)²/(4e√a)`
  have hlow : (β * ν) ^ 2 / 4 * exp (-1) * (√(mZero K K' β ν).2.2.2.1)⁻¹ ≤
      ∫ x in Ioi 0, ouW ((mZero K K' β ν).2.2.2.1 / ν) x *
        (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) := by
    set a := (mZero K K' β ν).2.2.2.1 with hadef
    have hb : 0 < a / ν := div_pos ha hν0
    have hint : IntegrableOn (fun x => ouW (a / ν) x *
        (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x)) (Ioi 0) :=
      integrableOn_ouW_mul_of_memLp hb (hcn.memLp0 hb) (hcn.memLp0 hb)
    have hsub : Ioc (0 : ℝ) (√a)⁻¹ ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hmono := setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : x ∈ Ioi (0 : ℝ)) => by
        show (0 : ℝ) ≤ _
        have := ouW_pos (a / ν) x
        have := mul_self_nonneg (asmF K K' β ν (mZero K K' β ν) x)
        positivity) (Eventually.of_forall hsub)
    refine le_trans ?_ hmono
    have hsa2 : (√a)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hsa (by norm_num)]
      rw [show (1 / 2 : ℝ)⁻¹ = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have hconst : ∀ x ∈ Ioc (0 : ℝ) (√a)⁻¹, (β * ν) ^ 2 / 4 * exp (-1) ≤ ouW (a / ν) x *
        (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ (√a)⁻¹ := hx.2
      have hxa : a * x ^ 2 ≤ 1 := by
        have h1 : x * √a ≤ 1 := by rw [← le_div_iff₀ hsa, one_div]; exact hx1
        have h2 : (x * √a) ^ 2 ≤ 1 := by
          have := mul_nonneg hx0.le hsa.le
          nlinarith
        rw [mul_pow, Real.sq_sqrt ha.le] at h2
        linarith
      -- the cold core estimate
      have hxI : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx0.le, hx1.trans hsa2⟩
      have hc := hcold' x hxI
      have he : exp (a / ν * x ^ 2 / 2) ≤ 3 := by
        have h1 : a / ν * x ^ 2 / 2 ≤ 1 := by
          rw [div_mul_eq_mul_div, div_div, div_le_one (by positivity)]
          nlinarith
        have h2 := exp_le_exp.mpr h1
        have h3 := Real.exp_one_lt_d9
        linarith
      have hZ : 24 ≤ cutZ β := by
        unfold cutZ
        have := (Real.le_log_iff_exp_le hβ0).mpr hβ4
        linarith
      have hZ0 : 0 < cutZ β := by linarith
      have hsmall : β * x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β) ≤ β / 4 := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        have h1 : 2 * C₂ / β ≤ 1 / 24 := by
          rw [div_le_div_iff₀ hβ0 (by norm_num)]; linarith
        have h2 : 1 / cutZ β ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) hZ
        have h3 : 0 ≤ 2 * C₂ / β + 1 / cutZ β := by positivity
        have h4 : x ^ 2 * exp (a / ν * x ^ 2 / 2) ≤ 3 := by
          have := exp_pos (a / ν * x ^ 2 / 2)
          nlinarith
        have h5 : x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β) ≤ 3 * (1 / 12) := by
          have h6 : 2 * C₂ / β + 1 / cutZ β ≤ 1 / 12 := by linarith
          have h7 : 0 ≤ x ^ 2 * exp (a / ν * x ^ 2 / 2) := by positivity
          calc x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β) ≤
                3 * (2 * C₂ / β + 1 / cutZ β) := mul_le_mul_of_nonneg_right h4 h3
            _ ≤ 3 * (1 / 12) := by linarith
        calc β * x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β) =
              β * (x ^ 2 * exp (a / ν * x ^ 2 / 2) * (2 * C₂ / β + 1 / cutZ β)) := by ring
          _ ≤ β * (3 * (1 / 12)) := mul_le_mul_of_nonneg_left h5 hβ0.le
          _ = β / 4 := by ring
      have hf : β * ν / 2 ≤ asmF K K' β ν (mZero K K' β ν) x := by
        have := (abs_le.mp (hc.trans hsmall)).1
        nlinarith
      have hw : exp (-1) ≤ ouW (a / ν) x := by
        unfold ouW
        apply exp_le_exp.mpr
        have h1 : a / ν * x ^ 2 / 2 ≤ 1 := by
          rw [div_mul_eq_mul_div, div_div, div_le_one (by positivity)]
          nlinarith
        linarith
      have hf2 : (β * ν) ^ 2 / 4 ≤ asmF K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) x := by
        have := mul_le_mul hf hf (by positivity) (by linarith)
        nlinarith
      have hE := exp_pos (-1)
      calc (β * ν) ^ 2 / 4 * exp (-1) ≤ (asmF K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) x) * ouW (a / ν) x :=
            mul_le_mul hf2 hw hE.le (mul_self_nonneg _)
        _ = _ := by ring
    have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hconst (hint.mono_set hsub)
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at this
    exact this
  -- combine
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  set X := ∫ x in Ioi 0, ouW a x *
      (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) with hX
  set Y := ∫ x in Ioi 0, ouW (a / ν) x *
      (asmF K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) with hY
  have hN := resN_nonneg
  have hsi : 0 < (√a)⁻¹ := inv_pos.mpr hsa
  have hY0 : 0 < (β * ν) ^ 2 / 4 * exp (-1) * (√a)⁻¹ := by positivity
  have hYpos : 0 < Y := lt_of_lt_of_le hY0 hlow
  have hratio : X / Y ≤ 12 * resN := by
    rw [div_le_iff₀ hYpos]
    have he3 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hee : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
    have hβν2 : 0 < (β * ν) ^ 2 := by positivity
    -- `X ≤ (√a)⁻¹(βν)²N ≤ 12N·(βν)²/(4e)·(√a)⁻¹ ≤ 12N·Y`
    have h1 : (√a)⁻¹ * ((β * ν) ^ 2 * resN) ≤
        12 * resN * ((β * ν) ^ 2 / 4 * exp (-1) * (√a)⁻¹) := by
      have h2 : 1 ≤ 3 * exp (-1) := by nlinarith [exp_pos (-1)]
      have h3 : 0 ≤ (√a)⁻¹ * ((β * ν) ^ 2 * resN) := by positivity
      nlinarith
    calc X ≤ (√a)⁻¹ * ((β * ν) ^ 2 * resN) := hup
      _ ≤ 12 * resN * ((β * ν) ^ 2 / 4 * exp (-1) * (√a)⁻¹) := h1
      _ ≤ 12 * resN * Y := mul_le_mul_of_nonneg_left hlow (by positivity)
  exact Real.le_sqrt_of_sq_le (hsq.trans hratio)

/-- **Theorem `fuelcommonv4:resolvent` for the constructed profiles, with uniform constants**: for
every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, the conclusions hold, the residue is
uniformly bounded (`‖P_f‖ ≤ C₁ = √(12N)`), and the regular part satisfies
`‖R_m(z)‖ ≤ 12(1 + C₁)/(a + |z|)` for `Re z ≥ -a/16`; in particular `‖R_m(z)‖ = O(a⁻¹)` on
`|z| = a/16`, uniformly in the constructed family. -/
theorem fuelcommonv4_family_uniform (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        H.Conclusions ∧
        ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤ √(12 * resN) ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
          ‖H.Rm z‖ ≤ 12 * (1 + √(12 * resN)) / ((mZero K K' β ν).2.2.2.1 + ‖z‖) := by
  obtain ⟨β₁, h1⟩ := commonHyp_family hF
  obtain ⟨β₂, h2⟩ := residue_family hF
  refine ⟨max β₁ β₂, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H⟩ := h1 β (le_trans (le_max_left _ _) hβ) ν hν
  have hP := h2 β (le_trans (le_max_right _ _) hβ) ν hν ha hcn
  refine ⟨ha, hEm, KE, hEK, hcn, H, H.conclusions, hP, fun z hz => ?_⟩
  have hR := (H.conclusions.2.1 z hz).1
  refine hR.trans ?_
  have hpos : 0 < (mZero K K' β ν).2.2.2.1 + ‖z‖ := by positivity
  rw [div_le_div_iff_of_pos_right hpos]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
        commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤
        ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ +
          ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ := norm_sub_le _ _
    _ ≤ 1 + √(12 * resN) := add_le_add ContinuousLinearMap.norm_id_le hP

end ThermoBlowup
