import ThermoBlowup.ExactGaugeDeriv

/-!
# The fuel component of the weak column is exponentially small

`pocket_mass`: for a classical solution of the fuel equation the value at the center is controlled by the natural flux
through a point `x₁ ≤ 1` of the pocket, divided by `|λ − μ|`; `pocket_diff`: the variation of `u` in the pocket.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- The variation of `u` in the pocket: `|u(x) − u(0)| ≤ Mxe^{bx²/2}` if `e^{−bx²/2}|u'| ≤ M`. -/
lemma pocket_diff {b x₁ M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) {u u1 u2 : ℝ → ℝ} (cu : ClassicalNeumann u u1 u2)
    (h1 : ∀ x ∈ Icc 0 x₁, ouW b x * |u1 x| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    |u x - u 0| ≤ M * x * Real.exp (b * x ^ 2 / 2) := by
  have hc1 : ContinuousOn u1 (Icc 0 x) := cu.cont1.mono Icc_subset_Ici_self
  have e : ∫ t in (0 : ℝ)..x, u1 t = u x - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (cu.cont0.mono Icc_subset_Ici_self)
      (fun t ht => cu.deriv1 t ht.1) (hc1.intervalIntegrable_of_Icc hx.1)
  rw [← e, ← Real.norm_eq_abs]
  have h2 : ∀ t ∈ Set.uIoc 0 x, ‖u1 t‖ ≤ M * Real.exp (b * x ^ 2 / 2) := by
    intro t ht
    rw [uIoc_of_le hx.1] at ht
    have h3 := h1 t ⟨ht.1.le, ht.2.trans hx.2⟩
    have h4 : ouW b t * Real.exp (b * t ^ 2 / 2) = 1 := by
      show Real.exp (-(b * t ^ 2 / 2)) * _ = 1
      rw [← Real.exp_add]; simp
    have h5 : |u1 t| ≤ M * Real.exp (b * t ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (b * t ^ 2 / 2)).le
      calc |u1 t| = ouW b t * Real.exp (b * t ^ 2 / 2) * |u1 t| := by rw [h4, one_mul]
        _ = ouW b t * |u1 t| * Real.exp (b * t ^ 2 / 2) := by ring
        _ ≤ _ := this
    rw [Real.norm_eq_abs]
    refine h5.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    have : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
    have := mul_le_mul_of_nonneg_left this hb
    linarith
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [sub_zero, abs_of_nonneg hx.1] at h3
  exact h3.trans (le_of_eq (by ring))

/-- **The value at the center of the pocket**: `|u(0)| ≤ 2b((M + 2Bε)/δ + M)`, for a solution of
`νu'' − axu' = (l − μ + E)u + Fv` with natural flux `≤ M`, `|u|, |v| ≤ B`, `E, F ≤ ε` on `[0, x₁]`, `|l − μ| ≥ δ`. -/
lemma pocket_mass {a ν b l μ x₁ M B ε δ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hb : b = a / ν) (hb1 : 2 ≤ b)
    (hx₁ : 1 / 2 ≤ x₁) (hx₁' : x₁ ≤ 1) (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ : 0 < δ) (hl : δ ≤ |l - μ|)
    {u u1 u2 v E F : ℝ → ℝ} (cu : ClassicalNeumann u u1 u2)
    (hu2 : ∀ x, u2 x = ν⁻¹ * (a * x * u1 x + (l - μ + E x) * u x + F x * v x))
    (h1 : ∀ x ∈ Icc 0 x₁, ouW b x * |u1 x| ≤ M) (hu : ∀ x ∈ Icc 0 x₁, |u x| ≤ B)
    (hv : ∀ x ∈ Icc 0 x₁, |v x| ≤ B) (hE : ∀ x ∈ Icc 0 x₁, |E x| ≤ ε) (hF : ∀ x ∈ Icc 0 x₁, |F x| ≤ ε) :
    |u 0| ≤ 2 * b * ((M + 2 * B * ε) / δ + M) := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 ≤ x₁ := by linarith
  have hab : a = ν * b := by rw [hb]; field_simp
  have hsub : Icc 0 x₁ ⊆ Ici 0 := Icc_subset_Ici_self
  have cW : Continuous (ouW b) := continuous_ouW b
  have hW1 : ∀ x, 0 < ouW b x ∧ ouW b x ≤ 1 := fun x => ⟨Real.exp_pos _, by
    show Real.exp (-(b * x ^ 2 / 2)) ≤ 1
    rw [Real.exp_le_one_iff]
    have : 0 ≤ b * x ^ 2 / 2 := by positivity
    linarith⟩
  -- the flux identity
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => ouW b x * (ν * u2 x - a * x * u1 x) := ⟨_, rfl⟩
  have cg : ContinuousOn g (Icc 0 x₁) := by
    rw [hg]
    exact cW.continuousOn.mul ((continuousOn_const.mul (cu.cont2.mono hsub)).sub
      ((continuousOn_const.mul continuousOn_id).mul (cu.cont1.mono hsub)))
  have e1 : ∫ x in (0 : ℝ)..x₁, g x = ν * (ouW b x₁ * u1 x₁) := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => ν * (ouW b x * u1 x)) hx0
      (continuousOn_const.mul (cW.continuousOn.mul (cu.cont1.mono hsub))) (f' := g) (fun x hx => by
        have h3 := ((hasDerivAt_ouW b x).fun_mul (cu.deriv2 x hx.1)).const_mul ν
        refine h3.congr_deriv ?_
        rw [hg, hab]; ring) (cg.intervalIntegrable_of_Icc hx0)
    rw [h2, cu.neumann]; ring
  -- the mass of `u`
  have cu0 : ContinuousOn (fun x => ouW b x * u x) (Icc 0 x₁) := cW.continuousOn.mul (cu.cont0.mono hsub)
  have e2 : (l - μ) * ∫ x in (0 : ℝ)..x₁, ouW b x * u x = (∫ x in (0 : ℝ)..x₁, g x) -
      ∫ x in (0 : ℝ)..x₁, (g x - (l - μ) * (ouW b x * u x)) := by
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable_of_Icc hx0)
      ((cu0.intervalIntegrable_of_Icc hx0).const_mul _), intervalIntegral.integral_const_mul]
    ring
  have e3 : |∫ x in (0 : ℝ)..x₁, (g x - (l - μ) * (ouW b x * u x))| ≤ 2 * B * ε := by
    rw [← Real.norm_eq_abs]
    have h2 : ∀ x ∈ Set.uIoc 0 x₁, ‖g x - (l - μ) * (ouW b x * u x)‖ ≤ 2 * B * ε := by
      intro x hx
      rw [uIoc_of_le hx0] at hx
      have hxI : x ∈ Icc 0 x₁ := ⟨hx.1.le, hx.2⟩
      have h3 : g x - (l - μ) * (ouW b x * u x) = ouW b x * (E x * u x + F x * v x) := by
        rw [hg]; simp only []; rw [hu2]; field_simp; ring
      rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos (hW1 x).1]
      have h4 : |E x * u x + F x * v x| ≤ 2 * B * ε := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h5 := mul_le_mul (hE x hxI) (hu x hxI) (abs_nonneg _) hε
        have h6 := mul_le_mul (hF x hxI) (hv x hxI) (abs_nonneg _) hε
        linarith
      exact (mul_le_mul (hW1 x).2 h4 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
    rw [sub_zero, abs_of_nonneg hx0] at h3
    exact h3.trans (mul_le_of_le_one_right (by positivity) hx₁')
  have e4 : |∫ x in (0 : ℝ)..x₁, g x| ≤ M := by
    rw [e1, abs_mul, abs_of_pos hν0, abs_mul, abs_of_pos (hW1 x₁).1]
    have := h1 x₁ ⟨hx0, le_rfl⟩
    exact (mul_le_mul hν1 this (mul_nonneg (hW1 x₁).1.le (abs_nonneg _)) zero_le_one).trans (by rw [one_mul])
  have e5 : |∫ x in (0 : ℝ)..x₁, ouW b x * u x| ≤ (M + 2 * B * ε) / δ := by
    rw [le_div_iff₀ hδ]
    have h2 : |l - μ| * |∫ x in (0 : ℝ)..x₁, ouW b x * u x| ≤ M + 2 * B * ε := by
      rw [← abs_mul, e2]
      exact (abs_sub _ _).trans (add_le_add e4 e3)
    have h3 := mul_le_mul_of_nonneg_right hl (abs_nonneg (∫ x in (0 : ℝ)..x₁, ouW b x * u x))
    linarith
  -- the deviation from the center
  have e6 : |∫ x in (0 : ℝ)..x₁, ouW b x * (u x - u 0)| ≤ M := by
    rw [← Real.norm_eq_abs]
    have h2 : ∀ x ∈ Set.uIoc 0 x₁, ‖ouW b x * (u x - u 0)‖ ≤ M := by
      intro x hx
      rw [uIoc_of_le hx0] at hx
      have hxI : x ∈ Icc 0 x₁ := ⟨hx.1.le, hx.2⟩
      have h3 := pocket_diff hb0.le hM cu h1 hxI
      have h4 : ouW b x * Real.exp (b * x ^ 2 / 2) = 1 := by
        show Real.exp (-(b * x ^ 2 / 2)) * _ = 1
        rw [← Real.exp_add]; simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hW1 x).1]
      calc ouW b x * |u x - u 0| ≤ ouW b x * (M * x * Real.exp (b * x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left h3 (hW1 x).1.le
        _ = M * x * (ouW b x * Real.exp (b * x ^ 2 / 2)) := by ring
        _ = M * x := by rw [h4, mul_one]
        _ ≤ M := mul_le_of_le_one_right hM (hx.2.trans hx₁')
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
    rw [sub_zero, abs_of_nonneg hx0] at h3
    exact h3.trans (mul_le_of_le_one_right hM hx₁')
  -- the mass of the weight
  have iW : IntervalIntegrable (ouW b) volume 0 x₁ := cW.intervalIntegrable _ _
  have e7 : 1 / (2 * b) ≤ ∫ x in (0 : ℝ)..x₁, ouW b x := by
    have hs : 1 / b ≤ x₁ := by rw [div_le_iff₀ hb0]; nlinarith
    have hs0 : 0 ≤ 1 / b := by positivity
    have h2 : ∫ x in (0 : ℝ)..(1 / b), ouW b x ≤ ∫ x in (0 : ℝ)..x₁, ouW b x :=
      intervalIntegral.integral_mono_interval le_rfl hs0 hs
        (Eventually.of_forall fun x => (hW1 x).1.le) iW
    refine le_trans ?_ h2
    have h3 : ∫ _ in (0 : ℝ)..(1 / b), (1 / 2 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / b), ouW b x := by
      refine intervalIntegral.integral_mono_on hs0 intervalIntegrable_const (cW.intervalIntegrable _ _)
        fun x hx => ?_
      show (1 / 2 : ℝ) ≤ Real.exp (-(b * x ^ 2 / 2))
      have h4 : b * x ^ 2 / 2 ≤ 1 / 2 := by
        have h5 : x ^ 2 ≤ (1 / b) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
        have h6 : b * x ^ 2 ≤ b * (1 / b) ^ 2 := mul_le_mul_of_nonneg_left h5 hb0.le
        have h7 : b * (1 / b) ^ 2 = 1 / b := by field_simp
        have h8 : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
        linarith
      have h5 := Real.add_one_le_exp (-(b * x ^ 2 / 2))
      linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
    refine le_trans (le_of_eq ?_) h3
    field_simp
  have e8 : u 0 * ∫ x in (0 : ℝ)..x₁, ouW b x = (∫ x in (0 : ℝ)..x₁, ouW b x * u x) -
      ∫ x in (0 : ℝ)..x₁, ouW b x * (u x - u 0) := by
    have h2 : ContinuousOn (fun x => ouW b x * (u x - u 0)) (Icc 0 x₁) :=
      cW.continuousOn.mul ((cu.cont0.mono hsub).sub continuousOn_const)
    rw [← intervalIntegral.integral_sub (cu0.intervalIntegrable_of_Icc hx0) (h2.intervalIntegrable_of_Icc hx0),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have e9 : |u 0| * (1 / (2 * b)) ≤ (M + 2 * B * ε) / δ + M := by
    have h2 := mul_le_mul_of_nonneg_left e7 (abs_nonneg (u 0))
    have h3 : |u 0| * ∫ x in (0 : ℝ)..x₁, ouW b x = |u 0 * ∫ x in (0 : ℝ)..x₁, ouW b x| := by
      rw [abs_mul, abs_of_nonneg (le_trans (by positivity) e7)]
    rw [h3, e8] at h2
    exact h2.trans ((abs_sub _ _).trans (add_le_add e5 e6))
  have h2 := mul_le_mul_of_nonneg_left e9 (by positivity : 0 ≤ 2 * b)
  calc |u 0| = 2 * b * (|u 0| * (1 / (2 * b))) := by field_simp
    _ ≤ _ := h2

/-- **The norm of a function that is almost constant in the pocket and moderate outside.** -/
lemma pocket_norm {a b x₁ M T U₀ A : ℝ} {k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hx₁ : 9 / 10 ≤ x₁) (hx₁' : x₁ ≤ 1)
    (hM : 0 ≤ M) {u : ℝ → ℝ} (cu : ContinuousOn u (Ici 0))
    (hA : ∀ x, 0 < x → |u x| ≤ A * (1 + x) ^ k)
    (hd : ∀ x ∈ Icc 0 x₁, |u x - u 0| ≤ M * x * Real.exp (b * x ^ 2 / 2)) (h0 : |u 0| ≤ U₀)
    (hu : ∀ x, x₁ ≤ x → |u x| ≤ T * (1 + x) ^ (1 / 2 : ℝ)) :
    ∫ x in Ioi (0 : ℝ), ouW a x * u x ^ 2 ≤ 2 * U₀ ^ 2 + 2 * M ^ 2 * Real.exp (b - a / 2) +
      T ^ 2 * (Real.exp (-((a - 1) * x₁ ^ 2 / 2)) * (3 * ((Nat.ceil (2 * (1 / 2 : ℝ))).factorial : ℝ) * Real.exp 2)) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 ≤ x₁ := by linarith
  obtain ⟨hint, -⟩ := sq_int ha0 cu hA
  have hU : Ioi (0 : ℝ) = Ioc 0 x₁ ∪ Ioi x₁ := (Ioc_union_Ioi_eq_Ioi hx0).symm
  have i1 : IntegrableOn (fun x => ouW a x * u x ^ 2) (Ioc 0 x₁) := hint.mono_set Ioc_subset_Ioi_self
  have i2 : IntegrableOn (fun x => ouW a x * u x ^ 2) (Ioi x₁) := hint.mono_set (Ioi_subset_Ioi hx0)
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  refine add_le_add ?_ ?_
  · -- the pocket
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * U₀ ^ 2 + 2 * M ^ 2 * Real.exp (b - a / 2) := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have h1 : ∫ x in Ioc 0 x₁, ouW a x * u x ^ 2 ≤ ∫ _ in Ioc 0 x₁, c := by
      refine setIntegral_mono_on i1 (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
      have hxI : x ∈ Icc 0 x₁ := ⟨hx.1.le, hx.2⟩
      have hx1 : x ≤ 1 := hx.2.trans hx₁'
      have h2 := hd x hxI
      have h3 : |u x| ≤ U₀ + M * Real.exp (b * x ^ 2 / 2) := by
        have h4 : |u x| ≤ |u x - u 0| + |u 0| := by
          have := abs_add_le (u x - u 0) (u 0)
          rwa [sub_add_cancel] at this
        have h5 : M * x * Real.exp (b * x ^ 2 / 2) ≤ M * Real.exp (b * x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hx1) (Real.exp_pos _).le
        linarith
      have h4 : u x ^ 2 ≤ 2 * U₀ ^ 2 + 2 * (M * Real.exp (b * x ^ 2 / 2)) ^ 2 := by
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at h5
        have := sq_nonneg (U₀ - M * Real.exp (b * x ^ 2 / 2))
        nlinarith
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx1
      have h5 : ouW a x * Real.exp (b * x ^ 2 / 2) ^ 2 ≤ Real.exp (b - a / 2) := by
        show Real.exp (-(a * x ^ 2 / 2)) * _ ≤ _
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h6 : (b - a / 2) * x ^ 2 ≤ (b - a / 2) * 1 := mul_le_mul_of_nonneg_left hx2 (by linarith)
        push_cast
        linarith
      have h6 : ouW a x ≤ 1 := by
        show Real.exp (-(a * x ^ 2 / 2)) ≤ 1
        rw [Real.exp_le_one_iff]
        have : 0 ≤ a * x ^ 2 / 2 := by positivity
        linarith
      have h7 : 0 < ouW a x := Real.exp_pos _
      calc ouW a x * u x ^ 2 ≤ ouW a x * (2 * U₀ ^ 2 + 2 * (M * Real.exp (b * x ^ 2 / 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 h7.le
        _ = ouW a x * (2 * U₀ ^ 2) + 2 * M ^ 2 * (ouW a x * Real.exp (b * x ^ 2 / 2) ^ 2) := by ring
        _ ≤ 1 * (2 * U₀ ^ 2) + 2 * M ^ 2 * Real.exp (b - a / 2) :=
            add_le_add (mul_le_mul_of_nonneg_right h6 (by positivity))
              (mul_le_mul_of_nonneg_left h5 (by positivity))
        _ = c := by rw [hc]; ring
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0, hc]
    exact mul_le_of_le_one_left (by rw [← hc]; exact hc0) hx₁'
  · -- outside the pocket
    obtain ⟨j1, j2⟩ := tail_moment (a := a) (r := x₁) (J := 1 / 2) ha hx0 (by norm_num)
    have h1 : ∫ x in Ioi x₁, ouW a x * u x ^ 2 ≤ ∫ x in Ioi x₁, T ^ 2 * (ouW a x * (1 + x) ^ (2 * (1 / 2 : ℝ))) := by
      refine setIntegral_mono_on i2 (j1.const_mul _) measurableSet_Ioi fun x hx => ?_
      have hx' : x₁ < x := hx
      have h2 := hu x hx'.le
      have h3 : 0 ≤ 1 + x := by linarith
      have h4 : u x ^ 2 ≤ T ^ 2 * (1 + x) ^ (2 * (1 / 2 : ℝ)) := by
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 + x) ^ (1 / 2 : ℝ)), ← Real.rpow_mul h3] at h5
        have e : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 2 * (1 / 2) := by norm_num
        rwa [e] at h5
      calc ouW a x * u x ^ 2 ≤ ouW a x * (T ^ 2 * (1 + x) ^ (2 * (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = _ := by ring
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left j2 (sq_nonneg _)

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- `a(β) → ∞` along the constructed family. -/
lemma refA_tendsto (hνI : ν ∈ Icc (1 / 2 : ℝ) 1) : Tendsto (refA ν) atTop atTop := by
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop βC] with β hβ
  exact (hCF β hβ ν hνI).hloga

/-- `μ ≤ 2a²e^{−a/(2ν)}`. -/
lemma refMu_le {a μ : ℝ} (ha : 50000 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (h : |μ - a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))))) :
    μ ≤ 2 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : √(2 * a / (π * ν)) ≤ a := by
    rw [Real.sqrt_le_left ha0.le, div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ π * ν := by nlinarith [Real.pi_gt_three]
    have h3 : 2 * a ≤ a ^ 2 := by nlinarith
    exact h3.trans (le_mul_of_one_le_right (by positivity) h2)
  obtain ⟨G, hG⟩ : ∃ G, G = a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))) := ⟨_, rfl⟩
  rw [← hG] at h
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have h2 := (abs_le.mp h).2
  have h3 : 5 / a * G ≤ 1 * G := mul_le_mul_of_nonneg_right (by rw [div_le_one ha0]; linarith) hG0
  have h4 : G ≤ a ^ 2 * Real.exp (-(a / (2 * ν))) := by
    rw [hG]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [sq]; exact mul_le_mul_of_nonneg_left h1 ha0.le
  linarith

/-- The arithmetic of `weak_small`: all terms are `≤ N(a)e^{−c₂a}`. -/
lemma weak_arith {a b P μ T M ε U₀ x₁ s : ℝ} (ha : 50000 ≤ a) (hν0 : 0 < ν) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hb : b = a / ν) (hs : s = min (ν⁻¹ - 1) (1 / 4)) (hT : 1 ≤ T) (hP0 : 0 < P) (hP1 : 1 ≤ P)
    (hexpP : Real.exp (a / 2) ≤ P) (hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2)) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 2 * a ^ 2 * Real.exp (-(a / (2 * ν)))) (hM : M = 73 * a * T * μ) (hε : 0 ≤ ε)
    (hεP : P * ε ≤ 1 / P) (hU : U₀ = 2 * b * ((M + 2 * (2 * T) * ε) / (1 / P) + M)) (hx₁ : 9 / 10 ≤ x₁) :
    2 * U₀ ^ 2 + 2 * M ^ 2 * Real.exp (b - a / 2) +
      T ^ 2 * (Real.exp (-((a - 1) * x₁ ^ 2 / 2)) * (3 * ((Nat.ceil (2 * (1 / 2 : ℝ))).factorial : ℝ) * Real.exp 2)) ≤
        10 ^ 9 * (a ^ 12 * T ^ 2) * Real.exp (-(s * a)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hνi : 1 < ν⁻¹ := by rw [one_lt_inv₀ hν0]; exact hν2
  have hs0 : 0 < s := by rw [hs]; exact lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ ν⁻¹ - 1 := by rw [hs]; exact min_le_left _ _
  have hs2 : s ≤ 1 / 4 := by rw [hs]; exact min_le_right _ _
  have hT0 : 0 < T := by linarith
  have hb2 : b ≤ 2 * a := by rw [hb, div_le_iff₀ hν0]; nlinarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbν : b = a * ν⁻¹ := by rw [hb, div_eq_mul_inv]
  have e0 : a / (2 * ν) = b / 2 := by rw [hb]; field_simp
  rw [e0] at hμ
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(s / 2 * a)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  -- `Pμ ≤ 32a⁴q`
  have h1 : P * μ ≤ 32 * a ^ 4 * q := by
    have h2 : 4 * (1 + a) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    have h3 : P ≤ 16 * a ^ 2 * Real.exp (a / 2) :=
      hPa.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have h4 := mul_le_mul h3 hμ hμ0 (by positivity)
    refine h4.trans ?_
    have h5 : Real.exp (a / 2) * Real.exp (-(b / 2)) ≤ q := by
      rw [hq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hs1 ha0.le
      rw [hbν]; linarith
    calc 16 * a ^ 2 * Real.exp (a / 2) * (2 * a ^ 2 * Real.exp (-(b / 2))) =
          32 * a ^ 4 * (Real.exp (a / 2) * Real.exp (-(b / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hiP : 1 / P ≤ q := by
    rw [div_le_iff₀ hP0, hq]
    have h2 : Real.exp (-(a / 2)) ≤ Real.exp (-(s / 2 * a)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hs2 ha0.le
      linarith
    have h3 := mul_le_mul h2 hexpP (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    exact h3
  -- `PM`
  have hPM : P * M ≤ 2336 * a ^ 5 * T * q := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 73 * a * T)
    calc P * M = 73 * a * T * (P * μ) := by rw [hM]; ring
      _ ≤ 73 * a * T * (32 * a ^ 4 * q) := this
      _ = _ := by ring
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hMP : M ≤ P * M := le_mul_of_one_le_left hM0 hP1
  have hU0 : 0 ≤ U₀ := by rw [hU]; positivity
  have ha5 : 1 ≤ a ^ 5 := one_le_pow₀ ha1
  have hUb : U₀ ≤ 20000 * a ^ 6 * T * q := by
    have h2 : (M + 2 * (2 * T) * ε) / (1 / P) + M = P * M + 4 * T * (P * ε) + M := by field_simp; ring
    have h3 : 4 * T * (P * ε) ≤ 4 * T * q := mul_le_mul_of_nonneg_left (hεP.trans hiP) (by positivity)
    have h4 : 4 * T * q ≤ 4 * a ^ 5 * T * q := by
      have := mul_le_mul_of_nonneg_right ha5 (by positivity : 0 ≤ 4 * (T * q))
      linarith
    have h5 : P * M + 4 * T * (P * ε) + M ≤ 4676 * a ^ 5 * T * q := by linarith
    rw [hU, h2]
    have h6 : 0 ≤ P * M + 4 * T * (P * ε) + M := by positivity
    calc 2 * b * (P * M + 4 * T * (P * ε) + M) ≤ 4 * a * (4676 * a ^ 5 * T * q) :=
          mul_le_mul (by linarith) h5 h6 (by positivity)
      _ = 18704 * (a ^ 6 * T * q) := by ring
      _ ≤ 20000 * (a ^ 6 * T * q) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hqq : q ^ 2 = Real.exp (-(s * a)) := by rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (-(s * a)) := ⟨_, rfl⟩
  rw [← hQ] at hqq ⊢
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.exp_pos _
  have ha12 : ∀ {k : ℕ}, k ≤ 12 → a ^ k ≤ a ^ 12 := fun hk => pow_le_pow_right₀ ha1 hk
  -- first term
  have t1 : 2 * U₀ ^ 2 ≤ 8 * 10 ^ 8 * (a ^ 12 * T ^ 2) * Q := by
    have := pow_le_pow_left₀ hU0 hUb 2
    calc 2 * U₀ ^ 2 ≤ 2 * (20000 * a ^ 6 * T * q) ^ 2 := by linarith
      _ = 8 * 10 ^ 8 * (a ^ 12 * T ^ 2) * q ^ 2 := by ring
      _ = _ := by rw [hqq]
  -- second term
  have t2 : 2 * M ^ 2 * Real.exp (b - a / 2) ≤ 50000 * (a ^ 12 * T ^ 2) * Q := by
    have h2 : M ≤ 146 * a ^ 3 * T * Real.exp (-(b / 2)) := by
      have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 73 * a * T)
      calc M = 73 * a * T * μ := hM
        _ ≤ 73 * a * T * (2 * a ^ 2 * Real.exp (-(b / 2))) := this
        _ = _ := by ring
    have h3 := pow_le_pow_left₀ hM0 h2 2
    have h4 : Real.exp (-(b / 2)) ^ 2 * Real.exp (b - a / 2) ≤ Q := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, hQ]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hs2 ha0.le
      push_cast; linarith
    calc 2 * M ^ 2 * Real.exp (b - a / 2) ≤
          2 * (146 * a ^ 3 * T * Real.exp (-(b / 2))) ^ 2 * Real.exp (b - a / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 42632 * (a ^ 6 * T ^ 2) * (Real.exp (-(b / 2)) ^ 2 * Real.exp (b - a / 2)) := by ring
      _ ≤ 42632 * (a ^ 6 * T ^ 2) * Q := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 50000 * (a ^ 12 * T ^ 2) * Q := by
          refine mul_le_mul_of_nonneg_right ?_ hQ0.le
          have := mul_le_mul_of_nonneg_right (ha12 (by norm_num : 6 ≤ 12)) (sq_nonneg T)
          have h5 : 0 ≤ a ^ 12 * T ^ 2 := by positivity
          linarith
  -- third term
  have t3 : T ^ 2 * (Real.exp (-((a - 1) * x₁ ^ 2 / 2)) *
      (3 * ((Nat.ceil (2 * (1 / 2 : ℝ))).factorial : ℝ) * Real.exp 2)) ≤ 24 * (a ^ 12 * T ^ 2) * Q := by
    have h2 : Nat.ceil (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2, Nat.factorial_one, Nat.cast_one, mul_one]
    have he2 : Real.exp 2 ≤ 8 := by
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
      exact this.trans (by norm_num)
    have h3 : Real.exp (-((a - 1) * x₁ ^ 2 / 2)) ≤ Q := by
      rw [hQ]
      refine Real.exp_le_exp.mpr ?_
      have h4 : (9 / 10 : ℝ) ^ 2 ≤ x₁ ^ 2 := pow_le_pow_left₀ (by norm_num) hx₁ 2
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ a - 1)
      have h6 := mul_le_mul_of_nonneg_right hs2 ha0.le
      linarith
    have h4 : (1 : ℝ) ≤ a ^ 12 := one_le_pow₀ ha1
    calc T ^ 2 * (Real.exp (-((a - 1) * x₁ ^ 2 / 2)) * (3 * Real.exp 2)) ≤ T ^ 2 * (Q * 24) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg T)
          exact mul_le_mul h3 (by linarith) (by positivity) hQ0.le
      _ = 24 * (1 * T ^ 2) * Q := by ring
      _ ≤ 24 * (a ^ 12 * T ^ 2) * Q := by
          refine mul_le_mul_of_nonneg_right ?_ hQ0.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg T)) (by norm_num)
  have h5 : 0 ≤ a ^ 12 * T ^ 2 * Q := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The fuel component of the weak column tends to zero**: `‖φ_{s,u}‖ < 1/2` for all large `β`. -/
theorem weak_small (h : IsNamed PF lam) : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
    ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ < 1 / 2 := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨K₀, hK₀, hcore⟩ := central_core_family hν1 hν2 h.named.central hω.1.continuous hω.2.1 hω.2.2
    (le_refl (0 : ℝ))
  obtain ⟨KZ, Cr, C, n, -, -, hC, β₁, h1⟩ := hcore K₀ le_rfl
  obtain ⟨β₂, h2⟩ := faRegional_at (H := 0) (K := K₀) le_rfl (by linarith)
  obtain ⟨β₃, h3⟩ := h.columns_classical
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₅, h5⟩ := assembled_mu canonColdFamily
  obtain ⟨β₆, h6⟩ := mZero_spec canonColdFamily
  obtain ⟨β₇, h7⟩ := eventually_atTop.mp
    (h.named.central.asympS.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -(1 / 2))))
  -- the final smallness
  obtain ⟨s, hs⟩ : ∃ s, s = min (ν⁻¹ - 1) (1 / 4) := ⟨_, rfl⟩
  have hνi : 1 < ν⁻¹ := by rw [one_lt_inv₀ hν0]; exact hν2
  have hs0 : 0 < s := by rw [hs]; exact lt_min (by linarith) (by norm_num)
  have hlim : Tendsto (fun β => 10 ^ 9 * C ^ 2 * (refA ν β ^ (12 + 2 * n) * Real.exp (-(s * refA ν β))))
      atTop (𝓝 0) := by
    have h8 : Tendsto (fun a : ℝ => a ^ (12 + 2 * n) * Real.exp (-(s * a))) atTop (𝓝 0) := by
      have h9 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (12 + 2 * n)).comp
        (tendsto_id.const_mul_atTop hs0)
      have h10 := h9.const_mul ((s ^ (12 + 2 * n))⁻¹)
      rw [mul_zero] at h10
      refine h10.congr fun a => ?_
      simp only [Function.comp_apply, id_eq, mul_pow]
      field_simp
    have h9 := (h8.comp (refA_tendsto hνI)).const_mul (10 ^ 9 * C ^ 2)
    rw [mul_zero] at h9
    exact h9
  obtain ⟨β₈, h8⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈)), fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hb
  obtain ⟨xc, sc, xh, Z, F, hcol⟩ := h1 β b1
  have FR := h2 β b2 ν hν1 hν2
  obtain ⟨cu, cv⟩ := h3 β hβ b3 .weak
  have F0 := h4 β b4 ν hνI
  obtain ⟨hy, -⟩ := h6 β b6 ν hνI
  have hmu : |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) :=
    h5 β b5 ν hνI _ hy
  have hS := h7 β b7
  have hfin := h8 β b8
  have he := h.eig_eq β hβ .weak
  have hφ := (PF.five β hβ).hphi_eig .weak
  have hn := (PF.five β hβ).hnorm_weak
  have B := (hcol (PF.coupled β hβ) _ ((PF.five β hβ).phi .weak) hφ (Or.inl ⟨he, hn⟩) _ rfl).2.2.2
  have hφe := phi_eq_toX2 (PF.five β hβ) .weak
  have ha : 50000 ≤ refA ν β := F0.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP12 := F.hP12
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hμ0 : 0 ≤ refMu ν β := F.hμ0.le
  have hx1 := F.hxc1
  have hx2 : xc ≤ 1 := F.hxcK.trans F.hK1
  obtain ⟨T, hT⟩ : ∃ T, T = C * refA ν β ^ n := ⟨_, rfl⟩
  rw [← hT] at B
  have hT1 := B.hT
  have hT0 : 0 < T := by linarith
  have hbν : 2 ≤ refA ν β / ν := by rw [le_div_iff₀ hν0]; linarith
  have hab : refA ν β ≤ refA ν β / ν := by rw [le_div_iff₀ hν0]; nlinarith
  -- the pocket bounds
  obtain ⟨M, hM⟩ : ∃ M, M = 73 * refA ν β * T * refMu ν β := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have q1 : ∀ x ∈ Icc 0 xc, ouW (refA ν β / ν) x * |phiU1 (PF.five β hβ) .weak x| ≤ M := by
    intro x hx
    have hxI : x ∈ Icc 0 (cutPoint (-K₀) (Dyn.refP ν β)) := ⟨hx.1, hx.2.trans F.hxcK⟩
    obtain ⟨⟨r1, -⟩, -, -⟩ := B.cold x hxI
    obtain ⟨-, r2, -⟩ := FR.cold x hxI
    have m0 : 0 < ouW (refA ν β / ν) x := Real.exp_pos _
    have r3 : |phiU1 (PF.five β hβ) .weak x| ≤ ‖ouRepD (PF.coupled β hβ).ha
        ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x‖ := Complex.abs_re_le_norm _
    obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
      ((PF.five β hβ).phi .weak : H2Space (refA ν β)) := ⟨_, rfl⟩
    have hc1 := B.hc
    rw [← hc] at r1 hc1
    have r4 : ‖ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x‖ ≤
        ‖ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x -
          c * (refFaU1 ν β x : ℂ)‖ + ‖c‖ * |refFaU1 ν β x| := by
      have := norm_add_le (ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x -
          c * (refFaU1 ν β x : ℂ)) (c * (refFaU1 ν β x : ℂ))
      rwa [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    have r5 : ouW (refA ν β / ν) x * |refFaU1 ν β x| ≤ 72 * refA ν β * (refMu ν β * Dyn.refP ν β) := by
      unfold refFaU1; rw [abs_neg]; exact r2
    have r6 : ‖c‖ * (ouW (refA ν β / ν) x * |refFaU1 ν β x|) ≤ 72 * refA ν β * T * refMu ν β := by
      have := mul_le_mul hc1 r5 (mul_nonneg m0.le (abs_nonneg _)) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    have r7 : T * refMu ν β ≤ refA ν β * T * refMu ν β := by
      have := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hT0.le hμ0)
      linarith
    calc ouW (refA ν β / ν) x * |phiU1 (PF.five β hβ) .weak x| ≤ ouW (refA ν β / ν) x *
          (‖ouRepD (PF.coupled β hβ).ha ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x -
            c * (refFaU1 ν β x : ℂ)‖ + ‖c‖ * |refFaU1 ν β x|) :=
          mul_le_mul_of_nonneg_left (r3.trans r4) m0.le
      _ = ouW (refA ν β / ν) x * ‖ouRepD (PF.coupled β hβ).ha
            ((PF.five β hβ).phi .weak : H2Space (refA ν β)).1 x - c * (refFaU1 ν β x : ℂ)‖ +
          ‖c‖ * (ouW (refA ν β / ν) x * |refFaU1 ν β x|) := by ring
      _ ≤ T * refMu ν β + 72 * refA ν β * T * refMu ν β := add_le_add r1 r6
      _ ≤ M := by rw [hM]; linarith
  have valU : ∀ x, 0 ≤ x → |(PF.five β hβ).phiU .weak x| ≤ T * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [phiU_of_nonneg _ _ hx]
    exact (Complex.abs_re_le_norm _).trans (B.val x hx).1
  have valV : ∀ x, 0 ≤ x → |(PF.five β hβ).phiV .weak x| ≤ T * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [phiV_of_nonneg _ _ hx]
    exact (Complex.abs_re_le_norm _).trans (B.val x hx).2
  have two : ∀ x ∈ Icc 0 xc, T * (1 + x) ^ (1 / 2 : ℝ) ≤ 2 * T := by
    intro x hx
    have h9 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by norm_num)
    rw [Real.rpow_one] at h9
    have := mul_le_mul_of_nonneg_left (h9.trans (by linarith [hx.2] : 1 + x ≤ 2)) hT0.le
    linarith
  -- the eigenvalue
  have hlam : 1 / Dyn.refP ν β ≤ |lam .weak β - refMu ν β| := by
    have hA4 : 0 < refA ν β ^ 4 := by positivity
    have h9 : lam .weak β * ((1 - ν) * Dyn.refP ν β) < -(1 / 2) * refA ν β ^ 4 := by
      have := mul_lt_mul_of_pos_right hS hA4
      have e : lam .weak β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) * refA ν β ^ 4 =
          lam .weak β * ((1 - ν) * Dyn.refP ν β) := by field_simp
      rwa [e] at this
    have h10 : 1 ≤ refA ν β ^ 4 / 2 := by
      have : (2 : ℝ) ^ 4 ≤ refA ν β ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith
    have h11 : lam .weak β < 0 := by
      by_contra h12
      push Not at h12
      have : 0 ≤ lam .weak β * ((1 - ν) * Dyn.refP ν β) :=
        mul_nonneg h12 (mul_nonneg (by linarith) hP0.le)
      linarith
    have h12 : 1 ≤ -lam .weak β * Dyn.refP ν β := by
      have h13 : 0 ≤ ν * (-lam .weak β * Dyn.refP ν β) :=
        mul_nonneg hν0.le (mul_nonneg (by linarith) hP0.le)
      linarith
    rw [div_le_iff₀ hP0]
    have h13 : -lam .weak β ≤ |lam .weak β - refMu ν β| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    exact h12.trans (mul_le_mul_of_nonneg_right h13 hP0.le)
  -- the reaction in the pocket
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Dyn.refP ν β ^ (-((0 : ℝ) + 12)) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεP : Dyn.refP ν β * ε ≤ 1 / Dyn.refP ν β := by
    have h9 : ε ≤ Dyn.refP ν β ^ (-(2 : ℝ)) := by
      rw [hε]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h10 : Dyn.refP ν β ^ (-(2 : ℝ)) = 1 / Dyn.refP ν β ^ 2 := by
      rw [Real.rpow_neg hP0.le, one_div]; norm_cast
    rw [h10] at h9
    have := mul_le_mul_of_nonneg_left h9 hP0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have hEb : ∀ x ∈ Icc 0 xc, |(PF.coupled β hβ).prof.E x| ≤ ε := fun x hx => by
    rw [(PF.coupled β hβ).hE_eq, abs_of_nonneg (F.hE x hx.1).1, hε]; exact (F.hcold x hx).1
  have hFb : ∀ x ∈ Icc 0 xc, |(PF.coupled β hβ).prof.F x| ≤ ε := fun x hx => by
    rw [(PF.coupled β hβ).hF_eq, hε]
    have h9 := (F.hF x hx.1).1
    have h10 := (F.hcold x hx).2
    exact (abs_of_nonneg h9).trans_le h10
  have eμ : (PF.coupled β hβ).prof.μ = refMu ν β := (PF.coupled β hβ).hμ_eq
  have hu0 := pocket_mass (a := refA ν β) (ν := ν) (b := refA ν β / ν) (l := lam .weak β) (μ := refMu ν β)
    (x₁ := xc) (M := M) (B := 2 * T) (ε := ε) (δ := 1 / Dyn.refP ν β) hν0 hν2.le rfl hbν (by linarith) hx2 hM0
    (by positivity) hε0 (by positivity) hlam cu (E := (PF.coupled β hβ).prof.E) (F := (PF.coupled β hβ).prof.F)
    (v := (PF.five β hβ).phiV .weak) (fun x => by rw [← he, ← eμ]; rfl) q1
    (fun x hx => (valU x hx.1).trans (two x hx)) (fun x hx => (valV x hx.1).trans (two x hx)) hEb hFb
  obtain ⟨U₀, hU₀⟩ : ∃ U, U = 2 * (refA ν β / ν) * ((M + 2 * (2 * T) * ε) / (1 / Dyn.refP ν β) + M) := ⟨_, rfl⟩
  rw [← hU₀] at hu0
  obtain ⟨A, k, hA⟩ := cu.growth
  have hN := pocket_norm (a := refA ν β) (b := refA ν β / ν) (x₁ := xc) (M := M) (T := T) (U₀ := U₀) (A := A)
    (k := k) ha1 hab hx1 hx2 hM0 cu.cont0 (fun x hx => (hA x hx).1)
    (fun x hx => pocket_diff (by linarith) hM0 cu q1 hx) hu0 (fun x hx => valU x (by linarith))
  have hW := weak_arith (ν := ν) (a := refA ν β) (b := refA ν β / ν) (P := Dyn.refP ν β) (μ := refMu ν β) (T := T)
    (M := M) (ε := ε) (U₀ := U₀) (x₁ := xc) (s := s) ha hν0 hν1 hν2 rfl hs hT1 hP0 hP1 F.hexpP F.hPa hμ0
    (refMu_le ha hν1 hmu) hM hε0 hεP hU₀ hx1
  have hsq := hN.trans hW
  have e3 : 10 ^ 9 * (refA ν β ^ 12 * T ^ 2) * Real.exp (-(s * refA ν β)) =
      10 ^ 9 * C ^ 2 * (refA ν β ^ (12 + 2 * n) * Real.exp (-(s * refA ν β))) := by
    rw [hT, pow_add, pow_mul']; ring
  rw [e3] at hsq
  have hsq2 := lt_of_le_of_lt hsq hfin
  -- the norm
  have e4 : ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (PF.five β hβ).phiU .weak x ^ 2 := by
    have e5 := (sq_int ha0 cu.cont0 (fun x hx => (hA x hx).1)).2
    rw [hφe]
    refine Eq.trans ?_ e5
    rfl
  rw [← e4] at hsq2
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hsq2.trans_eq (by norm_num))

/-- **The temperature component dominates the weak column.** -/
theorem weak_dominated (h : IsNamed PF lam) : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
    ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ <
      ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖ := by
  obtain ⟨β₀, h0⟩ := weak_small h
  refine ⟨β₀, fun β hβ hb => ?_⟩
  have h1 := h0 β hβ hb
  have hn := (PF.five β hβ).hnorm_weak
  by_contra hcon
  push Not at hcon
  rw [Prod.norm_def, max_eq_left hcon] at hn
  linarith

end Family

end ThermoBlowup.Dyn.Final
