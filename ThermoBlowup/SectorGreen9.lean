/-
# Task F, part 15: the integral bounds `nativesectorv4:L1` and `nativesectorv4:L2`

Under the cut hypotheses (`|h| + 2 < Z`, `Z + |c₀| ≤ P/2`) and the size hypotheses
`4a ≤ γP`, `2aZ ≤ P` (`γ = √c_h/2`; in the paper `a ≍ log P`, `Z = K log P`), uniformly for
`y ∈ [-Z, Z]` (`native_L1`, `native_L2`):

  `∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)| dη ≤ C_tr (360 + 900/γ + 9·10⁶/γ²) Z²`,
  `∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)|² dη ≤ C_tr² (64800 + 302400/γ + 2·10¹⁰/γ²) Z³`,

with `C_tr = 6 + 4/c_h`, and both integrands are integrable. The proof splits `(-Z, ∞)` at
`t_y` and `H`: the core bound on `(-Z, t_y]` (length `≤ 2Z`, `|G| ≤ 12 C_tr Z`), the hot-barrier
decay on `(t_y, H]`, and `native_far_common` on `(H, ∞)` with `dη = P dx`.
-/
import ThermoBlowup.SectorGreen8

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

/-! ### Elementary integrals and inequalities -/

/-- `∫_c^∞ A e^{-k(η - c)} dη = A/k`. -/
lemma exp_decay_integral {c k A : ℝ} (hk : 0 < k) :
    IntegrableOn (fun η => A * Real.exp (-(k * (η - c)))) (Ioi c) ∧
      ∫ η in Ioi c, A * Real.exp (-(k * (η - c))) = A / k := by
  have e : ∀ η, A * Real.exp (-(k * (η - c))) = A * Real.exp (k * c) * Real.exp (-k * η) := by
    intro η; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hi := (integrableOn_exp_mul_Ioi (a := -k) (by linarith) c).const_mul (A * Real.exp (k * c))
  refine ⟨IntegrableOn.congr_fun hi (fun η _ => (e η).symm) measurableSet_Ioi, ?_⟩
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  rw [mul_assoc, show Real.exp (k * c) * (-Real.exp (-k * c) / -k) =
    Real.exp (k * c) * Real.exp (-k * c) / k by ring, ← Real.exp_add]
  ring_nf; rw [Real.exp_zero]; ring

/-- `t e^{-t} ≤ 1`. -/
lemma mul_exp_neg_le_one (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  have h := Real.add_one_le_exp t
  have h1 : t ≤ Real.exp t := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h1

/-- `P² e^{-2kP} ≤ 1/k²` for `P ≥ 0`. -/
lemma sq_mul_exp_le {k P : ℝ} (hk : 0 < k) (hP : 0 ≤ P) :
    P ^ 2 * Real.exp (-(2 * k * P)) ≤ 1 / k ^ 2 := by
  have h := mul_exp_neg_le_one (k * P)
  have h0 : 0 ≤ k * P * Real.exp (-(k * P)) := by positivity
  have e : P ^ 2 * Real.exp (-(2 * k * P)) = (k * P * Real.exp (-(k * P))) ^ 2 / k ^ 2 := by
    rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]
    field_simp
    ring_nf
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- `(1 + x²)e^{-a(x² - 4)/16} ≤ 384 e^{-(x - 2)/8}` for `x ≥ 2`, `a ≥ 1`. -/
lemma gauss_tail {a x : ℝ} (ha : 1 ≤ a) (hx : 2 ≤ x) :
    (1 + x ^ 2) * Real.exp (-(a * (x ^ 2 - 4) / 16)) ≤ 384 * Real.exp (-((x - 2) / 8)) := by
  set u := x - 2 with hu
  have hu0 : 0 ≤ u := by linarith
  have h1 : 1 + x ^ 2 ≤ 384 * Real.exp (u / 8) := by
    have e1 := Real.pow_div_factorial_le_exp (u / 8) (by positivity) 2
    have e2 := Real.add_one_le_exp (u / 8)
    norm_num [Nat.factorial] at e1
    have e : 1 + x ^ 2 = 5 + 4 * u + u ^ 2 := by rw [hu]; ring
    nlinarith
  have h2 : Real.exp (-(a * (x ^ 2 - 4) / 16)) ≤ Real.exp (-(u / 4)) := by
    apply Real.exp_le_exp.mpr
    have : u / 4 ≤ (x ^ 2 - 4) / 16 := by rw [hu]; nlinarith
    have h3 : (x ^ 2 - 4) / 16 ≤ a * (x ^ 2 - 4) / 16 := by
      have : 0 ≤ x ^ 2 - 4 := by nlinarith
      rw [mul_div_assoc]; nlinarith
    linarith
  calc (1 + x ^ 2) * Real.exp (-(a * (x ^ 2 - 4) / 16))
      ≤ 384 * Real.exp (u / 8) * Real.exp (-(u / 4)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = 384 * Real.exp (-(u / 8)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Integration over three regions: a bounded part on `(L, t]`, exponential decay on `(t, H]`
and on `(H, ∞)`. -/
lemma three_region {F : ℝ → ℝ} {L t H A₁ A₂ A₃ k₂ k₃ : ℝ} (hLt : L ≤ t) (htH : t ≤ H)
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hA₂ : 0 ≤ A₂)
    (hFc : ContinuousOn F (Ici L)) (hF0 : ∀ η, 0 ≤ F η)
    (h1 : ∀ η ∈ Ioc L t, F η ≤ A₁)
    (h2 : ∀ η ∈ Ioc t H, F η ≤ A₂ * Real.exp (-(k₂ * (η - t))))
    (h3 : ∀ η ∈ Ioi H, F η ≤ A₃ * Real.exp (-(k₃ * (η - H)))) :
    IntegrableOn F (Ioi L) ∧ ∫ η in Ioi L, F η ≤ A₁ * (t - L) + A₂ / k₂ + A₃ / k₃ := by
  have hI : IntegrableOn F (Ioc L t) :=
    ((hFc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hII : IntegrableOn F (Ioc t H) :=
    ((hFc.mono fun η (hη : η ∈ Icc t H) => (show L ≤ η from hLt.trans hη.1)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  obtain ⟨hint2, hval2⟩ := exp_decay_integral (c := t) (A := A₂) hk₂
  obtain ⟨hint3, hval3⟩ := exp_decay_integral (c := H) (A := A₃) hk₃
  have hIII : IntegrableOn F (Ioi H) := by
    have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi H)) :=
      (hFc.mono fun η (hη : η ∈ Ioi H) => (show L ≤ η by
        have := hη.out; linarith)).aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' hint3 hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun η hη => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 η)]; exact h3 η hη
  have hIt : IntegrableOn F (Ioi t) := by
    rw [← Ioc_union_Ioi_eq_Ioi htH]; exact hII.union hIII
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi hLt]; exact hI.union hIt, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hLt, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI hIt,
    ← Ioc_union_Ioi_eq_Ioi htH,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hII hIII]
  have hfin : volume (Ioc L t) ≠ ∞ := by simp [Real.volume_Ioc]
  have b1 : ∫ η in Ioc L t, F η ≤ A₁ * (t - L) := by
    have := setIntegral_mono_on hI (integrableOn_const hfin) measurableSet_Ioc h1
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hLt, smul_eq_mul] at this
    linarith
  have b2 : ∫ η in Ioc t H, F η ≤ A₂ / k₂ := by
    have e1 := setIntegral_mono_on hII (hint2.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc h2
    have e2 := setIntegral_mono_set hint2
      (ae_of_all _ fun η => mul_nonneg hA₂ (Real.exp_pos _).le)
      (show Ioc t H ≤ᵐ[volume] Ioi t from ae_of_all _ fun x hx => Ioc_subset_Ioi_self hx)
    linarith
  have b3 : ∫ η in Ioi H, F η ≤ A₃ / k₃ := by
    have := setIntegral_mono_on hIII hint3 measurableSet_Ioi h3
    linarith
  linarith

namespace Native

open Robin

variable {N : Native} {Z : ℝ}

/-! ### Pointwise facts on the cut -/

lemma Cut.xx_nonneg (hc : N.Cut Z) {η : ℝ} (hη : -Z ≤ η) : 0 ≤ N.xx η := by
  have h1 : -(Z + |N.c₀|) / N.P ≤ (η - N.c₀) / N.P := by
    apply div_le_div_of_nonneg_right _ N.hP.le
    have := le_abs_self N.c₀; linarith
  have h2 : -(1 / 2 : ℝ) ≤ -(Z + |N.c₀|) / N.P := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ N.hP]; have := hc.hZP; linarith
  unfold xx; linarith

/-- The gauge: `b₀(x(η)² - x(y)²) ≤ (a/P)(η - y)₊` on the cut below `H`. -/
lemma gauge_le (hc : N.Cut Z) {η y : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H) (hy : -Z ≤ y)
    (hyH : y ≤ N.H) : N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) ≤ N.a / N.P * max (η - y) 0 := by
  have hx1 := hc.xx_nonneg hη
  have hx2 := N.xx_le_two hηH
  have hy1 := hc.xx_nonneg hy
  have hy2 := N.xx_le_two hyH
  have hν := N.ν_pos; have hν1 := N.hν1; have hν2 := N.hν2; have ha := N.ha; have hP := N.hP
  have hb0 : 0 ≤ N.b₀ := by unfold b₀; apply div_nonneg <;> nlinarith
  have hb1 : N.b₀ ≤ N.a / 4 := by
    unfold b₀; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hd : N.xx η - N.xx y = (η - y) / N.P := by unfold xx; field_simp; ring
  have e : N.xx η ^ 2 - N.xx y ^ 2 = (N.xx η - N.xx y) * (N.xx η + N.xx y) := by ring
  rcases le_total η y with h | h
  · rw [max_eq_right (by linarith), mul_zero, e]
    have : N.xx η - N.xx y ≤ 0 := by rw [hd]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
    have : (N.xx η - N.xx y) * (N.xx η + N.xx y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by linarith)
    nlinarith
  · rw [max_eq_left (by linarith), e, hd]
    have h0 : 0 ≤ (η - y) / N.P := div_nonneg (by linarith) hP.le
    have h1 : (η - y) / N.P * (N.xx η + N.xx y) ≤ (η - y) / N.P * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : 0 ≤ (η - y) / N.P * (N.xx η + N.xx y) := mul_nonneg h0 (by linarith)
    calc N.b₀ * ((η - y) / N.P * (N.xx η + N.xx y)) ≤ N.a / 4 * ((η - y) / N.P * 4) :=
          mul_le_mul hb1 h1 h2 (by positivity)
      _ = N.a / N.P * (η - y) := by field_simp

lemma Cut.ty_sub_le (hc : N.Cut Z) {y : ℝ} (hy : -Z ≤ y) : N.ty y - y ≤ 2 * Z := by
  have := hc.hZh; have := le_abs_self N.h; have := abs_nonneg N.h
  unfold ty
  rcases le_total N.h y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma Cut.P_ge (hc : N.Cut Z) : 1 ≤ N.P := by
  have := hc.hZP; have := hc.Z_pos; have := abs_nonneg N.c₀; linarith

lemma continuousOn_green (y : ℝ) : ContinuousOn (fun η => N.green Z η y) (Ici (-Z)) :=
  Complex.continuous_conj.comp_continuousOn (continuousOn_rep _)

lemma continuousOn_F (y : ℝ) :
    ContinuousOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖) (Ici (-Z)) := by
  have hx : Continuous N.xx := N.continuous_xx
  have h1 : ContinuousOn (fun η => N.frak Z η y) (Ici (-Z)) := by
    unfold frak
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((hx.pow 2).sub continuous_const)))).continuousOn.mul
      (continuousOn_green y)
  exact ((continuous_const.add (hx.pow 2)).continuousOn).mul h1.norm

/-! ### The three regions -/

/-- **Region I** (`-Z ≤ η ≤ t_y`): `(1 + x²)|𝔑| ≤ 180 C_tr Z`. -/
lemma bound_core (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {y η : ℝ} (hy : -Z ≤ y)
    (hyZ : y ≤ Z) (hη : -Z ≤ η) (hηt : η ≤ N.ty y) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ 180 * N.Ctr * Z := by
  have hty := hc.ty_le hyZ
  have hηH : η ≤ N.H := hηt.trans hty
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hC := N.Ctr_pos
  have hZ := hc.Z_pos
  have hP := N.hP
  have ha := N.ha
  -- `1 + x² ≤ 5`
  have hx1 := hc.xx_nonneg hη
  have hx2 := N.xx_le_two hηH
  have h5 : 1 + N.xx η ^ 2 ≤ 5 := by nlinarith
  -- the gauge is at most `e ≤ 3`
  have hg := gauge_le hc hη hηH hy hyH
  have hg2 : N.a / N.P * max (η - y) 0 ≤ 1 := by
    have h1 : max (η - y) 0 ≤ 2 * Z := max_le (by linarith [hc.ty_sub_le hy]) (by linarith)
    calc N.a / N.P * max (η - y) 0 ≤ N.a / N.P * (2 * Z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
  have hexp : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) ≤ 3 := by
    calc _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (hg.trans hg2)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- the core bound `|G| ≤ 12 C_tr Z`
  have hG := native_core hc hη hηH hy hyH
  have hl1 := hc.ell_le hη
  have hl2 := hc.ell_le hy
  have hsq : √(ell0 N.h η * ell0 N.h y) ≤ 2 * Z := by
    rw [show 2 * Z = √((2 * Z) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    have := one_le_ell0 N.h η; have := one_le_ell0 N.h y
    rw [sq]; exact mul_le_mul hl1 hl2 (by linarith) (by linarith)
  have hG2 : ‖N.green Z η y‖ ≤ 12 * N.Ctr * Z := by nlinarith
  rw [norm_frak]
  have hgn := norm_nonneg (N.green Z η y)
  calc (1 + N.xx η ^ 2) * (Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖)
      ≤ 5 * (3 * (12 * N.Ctr * Z)) := by
        apply mul_le_mul h5 (mul_le_mul hexp hG2 hgn (by norm_num)) (by positivity)
          (by norm_num)
    _ = 180 * N.Ctr * Z := by ring

/-- **Region II** (`t_y ≤ η ≤ H`): `(1 + x²)|𝔑| ≤ 15 C_tr √(2016Z) e^{-(3γ/4)(η - t_y)}`. -/
lemma bound_hot (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη1 : N.ty y ≤ η) (hη2 : η ≤ N.H) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤
      15 * N.Ctr * √(2016 * Z) * Real.exp (-(3 * N.γ / 4 * (η - N.ty y))) := by
  have hη : -Z ≤ η := (hc.Lh.trans (h_le_ty y)).trans hη1
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hC := N.Ctr_pos
  have hZ := hc.Z_pos
  have hP := N.hP
  have hγ := N.γ_pos
  have ha := N.ha
  have hx1 := hc.xx_nonneg hη
  have hx2 := N.xx_le_two hη2
  have h5 : 1 + N.xx η ^ 2 ≤ 5 := by nlinarith
  -- the gauge: `≤ (γ/4)(η - t_y) + 1`
  have hg := gauge_le hc hη hη2 hy hyH
  have hyt := y_le_ty (N := N) y
  have hg2 : N.a / N.P * max (η - y) 0 ≤ N.γ / 4 * (η - N.ty y) + 1 := by
    rw [max_eq_left (by linarith)]
    have h1 : N.a / N.P ≤ N.γ / 4 := by rw [div_le_iff₀ hP]; linarith
    have h2 : N.a / N.P * (N.ty y - y) ≤ 1 := by
      have := hc.ty_sub_le hy
      calc N.a / N.P * (N.ty y - y) ≤ N.a / N.P * (2 * Z) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
    have h3 : N.a / N.P * (η - N.ty y) ≤ N.γ / 4 * (η - N.ty y) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : N.a / N.P * (η - y) = N.a / N.P * (η - N.ty y) + N.a / N.P * (N.ty y - y) := by ring
    linarith
  -- the hot decay
  have hG := native_hot hc hy hyZ hη1 hη2
  have hl := hc.ell_le hy
  have hs : √(1008 * ell0 N.h y) ≤ √(2016 * Z) := Real.sqrt_le_sqrt (by linarith)
  rw [norm_frak]
  have hgn := norm_nonneg (N.green Z η y)
  have hE : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) ≤
      3 * Real.exp (N.γ / 4 * (η - N.ty y)) := by
    calc _ ≤ Real.exp (N.γ / 4 * (η - N.ty y) + 1) := Real.exp_le_exp.mpr (hg.trans hg2)
      _ = Real.exp 1 * Real.exp (N.γ / 4 * (η - N.ty y)) := by rw [Real.exp_add]; ring
      _ ≤ 3 * Real.exp (N.γ / 4 * (η - N.ty y)) := by
          have := Real.exp_one_lt_d9
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hG2 : ‖N.green Z η y‖ ≤ N.Ctr * √(2016 * Z) * Real.exp (-(N.γ * (η - N.ty y))) :=
    hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
      (Real.exp_pos _).le)
  calc (1 + N.xx η ^ 2) * (Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖)
      ≤ 5 * (3 * Real.exp (N.γ / 4 * (η - N.ty y)) *
          (N.Ctr * √(2016 * Z) * Real.exp (-(N.γ * (η - N.ty y))))) := by
        apply mul_le_mul h5 (mul_le_mul hE hG2 hgn (by positivity)) (by positivity)
          (by norm_num)
    _ = 15 * N.Ctr * √(2016 * Z) * (Real.exp (N.γ / 4 * (η - N.ty y)) *
          Real.exp (-(N.γ * (η - N.ty y)))) := by ring
    _ = 15 * N.Ctr * √(2016 * Z) * Real.exp (-(3 * N.γ / 4 * (η - N.ty y))) := by
        rw [← Real.exp_add]; ring_nf

lemma xx_sub_two (η : ℝ) : N.xx η - 2 = (η - N.H) / N.P := by
  unfold xx H; field_simp [N.hP.ne']; ring

/-- **Region III** (`η ≥ H`):
`(1 + x²)|𝔑| ≤ 384 √(2016 C_tr Z P) e^{-γP/4} e^{-(η - H)/(8P)}`. -/
lemma bound_far (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) {y η : ℝ} (hy : -Z ≤ y)
    (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ 384 * √(2016 * N.Ctr * Z * N.P) *
      Real.exp (-(N.γ * N.P / 4)) * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
  have hf := native_far_common hc haP hy hyZ hη
  have hx := N.two_le_xx hη
  have ht := gauss_tail N.ha hx
  rw [xx_sub_two] at ht
  have e : (η - N.H) / N.P / 8 = 1 / (8 * N.P) * (η - N.H) := by field_simp [N.hP.ne']
  rw [e] at ht
  have h1 : 0 ≤ 1 + N.xx η ^ 2 := by positivity
  calc (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ (1 + N.xx η ^ 2) * (√(2016 * N.Ctr * Z * N.P) *
        Real.exp (-(N.γ * N.P / 4)) * Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16))) :=
        mul_le_mul_of_nonneg_left hf h1
    _ = √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4)) *
        ((1 + N.xx η ^ 2) * Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16))) := by ring
    _ ≤ √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4)) *
        (384 * Real.exp (-(1 / (8 * N.P) * (η - N.H)))) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

lemma continuousOn_F2 (y : ℝ) :
    ContinuousOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2) (Ici (-Z)) := by
  have h := continuousOn_F (N := N) (Z := Z) y
  have hx : Continuous N.xx := N.continuous_xx
  have h1 : ContinuousOn (fun η => N.frak Z η y) (Ici (-Z)) := by
    unfold frak
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((hx.pow 2).sub continuous_const)))).continuousOn.mul
      (continuousOn_green y)
  exact ((continuous_const.add (hx.pow 2)).continuousOn).mul (h1.norm.pow 2)

lemma sqrt_le_sq_mul {c Z : ℝ} (hc : 1 ≤ c) (hZ : 1 ≤ Z) : √(2016 * c * Z) ≤ 45 * c * Z ^ 2 := by
  rw [show 45 * c * Z ^ 2 = √((45 * c * Z ^ 2) ^ 2) by
    rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have h1 : Z ≤ Z ^ 4 := by nlinarith [sq_nonneg (Z ^ 2 - 1), sq_nonneg Z]
  have h2 : c ≤ c ^ 2 := by nlinarith
  have h3 : c * Z ≤ c ^ 2 * Z ^ 4 := mul_le_mul h2 h1 (by linarith) (by positivity)
  nlinarith

lemma one_le_Ctr : 1 ≤ N.Ctr := by
  unfold Ctr
  have := N.hch
  have : 0 ≤ 4 / N.ch := by positivity
  linarith

lemma sq_mul_exp (A x : ℝ) : (A * Real.exp x) ^ 2 = A ^ 2 * Real.exp (2 * x) := by
  rw [mul_pow, sq (Real.exp x), ← Real.exp_add]; ring_nf

/-- **The bound `nativesectorv4:L1`**: uniformly for `y ∈ [-Z, Z]`,
`∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)| dη ≤ C_tr (360 + 900/γ + 9·10⁶/γ²) Z²`. -/
theorem native_L1 (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {y : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖) (Ioi (-Z)) ∧
      ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤
        N.Ctr * (360 + 900 / N.γ + 9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 := by
  have hty := hc.ty_le hyZ
  have hLt : -Z ≤ N.ty y := hc.Lh.trans (h_le_ty y)
  have hγ := N.γ_pos
  have hP := N.hP
  have hP1 := hc.P_ge
  have hC := N.Ctr_pos
  have hC1 := one_le_Ctr (N := N)
  have hZ := hc.Z_pos
  have hk₃ : 0 < 1 / (8 * N.P) := by positivity
  obtain ⟨hint, hbound⟩ := three_region (F := fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖)
    (A₁ := 180 * N.Ctr * Z) (A₂ := 15 * N.Ctr * √(2016 * Z))
    (A₃ := 384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4)))
    (k₂ := 3 * N.γ / 4) (k₃ := 1 / (8 * N.P)) hLt hty (by positivity) hk₃
    (by positivity) (continuousOn_F y) (fun η => by positivity)
    (fun η hη => bound_core hc haZ hy hyZ hη.1.le hη.2)
    (fun η hη => bound_hot hc haP haZ hy hyZ hη.1.le hη.2)
    (fun η hη => bound_far hc haP hy hyZ (le_of_lt hη))
  refine ⟨hint, hbound.trans ?_⟩
  -- the three contributions
  have hty' : N.ty y ≤ Z := by
    have := hc.hZh; have := le_abs_self N.h; unfold ty; exact max_le (by linarith) hyZ
  have c1 : 180 * N.Ctr * Z * (N.ty y - -Z) ≤ N.Ctr * 360 * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show N.ty y - -Z ≤ 2 * Z by linarith)
      (show 0 ≤ 180 * N.Ctr * Z by positivity)
    nlinarith
  have hs1 : √(2016 * Z) ≤ 45 * Z ^ 2 := by
    have := sqrt_le_sq_mul (c := 1) le_rfl (by linarith : (1 : ℝ) ≤ Z); simpa using this
  have c2 : 15 * N.Ctr * √(2016 * Z) / (3 * N.γ / 4) ≤ N.Ctr * (900 / N.γ) * Z ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : N.Ctr * (900 / N.γ) * Z ^ 2 * (3 * N.γ / 4) = 675 * N.Ctr * Z ^ 2 := by
      field_simp; ring
    rw [e]; nlinarith
  have hsP : √(2016 * N.Ctr * Z * N.P) = √(2016 * N.Ctr * Z) * √N.P :=
    Real.sqrt_mul (by positivity) _
  have hs2 := sqrt_le_sq_mul hC1 (by linarith : (1 : ℝ) ≤ Z)
  have hsqP : √N.P ≤ N.P := by
    calc √N.P ≤ √(N.P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N.P := Real.sqrt_sq hP.le
  have hexp : N.P ^ 2 * Real.exp (-(N.γ * N.P / 4)) ≤ 64 / N.γ ^ 2 := by
    have := sq_mul_exp_le (k := N.γ / 8) (P := N.P) (by positivity) hP.le
    rw [show 2 * (N.γ / 8) * N.P = N.γ * N.P / 4 by ring] at this
    calc _ ≤ 1 / (N.γ / 8) ^ 2 := this
      _ = 64 / N.γ ^ 2 := by field_simp; ring
  have c3 : 384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4)) / (1 / (8 * N.P)) ≤
      N.Ctr * (9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 := by
    rw [div_div_eq_mul_div, div_one, hsP]
    have hE := Real.exp_pos (-(N.γ * N.P / 4))
    calc 384 * (√(2016 * N.Ctr * Z) * √N.P) * Real.exp (-(N.γ * N.P / 4)) * (8 * N.P)
        ≤ 384 * (45 * N.Ctr * Z ^ 2 * N.P) * Real.exp (-(N.γ * N.P / 4)) * (8 * N.P) := by
          gcongr
      _ = 138240 * N.Ctr * Z ^ 2 * (N.P ^ 2 * Real.exp (-(N.γ * N.P / 4))) := by ring
      _ ≤ 138240 * N.Ctr * Z ^ 2 * (64 / N.γ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ N.Ctr * (9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 := by
          rw [show 138240 * N.Ctr * Z ^ 2 * (64 / N.γ ^ 2) =
            N.Ctr * (8847360 / N.γ ^ 2) * Z ^ 2 by ring]
          gcongr
          norm_num
  have e : N.Ctr * (360 + 900 / N.γ + 9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 =
      N.Ctr * 360 * Z ^ 2 + N.Ctr * (900 / N.γ) * Z ^ 2 +
        N.Ctr * (9 * 10 ^ 6 / N.γ ^ 2) * Z ^ 2 := by ring
  rw [e]
  linarith

/-- **The bound `nativesectorv4:L2`**: uniformly for `y ∈ [-Z, Z]`,
`∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)|² dη ≤ C_tr² (64800 + 302400/γ + 2·10¹⁰/γ²) Z³`. -/
theorem native_L2 (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {y : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2) (Ioi (-Z)) ∧
      ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤
        N.Ctr ^ 2 * (64800 + 302400 / N.γ + 2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 := by
  have hty := hc.ty_le hyZ
  have hLt : -Z ≤ N.ty y := hc.Lh.trans (h_le_ty y)
  have hγ := N.γ_pos
  have hP := N.hP
  have hP1 := hc.P_ge
  have hC := N.Ctr_pos
  have hC1 := one_le_Ctr (N := N)
  have hZ := hc.Z_pos
  have hk₃ : 0 < 1 / (4 * N.P) := by positivity
  -- `(1 + x²)|𝔑|² ≤ ((1 + x²)|𝔑|)²`
  have hsq : ∀ η, (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤
      ((1 + N.xx η ^ 2) * ‖N.frak Z η y‖) ^ 2 := by
    intro η
    have h1 : 1 ≤ 1 + N.xx η ^ 2 := by nlinarith [sq_nonneg (N.xx η)]
    have h2 := sq_nonneg ‖N.frak Z η y‖
    nlinarith
  have hsq' : ∀ {η A : ℝ}, (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ A →
      (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤ A ^ 2 := by
    intro η A hA
    have h0 : 0 ≤ (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ := by positivity
    exact (hsq η).trans (pow_le_pow_left₀ h0 hA 2)
  obtain ⟨hint, hbound⟩ := three_region (F := fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2)
    (A₁ := (180 * N.Ctr * Z) ^ 2) (A₂ := (15 * N.Ctr * √(2016 * Z)) ^ 2)
    (A₃ := (384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4))) ^ 2)
    (k₂ := 3 * N.γ / 2) (k₃ := 1 / (4 * N.P)) hLt hty (by positivity) hk₃
    (by positivity) (continuousOn_F2 y) (fun η => by positivity)
    (fun η hη => hsq' (bound_core hc haZ hy hyZ hη.1.le hη.2))
    (fun η hη => by
      have h := hsq' (bound_hot hc haP haZ hy hyZ hη.1.le hη.2)
      rw [sq_mul_exp] at h
      convert h using 3; ring)
    (fun η hη => by
      have h := hsq' (bound_far hc haP hy hyZ (le_of_lt hη))
      rw [sq_mul_exp] at h
      convert h using 3; field_simp; ring)
  refine ⟨hint, hbound.trans ?_⟩
  have hty' : N.ty y ≤ Z := by
    have := hc.hZh; have := le_abs_self N.h; unfold ty; exact max_le (by linarith) hyZ
  have hZ3 : Z ≤ Z ^ 3 := by
    have h1 : 1 ≤ Z ^ 2 := by nlinarith
    calc Z = Z * 1 := by ring
      _ ≤ Z * Z ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z ^ 3 := by ring
  have hC2 : N.Ctr ≤ N.Ctr ^ 2 := by nlinarith
  have c1 : (180 * N.Ctr * Z) ^ 2 * (N.ty y - -Z) ≤ N.Ctr ^ 2 * 64800 * Z ^ 3 := by
    have : (180 * N.Ctr * Z) ^ 2 * (N.ty y - -Z) ≤ (180 * N.Ctr * Z) ^ 2 * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have c2 : (15 * N.Ctr * √(2016 * Z)) ^ 2 / (3 * N.γ / 2) ≤
      N.Ctr ^ 2 * (302400 / N.γ) * Z ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    have e : N.Ctr ^ 2 * (302400 / N.γ) * Z ^ 3 * (3 * N.γ / 2) = 453600 * N.Ctr ^ 2 * Z ^ 3 := by
      field_simp; ring
    rw [e]
    have : (15 * N.Ctr) ^ 2 * (2016 * Z) = 453600 * N.Ctr ^ 2 * Z := by ring
    rw [this]; nlinarith
  have hexp : N.P ^ 2 * Real.exp (-(N.γ * N.P / 2)) ≤ 16 / N.γ ^ 2 := by
    have := sq_mul_exp_le (k := N.γ / 4) (P := N.P) (by positivity) hP.le
    rw [show 2 * (N.γ / 4) * N.P = N.γ * N.P / 2 by ring] at this
    calc _ ≤ 1 / (N.γ / 4) ^ 2 := this
      _ = 16 / N.γ ^ 2 := by field_simp; ring
  have c3 : (384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 4))) ^ 2 /
      (1 / (4 * N.P)) ≤ N.Ctr ^ 2 * (2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 := by
    rw [sq_mul_exp, mul_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, div_one,
      show 2 * -(N.γ * N.P / 4) = -(N.γ * N.P / 2) by ring]
    calc 384 ^ 2 * (2016 * N.Ctr * Z * N.P) * Real.exp (-(N.γ * N.P / 2)) * (4 * N.P)
        = 1189085184 * N.Ctr * Z * (N.P ^ 2 * Real.exp (-(N.γ * N.P / 2))) := by ring
      _ ≤ 1189085184 * N.Ctr * Z * (16 / N.γ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = N.Ctr * (19025362944 / N.γ ^ 2) * Z := by ring
      _ ≤ N.Ctr ^ 2 * (2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 := by
          have h1 : 19025362944 / N.γ ^ 2 ≤ 2 * 10 ^ 10 / N.γ ^ 2 := by gcongr; norm_num
          have h2 : 0 ≤ 19025362944 / N.γ ^ 2 := by positivity
          calc N.Ctr * (19025362944 / N.γ ^ 2) * Z
              ≤ N.Ctr ^ 2 * (2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 := by
                apply mul_le_mul (mul_le_mul hC2 h1 h2 (by positivity)) hZ3 (by linarith)
                  (by positivity)
            _ = _ := rfl
  have e : N.Ctr ^ 2 * (64800 + 302400 / N.γ + 2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 =
      N.Ctr ^ 2 * 64800 * Z ^ 3 + N.Ctr ^ 2 * (302400 / N.γ) * Z ^ 3 +
        N.Ctr ^ 2 * (2 * 10 ^ 10 / N.γ ^ 2) * Z ^ 3 := by ring
  rw [e]
  linarith

end Native

end ThermoBlowup.SectorGreen
