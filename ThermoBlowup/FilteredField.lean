/-
Copyright (c) 2026. All rights reserved.

# The projected and filtered field at a fixed profile

* `FilteredField`: the definitions `(filteredprepv6:definitions)`; `FilteredField.identity`:
  `W = V − Σq_iχ_i + dF_a`; `filtered_colBound`: its bounds from those of the columns;
* `ColBound.final`: the function norms (prepared norm, moments, `X̃`, `Y₀`, natural fuel) of a column
  from its bounds; `real_colBound`: the converse for the raw field;
* **`filtered_fixed`**: Theorem `filteredprepv6:theorem` at one time.
-/
import ThermoBlowup.ColumnBounds
import ThermoBlowup.CentralCompat
import ThermoBlowup.DynRawValues

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### The projected and filtered field -/

/-- **The definitions `(filteredprepv6:definitions)`** at a fixed profile, for a field `V ∈ X²`, a phase
`b` and a filter variable `k`: `U = V + bF_a`, `c_i = ℓφ_i`, `q_i = ψ_iU`, `χ_i = φ_i − c_iF_a`,
`R = QU = U − Σq_iφ_i`, `W = R − kF_a` and the defect `d = b − k − Σc_iq_i`. -/
structure FilteredField {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (ω : ℝ → ℝ)
    (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ)
    (V : H2Space (refA ν β)) (b k cS cA qS qA d : ℂ) (χS χA R W : H2Space (refA ν β)) : Prop where
  hcS : cS = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φS : H2Space (refA ν β))
  hcA : cA = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φA : H2Space (refA ν β))
  hqS : qS = ψS (V + b • refColAt ν β (refA ν β))
  hqA : qA = ψA (V + b • refColAt ν β (refA ν β))
  hχS : χS = (φS : H2Space (refA ν β)) - cS • refColAt ν β (refA ν β)
  hχA : χA = (φA : H2Space (refA ν β)) - cA • refColAt ν β (refA ν β)
  hR : R = V + b • refColAt ν β (refA ν β) -
    (qS • (φS : H2Space (refA ν β)) + qA • (φA : H2Space (refA ν β)))
  hW : W = R - k • refColAt ν β (refA ν β)
  hd : d = b - k - (cS * qS + cA * qA)

variable {ν β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {ω : ℝ → ℝ}
  {φS φA : (ouDomain D.ha).prod (ouDomain D.ha)} {ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ}
  {V : H2Space (refA ν β)} {b k cS cA qS qA d : ℂ} {χS χA R W : H2Space (refA ν β)}

/-- **The exact algebra `(filteredprepv6:identity)`**: `W = V − Σq_iχ_i + dF_a`. -/
lemma FilteredField.identity (h : FilteredField D ω φS φA ψS ψA V b k cS cA qS qA d χS χA R W) :
    W = V - (qS • χS + qA • χA) + d • refColAt ν β (refA ν β) := by
  rw [h.hW, h.hR, h.hχS, h.hχA, h.hd]
  module

/-- A function square integrable for `e^{−ax²/4}` is square integrable for `e^{−ax²/2}`. -/
lemma memLp_of_wide {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure (a / 2))) :
    MemLp f 2 (ouMeasure a) ∧ ‖R10.toLpOU a f‖ ≤ ‖R10.toLpOU (a / 2) f‖ := by
  have hle : ouMeasure a ≤ ouMeasure (a / 2) := by
    unfold ouMeasure
    refine withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
    unfold ouW
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ a * x ^ 2 := by positivity
    linarith
  have h1 : MemLp f 2 (ouMeasure a) := h.mono_measure hle
  refine ⟨h1, ?_⟩
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_
  rw [norm_toLpOU_sq h1, norm_toLpOU_sq h]
  exact integral_mono_measure hle (Eventually.of_forall fun x => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)

/-- **The filtered field is a combination of columns** (`(filteredprepv6:identity)` applied to the
representatives and to the dilations): the bounds of `W = V − Σq_iχ_i + dF_a` and of
`DW = DV − Σq_iDχ_i + dDF_a` from those of `V`, of the pinned columns and of the scaling column. -/
lemma filtered_colBound (h : FilteredField D ω φS φA ψS ψA V b k cS cA qS qA d χS χA R W)
    {P H J K M : ℝ} {Av As Af At Ad Am An : ℝ} {Aq : ℕ → ℝ} {Vu Vv dVu dVv : ℝ → ℂ}
    {Bv Bs Bf Bt Bd Bm Bn : ℝ} {Bq : ℕ → ℝ} {Gv Gs Gf Gt Gd Gm Gn : ℝ} {Gq : ℕ → ℝ}
    (hV1 : (V.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Vu)
    (hV2 : (V.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Vv)
    (hV : ColBound (refA ν β) P ν H J K M (profEvalE ν β) Av As Af At Ad Am An Aq Vu Vv dVu dVv)
    (hχSd : χS ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hχAd : χA ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hS : ColBound (refA ν β) P ν H J K M (profEvalE ν β) Bv Bs Bf Bt Bd Bm Bn Bq
      (ouRep D.ha χS.1) (ouRep D.ha χS.2)
      (fun x => -((x : ℂ) * ouRepD D.ha χS.1 x)) (fun x => -((x : ℂ) * ouRepD D.ha χS.2 x)))
    (hA : ColBound (refA ν β) P ν H J K M (profEvalE ν β) Bv Bs Bf Bt Bd Bm Bn Bq
      (ouRep D.ha χA.1) (ouRep D.ha χA.2)
      (fun x => -((x : ℂ) * ouRepD D.ha χA.1 x)) (fun x => -((x : ℂ) * ouRepD D.ha χA.2 x)))
    (hF : ColBound (refA ν β) P ν H J K M (profEvalE ν β) Gv Gs Gf Gt Gd Gm Gn Gq
      (fun x => (refFaU ν β x : ℂ)) (fun x => (refFaV ν β x : ℂ))
      (fun x => -((x : ℂ) * (refFaU1 ν β x : ℂ))) (fun x => -((x : ℂ) * (refFaV1 ν β x : ℂ))))
    (hFrep : ∀ x, 0 ≤ x → ouRep D.ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ))
    (hFdom : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    {Wu Wv dWu dWv : ℝ → ℂ}
    (eWu : ∀ x, 0 ≤ x → Wu x = Vu x - (qS * ouRep D.ha χS.1 x + qA * ouRep D.ha χA.1 x) +
      d * (refFaU ν β x : ℂ))
    (eWv : ∀ x, 0 ≤ x → Wv x = Vv x - (qS * ouRep D.ha χS.2 x + qA * ouRep D.ha χA.2 x) +
      d * (refFaV ν β x : ℂ))
    (edu : ∀ x, 0 ≤ x → dWu x = dVu x - (qS * -((x : ℂ) * ouRepD D.ha χS.1 x) +
      qA * -((x : ℂ) * ouRepD D.ha χA.1 x)) + d * -((x : ℂ) * (refFaU1 ν β x : ℂ)))
    (edv : ∀ x, 0 ≤ x → dWv x = dVv x - (qS * -((x : ℂ) * ouRepD D.ha χS.2 x) +
      qA * -((x : ℂ) * ouRepD D.ha χA.2 x)) + d * -((x : ℂ) * (refFaV1 ν β x : ℂ))) :
    ((W.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Wu ∧ (W.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Wv) ∧
    ColBound (refA ν β) P ν H J K M (profEvalE ν β) (Av + (‖qS‖ + ‖qA‖) * Bv + ‖d‖ * Gv)
      (As + (‖qS‖ + ‖qA‖) * Bs + ‖d‖ * Gs) (Af + (‖qS‖ + ‖qA‖) * Bf + ‖d‖ * Gf)
      (At + (‖qS‖ + ‖qA‖) * Bt + ‖d‖ * Gt) (Ad + (‖qS‖ + ‖qA‖) * Bd + ‖d‖ * Gd)
      (Am + (‖qS‖ + ‖qA‖) * Bm + ‖d‖ * Gm) (An + (‖qS‖ + ‖qA‖) * Bn + ‖d‖ * Gn)
      (fun q => Aq q + (‖qS‖ + ‖qA‖) * Bq q + ‖d‖ * Gq q) Wu Wv dWu dWv := by
  have ha0 : 0 < refA ν β := D.ha
  constructor
  · have hid := h.identity
    have fS := R10.pairFormDomain.of_ouDomain hχSd
    have fA := R10.pairFormDomain.of_ouDomain hχAd
    have fF := R10.pairFormDomain.of_ouDomain hFdom
    have e1 : W.1 = V.1 - (qS • χS.1 + qA • χA.1) + d • (refColAt ν β (refA ν β)).1 := by
      rw [hid]; rfl
    have e2 : W.2 = V.2 - (qS • χS.2 + qA • χA.2) + d • (refColAt ν β (refA ν β)).2 := by
      rw [hid]; rfl
    constructor
    · rw [e1]
      filter_upwards [Lp.coeFn_add (V.1 - (qS • χS.1 + qA • χA.1)) (d • (refColAt ν β (refA ν β)).1),
        Lp.coeFn_sub V.1 (qS • χS.1 + qA • χA.1), Lp.coeFn_add (qS • χS.1) (qA • χA.1),
        Lp.coeFn_smul qS χS.1, Lp.coeFn_smul qA χA.1, Lp.coeFn_smul d (refColAt ν β (refA ν β)).1,
        hV1, (ouRep_spec D.ha fS.1).2.1, (ouRep_spec D.ha fA.1).2.1, (ouRep_spec D.ha fF.1).2.1,
        ae_pos_ouMeasure (refA ν β)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hx
      rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, h5, h6, Pi.smul_apply,
        Pi.smul_apply, Pi.smul_apply, h7, h8, h9, h10, (hFrep x hx.le).1, eWu x hx.le, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
    · rw [e2]
      filter_upwards [Lp.coeFn_add (V.2 - (qS • χS.2 + qA • χA.2)) (d • (refColAt ν β (refA ν β)).2),
        Lp.coeFn_sub V.2 (qS • χS.2 + qA • χA.2), Lp.coeFn_add (qS • χS.2) (qA • χA.2),
        Lp.coeFn_smul qS χS.2, Lp.coeFn_smul qA χA.2, Lp.coeFn_smul d (refColAt ν β (refA ν β)).2,
        hV2, (ouRep_spec D.ha fS.2).2.1, (ouRep_spec D.ha fA.2).2.1, (ouRep_spec D.ha fF.2).2.1,
        ae_pos_ouMeasure (refA ν β)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hx
      rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, h5, h6, Pi.smul_apply,
        Pi.smul_apply, Pi.smul_apply, h7, h8, h9, h10, (hFrep x hx.le).2, eWv x hx.le, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
  · have c := ((hV.add ha0.le (hS.smul (-qS))).add ha0.le (hA.smul (-qA))).add ha0.le (hF.smul d)
    have hP : (0 : ℝ) ≤ P ∨ P < 0 := le_or_gt 0 P
    have c2 := c.congr (zu := Wu) (zv := Wv) (eu := dWu) (ev := dWv)
      (fun x hx => by rw [eWu x hx]; ring) (fun x hx => by rw [eWv x hx]; ring)
      (fun x hx => by rw [edu x hx]; ring) (fun x hx => by rw [edv x hx]; ring)
    have key : ∀ A B G : ℝ, A + ‖-qS‖ * B + ‖-qA‖ * B + ‖d‖ * G = A + (‖qS‖ + ‖qA‖) * B + ‖d‖ * G := by
      intro A B G; rw [norm_neg, norm_neg]; ring
    simp only [key] at c2
    exact c2

/-! ### Function norms and `L²` classes -/

lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by unfold ouW gw; congr 1; ring

lemma ouW_eq_gwNu (a ν x : ℝ) : ouW (a / ν) x = gwNu a ν x := by unfold ouW gwNu; congr 1; ring

lemma ouW_eq_gwHalf (a x : ℝ) : ouW (a / 2) x = gwHalf a x := by unfold ouW gwHalf; congr 1; ring

/-- The Gaussian integral of the square of a square integrable function. -/
lemma sq_integral_of_memLp {b : ℝ} {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure b)) :
    IntegrableOn (fun x => ‖f x‖ ^ 2 * ouW b x) (Ioi 0) ∧
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * ouW b x = ‖R10.toLpOU b f‖ ^ 2 := by
  have h1 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have e : (fun x => ‖f x‖ ^ 2 * ouW b x) = fun x => ouW b x * ‖f x‖ ^ 2 := by funext x; ring
  constructor
  · unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity b)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    show ‖f x‖ ^ 2 * (ENNReal.ofReal (ouW b x)).toReal = ‖f x‖ ^ 2 * ouW b x
    rw [ENNReal.toReal_ofReal (ouW_pos b x).le]
  · rw [norm_toLpOU_sq h, integral_ouMeasure_real, e]

/-- Square integrable real functions as `L²` classes. -/
lemma memLp_of_sq {b : ℝ} {u : ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun x => u x ^ 2 * ouW b x) (Ioi 0)) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
      ‖R10.toLpOU b (fun x => (u x : ℂ))‖ = √(∫ x in Ioi 0, u x ^ 2 * ouW b x) := by
  have hn : ∀ x, ‖(u x : ℂ)‖ ^ 2 = u x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hm : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure b) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hu).mono_ac (ouMeasure_ac' b)
  have h1 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) := by
    refine (memLp_two_iff_integrable_sq_norm hm).mpr (integrable_ouMeasure_of_integrableOn ?_)
    simp only [hn]
    refine h.congr (Eventually.of_forall fun x => ?_)
    show u x ^ 2 * ouW b x = ouW b x * u x ^ 2
    ring
  refine ⟨h1, ?_⟩
  have h2 := (sq_integral_of_memLp h1).2
  simp only [hn] at h2
  rw [h2, Real.sqrt_sq (norm_nonneg _)]

/-- The common Gaussian norm of a pair from its components. -/
lemma x2Norm_le_two {a B : ℝ} {f g : ℝ → ℂ} (hB : 0 ≤ B) (hf : MemLp f 2 (ouMeasure a))
    (hg : MemLp g 2 (ouMeasure a)) (h1 : ‖R10.toLpOU a f‖ ≤ B) (h2 : ‖R10.toLpOU a g‖ ≤ B) :
    IntegrableOn (fun x => (‖f x‖ ^ 2 + ‖g x‖ ^ 2) * gw a x) (Ioi 0) ∧
      x2Norm a (fun x => ‖f x‖) (fun x => ‖g x‖) ≤ 2 * B := by
  obtain ⟨i1, e1⟩ := sq_integral_of_memLp hf
  obtain ⟨i2, e2⟩ := sq_integral_of_memLp hg
  have e : (fun x => (‖f x‖ ^ 2 + ‖g x‖ ^ 2) * gw a x) =
      fun x => ‖f x‖ ^ 2 * ouW a x + ‖g x‖ ^ 2 * ouW a x := by
    funext x; rw [ouW_eq_gw]; ring
  constructor
  · rw [e]; exact i1.add i2
  · unfold x2Norm
    rw [e, integral_add i1 i2, e1, e2, Real.sqrt_le_left (by linarith)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
    have h6 := sq_nonneg B
    linarith

lemma norm_scale {s : ℝ} (hs : 0 < s) (z : ℂ) : ‖z‖ / s = ‖((s⁻¹ : ℝ) : ℂ) * z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]

section

variable {a P ν H J K M : ℝ} {E : ℝ → ℝ} {Av As Af At Ad Am An : ℝ} {Aq : ℕ → ℝ}
  {yu yv du dv : ℝ → ℂ}

/-- **The function norms of a column from its bounds.** -/
theorem ColBound.final (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq yu yv du dv)
    (hP : 0 < P) (hcut : 0 ≤ cutPoint K P) {s : ℝ} (hs : 0 < s) :
    prepFnNorm a P H J K (fun x => ‖du x‖ / s) (fun x => ‖dv x‖ / s) ≤
      √P * (2 * Aq 0 / s) + 3 * Ad / s ∧
    (∀ (q : ℕ) (r : ℝ), r ≤ q →
      IntegrableOn (fun x => (((1 + x) ^ r * (‖du x‖ / s)) ^ 2 +
        ((1 + x) ^ r * (‖dv x‖ / s)) ^ 2) * gw a x) (Ioi 0) ∧
      x2Norm a (fun x => (1 + x) ^ r * (‖du x‖ / s)) (fun x => (1 + x) ^ r * (‖dv x‖ / s)) ≤
        2 * Aq q / s) ∧
    (∀ x, 0 ≤ x → ‖du x‖ / s + ‖dv x‖ / s ≤ 2 * Ad / s * (1 + x) ^ 4) ∧
    (IntegrableOn (fun x => ‖yu x‖ ^ 2 * gwHalf a x) (Ioi 0) ∧
      IntegrableOn (fun x => ‖yv x‖ ^ 2 * gwHalf a x) (Ioi 0) ∧
      √(xTildeNorm a (fun x => ‖yu x‖) ^ 2 + xTildeNorm a (fun x => ‖yv x‖) ^ 2) ≤ 2 * At) ∧
    (∀ x, 0 ≤ x → ‖yu x‖ + ‖yv x‖ ≤ 2 * Av * (1 + x) ^ 2) ∧
    (IntegrableOn (fun x => (√(E x) * ‖yu x‖) ^ 2 * gw a x) (Ioi 0) ∧
      y0FnNorm a P M E (fun x => ‖yu x‖) (fun x => ‖yv x‖) ≤ max As 0 + Af) ∧
    (IntegrableOn (fun x => ‖du x‖ * gwNu a ν x) (Ioi 0) ∧
      xNuMass a ν (fun x => ‖du x‖) ≤ Am) ∧
    IntegrableOn (fun x => ‖du x‖ ^ 2 * gwNu a ν x) (Ioi 0) ∧
      xNuNorm a ν (fun x => ‖du x‖) ≤ An := by
  have hsi : 0 < s⁻¹ := inv_pos.mpr hs
  have hAq : ∀ q, 0 ≤ Aq q := fun q => (norm_nonneg _).trans (h.duq q)
  have hAt : 0 ≤ At := (norm_nonneg _).trans h.wu
  -- the moments with natural powers
  have mom : ∀ q : ℕ, IntegrableOn (fun x => (((1 + x) ^ q * (‖du x‖ / s)) ^ 2 +
        ((1 + x) ^ q * (‖dv x‖ / s)) ^ 2) * gw a x) (Ioi 0) ∧
      x2Norm a (fun x => (1 + x) ^ q * (‖du x‖ / s)) (fun x => (1 + x) ^ q * (‖dv x‖ / s)) ≤
        2 * Aq q / s := by
    intro q
    obtain ⟨m1, e1⟩ := toLpOU_smul_eq ((s⁻¹ : ℝ) : ℂ) (h.duM q)
    obtain ⟨m2, e2⟩ := toLpOU_smul_eq ((s⁻¹ : ℝ) : ℂ) (h.dvM q)
    have hc : ‖((s⁻¹ : ℝ) : ℂ)‖ = s⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsi]
    have b1 : ‖R10.toLpOU a (fun x : ℝ => ((s⁻¹ : ℝ) : ℂ) * ((((1 + x) ^ q : ℝ) : ℂ) * du x))‖ ≤
        s⁻¹ * Aq q := by rw [e1, hc]; exact mul_le_mul_of_nonneg_left (h.duq q) hsi.le
    have b2 : ‖R10.toLpOU a (fun x : ℝ => ((s⁻¹ : ℝ) : ℂ) * ((((1 + x) ^ q : ℝ) : ℂ) * dv x))‖ ≤
        s⁻¹ * Aq q := by rw [e2, hc]; exact mul_le_mul_of_nonneg_left (h.dvq q) hsi.le
    obtain ⟨i1, i2⟩ := x2Norm_le_two (mul_nonneg hsi.le (hAq q)) m1 m2 b1 b2
    have hn : ∀ (z : ℝ → ℂ) (x : ℝ), 0 < x → ‖((s⁻¹ : ℝ) : ℂ) * ((((1 + x) ^ q : ℝ) : ℂ) * z x)‖ =
        (1 + x) ^ q * (‖z x‖ / s) := by
      intro z x hx
      rw [norm_mul, norm_mul, hc, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by linarith) q), div_eq_mul_inv]
      ring
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        (‖((s⁻¹ : ℝ) : ℂ) * ((((1 + x) ^ q : ℝ) : ℂ) * du x)‖ ^ 2 +
          ‖((s⁻¹ : ℝ) : ℂ) * ((((1 + x) ^ q : ℝ) : ℂ) * dv x)‖ ^ 2) * gw a x =
        (((1 + x) ^ q * (‖du x‖ / s)) ^ 2 + ((1 + x) ^ q * (‖dv x‖ / s)) ^ 2) * gw a x := by
      intro x hx; rw [hn du x hx, hn dv x hx]
    refine ⟨i1.congr_fun hpt measurableSet_Ioi, ?_⟩
    unfold x2Norm at i2 ⊢
    rw [setIntegral_congr_fun measurableSet_Ioi hpt] at i2
    refine i2.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]; ring
  have hmeas : ∀ (z : ℝ → ℂ), MemLp (fun x : ℝ => (((1 + x) ^ 0 : ℝ) : ℂ) * z x) 2 (ouMeasure a) →
      AEStronglyMeasurable (fun x => ‖z x‖ / s) (volume.restrict (Ioi 0)) := by
    intro z hz
    simp only [pow_zero, Complex.ofReal_one, one_mul] at hz
    have h1 : AEStronglyMeasurable (fun x => ‖z x‖ * s⁻¹) (volume.restrict (Ioi 0)) :=
      ((hz.aestronglyMeasurable.mono_ac (ouMeasure_ac a)).norm).mul_const s⁻¹
    simpa only [div_eq_mul_inv] using h1
  refine ⟨?_, fun q r hr => ?_, fun x hx => ?_, ⟨?_, ?_, ?_⟩, fun x hx => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- the prepared norm
    have h0 := (mom 0).2
    simp only [pow_zero, one_mul] at h0
    have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP _
    have h1 := prepNorm_le (a := a) (P := P) (H := H) (J := J) (Kc := K) (A := 2 * Aq 0 / s)
      (S := 2 * Ad / s) (T := Ad / s * P ^ (-H)) (gu := fun x => ‖du x‖ / s)
      (gv := fun x => ‖dv x‖ / s) hP.le h0
      (fun x hx => by
        obtain ⟨k1, k2⟩ := h.dsup x hx
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hs.le)
      (fun x hx => by
        have hx0 : 0 ≤ x := hcut.trans hx
        have k1 := h.dtail x hx0 hx
        have hJ0 : 0 < (1 + x) ^ J := Real.rpow_pos_of_pos (by linarith) _
        rw [abs_of_nonneg (by positivity), Real.rpow_neg (by linarith)]
        have k2 := div_le_div_of_nonneg_right k1 hs.le
        have k3 := mul_le_mul_of_nonneg_left k2 (inv_pos.mpr hJ0).le
        refine k3.trans (le_of_eq ?_)
        field_simp)
    refine h1.trans (le_of_eq ?_)
    have e : P ^ H * (Ad / s * P ^ (-H)) = Ad / s := by
      rw [Real.rpow_neg hP.le]; field_simp
    rw [e]; ring
  · -- real powers
    obtain ⟨i1, i2⟩ := mom q
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        (((1 + x) ^ r * (‖du x‖ / s)) ^ 2 + ((1 + x) ^ r * (‖dv x‖ / s)) ^ 2) * gw a x ≤
          (((1 + x) ^ q * (‖du x‖ / s)) ^ 2 + ((1 + x) ^ q * (‖dv x‖ / s)) ^ 2) * gw a x := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      have h1 : (1 + x) ^ r ≤ (1 + x) ^ q := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith) hr
        rwa [Real.rpow_natCast] at this
      have h0 : 0 ≤ (1 + x) ^ r := Real.rpow_nonneg (by linarith) _
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (gw_pos _ _).le
      · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) 2
      · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) 2
    have hw : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ r) (volume.restrict (Ioi 0)) :=
      ((measurable_const.add measurable_id).pow_const r).aestronglyMeasurable
    have hg : AEStronglyMeasurable (gw a) (volume.restrict (Ioi 0)) := by
      have : Continuous (gw a) := by unfold gw; fun_prop
      exact this.aestronglyMeasurable
    have i3 : IntegrableOn (fun x => (((1 + x) ^ r * (‖du x‖ / s)) ^ 2 +
        ((1 + x) ^ r * (‖dv x‖ / s)) ^ 2) * gw a x) (Ioi 0) := by
      refine Integrable.mono' i1 ((((hw.mul (hmeas du (h.duM 0))).pow 2).add
        ((hw.mul (hmeas dv (h.dvM 0))).pow 2)).mul hg) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos _ _).le)]
      exact hpt x hx
    refine ⟨i3, le_trans ?_ i2⟩
    unfold x2Norm
    exact Real.sqrt_le_sqrt (setIntegral_mono_on i3 i1 measurableSet_Ioi hpt)
  · obtain ⟨k1, k2⟩ := h.denv x hx
    rw [← add_div]
    have := div_le_div_of_nonneg_right (add_le_add k1 k2) hs.le
    refine this.trans (le_of_eq (by ring))
  · have := (sq_integral_of_memLp h.wuM).1
    simpa only [ouW_eq_gwHalf] using this
  · have := (sq_integral_of_memLp h.wvM).1
    simpa only [ouW_eq_gwHalf] using this
  · have e1 : xTildeNorm a (fun x => ‖yu x‖) = ‖R10.toLpOU (a / 2) yu‖ := by
      have := (sq_integral_of_memLp h.wuM).2
      simp only [ouW_eq_gwHalf] at this
      unfold xTildeNorm
      rw [this, Real.sqrt_sq (norm_nonneg _)]
    have e2 : xTildeNorm a (fun x => ‖yv x‖) = ‖R10.toLpOU (a / 2) yv‖ := by
      have := (sq_integral_of_memLp h.wvM).2
      simp only [ouW_eq_gwHalf] at this
      unfold xTildeNorm
      rw [this, Real.sqrt_sq (norm_nonneg _)]
    rw [e1, e2, Real.sqrt_le_left (by linarith)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h.wu 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h.wv 2
    have h5 : (2 * At) ^ 2 = 4 * At ^ 2 := by ring
    have h6 := sq_nonneg At
    linarith
  · obtain ⟨k1, k2⟩ := h.val x hx
    linarith
  · have := (sq_integral_of_memLp h.fuelM).1
    refine this.congr (Eventually.of_forall fun x => ?_)
    show ‖((√(E x) : ℝ) : ℂ) * yu x‖ ^ 2 * ouW a x = (√(E x) * ‖yu x‖) ^ 2 * gw a x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ouW_eq_gw]
  · have e1 : xNorm a (fun x => √(E x) * ‖yu x‖) =
        ‖R10.toLpOU a (fun x => ((√(E x) : ℝ) : ℂ) * yu x)‖ := by
      have := (sq_integral_of_memLp h.fuelM).2
      unfold xNorm
      rw [← Real.sqrt_sq (norm_nonneg (R10.toLpOU a (fun x => ((√(E x) : ℝ) : ℂ) * yu x))), ← this]
      congr 2
      funext x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ouW_eq_gw]
    unfold y0FnNorm
    rw [e1]
    refine add_le_add ?_ h.fuel
    unfold stripSupFn
    refine Real.sSup_le ?_ (le_max_right _ _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k1, k2⟩ := h.strip x hx
    beta_reduce
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact (max_le k1 k2).trans (le_max_left _ _)
  · refine h.massM.congr (Eventually.of_forall fun x => ?_)
    show gwNu a ν x * ‖du x‖ = ‖du x‖ * gwNu a ν x
    ring
  · unfold xNuMass
    refine le_trans (le_of_eq ?_) h.mass
    congr 1; funext x
    rw [abs_of_nonneg (norm_nonneg _)]; ring
  · have := (sq_integral_of_memLp h.natM).1
    simpa only [ouW_eq_gwNu] using this
  · have := (sq_integral_of_memLp h.natM).2
    simp only [ouW_eq_gwNu] at this
    unfold xNuNorm
    rw [this, Real.sqrt_sq (norm_nonneg _)]
    exact h.nat

end

/-- The fuel tail contained in the prepared norm, for a function with a polynomial envelope. -/
lemma tail_of_prepFnNorm {a P H J K N B : ℝ} {gu gv : ℝ → ℝ} (hP : 0 < P) (hcut : 0 ≤ cutPoint K P)
    (hJ : 4 ≤ J) (hB : 0 ≤ B) (henv : ∀ x, 0 ≤ x → |gu x| ≤ B * (1 + x) ^ 4)
    (h : prepFnNorm a P H J K gu gv ≤ N) :
    ∀ x, cutPoint K P ≤ x → |gu x| ≤ N * P ^ (-H) * (1 + x) ^ J := by
  intro x hx
  have hx0 : 0 ≤ x := hcut.trans hx
  have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP _
  have hJ0 : 0 < (1 + x) ^ J := Real.rpow_pos_of_pos (by linarith) _
  have hbdd : BddAbove ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := hcut.trans ht
    have h1 := henv t ht0
    have h2 : (1 + t) ^ (4 : ℕ) ≤ (1 + t) ^ J := by
      calc (1 + t) ^ (4 : ℕ) = (1 + t) ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ (1 + t) ^ J := Real.rpow_le_rpow_of_exponent_le (by linarith) hJ
    have h3 : 0 < (1 + t) ^ J := Real.rpow_pos_of_pos (by linarith) _
    beta_reduce
    rw [Real.rpow_neg (by linarith), inv_mul_le_iff₀ h3]
    have := mul_le_mul_of_nonneg_left h2 hB
    linarith
  have h1 : (1 + x) ^ (-J) * |gu x| ≤ sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) := le_csSup hbdd ⟨x, hx, rfl⟩
  have h2 : P ^ H * ((1 + x) ^ (-J) * |gu x|) ≤ N := by
    refine le_trans ?_ h
    have k1 : 0 ≤ √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := by positivity
    have k2 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
      Real.sSup_nonneg fun _ ⟨t, _, ht⟩ => ht ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have k3 := mul_le_mul_of_nonneg_left h1 hPH.le
    show _ ≤ prepNorm a P H J K gu gv
    unfold prepNorm
    linarith
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + x)] at h2
  rw [Real.rpow_neg hP.le]
  have h3 : |gu x| = (P ^ H)⁻¹ * (P ^ H * (((1 + x) ^ J)⁻¹ * |gu x|)) * (1 + x) ^ J := by
    field_simp
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ hJ0.le
  rw [mul_comm N]
  exact mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hPH).le

set_option maxHeartbeats 1000000 in
/-- **The column bounds of a real field from its function norms.** -/
theorem real_colBound {a P ν H J K M A Ad Am An s Np : ℝ} {Bq : ℕ → ℝ} {E Vu Vv Du Dv : ℝ → ℝ}
    (ha : 2 ≤ a) (hP : 1 ≤ P) (hcut : 0 ≤ cutPoint K P) (hJ : 4 ≤ J) (hs : 0 < s)
    (hA : 0 ≤ A) (hNp : 0 ≤ Np) (hNpA : Np * s ≤ Ad)
    (cE : ContinuousOn E (Ici 0)) (hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ 2 * P ^ 2)
    (cu : ContinuousOn Vu (Ici 0)) (cv : ContinuousOn Vv (Ici 0))
    (hval : ∀ x, 0 ≤ x → |Vu x| + |Vv x| ≤ A * (1 + x) ^ 2)
    (mu : AEStronglyMeasurable Du (volume.restrict (Ioi 0)))
    (mv : AEStronglyMeasurable Dv (volume.restrict (Ioi 0)))
    (hsup : ∀ x ∈ Icc (0 : ℝ) 3, |Du x| + |Dv x| ≤ Ad)
    (henv : ∀ x, 0 ≤ x → |Du x / s| + |Dv x / s| ≤ Np * (1 + x) ^ 4)
    (hprep : prepFnNorm a P H J K (fun x => Du x / s) (fun x => Dv x / s) ≤ Np)
    (hmomI : ∀ q : ℕ, IntegrableOn (fun x => (((1 + x) ^ q * (Du x / s)) ^ 2 +
      ((1 + x) ^ q * (Dv x / s)) ^ 2) * gw a x) (Ioi 0))
    (hmom : ∀ q : ℕ, x2Norm a (fun x => (1 + x) ^ q * (Du x / s))
      (fun x => (1 + x) ^ q * (Dv x / s)) ≤ Bq q)
    (hmassI : IntegrableOn (fun x => |Du x| * gwNu a ν x) (Ioi 0)) (hmass : xNuMass a ν Du ≤ Am)
    (hnatI : IntegrableOn (fun x => Du x ^ 2 * gwNu a ν x) (Ioi 0)) (hnat : xNuNorm a ν Du ≤ An) :
    ColBound a P ν H J K M E A (stripSupFn P M Vu Vv)
      (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun x => √(E x) * Vu x)) (√(momC 2) * A) Ad Am An
      (fun q => s * Bq q) (fun x => (Vu x : ℂ)) (fun x => (Vv x : ℂ)) (fun x => (Du x : ℂ))
      (fun x => (Dv x : ℂ)) := by
  have hP0 : 0 < P := by linarith
  have nr : ∀ t : ℝ, ‖(t : ℂ)‖ = |t| := fun t => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hu1 : ∀ x, 0 ≤ x → |Vu x| ≤ A * (1 + x) ^ 2 := fun x hx =>
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hval x hx)
  have hv1 : ∀ x, 0 ≤ x → |Vv x| ≤ A * (1 + x) ^ 2 := fun x hx =>
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hval x hx)
  -- polynomial functions
  have poly : ∀ (b B : ℝ) (f : ℝ → ℂ), 1 ≤ b → 0 ≤ B → ContinuousOn f (Ici 0) →
      (∀ x, 0 ≤ x → ‖f x‖ ≤ B * (1 + x) ^ 2) →
      MemLp f 2 (ouMeasure b) ∧ ‖R10.toLpOU b f‖ ≤ √(momC 2) * B := by
    intro b B f hb hB hf hfB
    refine zone_norm (b := b) (r₁ := 0) (r₂ := 0) (A₁ := 0) (A₂ := 0) (A₃ := B ^ 2) (J := 2) hb le_rfl
      le_rfl (by norm_num) hf (sq_nonneg _) (fun x hx => absurd hx.1 (not_lt.mpr hx.2))
      (fun x hx => absurd hx.1 (not_lt.mpr hx.2)) (fun x hx => ?_) (by positivity) ?_
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hfB x hx.le) 2
      refine h1.trans (le_of_eq ?_)
      have e : (1 + x) ^ (2 * (2 : ℝ)) = (1 + x) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e]; ring
    · rw [mul_pow, Real.sq_sqrt (momC_nonneg _)]
      linarith
  have ccu : ContinuousOn (fun x => (Vu x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cu
  have ccv : ContinuousOn (fun x => (Vv x : ℂ)) (Ici 0) := Complex.continuous_ofReal.comp_continuousOn cv
  obtain ⟨p1, p2⟩ := poly (a / 2) A _ (by linarith) hA ccu (fun x hx => by rw [nr]; exact hu1 x hx)
  obtain ⟨p3, p4⟩ := poly (a / 2) A _ (by linarith) hA ccv (fun x hx => by rw [nr]; exact hv1 x hx)
  have csE : ContinuousOn (fun x => ((√(E x) : ℝ) : ℂ) * (Vu x : ℂ)) (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn cE.sqrt).mul ccu
  obtain ⟨p5, -⟩ := poly a (√(2 * P ^ 2) * A) _ (by linarith) (by positivity) csE (fun x hx => by
    rw [norm_mul, nr, nr, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := mul_le_mul (Real.sqrt_le_sqrt (hE x hx).2) (hu1 x hx) (abs_nonneg _)
      (Real.sqrt_nonneg _)
    linarith)
  have hstripB : BddAbove ((fun x => max |Vu x| |Vv x|) '' stripSet P M) := by
    have hc : IsCompact (stripSet P M) := R10.obsStrip_isCompact hP0
    have hsub : stripSet P M ⊆ Ici 0 := fun x hx => hx.1
    exact (hc.image_of_continuousOn ((cu.mono hsub).abs.sup (cv.mono hsub).abs)).bddAbove
  have hNa : ∀ {x : ℝ}, 0 ≤ x → |Du x| ≤ Ad * (1 + x) ^ 4 ∧ |Dv x| ≤ Ad * (1 + x) ^ 4 := by
    intro x hx
    have h1 := henv x hx
    rw [abs_div, abs_div, abs_of_pos hs] at h1
    have h2 : 0 ≤ |Du x| / s := by positivity
    have h3 : 0 ≤ |Dv x| / s := by positivity
    have h4 : Np * (1 + x) ^ 4 * s ≤ Ad * (1 + x) ^ 4 := by
      have := mul_le_mul_of_nonneg_right hNpA (by positivity : 0 ≤ (1 + x) ^ 4)
      linarith
    constructor
    · have h5 : |Du x| / s ≤ Np * (1 + x) ^ 4 := by linarith
      rw [div_le_iff₀ hs] at h5
      exact h5.trans h4
    · have h5 : |Dv x| / s ≤ Np * (1 + x) ^ 4 := by linarith
      rw [div_le_iff₀ hs] at h5
      exact h5.trans h4
  have hgNu : ∀ x, gwNu a ν x = ouW (a / ν) x := fun x => (ouW_eq_gwNu a ν x).symm
  -- the moments
  have mom : ∀ (q : ℕ) (Df : ℝ → ℝ), AEStronglyMeasurable Df (volume.restrict (Ioi 0)) →
      (∀ x, ((1 + x) ^ q * (Df x / s)) ^ 2 ≤ ((1 + x) ^ q * (Du x / s)) ^ 2 +
        ((1 + x) ^ q * (Dv x / s)) ^ 2) →
      MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * (Df x : ℂ)) 2 (ouMeasure a) ∧
      ‖R10.toLpOU a (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * (Df x : ℂ))‖ ≤ s * Bq q := by
    intro q Df hDf hle
    have m1 : AEStronglyMeasurable (fun x => (1 + x) ^ q * (Df x / s)) (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ q) (volume.restrict (Ioi 0)) :=
        (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ q).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x => Df x * s⁻¹) (volume.restrict (Ioi 0)) :=
        hDf.mul_const s⁻¹
      exact h1.mul (by simpa only [div_eq_mul_inv] using h2)
    have hg : AEStronglyMeasurable (ouW a) (volume.restrict (Ioi 0)) :=
      (continuous_ouW a).aestronglyMeasurable
    have hpt : ∀ x, ((1 + x) ^ q * (Df x / s)) ^ 2 * ouW a x ≤
        (((1 + x) ^ q * (Du x / s)) ^ 2 + ((1 + x) ^ q * (Dv x / s)) ^ 2) * gw a x := by
      intro x
      rw [ouW_eq_gw]
      exact mul_le_mul_of_nonneg_right (hle x) (gw_pos _ _).le
    have i1 : IntegrableOn (fun x => ((1 + x) ^ q * (Df x / s)) ^ 2 * ouW a x) (Ioi 0) := by
      refine Integrable.mono' (hmomI q) ((m1.pow 2).mul hg) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos _ _).le)]
      exact hpt x
    obtain ⟨m2, e2⟩ := memLp_of_sq m1 i1
    have h3 : √(∫ x in Ioi 0, ((1 + x) ^ q * (Df x / s)) ^ 2 * ouW a x) ≤ Bq q := by
      refine le_trans (Real.sqrt_le_sqrt ?_) (hmom q)
      exact setIntegral_mono_on i1 (hmomI q) measurableSet_Ioi fun x _ => hpt x
    rw [← e2] at h3
    obtain ⟨m3, e3⟩ := toLpOU_smul_eq (s : ℂ) m2
    have ef : (fun x : ℝ => (s : ℂ) * (((1 + x) ^ q * (Df x / s) : ℝ) : ℂ)) =
        fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * (Df x : ℂ) := by
      funext x
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      push_cast
      field_simp
    rw [ef] at m3 e3
    refine ⟨m3, ?_⟩
    rw [e3, nr, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left h3 hs.le
  have momu := fun q => mom q Du mu fun x => le_add_of_nonneg_right (sq_nonneg _)
  have momv := fun q => mom q Dv mv fun x => le_add_of_nonneg_left (sq_nonneg _)
  have natF : IntegrableOn (fun x => Du x ^ 2 * ouW (a / ν) x) (Ioi 0) := by
    simpa only [hgNu] using hnatI
  obtain ⟨n1, n2⟩ := memLp_of_sq mu natF
  refine ⟨fun x hx => by rw [nr, nr]; exact ⟨hu1 x hx, hv1 x hx⟩, fun x hx => ?_, p5, le_of_eq ?_,
    p1, p2, p3, p4, fun x hx => ?_, fun x hx hK => ?_, fun x hx => by rw [nr, nr]; exact hNa hx,
    fun q => (momu q).1, fun q => (momu q).2, fun q => (momv q).1, fun q => (momv q).2, ?_, ?_, n1, ?_⟩
  · have h1 := le_csSup hstripB ⟨x, hx, rfl⟩
    rw [nr, nr]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  · have e1 : xNorm a (fun x => √(E x) * Vu x) =
        ‖R10.toLpOU a (fun x => ((√(E x) : ℝ) : ℂ) * (Vu x : ℂ))‖ := by
      have h1 := (sq_integral_of_memLp p5).2
      unfold xNorm
      rw [← Real.sqrt_sq (norm_nonneg (R10.toLpOU a (fun x => ((√(E x) : ℝ) : ℂ) * (Vu x : ℂ)))), ← h1]
      congr 2
      funext x
      rw [norm_mul, nr, nr, abs_of_nonneg (Real.sqrt_nonneg _), ouW_eq_gw, mul_pow, mul_pow, sq_abs]
    rw [e1]
  · have h1 := hsup x hx
    rw [nr, nr]
    exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) h1,
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) h1⟩
  · have h1 := tail_of_prepFnNorm hP0 hcut hJ hNp (fun t ht =>
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (henv t ht)) hprep x hK
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at h1
    rw [nr]
    have h2 : 0 ≤ P ^ (-H) * (1 + x) ^ J :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith) _)
    have h3 := mul_le_mul_of_nonneg_right hNpA h2
    linarith
  · refine hmassI.congr (Eventually.of_forall fun x => ?_)
    show |Du x| * gwNu a ν x = gwNu a ν x * ‖(Du x : ℂ)‖
    rw [nr]; ring
  · refine le_trans (le_of_eq ?_) hmass
    unfold xNuMass
    congr 1; funext x; rw [nr]; ring
  · rw [n2]
    refine le_trans (le_of_eq ?_) hnat
    unfold xNuNorm
    congr 2; funext x; rw [hgNu]

/-- A real quotient estimate used for the budget `𝔅 = 1 + Q/(PΔ) + P|d|/Δ`. -/
lemma budget_eq {P Δ Qc e : ℝ} (hP : 0 < P) (hΔ : 0 < Δ) :
    (P * Δ) * (1 + Qc / (P * Δ) + P * e / Δ) = P * Δ + Qc + P ^ 2 * e := by
  field_simp

set_option maxHeartbeats 4000000 in
/-- **Theorem `filteredprepv6:theorem` at one time**, from column bounds: if `V` has the column bounds
of the raw field with amplitude `x`, the pinned columns and the scaling column those of
`colBound_family` with amplitude `x`, then `W = V − Σq_iχ_i + dF_a` satisfies all the bounds of the
theorem with the budget `𝔅 = 1 + Q/(PΔ) + P|d|/Δ`. -/
theorem filtered_fixed {a P ν μ Δ H J K M x Qc e B : ℝ} {E Vu Vv : ℝ → ℝ} {y : ℕ → ℝ}
    {Wu Wv dWu dWv : ℝ → ℂ} (hP : 1 ≤ P) (hcut : 0 ≤ cutPoint K P) (hμ : 0 ≤ μ) (hΔ : 0 < Δ)
    (hx : 0 ≤ x) (hy : ∀ q, 0 ≤ y q) (hQc : 0 ≤ Qc) (he : 0 ≤ e)
    (hB : B = 1 + Qc / (P * Δ) + P * e / Δ)
    (hW : ColBound a P ν H J K M E (x * (P * Δ) + Qc * x + e * (x * P))
      (stripSupFn P M Vu Vv + Qc * (x / P) + e * (x * P))
      (a ^ (-(1 / 4 : ℝ)) * xNorm a (fun t => √(E t) * Vu t) + Qc * (x / P) + e * (x * P))
      (x * (P * Δ) + Qc * x + e * (x * P)) (x * (P * Δ) + Qc * x + e * (x * P ^ 2))
      (x * (μ * (P * Δ)) + Qc * (x * μ) + e * (x * (μ * P)))
      (x * (√μ * (P * Δ)) + Qc * (x * √μ) + e * (x * (√μ * (P * √P))))
      (fun q => y q / √P * (P * Δ) + Qc * (y q / √P) + e * (y q * P)) Wu Wv dWu dWv) :
    prepFnNorm a P H J K (fun t => ‖dWu t‖ / (P * Δ)) (fun t => ‖dWv t‖ / (P * Δ)) ≤
      (2 * y 0 + 3 * x) * B ∧
    (∀ (q : ℕ) (r : ℝ), r ≤ q →
      IntegrableOn (fun t => (((1 + t) ^ r * (‖dWu t‖ / (P * Δ))) ^ 2 +
        ((1 + t) ^ r * (‖dWv t‖ / (P * Δ))) ^ 2) * gw a t) (Ioi 0) ∧
      x2Norm a (fun t => (1 + t) ^ r * (‖dWu t‖ / (P * Δ)))
        (fun t => (1 + t) ^ r * (‖dWv t‖ / (P * Δ))) ≤ 2 * y q * B / √P) ∧
    (∀ t, 0 ≤ t → ‖dWu t‖ / (P * Δ) + ‖dWv t‖ / (P * Δ) ≤ 2 * x * B * (1 + t) ^ 4) ∧
    (IntegrableOn (fun t => ‖Wu t‖ ^ 2 * gwHalf a t) (Ioi 0) ∧
      IntegrableOn (fun t => ‖Wv t‖ ^ 2 * gwHalf a t) (Ioi 0) ∧
      √(xTildeNorm a (fun t => ‖Wu t‖) ^ 2 + xTildeNorm a (fun t => ‖Wv t‖) ^ 2) ≤
        2 * x * (P * Δ + Qc + P * e)) ∧
    (∀ t, 0 ≤ t → ‖Wu t‖ + ‖Wv t‖ ≤ 2 * x * (P * Δ + Qc + P * e) * (1 + t) ^ 2) ∧
    (IntegrableOn (fun t => (√(E t) * ‖Wu t‖) ^ 2 * gw a t) (Ioi 0) ∧
      y0FnNorm a P M E (fun t => ‖Wu t‖) (fun t => ‖Wv t‖) ≤
        y0FnNorm a P M E Vu Vv + 2 * x * Qc / P + 2 * x * P * e) ∧
    (IntegrableOn (fun t => ‖dWu t‖ * gwNu a ν t) (Ioi 0) ∧
      xNuMass a ν (fun t => ‖dWu t‖) ≤ x * B * (μ * (P * Δ))) ∧
    IntegrableOn (fun t => ‖dWu t‖ ^ 2 * gwNu a ν t) (Ioi 0) ∧
      xNuNorm a ν (fun t => ‖dWu t‖) ≤ x * B * (√μ * (P * Δ)) := by
  have hP0 : 0 < P := by linarith
  have hS0 : 0 < P * Δ := mul_pos hP0 hΔ
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP
  have hsPP : √P * √P = P := Real.mul_self_sqrt hP0.le
  have hsP : √P ≤ P := by
    have := mul_le_mul_of_nonneg_left hsP1 hsP0.le
    linarith
  have hBS := budget_eq (P := P) (Δ := Δ) (Qc := Qc) (e := e) hP0 hΔ
  rw [← hB] at hBS
  have hB1 : 1 ≤ B := by
    rw [hB]
    have h1 : 0 ≤ Qc / (P * Δ) := by positivity
    have h2 : 0 ≤ P * e / Δ := by positivity
    linarith
  have hB0 : 0 ≤ B := by linarith
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
  have hPe : P * e ≤ P ^ 2 * e := mul_le_mul_of_nonneg_right hPP he
  -- the amplitude of the dilation
  have eAd : x * (P * Δ) + Qc * x + e * (x * P ^ 2) = x * B * (P * Δ) := by
    have : x * B * (P * Δ) = x * ((P * Δ) * B) := by ring
    rw [this, hBS]; ring
  have eAq : ∀ q, y q / √P * (P * Δ) + Qc * (y q / √P) + e * (y q * P) ≤ y q * B / √P * (P * Δ) := by
    intro q
    have h1 : y q * B / √P * (P * Δ) = y q / √P * ((P * Δ) * B) := by ring
    rw [h1, hBS]
    have h2 : P ≤ P ^ 2 / √P := by
      rw [le_div_iff₀ hsP0]
      have := mul_le_mul_of_nonneg_left hsP hP0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg he (hy q))
    have h4 : e * y q * (P ^ 2 / √P) = y q / √P * (P ^ 2 * e) := by ring
    linarith
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hW.final hP0 hcut hS0
  have hstrip0 : 0 ≤ stripSupFn P M Vu Vv := by
    unfold stripSupFn
    exact Real.sSup_nonneg fun _ ⟨t, _, ht⟩ => ht ▸ le_max_of_le_left (abs_nonneg _)
  have hR : x * (P * Δ) + Qc * x + e * (x * P) = x * (P * Δ + Qc + P * e) := by ring
  refine ⟨?_, fun q r hr => ⟨(f2 q r hr).1, ?_⟩, fun t ht => ?_, ⟨f4.1, f4.2.1, ?_⟩, fun t ht => ?_,
    ⟨f6.1, ?_⟩, ⟨f7.1, ?_⟩, f8, ?_⟩
  · refine f1.trans ?_
    rw [eAd]
    have h1 : 3 * (x * B * (P * Δ)) / (P * Δ) = 3 * x * B := by field_simp
    have h2 : √P * (2 * (y 0 / √P * (P * Δ) + Qc * (y 0 / √P) + e * (y 0 * P)) / (P * Δ)) ≤
        2 * y 0 * B := by
      have h3 := mul_le_mul_of_nonneg_left (eAq 0) (by positivity : 0 ≤ √P * 2 / (P * Δ))
      have h4 : √P * 2 / (P * Δ) * (y 0 * B / √P * (P * Δ)) = 2 * y 0 * B := by field_simp
      rw [h4] at h3
      refine le_trans (le_of_eq (by ring)) h3
    rw [h1]; linarith
  · refine (f2 q r hr).2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (eAq q) (by positivity : 0 ≤ 2 / (P * Δ))
    have h4 : 2 / (P * Δ) * (y q * B / √P * (P * Δ)) = 2 * y q * B / √P := by field_simp
    rw [h4] at h3
    exact le_trans (le_of_eq (by ring)) h3
  · refine (f3 t ht).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [eAd]
    refine le_of_eq ?_
    field_simp
  · refine f4.2.2.trans (le_of_eq ?_)
    rw [hR]; ring
  · refine (f5 t ht).trans (le_of_eq ?_)
    rw [hR]; ring
  · refine f6.2.trans ?_
    have h1 : 0 ≤ stripSupFn P M Vu Vv + Qc * (x / P) + e * (x * P) := by positivity
    rw [max_eq_left h1]
    unfold y0FnNorm
    refine le_of_eq ?_
    ring
  · refine f7.2.trans ?_
    have h1 : x * B * (μ * (P * Δ)) = x * μ * ((P * Δ) * B) := by ring
    rw [h1, hBS]
    have h2 := mul_le_mul_of_nonneg_left hPe (mul_nonneg hx hμ)
    linarith
  · refine f9.trans ?_
    have h1 : x * B * (√μ * (P * Δ)) = x * √μ * ((P * Δ) * B) := by ring
    rw [h1, hBS]
    have h2 : P * √P ≤ P ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsP hP0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x * √μ * e)
    linarith

end ThermoBlowup.CentralCol
