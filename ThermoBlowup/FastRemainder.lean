/-
Copyright (c) 2026. All rights reserved.

# Corollary `rc9:fast` for the constructed family: the fast remainder

`χ_f = φ_f − c_fF_a`, `c_f = ℓφ_f`, region by region (paper lines 29439–29462), from Lemmas
`uc8:fastcol`, `rc9:fastloc` (`FastColumn.lean`, `FastColumnNorms.lean`) and the regional bounds of the
scaling column (`FaRegional.lean`):

* `refFaU1`, `refFaV1`, `refFa_deriv`: the derivatives of the reference scaling column;
* `weight_shift`: `m_b(x)e^{−κ(x_c−x)} ≤ m_b(x_c)` for `b ≤ κ`;
* **`rc9_fast_family`**.
-/
import ThermoBlowup.FaRegional

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn ThermoBlowup.FimiSpec

/-- `F_{a,u}'(x) = −(f' + xf'')` of the reference scaling column. -/
noncomputable def refFaU1 (ν β x : ℝ) : ℝ :=
  -(asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
    x * f2 (refA ν β) (refMu ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x)

/-- `F_{a,v}'(x) = −(w' + xw'')` of the reference scaling column. -/
noncomputable def refFaV1 (ν β x : ℝ) : ℝ :=
  -(asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x +
    x * w2 (refA ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x)

lemma refFaU_eq {ν β x : ℝ} (hx : 0 ≤ x) :
    refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
  unfold refFaU profF'; simp only [hx, ↓reduceIte]

lemma refFaV_eq {ν β x : ℝ} (hx : 0 ≤ x) :
    refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 := by
  unfold refFaV profW'; simp only [hx, ↓reduceIte]

/-- The derivatives of the reference scaling column on `(0, ∞)`, their continuity on `[0, ∞)` and
their value `0` at the origin. -/
lemma refFa_deriv {ν β P H K : ℝ} (h : FaRegional (refA ν β) P (refMu ν β) ν H K
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) :
    (∀ x, 0 < x → HasDerivAt (refFaU ν β) (refFaU1 ν β x) x ∧
      HasDerivAt (refFaV ν β) (refFaV1 ν β x) x) ∧
    ContinuousOn (refFaU1 ν β) (Ici 0) ∧ ContinuousOn (refFaV1 ν β) (Ici 0) ∧
      refFaU1 ν β 0 = 0 ∧ refFaV1 ν β 0 = 0 := by
  have c1 : ContinuousOn (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (h.ode x hx).1.continuousAt.continuousWithinAt
  have c2 : ContinuousOn (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (h.ode x hx).2.1.continuousAt.continuousWithinAt
  have c3 : ContinuousOn (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (h.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have c4 : ContinuousOn (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) (Ici 0) :=
    fun x hx => (h.ode x hx).2.2.2.continuousAt.continuousWithinAt
  have c5 := c3.rexp
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Fa_hasDerivAt (h.ode x hx.le)
    constructor
    · refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with t ht using refFaU_eq ht.le
    · refine h2.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with t ht using refFaV_eq ht.le
  · unfold refFaU1 f2
    exact (c2.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul c2).sub
      ((continuousOn_const.sub c5).mul c1)).div_const _))).neg
  · unfold refFaV1 w2
    exact (c4.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul c4).sub
      ((continuousOn_const.mul c5).mul c1)).add continuousOn_const))).neg
  · unfold refFaU1; rw [h.nf]; ring
  · unfold refFaV1; rw [h.nw]; ring

/-- `m_b(x)e^{−κ(x_c − x)} ≤ m_b(x_c)` for `0 ≤ x ≤ x_c ≤ 1`, `0 ≤ b ≤ κ`. -/
lemma weight_shift {b κ x xc : ℝ} (hb : 0 ≤ b) (hbκ : b ≤ κ) (hx : x ∈ Icc 0 xc) (hxc : xc ≤ 1) :
    ouW b x * Real.exp (-(κ * (xc - x))) ≤ ouW b xc := by
  unfold ouW
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h0 : 0 ≤ xc - x := by linarith [hx.2]
  have h1 : b * (xc + x) ≤ b * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hb
  have h2 := mul_le_mul_of_nonneg_right (h1.trans (by linarith : b * 2 ≤ κ * 2)) h0
  have h3 : b * (xc + x) * (xc - x) = b * xc ^ 2 - b * x ^ 2 := by ring
  linarith

lemma ouW_le_one' {b x : ℝ} (hb : 0 ≤ b) : ouW b x ≤ 1 := by
  unfold ouW
  rw [Real.exp_le_one_iff]
  have : 0 ≤ b * x ^ 2 / 2 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **Corollary `rc9:fast` for the constructed family.** For every fixed `ν` with
`1 < ν⁻¹ < 1 + ε_*` and every pin weight there are `c₂ > 0` and `C` such that, for every `H ≥ 0` and
every cut `K ≥ K₀(H)`, for all large `β`, every realization of `𝓛_β` and every eigenvector `φ_f` of the
fast eigenvalue with `‖φ_f‖_{X²} ≤ 1`, the remainder `χ_f = φ_f − c_fF_a`, `c_f = ℓφ_f`, satisfies with
`θ_f = Ca²P` (`x_c = x(−K)`, `x_Z = x(K)`, `P = P_b`):

* on `[0, x_c]`: `f ≥ 1`, `|χ_{f,u}| ≤ θ_f` (hence `≤ θ_f f`), `|χ_{f,v}| ≤ θ_f`,
  `m_ν|χ_{f,u}'| ≤ θ_f μP`, `m|χ_{f,v}'| ≤ θ_f`;
* on the strip `|η| ≤ K log P`: `|χ_f| + |∂_ηχ_f| ≤ θ_f`, `∂_η = P⁻¹∂_x`;
* for `x ≥ x_Z`: `|χ_{f,v}| ≤ θ_f(1 + x)`, `|χ_{f,v}'| ≤ θ_fPe^{−c₂P(x − x_Z)} + Ca²(1 + x)`,
  `|χ_{f,u}| + |χ_{f,u}'| ≤ P^{−H}(1 + x)³`. -/
theorem rc9_fast_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ (Ω₁ : ℝ) (lamF : ℝ → ℝ), FastEigenvalue ν Ω₁ lamF ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∃ c₂ C : ℝ, 0 < c₂ ∧ 1 ≤ C ∧
        ∀ H : ℝ, 0 ≤ H → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamF β : ℂ) • (φ : H2Space (refA ν β)) →
          ‖(φ : H2Space (refA ν β)).1‖ ^ 2 + ‖(φ : H2Space (refA ν β)).2‖ ^ 2 ≤ 1 →
          ∀ (a P θ : ℝ) (c : ℂ) (χu χv : ℝ → ℂ), a = refA ν β → P = Dyn.refP ν β →
            θ = C * a ^ 2 * P → c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            χu = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) →
            χv = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ)) →
            ∃ χu' χv' : ℝ → ℂ,
              (∀ x, 0 < x → HasDerivAt χu (χu' x) x ∧ HasDerivAt χv (χv' x) x) ∧
              ContinuousOn χu' (Ici 0) ∧ ContinuousOn χv' (Ici 0) ∧ χu' 0 = 0 ∧ χv' 0 = 0 ∧
              (∀ x ∈ Icc 0 (cutPoint (-K) P), 1 ≤ Dyn.profF ν β x ∧ ‖χu x‖ ≤ θ ∧ ‖χv x‖ ≤ θ ∧
                gwNu a ν x * ‖χu' x‖ ≤ θ * refMu ν β * P ∧ gw a x * ‖χv' x‖ ≤ θ) ∧
              (∀ x, |etaCoord P x| ≤ K * Real.log P →
                ‖χu x‖ + ‖χv x‖ + P⁻¹ * (‖χu' x‖ + ‖χv' x‖) ≤ θ) ∧
              (∀ x, cutPoint K P ≤ x → ‖χv x‖ ≤ θ * (1 + x) ∧
                ‖χv' x‖ ≤ θ * P * Real.exp (-(c₂ * P * (x - cutPoint K P))) +
                  C * a ^ 2 * (1 + x) ∧
                ‖χu x‖ + ‖χu' x‖ ≤ P ^ (-H) * (1 + x) ^ 3) := by
  obtain ⟨ε_star, hε, hF⟩ := fast_eigenvalue_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, lamF, hfast⟩ := hF hL1 hL2
  refine ⟨Ω₁, lamF, hfast, fun {ω} hω => ?_⟩
  obtain ⟨hcL0, β₁, hβ₁⟩ := hfast.bounds ⟨hν.1, hν.2.le⟩
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = min (Ω₁ / 2) 1 := ⟨_, rfl⟩
  rw [← hcL] at hcL0 hβ₁
  have hcL1 : cL ≤ 1 := by rw [hcL]; exact min_le_right _ _
  obtain ⟨C₁, hC₁, h1⟩ := fastcol_bounds_family hcL0 hcL1 (le_max_right (2 * Ω₁) 100)
  obtain ⟨C₂, hC₂, h2⟩ := fastcol_norms_family hcL0 hcL1
    (le_max_right (2 * Ω₁) 100) hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨K₂, hK₂, h2'⟩ := h2 0 2 1 le_rfl le_rfl zero_le_one
  obtain ⟨C, hC⟩ : ∃ C, C = 100 * C₁ + 3000 * C₂ + 2 := ⟨_, rfl⟩
  refine ⟨cL / 8, C, by positivity, by rw [hC]; linarith, fun H hH => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 (H + 6) (by linarith)
  obtain ⟨K₃, hK₃, h3'⟩ := faRegional_family (H := H + 1) (by linarith)
  refine ⟨max (max K₁ 3) (max K₂ K₃), lt_max_of_lt_left (lt_max_of_lt_left hK₁), fun K hK => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hK
  obtain ⟨⟨hKa, hK3⟩, hKb, hKc⟩ := hK
  have hK0 : 0 < K := by linarith
  obtain ⟨β₂, h1''⟩ := h1' K hKa
  obtain ⟨β₃, h2''⟩ := h2' K hKb
  obtain ⟨β₄, h3''⟩ := h3' K hKc
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (48 / cL) 1
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (2 * K + 4) 1
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max (max βC P₁) (max P₂ (C₂ + 3)))),
    fun β hβ D φ hφ hn a P θ c χu χv ha hP hθ hc hχu hχv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ1, hβ2⟩, ⟨hβ3, hβ4⟩, ⟨hβC, hβP⟩, hβP2, hβC2⟩ := hβ
  obtain ⟨l1, l2⟩ := hβ₁ β hβ1
  obtain ⟨n1, n2⟩ := norm_le_one_of_sq (norm_nonneg _) (norm_nonneg _) hn
  have F0 := hCF β hβC ν ⟨hν.1, hν.2.le⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨a1, a2, -, a4, a5, a6⟩ := h1'' β hβ2 ν hν.1 hν.2 D φ (lamF β) hφ l1 l2 n1 n2 P u u' v v'
    hP hu hu' hv hv'
  obtain ⟨-, -, -, -, b5, -⟩ := h2'' β hβ3 ν hν.1 hν.2 D φ (lamF β) hφ l1 l2 n1 n2 P _ _ hP rfl rfl
  rw [← hc] at b5
  have FR := h3'' β hβ4 ν hν.1 hν.2
  obtain ⟨d1, d2, d3, d4, d5⟩ := refFa_deriv FR
  rw [← ha, ← hP] at FR
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = refMu ν β := ⟨_, rfl⟩
  rw [← hμ] at FR ⊢
  rw [← hu] at hχu
  rw [← hv] at hχv
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha5 : 50000 ≤ a := by rw [ha]; exact F0.ha
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have halog : a ≤ 3 * Real.log P := by
    have h1 : a ≤ 3 * Real.log β := by rw [ha]; exact F0.halog
    have h2 := Real.log_le_log (by linarith) hPβ
    linarith
  have hμ0 : 0 ≤ μ := le_trans (Real.rpow_nonneg hP0.le _) FR.hμ
  have hlog0 : 0 < Real.log P := by linarith
  have h2a : 2 * a ≤ cL / 8 * P := by
    have h3 := hP₁ P (hβP.trans hPβ)
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcL0] at h3
    linarith
  obtain ⟨c1, c2⟩ := innerC0_bounds
  have hKP : 2 * (K * Real.log P + 2) ≤ P := by
    have h3 := hP₂ P (hβP2.trans hPβ)
    rw [pow_one] at h3
    linarith
  have hKl0 : 3 ≤ K * Real.log P := by
    have := mul_le_mul hK3 (by linarith : (1 : ℝ) ≤ Real.log P) zero_le_one hK0.le
    linarith
  have hgν : ∀ x, gwNu a ν x = ouW (a / ν) x := fun x => by unfold gwNu ouW; congr 1; ring
  have hg1 : ∀ x, gw a x = ouW a x := fun x => (ouW_eq_gw a x).symm
  have hxcδ : cutPoint (-K) P = 1 - (K * Real.log P + innerC0) / P := by unfold cutPoint; ring
  have hxZδ : cutPoint K P = 1 + (K * Real.log P - innerC0) / P := rfl
  have hC₂' : C₂ + 3 ≤ P := hβC2.trans hPβ
  have hrepU : ContinuousOn u' (Ici 0) := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).1
  have hrepV : ContinuousOn v' (Ici 0) := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).1
  have hdU : ∀ x, 0 < x → HasDerivAt u (u' x) x := by
    rw [hu, hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).2.2.1
  have hdV : ∀ x, 0 < x → HasDerivAt v (v' x) x := by
    rw [hv, hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).2.2.1
  have hU0 : u' 0 = 0 := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).2.1
  have hV0 : v' 0 = 0 := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).2.1
  -- the values of the scaling column
  have vU : ∀ x, 0 ≤ x → ‖c * (refFaU ν β x : ℂ)‖ ≤ C₂ * (30 * P * (1 + x)) := by
    intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, refFaU_eq hx, abs_neg]
    exact mul_le_mul b5 (FR.val x hx).1 (abs_nonneg _) (by linarith)
  have vV : ∀ x, 0 ≤ x → ‖c * (refFaV ν β x : ℂ)‖ ≤ C₂ * (30 * P * (1 + x)) := by
    intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, refFaV_eq hx,
      show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
        -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
    exact mul_le_mul b5 (FR.val x hx).2 (abs_nonneg _) (by linarith)
  have e1 : ∀ x, ‖(refFaU1 ν β x : ℂ)‖ = |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * f2 a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, ha, hμ]; unfold refFaU1; rw [abs_neg]
  have e2 : ∀ x, ‖(refFaV1 ν β x : ℂ)‖ = |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * w2 a ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, ha]; unfold refFaV1; rw [abs_neg]
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₁0 : 0 ≤ C₁ := by linarith
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ (by linarith)
  have haa : a ≤ a ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨fun x => u' x - c * (refFaU1 ν β x : ℂ), fun x => v' x - c * (refFaV1 ν β x : ℂ),
    fun x hx => ⟨?_, ?_⟩, hrepU.sub (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn d2)), hrepV.sub (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn d3)), by simp only [hU0, d4]; simp,
    by simp only [hV0, d5]; simp, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hχu]
    exact (hdU x hx).sub (((d1 x hx).1.ofReal_comp).const_mul c)
  · rw [hχv]
    exact (hdV x hx).sub (((d1 x hx).2.ofReal_comp).const_mul c)
  · -- the cold side
    have hx0 : 0 ≤ x := hx.1
    have hxc1 : cutPoint (-K) P ≤ 1 := by
      rw [hxcδ]
      have : 0 ≤ (K * Real.log P + innerC0) / P := div_nonneg (by linarith) hP0.le
      linarith
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    obtain ⟨r1, r2, r3⟩ := FR.cold x hx
    have q5 := a5 x hx
    have p1 := a1 x hx0
    have k1 : C₁ * P * (1 + x) + C₂ * (30 * P * (1 + x)) ≤ θ := by
      have h3 : C₁ * P * (1 + x) + C₂ * (30 * P * (1 + x)) = (C₁ + 30 * C₂) * P * (1 + x) := by
        ring
      have h4 : (C₁ + 30 * C₂) * P * (1 + x) ≤ (C₁ + 30 * C₂) * P * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : (C₁ + 30 * C₂) * P * 2 ≤ C * P := by
        have : (C₁ + 30 * C₂) * 2 ≤ C := by rw [hC]; linarith
        have := mul_le_mul_of_nonneg_right this hP0.le
        linarith
      have h6 : C * P ≤ C * a ^ 2 * P :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by rw [hC]; linarith) ha2) hP0.le
      rw [h3, hθ]; linarith
    -- the derivatives of the eigenvector
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(cL / 8 * P * (cutPoint (-K) P - x))) := ⟨_, rfl⟩
    rw [← hE] at q5
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hPs : P * P ^ (-(H + 6)) ≤ P ^ (-3 : ℝ) := by
      have h3 : P * P ^ (-(H + 6)) = P ^ (-(H + 5)) := by
        nth_rewrite 1 [← Real.rpow_one P]
        rw [← Real.rpow_add hP0]; congr 1; ring
      rw [h3]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have hder : ‖u' x‖ ≤ C₁ * P ^ 2 * E + P ^ (-3 : ℝ) ∧
        ‖v' x‖ ≤ C₁ * P ^ 2 * E + P ^ (-3 : ℝ) := by
      have h3 : P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤ C₁ * P * E + P ^ (-(H + 6)) := by
        linarith [norm_nonneg (u x), norm_nonneg (v x)]
      rw [inv_mul_le_iff₀ hP0] at h3
      constructor <;> linarith [norm_nonneg (u' x), norm_nonneg (v' x)]
    have hP3 : P ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
    have hP30 : 0 < P ^ (-3 : ℝ) := Real.rpow_pos_of_pos hP0 _
    have hbν : a / ν ≤ cL / 8 * P := by
      rw [div_le_iff₀ hν0]
      have := mul_le_mul_of_nonneg_left hν.1 (by linarith : 0 ≤ cL / 8 * P)
      linarith
    have w1 : ouW (a / ν) x * E ≤ μ := by
      rw [hE]
      exact (weight_shift (div_nonneg (by linarith) hν0.le) hbν hx hxc1).trans FR.wν
    have w2 : ouW a x * E ≤ 100 * a ^ 2 / P := by
      rw [hE]
      exact (weight_shift (by linarith) (by linarith) hx hxc1).trans FR.w1
    have m1 := ouW_pos (a / ν) x
    have m2 := ouW_pos a x
    have m1' : ouW (a / ν) x ≤ 1 := ouW_le_one' (div_nonneg (by linarith) hν0.le)
    have m2' : ouW a x ≤ 1 := ouW_le_one' (by linarith)
    have hμP2 : 0 ≤ μ * P ^ 2 := by positivity
    have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold Dyn.profF; rw [abs_of_nonneg hx0]; exact r1
    · rw [hχu]
      refine (norm_sub_le _ _).trans (le_trans ?_ k1)
      linarith [vU x hx0, norm_nonneg (v x)]
    · rw [hχv]
      refine (norm_sub_le _ _).trans (le_trans ?_ k1)
      linarith [vV x hx0, norm_nonneg (u x)]
    · rw [hgν]
      have h3 : ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ ‖u' x‖ + C₂ * ‖(refFaU1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      rw [e1] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 m1.le
      have h5 := mul_le_mul_of_nonneg_left r2 hC₂0
      have h6 := mul_le_mul_of_nonneg_left hder.1 m1.le
      have h7 := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ C₁ * P ^ 2)
      have h8 : ouW (a / ν) x * P ^ (-3 : ℝ) ≤ μ := by
        calc ouW (a / ν) x * P ^ (-3 : ℝ) ≤ 1 * P ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_right m1' hP30.le
          _ = P ^ (-3 : ℝ) := one_mul _
          _ ≤ μ := FR.hμ
      have h9 : μ ≤ μ * P ^ 2 := le_mul_of_one_le_right hμ0 hP21
      have h10 : a * (μ * P) ≤ a ^ 2 * (μ * P ^ 2) := by
        refine mul_le_mul haa ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hP1 (by norm_num)) hμ0
      have h11 : μ * P ^ 2 ≤ a ^ 2 * (μ * P ^ 2) := le_mul_of_one_le_left hμP2 ha2
      have h12 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ 72 * C₂)
      have h13 := mul_le_mul_of_nonneg_left h11 (by linarith : 0 ≤ C₁ + 1)
      have h14 : θ * μ * P = (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * (μ * P ^ 2)) := by
        rw [hθ, hC]; ring
      have h15 : 0 ≤ a ^ 2 * (μ * P ^ 2) := by positivity
      have h16 : (C₁ + 1 + 72 * C₂) * (a ^ 2 * (μ * P ^ 2)) ≤
          (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * (μ * P ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) h15
      rw [h14]
      linarith
    · rw [hg1]
      have h3 : ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ ‖v' x‖ + C₂ * ‖(refFaV1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      rw [e2] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 m2.le
      have h5 := mul_le_mul_of_nonneg_left r3 hC₂0
      have h6 := mul_le_mul_of_nonneg_left hder.2 m2.le
      have h7 := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ C₁ * P ^ 2)
      have h7' : C₁ * P ^ 2 * (100 * a ^ 2 / P) = 100 * C₁ * (a ^ 2 * P) := by field_simp
      have h8 : ouW a x * P ^ (-3 : ℝ) ≤ 1 := by
        have := mul_le_mul m2' hP3 hP30.le zero_le_one
        linarith
      have h9 : 1 ≤ a ^ 2 * P := by
        have := mul_le_mul ha2 hP1 zero_le_one (by positivity); linarith
      have h10 : a ^ 2 ≤ a ^ 2 * P := le_mul_of_one_le_right (by positivity) hP1
      have h12 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ 14 * C₂)
      have h14 : θ = (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) := by rw [hθ, hC]; ring
      have h15 : 0 ≤ a ^ 2 * P := by positivity
      have h16 : (100 * C₁ + 1 + 14 * C₂) * (a ^ 2 * P) ≤
          (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) :=
        mul_le_mul_of_nonneg_right (by linarith) h15
      rw [h14]
      linarith
  · -- the strip
    have hx12 : x ∈ Icc (1 / 2 : ℝ) 2 := by
      unfold etaCoord at hx
      obtain ⟨h3, h4⟩ := abs_le.mp hx
      constructor
      · by_contra h5
        rw [not_le] at h5
        have h6 := mul_lt_mul_of_pos_left (by linarith : x - 1 < -(1 / 2)) hP0
        linarith
      · by_contra h5
        rw [not_le] at h5
        have h6 := mul_lt_mul_of_pos_left (by linarith : 1 < x - 1) hP0
        linarith
    have hx0 : 0 ≤ x := by linarith [hx12.1]
    have p1 := a1 x hx0
    have p2 := a2 x ⟨hx0, by linarith [hx12.2]⟩
    have p3 := FR.strip x hx12
    have h3 : ‖χu x‖ + ‖χv x‖ ≤ 3 * C₁ * P + 180 * C₂ * P := by
      have h4 : ‖χu x‖ ≤ ‖u x‖ + C₂ * (30 * P * (1 + x)) := by
        rw [hχu]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (vU x hx0))
      have h5 : ‖χv x‖ ≤ ‖v x‖ + C₂ * (30 * P * (1 + x)) := by
        rw [hχv]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (vV x hx0))
      have h6 : C₁ * P * (1 + x) ≤ C₁ * P * 3 :=
        mul_le_mul_of_nonneg_left (by linarith [hx12.2]) (by positivity)
      have h7 : C₂ * (30 * P * (1 + x)) ≤ C₂ * (30 * P * 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hx12.2])
          (by positivity)) hC₂0
      linarith
    have h4 : P⁻¹ * (‖u' x - c * (refFaU1 ν β x : ℂ)‖ + ‖v' x - c * (refFaV1 ν β x : ℂ)‖) ≤
        C₁ * P + 2000 * C₂ * (a * P) := by
      rw [inv_mul_le_iff₀ hP0]
      have h5 : ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ ‖u' x‖ + C₂ * ‖(refFaU1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      have h6 : ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ ‖v' x‖ + C₂ * ‖(refFaV1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      rw [e1] at h5
      rw [e2] at h6
      have h7 := mul_le_mul_of_nonneg_left p3 hC₂0
      have h8 : P * (C₁ * P + 2000 * C₂ * (a * P)) = C₁ * P ^ 2 + C₂ * (2000 * a * P ^ 2) := by
        ring
      rw [h8]
      linarith
    have h9 : a * P ≤ a ^ 2 * P := mul_le_mul_of_nonneg_right haa hP0.le
    have h10 : P ≤ a ^ 2 * P := le_mul_of_one_le_left hP0.le ha2
    have h11 := mul_le_mul_of_nonneg_left h9 (by linarith : 0 ≤ 2000 * C₂)
    have h12 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ 4 * C₁ + 180 * C₂)
    have h14 : θ = (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) := by rw [hθ, hC]; ring
    have h16 : (4 * C₁ + 2180 * C₂) * (a ^ 2 * P) ≤
        (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show ‖χu x‖ + ‖χv x‖ + P⁻¹ * (‖u' x - c * (refFaU1 ν β x : ℂ)‖ +
      ‖v' x - c * (refFaV1 ν β x : ℂ)‖) ≤ θ
    rw [h14]
    linarith
  · -- the hot side
    have hx1 : 1 ≤ x := by
      have : 0 ≤ (K * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
      linarith
    have hx0 : 0 ≤ x := by linarith
    have h1x : 1 ≤ 1 + x := by linarith
    obtain ⟨r1, r2⟩ := FR.hot x hx
    have p1 := a1 x hx0
    have p4 := a4 x hx
    have p6 := a6 x hx
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(cL / 8 * P * (x - cutPoint K P))) := ⟨_, rfl⟩
    rw [← hE] at p6 ⊢
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have h14 : θ = (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) := by rw [hθ, hC]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h4 : ‖χv x‖ ≤ ‖v x‖ + C₂ * (30 * P * (1 + x)) := by
        rw [hχv]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (vV x hx0))
      have h5 : (C₁ + 30 * C₂) * P ≤ θ := by
        have h10 : P ≤ a ^ 2 * P := le_mul_of_one_le_left hP0.le ha2
        have h11 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ C₁ + 30 * C₂)
        have h12 : (C₁ + 30 * C₂) * (a ^ 2 * P) ≤ (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [h14]; linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 1 + x)
      linarith [norm_nonneg (u x)]
    · have h5 : ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ ‖v' x‖ + C₂ * ‖(refFaV1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      rw [e2] at h5
      have h6 := mul_le_mul_of_nonneg_left r1 hC₂0
      have h7 : ‖v' x‖ ≤ C₁ * P ^ 2 * E + (1 + x) := by
        have h3 : P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤ C₁ * P * E + P ^ (-(H + 6)) * (1 + x) := by
          linarith [norm_nonneg (u x), norm_nonneg (v x)]
        rw [inv_mul_le_iff₀ hP0] at h3
        have h8 : P * P ^ (-(H + 6)) ≤ 1 := by
          have h9 : P * P ^ (-(H + 6)) = P ^ (-(H + 5)) := by
            nth_rewrite 1 [← Real.rpow_one P]
            rw [← Real.rpow_add hP0]; congr 1; ring
          rw [h9]
          exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
        have h9 := mul_le_mul_of_nonneg_right h8 (by linarith : 0 ≤ 1 + x)
        linarith [norm_nonneg (u' x)]
      have h8 : C₁ * P ^ 2 * E ≤ θ * P * E := by
        refine mul_le_mul_of_nonneg_right ?_ hE0.le
        have h10 : P ^ 2 ≤ a ^ 2 * P ^ 2 := le_mul_of_one_le_left (by positivity) ha2
        have h11 := mul_le_mul_of_nonneg_left h10 hC₁0
        have h12 : C₁ * (a ^ 2 * P ^ 2) ≤ (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h13 : θ * P = (100 * C₁ + 3000 * C₂ + 2) * (a ^ 2 * P ^ 2) := by rw [h14]; ring
        rw [h13]; linarith
      have h9 : (1 + x) + C₂ * 6 ≤ C * a ^ 2 * (1 + x) := by
        have h10 : C₂ * 6 ≤ C₂ * 6 * (1 + x) := le_mul_of_one_le_right (by linarith) h1x
        have h11 : (1 + 6 * C₂) * (1 + x) ≤ C * a ^ 2 * (1 + x) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have h12 : C ≤ C * a ^ 2 := le_mul_of_one_le_right (by rw [hC]; linarith) ha2
          rw [hC] at h12 ⊢
          linarith
        linarith
      show ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ _
      linarith
    · have h4 : ‖χu x‖ ≤ ‖u x‖ + C₂ * |x * asmF' canonK canonK' β ν
          (mZero canonK canonK' β ν) x| := by
        rw [hχu]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, refFaU_eq hx0, abs_neg]
        exact mul_le_mul_of_nonneg_right b5 (abs_nonneg _)
      have h5 : ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ ‖u' x‖ + C₂ * ‖(refFaU1 ν β x : ℂ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right b5 (norm_nonneg _)
      rw [e1] at h5
      have h6 := mul_le_mul_of_nonneg_left r2 hC₂0
      have h7 : P ^ (-(H + 6)) * (1 + x) ≤ P ^ (-(H + 1)) * (1 + x) ^ 2 := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith))
          (le_self_pow₀ h1x (by norm_num)) (by linarith) (Real.rpow_nonneg hP0.le _)
      have h8 : (1 + C₂) * P ^ (-(H + 1)) ≤ P ^ (-H) := by
        have h9 : P * P ^ (-(H + 1)) = P ^ (-H) := by
          nth_rewrite 1 [← Real.rpow_one P]
          rw [← Real.rpow_add hP0]; congr 1; ring
        rw [← h9]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hP0.le _)
      have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ (1 + x) ^ 2)
      have h10 : P ^ (-H) * (1 + x) ^ 2 ≤ P ^ (-H) * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (by norm_num))
          (Real.rpow_nonneg hP0.le _)
      show ‖χu x‖ + ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ _
      linarith

end ThermoBlowup.FastCol
