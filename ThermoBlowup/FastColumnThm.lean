/-
Copyright (c) 2026. All rights reserved.

# Lemmas `uc8:fastcol` and `rc9:fastloc` for the constructed family

* `FastEigenvalue`, `fast_eigenvalue_family`: the fast eigenvalue `λ_f(β)` of Theorem
  `frozenallv4:five`: `λ_f/P² → Ω₁`, the only eigenvalue of the realized `𝓛_β` with `Re z ≥ 3a`, simple;
* **`uc8_fastcol_family`**: Lemma `uc8:fastcol` (crude structure of the fast eigenvector);
* **`rc9_fastloc_family`**: Lemma `rc9:fastloc` (localization of the fast eigenvector).
-/
import ThermoBlowup.FastColumnNorms

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn ThermoBlowup.FimiSpec

/-- **The fast eigenvalue** `λ_f(β)` of the constructed family (Theorem `frozenallv4:five`):
`λ_f/P² → Ω₁`, where `Ω₁ > 0` is the unique inner eigenvalue in the closed right half-plane, and for
all large `β` and every realization of `𝓛_β`, `λ_f` is the only eigenvalue with `Re z ≥ 3a`, and it
is isolated by a circle with a rank-one Riesz projection. -/
structure FastEigenvalue (ν Ω₁ : ℝ) (lamF : ℝ → ℝ) : Prop where
  pos : 0 < Ω₁
  inner : ∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))
  asymp : Tendsto (fun β => lamF β / Dyn.refP ν β ^ 2) atTop (𝓝 Ω₁)
  eig : ∃ β₁ : ℝ, ∀ β ≥ β₁, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
    3 * refA ν β ≤ lamF β ∧ ∀ D : ProfileCoupledData ν β (refA ν β),
      (∀ z : ℂ, 3 * refA ν β ≤ z.re → (z ∉ nonEig D.linOp ↔ z = (lamF β : ℂ))) ∧
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧ dist (lamF β : ℂ) c < r ∧
        Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
          H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1

/-- The fast eigenvalue exists for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`. -/
theorem fast_eigenvalue_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧ ∃ (Ω₁ : ℝ) (lamF : ℝ → ℝ), FastEigenvalue ν Ω₁ lamF := by
  obtain ⟨ε_star, hε, h5⟩ := five_modes_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, β₀, lam, hΩ, hinner, -, ht2, htF, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  refine ⟨hν, Ω₁, lam .fast, hΩ, hinner, htF, ?_⟩
  -- eventually `λ₂ < 3a ≤ λ_f`
  have e1 : ∀ᶠ β in atTop, lam .frame2 β / refA ν β < 3 :=
    ht2.eventually (gt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ β in atTop, Ω₁ / 2 < lam .fast β / Dyn.refP ν β ^ 2 :=
    htF.eventually (lt_mem_nhds (by linarith))
  have e3 : ∀ᶠ β in atTop, refA ν β ^ 1 / Dyn.refP ν β < Ω₁ / 6 :=
    (pow_div_scale hνI 1).eventually (gt_mem_nhds (by linarith))
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp ((e1.and e2).and (e3.and
    ((eventually_ge_atTop βa).and (eventually_ge_atTop β₀))))
  refine ⟨β₁, fun β hβ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hβ₁ β hβ
  obtain ⟨ha, haP⟩ := hβa β h4 ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have h2a : lam .frame2 β < 3 * refA ν β := by rwa [div_lt_iff₀ ha0] at h1
  have hF : 3 * refA ν β ≤ lam .fast β := by
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [pow_one, div_lt_iff₀ hP0] at h3
    have h6 : Dyn.refP ν β ≤ Dyn.refP ν β ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left hP0.le (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ Ω₁ / 2)
    linarith
  obtain ⟨hne, hD⟩ := hall β h5
  refine ⟨hne, hF, fun D => ?_⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hD D
  refine ⟨fun z hz => ?_, l9 .fast⟩
  rw [l8 z (by linarith)]
  constructor
  · rintro ⟨i, hi⟩
    have hre : z.re = lam i β := by rw [hi, Complex.ofReal_re]
    cases i with
    | weak => exact absurd hz (by rw [hre]; linarith)
    | amp => exact absurd hz (by rw [hre]; linarith)
    | frame1 => exact absurd hz (by rw [hre]; linarith)
    | frame2 => exact absurd hz (by rw [hre]; linarith)
    | fast => exact hi
  · exact fun h => ⟨.fast, h⟩

/-- Constants `c_L, C_Λ` with `c_LP² ≤ λ_f ≤ C_ΛP²`. -/
lemma FastEigenvalue.bounds {ν Ω₁ : ℝ} {lamF : ℝ → ℝ} (h : FastEigenvalue ν Ω₁ lamF)
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    0 < min (Ω₁ / 2) 1 ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, min (Ω₁ / 2) 1 * Dyn.refP ν β ^ 2 ≤ lamF β ∧
      lamF β ≤ max (2 * Ω₁) 100 * Dyn.refP ν β ^ 2 := by
  have hΩ := h.pos
  have e1 : ∀ᶠ β in atTop, Ω₁ / 2 < lamF β / Dyn.refP ν β ^ 2 :=
    h.asymp.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ β in atTop, lamF β / Dyn.refP ν β ^ 2 < 2 * Ω₁ :=
    h.asymp.eventually (gt_mem_nhds (by linarith))
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp ((e1.and e2).and (eventually_ge_atTop βa))
  refine ⟨lt_min (by linarith) one_pos, β₁, fun β hβ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hβ₁ β hβ
  obtain ⟨ha, haP⟩ := hβa β h3 ν hν
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP2 : 0 < Dyn.refP ν β ^ 2 := by positivity
  rw [lt_div_iff₀ hP2] at h1
  rw [div_lt_iff₀ hP2] at h2
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hP2.le).trans h1.le,
    h2.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP2.le)⟩

lemma norm_le_one_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 ≤ 1) :
    x ≤ 1 ∧ y ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- **Lemma `uc8:fastcol` for the constructed family.** For every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`,
the fast eigenvalue `λ_f` and every pin weight there is a constant `C` such that, for every `H ≥ 0`,
`J ≥ 2`, `M ≥ 0` and every cut `K ≥ K₀(H)`, for all large `β`, every realization of `𝓛_β` and every
eigenvector `φ_f = (u, v)`, `𝓛_βφ_f = λ_fφ_f`, `‖φ_f‖_{X²} ≤ 1` (`P = P_b`, `x(K) = 1 + (K log P − c₀)/P`):

* `|φ_f(x)| ≤ CP(1 + x)`, `sup_{[0,3]}|φ_f'| ≤ CP²`, `|φ_f'(x)| ≤ CP³(1 + x)`;
* `|u(x)| + |u'(x)| ≤ P^{−H}(1 + x)` for `x ≥ x(K)`;
* `‖Dφ_f‖_𝒢 ≤ CaP²` (`D = −x∂_x`, the prepared norm with parameters `H, J, K`), `‖φ_f‖_{Y₀} ≤ CP`
  (strip `|η| ≤ M log P`), `|c_f| = |ℓφ_f| ≤ C` and `|k_f| = |Pc_f/(λ_f + P)| ≤ C/P`. -/
theorem uc8_fastcol_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ (Ω₁ : ℝ) (lamF : ℝ → ℝ), FastEigenvalue ν Ω₁ lamF ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∃ C : ℝ, 1 ≤ C ∧
        ∀ H J M : ℝ, 0 ≤ H → 2 ≤ J → 0 ≤ M → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamF β : ℂ) • (φ : H2Space (refA ν β)) →
          ‖(φ : H2Space (refA ν β)).1‖ ^ 2 + ‖(φ : H2Space (refA ν β)).2‖ ^ 2 ≤ 1 →
          ∀ (P : ℝ) (u u' v v' Du Dv : ℝ → ℂ), P = Dyn.refP ν β →
            u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
            v = ouRep D.ha (φ : H2Space (refA ν β)).2 → v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 →
            Du = (fun x : ℝ => -((x : ℂ) * u' x)) → Dv = (fun x : ℝ => -((x : ℂ) * v' x)) →
            (∀ x, 0 ≤ x → ‖u x‖ + ‖v x‖ ≤ C * P * (1 + x)) ∧
            (∀ x ∈ Icc (0 : ℝ) 3, ‖u' x‖ + ‖v' x‖ ≤ C * P ^ 2) ∧
            (∀ x, 0 ≤ x → ‖u' x‖ + ‖v' x‖ ≤ C * P ^ 3 * (1 + x)) ∧
            (∀ x, cutPoint K P ≤ x → ‖u x‖ + ‖u' x‖ ≤ P ^ (-H) * (1 + x)) ∧
            MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β)) ∧
            R10.PreparedLow P H J K (C * refA ν β * P ^ 2)
              (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) ∧
            R10.y0Norm D.ha D.prof P M (φ : H2Space (refA ν β)) ≤ C * P ∧
            ‖R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤ C ∧
            ‖(P : ℂ) / ((lamF β : ℂ) + (P : ℂ)) *
              R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤ C / P := by
  obtain ⟨ε_star, hε, hF⟩ := fast_eigenvalue_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, lamF, hfast⟩ := hF hL1 hL2
  refine ⟨Ω₁, lamF, hfast, fun {ω} hω => ?_⟩
  obtain ⟨hcL0, β₁, hβ₁⟩ := hfast.bounds ⟨hν.1, hν.2.le⟩
  obtain ⟨C₁, hC₁, h1⟩ := fastcol_bounds_family hcL0 (min_le_right _ _)
    (le_max_right (2 * Ω₁) 100)
  obtain ⟨C₂, hC₂, h2⟩ := fastcol_norms_family hcL0 (min_le_right _ _)
    (le_max_right (2 * Ω₁) 100) hω.1.continuous hω.2.1 hω.2.2
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun H J M hH hJ hM => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 H hH
  obtain ⟨K₂, hK₂, h2'⟩ := h2 H J M hH hJ hM
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, fun K hK => ?_⟩
  obtain ⟨β₂, h1''⟩ := h1' K ((le_max_left _ _).trans hK)
  obtain ⟨β₃, h2''⟩ := h2' K ((le_max_right _ _).trans hK)
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨max (max β₁ βa) (max β₂ β₃), fun β hβ D φ hφ hn P u u' v v' Du Dv hP hu hu' hv hv' hDu
    hDv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ1, hβa'⟩, hβ2, hβ3⟩ := hβ
  obtain ⟨l1, l2⟩ := hβ₁ β hβ1
  obtain ⟨n1, n2⟩ := norm_le_one_of_sq (norm_nonneg _) (norm_nonneg _) hn
  obtain ⟨ha, haP⟩ := hβa β hβa' ν ⟨hν.1, hν.2.le⟩
  have hP0 : 0 < P := by rw [hP]; linarith
  have hCl : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hCr : C₂ ≤ max C₁ C₂ := le_max_right _ _
  obtain ⟨a1, a2, a3, a4, -, -⟩ := h1'' β hβ2 ν hν.1 hν.2 D φ (lamF β) hφ l1 l2 n1 n2 P u u' v v'
    hP hu hu' hv hv'
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2'' β hβ3 ν hν.1 hν.2 D φ (lamF β) hφ l1 l2 n1 n2 P Du Dv hP
    (by rw [hDu, hu']) (by rw [hDv, hv'])
  refine ⟨fun x hx => (a1 x hx).trans ?_, fun x hx => (a2 x hx).trans ?_,
    fun x hx => (a3 x hx).trans ?_, a4, b1, b2, ?_, b4.trans ?_, b5.trans hCr,
    b6.trans (div_le_div_of_nonneg_right hCr hP0.le)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl hP0.le) (by linarith)
  · exact mul_le_mul_of_nonneg_right hCl (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl (by positivity)) (by linarith)
  · exact FimiRed.preparedLow_mono hP0 b3 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCr (by linarith)) (by positivity))
  · exact mul_le_mul_of_nonneg_right hCr hP0.le

/-- **Lemma `rc9:fastloc` for the constructed family.** For every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`
there are `c₂ > 0` and `C` such that, for every `H ≥ 0` and every cut `K ≥ K₀(H)`, for all large `β`,
every realization of `𝓛_β` and every eigenvector `φ_f = (u, v)` of the fast eigenvalue with
`‖φ_f‖_{X²} ≤ 1` (`P = P_b`, `x_c = x(−K)`, `x_Z = x(K)`):
`|φ_f(x)| + P⁻¹|φ_f'(x)| ≤ CPe^{−c₂P(x_c − x)} + P^{−H}` for `0 ≤ x ≤ x_c`, and
`|φ_f(x)| + P⁻¹|φ_f'(x)| ≤ CPe^{−c₂P(x − x_Z)} + P^{−H}(1 + x)` for `x ≥ x_Z`. -/
theorem rc9_fastloc_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ (Ω₁ : ℝ) (lamF : ℝ → ℝ), FastEigenvalue ν Ω₁ lamF ∧
        ∃ c₂ C : ℝ, 0 < c₂ ∧ 1 ≤ C ∧ ∀ H : ℝ, 0 ≤ H → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamF β : ℂ) • (φ : H2Space (refA ν β)) →
          ‖(φ : H2Space (refA ν β)).1‖ ^ 2 + ‖(φ : H2Space (refA ν β)).2‖ ^ 2 ≤ 1 →
          ∀ (P : ℝ) (u u' v v' : ℝ → ℂ), P = Dyn.refP ν β →
            u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
            v = ouRep D.ha (φ : H2Space (refA ν β)).2 → v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 →
            (∀ x ∈ Icc 0 (cutPoint (-K) P), ‖u x‖ + ‖v x‖ + P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤
              C * P * Real.exp (-(c₂ * P * (cutPoint (-K) P - x))) + P ^ (-H)) ∧
            (∀ x, cutPoint K P ≤ x → ‖u x‖ + ‖v x‖ + P⁻¹ * (‖u' x‖ + ‖v' x‖) ≤
              C * P * Real.exp (-(c₂ * P * (x - cutPoint K P))) + P ^ (-H) * (1 + x)) := by
  obtain ⟨ε_star, hε, hF⟩ := fast_eigenvalue_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, lamF, hfast⟩ := hF hL1 hL2
  refine ⟨Ω₁, lamF, hfast, ?_⟩
  obtain ⟨hcL0, β₁, hβ₁⟩ := hfast.bounds ⟨hν.1, hν.2.le⟩
  obtain ⟨C₁, hC₁, h1⟩ := fastcol_bounds_family hcL0 (min_le_right _ _)
    (le_max_right (2 * Ω₁) 100)
  refine ⟨min (Ω₁ / 2) 1 / 8, C₁, by positivity, hC₁, fun H hH => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 H hH
  refine ⟨K₁, hK₁, fun K hK => ?_⟩
  obtain ⟨β₂, h1''⟩ := h1' K hK
  refine ⟨max β₁ β₂, fun β hβ D φ hφ hn P u u' v v' hP hu hu' hv hv' => ?_⟩
  obtain ⟨hβ1, hβ2⟩ := max_le_iff.mp hβ
  obtain ⟨l1, l2⟩ := hβ₁ β hβ1
  obtain ⟨n1, n2⟩ := norm_le_one_of_sq (norm_nonneg _) (norm_nonneg _) hn
  obtain ⟨-, -, -, -, a5, a6⟩ := h1'' β hβ2 ν hν.1 hν.2 D φ (lamF β) hφ l1 l2 n1 n2 P u u' v v'
    hP hu hu' hv hv'
  exact ⟨a5, a6⟩

end ThermoBlowup.FastCol
