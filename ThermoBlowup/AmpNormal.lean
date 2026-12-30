/-
# Theorem `ampv4:theorem`: the physical normalization of the amplitude eigenvector

For the constructed family at fixed `ν ∈ [1/2, 1)` and all large `β`:

* the upper bound `‖G‖_{X²} ≤ KG(a + 1)²β` of Lemma `ampv4:family` (`ampv4_family_G_upper`): the
  fuel parameter derivative by `pinmodesv4:F0`, the temperature parameter derivative by
  `|βẇ| ≤ 200(1 + |η|₋) ≤ 200(9/4 + P)`, the dilation column by `‖F_a‖ ≤ CP`, `βȧ ≤ 11/5`, and
  `P ≤ β(a + 4)`;
* the core value: `U = V - G` solves `𝓛U = λ_ampV - γF₀`, so the core trace estimate
  `ampv4:coretrace` gives `|V_u(0) - G_u(0)| ≤ 28(a + 1)(‖G - V‖ + |λ_amp|‖V‖ + |γ|‖F₀‖)`
  (`amp_normal_glue`), while `G_u(0) = βν`; hence `n = V_u(0) = βν(1 + o(1))`;
* `φ_amp = V/n` is an eigenvector with `φ_amp,u(0) = 1` and
  `1/(12(a + 1)) ≤ ‖φ_amp‖ ≤ 4(KG + 1)(a + 1)²`; the dual row `ψ_amp` (`Π_amp = φ_amp ⊗ ψ_amp`,
  `ψ_amp(φ_amp) = 1`) has `‖ψ_amp‖ ≤ ‖Π_amp‖/‖φ_amp‖ ≤ 12Kc(a + 1)¹⁹` (`rank_one_dual`).

Together with `ampv4_scale_family` this is Theorem `ampv4:theorem` for the constructed family
(the realness of `φ_amp` is not recorded).
-/
import ThermoBlowup.AmpTrace
import ThermoBlowup.LpStar

open MeasureTheory Set Filter Topology Complex Metric

namespace ThermoBlowup

/-! ### The dual row of a rank-one projection -/

/-- **The dual row of a rank-one projection**: if `Q` has rank one and `Qφ = φ ≠ 0`, there is a
continuous functional `ψ` with `ψ(φ) = 1`, `Q = φ ⊗ ψ` and `‖ψ‖ ≤ ‖Q‖/‖φ‖`. -/
lemma rank_one_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Q : E →L[ℂ] E)
    (hrank : Module.finrank ℂ (LinearMap.range (Q : E →ₗ[ℂ] E)) = 1) {φ : E} (hφ0 : φ ≠ 0)
    (hφ : Q φ = φ) :
    ∃ ψ : E →L[ℂ] ℂ, ψ φ = 1 ∧ (∀ g, Q g = ψ g • φ) ∧ ‖ψ‖ ≤ ‖Q‖ / ‖φ‖ := by
  have hn0 : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ0
  obtain ⟨f₀, hf₀n, hf₀φ⟩ := exists_dual_vector ℂ φ hn0
  have hfφ0 : f₀ φ ≠ 0 := by rw [hf₀φ]; exact RCLike.ofReal_ne_zero.mpr hn0
  have hspan : ∀ g, ∃ t : ℂ, Q g = t • φ := by
    intro g
    have hmem : (⟨φ, ⟨φ, hφ⟩⟩ : LinearMap.range (Q : E →ₗ[ℂ] E)) ≠ 0 :=
      fun h => hφ0 (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hmem).mp hrank ⟨Q g, ⟨g, rfl⟩⟩
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  refine ⟨(f₀ φ)⁻¹ • f₀.comp Q, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hφ, smul_eq_mul,
      inv_mul_cancel₀ hfφ0]
  · intro g
    obtain ⟨t, ht⟩ := hspan g
    have e : ((f₀ φ)⁻¹ • f₀.comp Q) g = t := by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ht, map_smul,
        smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e, ht]
  · calc ‖(f₀ φ)⁻¹ • f₀.comp Q‖ ≤ ‖(f₀ φ)⁻¹‖ * ‖f₀.comp Q‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖(f₀ φ)⁻¹‖ * (‖f₀‖ * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖Q‖ / ‖φ‖ := by
          rw [hf₀n, norm_inv, hf₀φ]; simp [div_eq_inv_mul]

/-! ### The core value of the amplitude column -/

section NormalGlue

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampv4:theorem`, the core value**: in the configuration of `amp_scale_glue`, if
moreover `F₀ ∈ D(𝓛)`, `V, B` are continuous and `|V|, |B| ≤ 1` on the core `[0, 1/(a + 1)]`, the
eigenvector `V = Π_ampG` also satisfies `Π_ampV = V` and
`|V_u(0) - G_u(0)| ≤ 28(a + 1)(‖G - V‖ + |λ_amp|‖V‖ + |γ|‖F₀‖)` (core trace estimate for
`U = V - G`, `𝓛U = λ_ampV - γF₀`). -/
theorem amp_normal_glue (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (P : CoupledProfile) {R₁ R₂ R₃ : ℂ → ((𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗))}
    (HR₁ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₁)
    (HR₂ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₂)
    (HR₃ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₃)
    {z₀ : ℂ} {r rs ra : ℝ} (hr : 0 < r) (hrs : 0 < rs) (hra : 0 < ra)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hSs : sphere z₀ rs ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hins : closedBall z₀ rs ⊆ ball (0 : ℂ) r)
    (hina : closedBall (0 : ℂ) ra ⊆ ball (0 : ℂ) r) (hsep : rs + ra < ‖z₀‖)
    {lamS lamA : ℝ} (hlamS : lamS ≠ 0) (hdS : dist (lamS : ℂ) z₀ < rs) (hlA : |lamA| < ra)
    (hclust : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      ‖μ‖ < r → μ = lamS ∨ μ = lamA)
    (hranks : Module.finrank ℂ (LinearMap.range (rieszP R₁ z₀ rs :
      (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1)
    (honlys : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      dist μ z₀ < rs → μ = lamS)
    (hranka : Module.finrank ℂ (LinearMap.range (rieszP R₁ 0 ra :
      (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1)
    (honlya : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      ‖μ‖ < ra → μ = lamA)
    (hVc : Continuous P.Vm.f) (hBc : Continuous P.Bm.f)
    (hVb : ∀ x ∈ Icc (0 : ℝ) (1 / (a + 1)), |P.Vm.f x| ≤ 1)
    (hBb : ∀ x ∈ Icc (0 : ℝ) (1 / (a + 1)), |P.Bm.f x| ≤ 1)
    {G : (ouDomain ha).prod (ouDomain ha)} {F0 : 𝓗 × 𝓗}
    (hF0 : F0 ∈ (ouDomain ha).prod (ouDomain ha)) {γ : ℝ}
    (hLG : coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) G = (γ : ℂ) • F0) :
    ∃ V : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) V = (lamA : ℂ) • (V : 𝓗 × 𝓗) ∧
      ‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ ≤
        |γ| * (‖rieszP R₂ z₀ rs‖ / |lamS| + ‖redInv R₃ r‖) * ‖F0‖ ∧
      |lamA| * ‖(V : 𝓗 × 𝓗)‖ ≤ |γ| * ‖rieszP R₂ 0 ra‖ * ‖F0‖ ∧
      ‖ouRep ha (V : 𝓗 × 𝓗).1 0 - ouRep ha (G : 𝓗 × 𝓗).1 0‖ ≤
        28 * (a + 1) * (‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ + |lamA| * ‖(V : 𝓗 × 𝓗)‖ +
          |γ| * ‖F0‖) ∧
      rieszP R₁ 0 ra (V : 𝓗 × 𝓗) = (V : 𝓗 × 𝓗) ∧ rieszP R₁ 0 ra = rieszP R₂ 0 ra ∧
      (V : 𝓗 × 𝓗) = rieszP R₁ 0 ra (G : 𝓗 × 𝓗) := by
  obtain ⟨V, hVe, hGV, hlaV, hVPi⟩ := amp_scale_glue ha hν1 hν2 hν P HR₁ HR₂ HR₃ hr hrs hra hS hSs
    hSa hins hina hsep hlamS hdS hlA hclust hranks honlys hranka honlya hLG
  obtain ⟨R₀, H₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
  have h12 : rieszP R₁ 0 ra = rieszP R₂ 0 ra :=
    (rieszP_congr_res HR₁ H₀ hra.le hSa).trans (rieszP_congr_res HR₂ H₀ hra.le hSa).symm
  have hPiV : rieszP R₁ 0 ra (V : 𝓗 × 𝓗) = (V : 𝓗 × 𝓗) := by
    rw [rieszP_congr_res HR₁ H₀ hra.le hSa]
    obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package H₀ hU₀ hR₀d hcpt₀ hra hSa
    exact hin V (lamA : ℂ) hVe (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlA)
  -- the difference `U = V - G`
  obtain ⟨H, hHdef⟩ : ∃ H : 𝓗 × 𝓗, H = (lamA : ℂ) • (V : 𝓗 × 𝓗) - (γ : ℂ) • F0 := ⟨_, rfl⟩
  have hU : coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (V - G) =
      (0 : ℂ) • ((V - G : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) + H := by
    have h : coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (V - G) =
        coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) V -
          coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) G :=
      (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)).map_sub V G
    rw [h, hVe, hLG, zero_smul, zero_add, hHdef]
  have hV1 : (V : 𝓗 × 𝓗).1 ∈ ouDomain ha := (Submodule.mem_prod.mp V.2).1
  have hG1 : (G : 𝓗 × 𝓗).1 ∈ ouDomain ha := (Submodule.mem_prod.mp G.2).1
  have hH1 : H.1 ∈ ouDomain ha := by
    rw [hHdef, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hV1)
      (Submodule.smul_mem _ _ (Submodule.mem_prod.mp hF0).1)
  have hHf : H.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨H.1, hH1⟩
  have htr := coupled_trace ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) hVc hBc hVb hBb (V - G)
    (lam := 0) (H := H) hHf hU
  -- `Û(0) = V̂(0) - Ĝ(0)`
  have hrep : ouRep ha ((V - G : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗).1 0 =
      ouRep ha (V : 𝓗 × 𝓗).1 0 - ouRep ha (G : 𝓗 × 𝓗).1 0 := by
    have e : ((V - G : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗).1 =
        (((1 : ℂ) • (⟨_, hV1⟩ : ouDomain ha) + (-1 : ℂ) • (⟨_, hG1⟩ : ouDomain ha) :
          ouDomain ha) : 𝓗) := by
      simp only [Submodule.coe_sub, Prod.fst_sub, Submodule.coe_add, Submodule.coe_smul,
        one_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [e, ouRep_lin ha _ _ _ _ le_rfl]
    ring
  have hnU : ‖((V - G : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗)‖ =
      ‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ := by
    rw [Submodule.coe_sub, norm_sub_rev]
  have hnH : ‖H‖ ≤ |lamA| * ‖(V : 𝓗 × 𝓗)‖ + |γ| * ‖F0‖ := by
    rw [hHdef]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  refine ⟨V, hVe, hGV, hlaV, ?_, hPiV, h12, hVPi⟩
  rw [← hrep]
  refine htr.trans ?_
  rw [norm_zero, hnU]
  have h28 : 14 * (a + 1) * (0 + 2) * (‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ + ‖H‖) =
      28 * (a + 1) * (‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ + ‖H‖) := by ring
  rw [h28]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith


/-- **The normalized amplitude column is real.** `𝓛` commutes with conjugation, so for a real
eigenvalue `λ` inside the circle the conjugate `φ̄` is again an eigenvector, hence fixed by the
rank-one Riesz projection `Π = φ ⊗ ψ`: `φ̄ = ψ(φ̄)φ`; evaluating the continuous representatives at
the origin, where `φ_u(0) = 1`, gives `ψ(φ̄) = 1`. -/
theorem amp_phi_real (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → ((𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {ra : ℝ} (hra : 0 < ra) (hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {lamA : ℝ} (hlA : |lamA| < ra) (φ : (ouDomain ha).prod (ouDomain ha))
    (hφe : coupledOp ha hν1 hν2 Vm β γ ρ φ = (lamA : ℂ) • (φ : 𝓗 × 𝓗))
    (hφ0 : ouRep ha (φ : 𝓗 × 𝓗).1 0 = 1) (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ)
    (hψP : ∀ g, rieszP R 0 ra g = ψ g • (φ : 𝓗 × 𝓗)) :
    star (φ : 𝓗 × 𝓗) = φ := by
  obtain ⟨R₀, H₀, hR₀d, hU₀, hcpt₀⟩ := coupled_resolvent ha hν1 hν2 Vm β γ ρ
  have hse : coupledOp ha hν1 hν2 Vm β γ ρ (starProdDom ha φ) =
      (lamA : ℂ) • ((starProdDom ha φ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) := by
    rw [coupledOp_star, hφe, Prod_Lp_star_smul, Complex.conj_ofReal, coe_starProdDom]
  have hfix : rieszP R 0 ra ((starProdDom ha φ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) =
      ((starProdDom ha φ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) := by
    rw [rieszP_congr_res HR H₀ hra.le hSa]
    obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package H₀ hU₀ hR₀d hcpt₀ hra hSa
    exact hin _ (lamA : ℂ) hse
      (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlA)
  rw [hψP, coe_starProdDom] at hfix
  have hφ1 : (φ : 𝓗 × 𝓗).1 ∈ ouDomain ha := (Submodule.mem_prod.mp φ.2).1
  have hc : ψ (star (φ : 𝓗 × 𝓗)) = 1 := by
    have e1 := congrArg (fun w : 𝓗 × 𝓗 => ouRep ha w.1 0) hfix
    simp only [Prod.smul_fst, Prod.fst_star] at e1
    have e2 : ouRep ha (ψ (star (φ : 𝓗 × 𝓗)) • (φ : 𝓗 × 𝓗).1) 0 =
        ψ (star (φ : 𝓗 × 𝓗)) * ouRep ha (φ : 𝓗 × 𝓗).1 0 := by
      have h := ouRep_lin ha ⟨_, hφ1⟩ ⟨_, hφ1⟩ (ψ (star (φ : 𝓗 × 𝓗))) 0 (le_refl (0 : ℝ))
      simpa only [Submodule.coe_add, Submodule.coe_smul, zero_smul, add_zero, zero_mul] using h
    rw [e2, hφ0, mul_one, ouRep_star ha (mem_formDomain_of_ouDomain ha ⟨_, hφ1⟩) le_rfl, hφ0,
      map_one] at e1
    exact e1
  rw [hc, one_smul] at hfix
  exact hfix.symm

end NormalGlue

/-! ### The upper bound `‖G‖ ≤ βN(a)` -/

section GUpper

variable {K K' : ℝ → ℝ → ℝ}

/-- The Gaussian norm of a real function in `𝓗`. -/
lemma norm_toLp_real_gw {a : ℝ} {φ : ℝ → ℝ}
    (hφ : MemLp (fun x => ((φ x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖hφ.toLp _‖ = Real.sqrt (∫ x in Ioi 0, φ x ^ 2 * gw a x) := by
  rw [norm_toLp_eq_sqrt, integral_ouMeasure_real a (fun x => ‖((φ x : ℝ) : ℂ)‖ ^ 2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW, gw]
  rw [mul_comm, neg_div]

/-- `∫₀^∞ e^{-ax²/2} ≤ ∫₀^∞(1 + x)⁴e^{-x²/2}` for `a ≥ 1`. -/
lemma integral_gw_le {a : ℝ} (ha : 1 ≤ a) :
    ∫ x in Ioi (0 : ℝ), gw a x ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x := by
  refine setIntegral_mono_on (integrableOn_gw (by linarith)) integrableOn_poly4_gw
    measurableSet_Ioi fun x hx => ?_
  have h1 : gw a x ≤ gw 1 x := by
    unfold gw; apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha
    linarith
  have h2 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith [mem_Ioi.mp hx])
  calc gw a x ≤ gw 1 x := h1
    _ = 1 * gw 1 x := (one_mul _).symm
    _ ≤ (1 + x) ^ 4 * gw 1 x := mul_le_mul_of_nonneg_right h2 (gw_pos 1 x).le

/-- A pointwise bound `|φ| ≤ B` on `(0, ∞)` gives `∫φ²m ≤ B²∫m`. -/
lemma integral_sq_gw_le_const {a B : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ : ∀ x, 0 < x → |φ x| ≤ B) :
    ∫ x in Ioi (0 : ℝ), φ x ^ 2 * gw a x ≤ B ^ 2 * ∫ x in Ioi (0 : ℝ), gw a x := by
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    ((integrableOn_gw ha).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have h1 : φ x ^ 2 ≤ B ^ 2 := by
    have := hφ x hx
    have hB : 0 ≤ B := (abs_nonneg _).trans this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact mul_le_mul_of_nonneg_right h1 (gw_pos a x).le

set_option maxHeartbeats 8000000 in
/-- **Lemma `ampv4:family`, the upper bound** `‖G‖_{X²} ≤ KG(a + 1)²β` for the family column
`G = βṠ + (βȧ/(2a))F_a` of the constructed family: `‖βḟ‖ ≤ C(1 + a)P` (`pinmodesv4:F0`),
`|βẇ| ≤ 200(9/4 + P)`, `‖F_a‖ ≤ CP`, `0 ≤ βȧ/(2a) ≤ 1` and `P ≤ β(a + 4)`. -/
theorem ampv4_family_G_upper (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ KG : ℝ, 0 ≤ KG ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ (ha : 0 < famA K K' ν β₀)
      (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
      (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
          ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
      (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
          ℂ)) 2 (ouMeasure (famA K K' ν β₀))),
      ‖(β₀ : ℂ) • ((hfd.toLp _, hwd.toLp _) : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
          Lp ℂ 2 (ouMeasure (famA K K' ν β₀))) +
          ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) •
            (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
        KG * (famA K K' ν β₀ + 1) ^ 2 * β₀ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set M := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  have hsM := Real.sqrt_nonneg M
  obtain ⟨C₀, hC₀, β₅, hF0⟩ := F0_family hF
  obtain ⟨CF, hCF, βF, hFa⟩ := Fa_family hF
  obtain ⟨βW, hW⟩ := param_functions hF
  obtain ⟨βP, hβP0, hP⟩ := fam_point hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  refine ⟨4 * (C₀ + 650 * Real.sqrt M + 3 * CF), by positivity,
    max (max β₅ βF) (max (max βW βP) (max βZ βA)), fun β₀ hβ₀ ha hS hfd hwd => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨h5, hF'⟩, ⟨hW', hP'⟩, hZ', hA'⟩ := hβ₀
  have hβ0 : 0 < β₀ := lt_of_lt_of_le hβP0 hP'
  obtain ⟨ha5, -, -, hAl, hAu, -⟩ := hP β₀ hP' ν hνI
  obtain ⟨hy, hy0⟩ := hZ β₀ hZ' ν hνI
  have FA := hAf β₀ hA' ν hνI _ hy hy0
  have hPβ : Pstar (famA K K' ν β₀) ≤ β₀ * (famA K K' ν β₀ + 4) := by
    show Pstar (mZero K K' β₀ ν).2.2.2.1 ≤ β₀ * ((mZero K K' β₀ ν).2.2.2.1 + 4)
    have := (abs_le.mp FA.hPβ).2; linarith
  have hP1 : 1 ≤ Pstar (famA K K' ν β₀) := by
    show 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1
    linarith [FA.hPb]
  have ha1 : 1 ≤ famA K K' ν β₀ := by linarith
  -- `β‖ḟ‖ ≤ C(1 + a)P`
  obtain ⟨-, -, hF0b⟩ := hF0 β₀ h5 ν hνI
  have hF0b' : Real.sqrt (∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 *
      gw (famA K K' ν β₀) x) + Real.sqrt (∫ x in Ioi 0,
      (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw (famA K K' ν β₀) x) ≤
      C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) := hF0b
  have hn1 : β₀ * ‖hfd.toLp _‖ ≤ C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) := by
    rw [norm_toLp_real_gw hfd]
    have e : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
        gw (famA K K' ν β₀) x = β₀ ^ 2 * ∫ x in Ioi 0,
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext x; ring
    have e2 : β₀ * Real.sqrt (∫ x in Ioi 0,
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x) =
        Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x) := by
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ0.le]
    rw [e2]
    have := Real.sqrt_nonneg (∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 *
      gw (famA K K' ν β₀) x)
    linarith
  -- `β‖ẇ‖ ≤ 200(9/4 + P)√M`
  have hwpt : ∀ x, 0 < x → |β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀| ≤
      200 * (9 / 4 + Pstar (famA K K' ν β₀)) := by
    intro x hx
    obtain ⟨wd, -, -, hwd', -, -, hbw, -, -⟩ := hW β₀ hW' ν hνI x hx.le
    rw [hwd'.deriv]
    refine hbw.trans ?_
    have hc := innerC0_bounds
    have h1 : max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (x - 1))) ≤
        5 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1 := by
      have hP0 : 0 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by
        have : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := hP1; linarith
      refine max_le (by linarith) ?_
      nlinarith
    show 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (x - 1)))) ≤
      200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1)
    linarith
  have hn2 : β₀ * ‖hwd.toLp _‖ ≤ 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M := by
    rw [norm_toLp_real_gw hwd]
    have e : β₀ * Real.sqrt (∫ x in Ioi 0,
        deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x) =
        Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x) := by
      have e1 : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x = β₀ ^ 2 * ∫ x in Ioi 0,
          deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1; funext x; ring
      rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ0.le]
    rw [e]
    have h1 := integral_sq_gw_le_const ha hwpt
    have h2 := integral_gw_le ha1
    have hB : 0 ≤ 200 * (9 / 4 + Pstar (famA K K' ν β₀)) := by linarith
    calc Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x)
        ≤ Real.sqrt ((200 * (9 / 4 + Pstar (famA K K' ν β₀))) ^ 2 * M) := by
          apply Real.sqrt_le_sqrt
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      _ = 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]
  -- `‖F_a‖ ≤ CP`
  obtain ⟨-, hFi, hFb⟩ := hFa β₀ hF' ν hνI
  have hFi' : IntegrableOn (fun x => ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
      (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x) (Ioi 0) := hFi
  have hFb' : Real.sqrt (∫ x in Ioi 0, ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
      (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x) ≤
      CF * Pstar (famA K K' ν β₀) := hFb
  have hn3 : ‖hS.cnFaU.toH ha‖ ≤ CF * Pstar (famA K K' ν β₀) := by
    rw [toH_norm_eq ha hS.cnFaU]
    refine le_trans (Real.sqrt_le_sqrt ?_) hFb'
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _)
      (gw_pos _ x).le) hFi' (ae_of_all _ fun x => ?_)
    show (-(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) ^ 2 * gw (famA K K' ν β₀) x ≤
      ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
        (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x
    apply mul_le_mul_of_nonneg_right _ (gw_pos _ x).le
    nlinarith [sq_nonneg (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2)]
  have hn4 : ‖hS.cnFaV.toH ha‖ ≤ CF * Pstar (famA K K' ν β₀) := by
    rw [toH_norm_eq ha hS.cnFaV]
    refine le_trans (Real.sqrt_le_sqrt ?_) hFb'
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _)
      (gw_pos _ x).le) hFi' (ae_of_all _ fun x => ?_)
    show (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2) ^ 2 * gw (famA K K' ν β₀) x ≤
      ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
        (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x
    apply mul_le_mul_of_nonneg_right _ (gw_pos _ x).le
    nlinarith [sq_nonneg (x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)]
  -- the coefficient `0 ≤ βȧ/(2a) ≤ 1`
  have hc0 : 0 ≤ β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) :=
    div_nonneg (by linarith) (by linarith)
  have hc1 : β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  -- assembling
  have hnG : ‖(β₀ : ℂ) • ((hfd.toLp _, hwd.toLp _) : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀))) +
      ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) •
        (hS.cnFaU.toH ha, hS.cnFaV.toH ha)‖ ≤
      β₀ * ‖hfd.toLp _‖ + β₀ * ‖hwd.toLp _‖ + (‖hS.cnFaU.toH ha‖ + ‖hS.cnFaV.toH ha‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0, Prod.norm_def]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
        hβ0.le
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, Prod.norm_def]
      calc β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            max ‖hS.cnFaU.toH ha‖ ‖hS.cnFaV.toH ha‖
          ≤ 1 * (‖hS.cnFaU.toH ha‖ + ‖hS.cnFaV.toH ha‖) :=
            mul_le_mul hc1 (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
              (le_max_of_le_left (norm_nonneg _)) zero_le_one
        _ = _ := one_mul _
  refine hnG.trans ?_
  have hPa : Pstar (famA K K' ν β₀) ≤ (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) := by
    nlinarith
  have hP94 : 9 / 4 + Pstar (famA K K' ν β₀) ≤ 13 / 4 * ((1 + famA K K' ν β₀) *
      Pstar (famA K K' ν β₀)) := by nlinarith
  have hsum : β₀ * ‖hfd.toLp _‖ + β₀ * ‖hwd.toLp _‖ +
      (‖hS.cnFaU.toH ha‖ + ‖hS.cnFaV.toH ha‖) ≤
      (C₀ + 650 * Real.sqrt M + 3 * CF) * ((1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀)) := by
    have t2 : 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M ≤
        650 * Real.sqrt M * ((1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀)) := by
      nlinarith
    have t3 : CF * Pstar (famA K K' ν β₀) ≤ CF * ((1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀)) :=
      mul_le_mul_of_nonneg_left hPa hCF
    nlinarith
  refine hsum.trans ?_
  have hX : 0 ≤ C₀ + 650 * Real.sqrt M + 3 * CF := by positivity
  have hPβ' : (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) ≤
      4 * (famA K K' ν β₀ + 1) ^ 2 * β₀ := by
    calc (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) ≤
          (1 + famA K K' ν β₀) * (β₀ * (famA K K' ν β₀ + 4)) :=
          mul_le_mul_of_nonneg_left hPβ (by linarith)
      _ ≤ 4 * (famA K K' ν β₀ + 1) ^ 2 * β₀ := by nlinarith
  calc (C₀ + 650 * Real.sqrt M + 3 * CF) * ((1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀))
      ≤ (C₀ + 650 * Real.sqrt M + 3 * CF) * (4 * (famA K K' ν β₀ + 1) ^ 2 * β₀) :=
        mul_le_mul_of_nonneg_left hPβ' hX
    _ = 4 * (C₀ + 650 * Real.sqrt M + 3 * CF) * (famA K K' ν β₀ + 1) ^ 2 * β₀ := by ring

/-! ### The arithmetic of the normalization -/

/-- `‖v‖ ≤ ‖g‖ + ‖g - v‖`. -/
lemma norm_le_add_sub {X : Type*} [SeminormedAddCommGroup X] (g v : X) :
    ‖v‖ ≤ ‖g‖ + ‖g - v‖ :=
  calc ‖v‖ = ‖g - (g - v)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖g‖ + ‖g - v‖ := norm_sub_le _ _

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampv4:theorem`, the arithmetic of the normalization**: in addition to the
conclusions of `amp_scale_arith`, the core value satisfies `|V_u(0) - βν| ≤ βν/2` and
`‖V‖ ≤ (KG + 1)(a + 1)²β`, once `μP(a + 1)²¹K ≤ 1` for a fixed `K`. -/
lemma amp_normal_arith {a β ν μ P Ps ls la γ nG nV nGV nF ps pa t Kc KF C KG : ℝ} {n g0 : ℂ}
    (ha : 1 ≤ a) (hβ : 0 < β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ : 0 < μ)
    (hP1 : 1 ≤ P) (hPβ : P ≤ β * (a + 4)) (hPs0 : 0 < Ps) (hPs : Ps ≤ 2 * P)
    (hls : |ls * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2)
    (hγ : |γ| ≤ 6 * μ) (hKc : 0 ≤ Kc) (hKF : 0 ≤ KF) (hC : 0 ≤ C)
    (hnG : β * ν / 2 * Real.sqrt (1 / Real.sqrt a * Real.exp (-(1 / 2))) ≤ nG)
    (hnGup : nG ≤ KG * (a + 1) ^ 2 * β)
    (hnGV : nGV ≤ |γ| * (ps / |ls| + t) * nF)
    (hla : |la| * nV ≤ |γ| * pa * nF)
    (hnV : nG - nGV ≤ nV) (hnVup : nV ≤ nG + nGV)
    (hps0 : 0 ≤ ps) (hps : ps ≤ 1 / 4 * (Kc * (a + 1) ^ 18) / (1 - 1 / 4))
    (hpa0 : 0 ≤ pa) (hpa : pa ≤ Kc * (a + 1) ^ 18)
    (ht0 : 0 ≤ t) (ht : t ≤ KF * (a + 1) ^ 16 / (1 / 32 * a))
    (hnF0 : 0 ≤ nF) (hnF : nF ≤ C * (1 + a) * P)
    (hsmall : μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) +
      2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) ≤ 1)
    (htr : ‖n - g0‖ ≤ 28 * (a + 1) * (nGV + |la| * nV + |γ| * nF))
    (hg0 : g0 = ((β * ν : ℝ) : ℂ)) :
    β * ν / (8 * (a + 1)) ≤ nV ∧ |la| ≤ 384 * C * Kc * (a + 1) ^ 21 * μ ∧
      ‖n - ((β * ν : ℝ) : ℂ)‖ ≤ β * ν / 2 ∧ nV ≤ (KG + 1) * (a + 1) ^ 2 * β ∧
      nGV ≤ 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) ∧
      ‖n - ((β * ν : ℝ) : ℂ)‖ ≤
        β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hP0 : 0 < P := by linarith
  have hK₂0 : 0 ≤ 4 / 3 * Kc + 32 * KF := by positivity
  have hQ0 : 0 ≤ μ * P * (a + 1) ^ 21 := by positivity
  have hB0 : 0 ≤ 2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) := by positivity
  have hs1 : μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF)) ≤ 1 := by
    have : 0 ≤ μ * P * (a + 1) ^ 21 * (2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) :=
      mul_nonneg hQ0 (by linarith)
    nlinarith
  have hs2 : μ * P * (a + 1) ^ 21 * (2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1)) ≤ 1 := by
    have : 0 ≤ μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) + 2) :=
      mul_nonneg hQ0 (by positivity)
    nlinarith
  obtain ⟨hV, hlam, hGV', hF'⟩ := amp_scale_arith ha hβ hν1 hν2 hμ hP1 hPβ hPs0 hPs hls hγ hKc
    hKF hC hnG hnGV hla hnV hps0 hps hpa0 hpa ht0 ht hnF0 hnF hs1
  have hcorev : ‖n - ((β * ν : ℝ) : ℂ)‖ ≤
      β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21)) ∧
      ‖n - ((β * ν : ℝ) : ℂ)‖ ≤ β * ν / 2 := by
    -- the core value
    have hpow2 : (a + 1) ^ 2 ≤ (a + 1) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hμP : μ ≤ μ * P := le_mul_of_one_le_right hμ.le hP1
    have u1 : μ * (a + 1) ^ 20 ≤ μ * P * (a + 1) ^ 20 :=
      mul_le_mul_of_nonneg_right hμP (by positivity)
    have u2 : μ * (a + 1) ^ 2 ≤ μ * P * (a + 1) ^ 20 :=
      (mul_le_mul_of_nonneg_left hpow2 hμ.le).trans u1
    have t2 : |la| * nV ≤ 24 * C * Kc * β * (μ * P * (a + 1) ^ 20) := by
      calc |la| * nV ≤ |γ| * pa * nF := hla
        _ ≤ (6 * μ) * (Kc * (a + 1) ^ 18) * (4 * C * β * (a + 1) ^ 2) :=
            mul_le_mul (mul_le_mul hγ hpa hpa0 (by positivity)) hF' hnF0 (by positivity)
        _ = 24 * C * Kc * β * (μ * (a + 1) ^ 20) := by ring
        _ ≤ 24 * C * Kc * β * (μ * P * (a + 1) ^ 20) :=
            mul_le_mul_of_nonneg_left u1 (by positivity)
    have t3 : |γ| * nF ≤ 24 * C * β * (μ * P * (a + 1) ^ 20) := by
      calc |γ| * nF ≤ (6 * μ) * (4 * C * β * (a + 1) ^ 2) :=
            mul_le_mul hγ hF' hnF0 (by positivity)
        _ = 24 * C * β * (μ * (a + 1) ^ 2) := by ring
        _ ≤ 24 * C * β * (μ * P * (a + 1) ^ 20) :=
            mul_le_mul_of_nonneg_left u2 (by positivity)
    have hS : nGV + |la| * nV + |γ| * nF ≤
        24 * C * β * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 20) := by
      have e : 24 * C * β * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 20) =
          24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) +
          24 * C * Kc * β * (μ * P * (a + 1) ^ 20) + 24 * C * β * (μ * P * (a + 1) ^ 20) := by
        ring
      rw [e]; linarith
    have h28 : 28 * (a + 1) * (nGV + |la| * nV + |γ| * nF) ≤
        β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21)) := by
      calc 28 * (a + 1) * (nGV + |la| * nV + |γ| * nF) ≤
            28 * (a + 1) * (24 * C * β * (4 / 3 * Kc + 32 * KF + Kc + 1) *
              (μ * P * (a + 1) ^ 20)) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21)) := by ring
    have hq : 672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21) ≤ 1 / 4 := by
      have e : 672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21) =
          μ * P * (a + 1) ^ 21 * (2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1)) / 4 := by ring
      rw [e]; linarith
    have h1 : β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) * (μ * P * (a + 1) ^ 21)) ≤
        β * (1 / 4) := mul_le_mul_of_nonneg_left hq hβ.le
    rw [← hg0]
    have : β * (1 / 4) ≤ β * ν / 2 := by nlinarith
    exact ⟨htr.trans h28, by linarith⟩
  refine ⟨hV, hlam, hcorev.2, ?_, hGV', hcorev.1⟩
  · -- the upper bound
    have hpow : (a + 1) ^ 20 ≤ (a + 1) ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have u : μ * P * (a + 1) ^ 20 ≤ μ * P * (a + 1) ^ 21 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have hGV2 : nGV ≤ β := by
      have e1 : 24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 20) ≤
          24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 21) :=
        mul_le_mul_of_nonneg_left u (by positivity)
      have e2 : 24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 21) ≤ 1 := by
        have e : 24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 21) =
            μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF)) / 16 := by ring
        rw [e]; linarith
      calc nGV ≤ 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) := hGV'
        _ = β * (24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 20)) := by ring
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left (e1.trans e2) hβ.le
        _ = β := mul_one β
    have hβa : β ≤ (a + 1) ^ 2 * β := le_mul_of_one_le_left hβ.le (one_le_pow₀ (by linarith))
    nlinarith

/-- **The norms of the normalized eigenvector and of its dual row**: if `|n - βν| ≤ βν/2`,
`βν/(8(a + 1)) ≤ ‖V‖ ≤ (KG + 1)(a + 1)²β` and `‖Π_amp‖ ≤ Kc(a + 1)¹⁸`, then `n ≠ 0`,
`1/(12(a + 1)) ≤ ‖V‖/|n| ≤ 4(KG + 1)(a + 1)²` and `‖Π_amp‖/(‖V‖/|n|) ≤ 12Kc(a + 1)¹⁹`. -/
lemma phi_norm_arith {a β ν nV pa Kc KG : ℝ} {n : ℂ} (ha : 0 ≤ a) (hβ : 0 < β)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hn : ‖n - ((β * ν : ℝ) : ℂ)‖ ≤ β * ν / 2)
    (hVl : β * ν / (8 * (a + 1)) ≤ nV) (hVu : nV ≤ (KG + 1) * (a + 1) ^ 2 * β)
    (hKG : 0 ≤ KG) (hpa0 : 0 ≤ pa) (hpa : pa ≤ Kc * (a + 1) ^ 18) (hKc : 0 ≤ Kc) :
    n ≠ 0 ∧ 1 / (12 * (a + 1)) ≤ nV / ‖n‖ ∧ nV / ‖n‖ ≤ 4 * (KG + 1) * (a + 1) ^ 2 ∧
      pa / (nV / ‖n‖) ≤ 12 * Kc * (a + 1) ^ 19 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb : 0 < β * ν := by nlinarith
  have hnb : ‖((β * ν : ℝ) : ℂ)‖ = β * ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  have hnl : β * ν / 2 ≤ ‖n‖ := by
    have := norm_sub_norm_le ((β * ν : ℝ) : ℂ) n
    rw [hnb, norm_sub_rev] at this
    linarith
  have hnu : ‖n‖ ≤ 3 * (β * ν) / 2 := by
    have := norm_le_add_sub (((β * ν : ℝ) : ℂ)) n
    rw [hnb, norm_sub_rev] at this
    linarith
  have hn0 : 0 < ‖n‖ := lt_of_lt_of_le (by positivity) hnl
  have hV0 : 0 < nV := lt_of_lt_of_le (by positivity) hVl
  refine ⟨norm_pos_iff.mp hn0, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hn0]
    calc 1 / (12 * (a + 1)) * ‖n‖ ≤ 1 / (12 * (a + 1)) * (3 * (β * ν) / 2) :=
          mul_le_mul_of_nonneg_left hnu (by positivity)
      _ = β * ν / (8 * (a + 1)) := by field_simp; ring
      _ ≤ nV := hVl
  · rw [div_le_iff₀ hn0]
    calc nV ≤ (KG + 1) * (a + 1) ^ 2 * β := hVu
      _ ≤ 4 * (KG + 1) * (a + 1) ^ 2 * (β * ν / 2) := by
          have : 0 ≤ (KG + 1) * (a + 1) ^ 2 * β := by positivity
          nlinarith
      _ ≤ 4 * (KG + 1) * (a + 1) ^ 2 * ‖n‖ :=
          mul_le_mul_of_nonneg_left hnl (by positivity)
  · have hq : 1 / (12 * (a + 1)) ≤ nV / ‖n‖ := by
      rw [le_div_iff₀ hn0]
      calc 1 / (12 * (a + 1)) * ‖n‖ ≤ 1 / (12 * (a + 1)) * (3 * (β * ν) / 2) :=
            mul_le_mul_of_nonneg_left hnu (by positivity)
        _ = β * ν / (8 * (a + 1)) := by field_simp; ring
        _ ≤ nV := hVl
    have hq0 : 0 < nV / ‖n‖ := lt_of_lt_of_le (by positivity) hq
    rw [div_le_iff₀ hq0]
    calc pa ≤ Kc * (a + 1) ^ 18 := hpa
      _ = 12 * Kc * (a + 1) ^ 19 * (1 / (12 * (a + 1))) := by field_simp
      _ ≤ 12 * Kc * (a + 1) ^ 19 * (nV / ‖n‖) :=
          mul_le_mul_of_nonneg_left hq (by positivity)

/-- `x ≤ yw`, `y ≤ z`, `0 ≤ w` give `x ≤ zw`. -/
lemma le_mul_of_le_mul_of_le {x y z w : ℝ} (h : x ≤ y * w) (hyz : y ≤ z) (hw : 0 ≤ w) :
    x ≤ z * w :=
  h.trans (mul_le_mul_of_nonneg_right hyz hw)

end GUpper

/-! ### The constructed family -/

/-- `|λ_amp| ≤ 1` from the scale bound and the smallness of `μP(a + 1)²¹`. -/
lemma lam_le_one_arith {la μ P a C Kc KF : ℝ} (hμ : 0 ≤ μ) (hP : 1 ≤ P) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hKc : 0 ≤ Kc) (hKF : 0 ≤ KF)
    (hlam : |la| ≤ 384 * C * Kc * (a + 1) ^ 21 * μ)
    (hsm : μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) +
      2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) ≤ 1) : |la| ≤ 1 := by
  have hA : 0 ≤ (a + 1) ^ 21 := by positivity
  have h1 : 384 * C * Kc ≤ 384 * C * (4 / 3 * Kc + 32 * KF) + 2688 * C * (4 / 3 * Kc + 32 * KF +
      Kc + 1) + 2 := by
    have : 0 ≤ 2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) := by positivity
    have : 384 * C * Kc ≤ 384 * C * (4 / 3 * Kc + 32 * KF) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have h2 : 384 * C * Kc * (a + 1) ^ 21 * μ ≤ μ * P * (a + 1) ^ 21 *
      (384 * C * (4 / 3 * Kc + 32 * KF) + 2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) := by
    have hμA : 0 ≤ μ * (a + 1) ^ 21 := mul_nonneg hμ hA
    have k1 : 384 * C * Kc * (a + 1) ^ 21 * μ = (μ * (a + 1) ^ 21) * (384 * C * Kc) := by ring
    have k2 : μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) +
        2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) = (μ * (a + 1) ^ 21) * P *
        (384 * C * (4 / 3 * Kc + 32 * KF) + 2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) := by
      ring
    rw [k1, k2]
    have hK0 : 0 ≤ 384 * C * Kc := by positivity
    calc μ * (a + 1) ^ 21 * (384 * C * Kc) ≤ μ * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) +
          2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) := mul_le_mul_of_nonneg_left h1 hμA
      _ ≤ μ * (a + 1) ^ 21 * P * (384 * C * (4 / 3 * Kc + 32 * KF) +
          2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) := by
          rw [mul_assoc (μ * (a + 1) ^ 21) P]
          apply mul_le_mul_of_nonneg_left _ hμA
          have : 0 ≤ 384 * C * (4 / 3 * Kc + 32 * KF) +
            2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2 := by positivity
          nlinarith
  linarith

section NormalFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- The reaction coefficient `E = e^w` of the assembled profile is continuous. -/
lemma profE_continuous {β ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y) :
    Continuous (profE K K' β ν y) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h1 : ContinuousAt (fun x : ℝ => max x 0) x :=
    (continuous_id'.max continuous_const).continuousAt
  have h2 : ContinuousAt (asmW K K' β ν y) (max x 0) :=
    (F.ode _ (le_max_right _ _)).2.2.1.continuousAt
  have h3 := h2.comp (f := fun t : ℝ => max t 0) h1
  simp only [Function.comp_def] at h3
  unfold profE
  exact h3.rexp

/-- The reaction `F = Ef` of the assembled profile is continuous. -/
lemma profEF_continuous {β ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y) :
    Continuous (fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0)) := by
  refine (profE_continuous F).mul (continuous_iff_continuousAt.mpr fun x => ?_)
  have h1 : ContinuousAt (fun x : ℝ => max x 0) x :=
    (continuous_id'.max continuous_const).continuousAt
  have h2 : ContinuousAt (asmF K K' β ν y) (max x 0) :=
    (F.ode _ (le_max_right _ _)).1.continuousAt
  exact h2.comp (f := fun t : ℝ => max t 0) h1

set_option maxHeartbeats 64000000 in
/-- **Theorem `ampv4:theorem` for the constructed family, with the family column**: the
conclusions of `ampv4_normal_family`, together with the family column
`G = βṠ + (βȧ/(2a))F_a` (Lemma `ampv4:family`), `𝓛G = γF₀`, and its amplitude coefficient
`n = ψ_amp(G)`: `Π_ampG = nφ_amp`, `|n - βν| ≤ K₁β·μP(a + 1)²¹`,
`‖G - nφ_amp‖ ≤ K₂β·μP(a + 1)²⁰` (equation `ampv4:reconstruction` and the core normalization
in the proof of Theorem `ampv4:theorem`) and `‖G‖ ≤ K_G(a + 1)²β`. -/
theorem ampv4_normal_family_ext (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN K₁ K₂ KG : ℝ, 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ KG ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (lamA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) φ = (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) ≤ ‖(φ : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        ψ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ g, rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
          kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
          ψ g • (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * P.μ ∧
        star (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φ ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        |lamA| ≤ 1 ∧ 400 ≤ (mZero K K' β ν).2.2.2.1 ∧ Continuous P.E ∧ Continuous P.F ∧
        ∃ (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)))
          (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β : ℝ) :
            ℂ)) 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β : ℝ) :
            ℂ)) 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (G : (ouDomain ha).prod (ouDomain ha)),
          (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
            (β : ℂ) • (hfd.toLp _, hwd.toLp _) +
              ((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ) •
                (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
              (P.Rm (ν := ν) (by linarith)) G =
            ((β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
              deriv (famMu K K' ν) β) : ℝ) : ℂ) • (hS.cnF.toH ha, 0) ∧
          ‖ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - ((β * ν : ℝ) : ℂ)‖ ≤
            β * (K₁ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 21)) ∧
          ‖(G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) • (φ : Lp ℂ 2 (ouMeasure
                (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            K₂ * β * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 20) ∧
          ‖(G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            KG * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * β := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀0 : 0 ≤ N₀ := by linarith [four_le_pocketN0]
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hμ₀ : (0 : ℝ) < (1 - ν) / 400 := by
    have : 0 < 1 - ν := by linarith
    positivity
  obtain ⟨β₁, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨Kc, hKc, β₂, hcp⟩ :=
    centralprojv4_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨KF, hKF, β₃, hfl⟩ := fixedlow_resolvent_family hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨β₄, hGl⟩ := ampv4_family_G_lower hF hν1 hν2
  obtain ⟨C, hC, β₅, hF0⟩ := F0_family hF
  obtain ⟨β₆, hcore⟩ := core_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  obtain ⟨A₇, -, hgeo⟩ := pocket_cluster_geometry hν1 hν2 hN₀0 hρ0
  obtain ⟨β₈, hscale⟩ := scale_error_eventually (δ := 1) one_pos
  obtain ⟨KG, hKG, βG, hGup⟩ := ampv4_family_G_upper hF hν1 hν2
  obtain ⟨βc, hGc⟩ := ampv4_G_core hF hν1 hν2
  have hK : 0 ≤ 384 * C * (4 / 3 * Kc + 32 * KF) +
      2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2 := by positivity
  obtain ⟨A₉, -, hsmall⟩ := amp_small hν1 hν2 hK
  refine ⟨384 * C * Kc, 4 * (KG + 1) + 12 * Kc, 672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1),
    24 * C * (4 / 3 * Kc + 32 * KF), KG, by positivity, by positivity, by positivity,
    by positivity, hKG,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max (max βZ βA)
      (max (max β₈ βG) (max βc (Real.exp (max A₇ A₉)))))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, ⟨hβZ, hβA⟩, ⟨hβ₈, hβG⟩, hβc, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  -- the scale `a`
  obtain ⟨ha400, hlog, -, -, hPl, hPu, -, hμu, -, -, -, hcoreS⟩ := hcore β hβ₆ ν hνI
  have hAa : max A₇ A₉ ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : max A₇ A₉ ≤ Real.log β := by
      rw [← Real.log_exp (max A₇ A₉)]; exact Real.log_le_log (Real.exp_pos _) hβe
    exact h1.trans hlog
  have hA₇ : A₇ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have hA₉ : A₉ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨hg1, hg2, hg3⟩ := hgeo _ hA₇
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have FA := hAf β hβA ν hνI _ hy hy0
  have hPβ : Pstar (mZero K K' β ν).2.2.2.1 ≤ β * ((mZero K K' β ν).2.2.2.1 + 4) := by
    have := (abs_le.mp FA.hPβ).2; linarith
  have hP1 : 1 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [FA.hPb]
  have hP8 : 8 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [FA.hPb]
  -- the pocket data, the projection bounds and the fixed-low bound
  obtain ⟨ha, P, R₁, Ps, lamS, lamA, hPE, hPμ, hPF, hPs0, hratio, HR₁, -, hlamS0, hlamS, hSs,
    hranks, hdS, honlys, -, hlamA, -, hSa, hranka, honlya, -, -, -, hclust⟩ := hpk β hβ₁
  obtain ⟨ha₂, P₂, Γ₂, Φ₂, R₂, Ps₂, hPs₂, hP₂E, hP₂μ, hP₂F, -, -, HR₂, -, -, -, -, hPis, hPia⟩ :=
    hcp β hβ₂
  obtain ⟨ha₃, P₃, Γ₃, Φ₃, R₃, -, hP₃E, hP₃μ, -, hP₃F, -, -, HR₃, -, -, hS₃, hR₃b⟩ := hfl β hβ₃
  have hL₂ := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P₂) (P₂ := P)
    (by rw [hP₂E, hPE]) (funext fun x => by rw [hP₂F x, hPF x]) (by rw [hP₂μ, hPμ])
  have hL₃ := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P₃) (P₂ := P)
    (by rw [hP₃E, hPE]) (funext fun x => by rw [hP₃F x, hPF x]) (by rw [hP₃μ, hPμ])
  rw [hL₂] at HR₂
  rw [hL₃] at HR₃ hS₃
  -- the circles
  have hr : 0 < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by positivity
  have hra : 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlamA
  have hz0 : 0 < ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by linarith
  have hrs : 0 < 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by positivity
  have hins : closedBall (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
      (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
      ball (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le z (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
    linarith
  have hina : closedBall (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆ ball (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hsep : 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ +
      2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) <
      ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by linarith
  -- the family column `G`
  obtain ⟨haG, hSG, -, hM0, hγ, hcol⟩ := hGl β hβ₄
  obtain ⟨hfd, hwd, G, hGeq, hLG, hlow⟩ := hcol P hPE hPF hPμ
  -- the smallness
  have hsm := hsmall _ hA₉ (Pstar (mZero K K' β ν).2.2.2.1) (famMu K K' ν β) (by linarith) hPu
    hM0.le hμu
  have hμh : famMu K K' ν β ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 :=
      one_le_pow₀ (by linarith)
    have h2 : 2 ≤ 384 * C * (4 / 3 * Kc + 32 * KF) +
        2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2 := by
      have : 0 ≤ 384 * C * (4 / 3 * Kc + 32 * KF) +
        2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) := by positivity
      linarith
    have h3 : famMu K K' ν β * 2 ≤ famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF) +
          2688 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) + 2) := by
      have hm := hM0.le
      have e1 : famMu K K' ν β ≤ famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 :=
        le_mul_of_one_le_right hm hP1
      have e2 : famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 ≤
          famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 :=
        le_mul_of_one_le_right (by positivity) h1
      calc famMu K K' ν β * 2 ≤ famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
            ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * 2 :=
            mul_le_mul_of_nonneg_right (e1.trans e2) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- the coefficients on the core
  have hcoreE : ∀ x ∈ Icc (0 : ℝ) (1 / (famA K K' ν β + 1)),
      0 ≤ P.E x ∧ P.E x ≤ 1 / 2 ∧ |P.F x| ≤ 1 := by
    intro x hx
    have hx12 : x ∈ Icc (0 : ℝ) (1 / 2) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have ha1 : (1 : ℝ) ≤ famA K K' ν β := by linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    obtain ⟨hFb, -, -, -, hEb⟩ := hcoreS x hx12
    have hPf : (20 : ℝ) ≤ Pstar (famA K K' ν β) := by
      have := FA.hPb; show (20 : ℝ) ≤ Pstar (mZero K K' β ν).2.2.2.1; linarith
    have hE' : P.E x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := by
      rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    have hF' : P.F x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) *
        asmF K K' β ν (mZero K K' β ν) x := by
      rw [hPF x]; unfold profE; rw [max_eq_left hx.1]
    have hE4 : Real.exp (asmW K K' β ν (mZero K K' β ν) x) ≤ 4 / Pstar (famA K K' ν β) ^ 2 := hEb
    have hP0 : 0 < Pstar (famA K K' ν β) := by linarith
    have h4 : 4 / Pstar (famA K K' ν β) ^ 2 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hfx : |asmF K K' β ν (mZero K K' β ν) x| ≤ 2 * Pstar (famA K K' ν β) := hFb
    have he0 := Real.exp_pos (asmW K K' β ν (mZero K K' β ν) x)
    refine ⟨by rw [hE']; exact he0.le, by rw [hE']; linarith, ?_⟩
    rw [hF', abs_mul, abs_of_pos he0]
    calc Real.exp (asmW K K' β ν (mZero K K' β ν) x) * |asmF K K' β ν (mZero K K' β ν) x|
        ≤ 4 / Pstar (famA K K' ν β) ^ 2 * (2 * Pstar (famA K K' ν β)) :=
          mul_le_mul hE4 hfx (abs_nonneg _) (by positivity)
      _ = 8 / Pstar (famA K K' ν β) := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one hP0]; linarith
  have hVc : Continuous P.Vm.f := by
    show Continuous (fun x => P.μ - P.E x)
    rw [hPE]; exact continuous_const.sub (profE_continuous FA)
  have hBc : Continuous P.Bm.f := by
    show Continuous (fun x => -P.F x)
    have : P.F = fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) := funext hPF
    rw [this]; exact (profEF_continuous FA).neg
  have hμP : P.μ = famMu K K' ν β := hPμ
  have hVb : ∀ x ∈ Icc (0 : ℝ) (1 / (famA K K' ν β + 1)), |P.Vm.f x| ≤ 1 := by
    intro x hx
    obtain ⟨hE0, hE1, -⟩ := hcoreE x hx
    show |P.μ - P.E x| ≤ 1
    rw [hμP, abs_le]
    constructor <;> linarith [hM0]
  have hBb : ∀ x ∈ Icc (0 : ℝ) (1 / (famA K K' ν β + 1)), |P.Bm.f x| ≤ 1 := by
    intro x hx
    obtain ⟨-, -, hF1⟩ := hcoreE x hx
    show |-P.F x| ≤ 1
    rw [abs_neg]; exact hF1
  -- the glue
  have hF0D : ((hSG.cnF.toH haG, 0) : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β))) ∈ (ouDomain haG).prod (ouDomain haG) :=
    Submodule.mem_prod.mpr ⟨hSG.cnF.mem_ouDomain haG, Submodule.zero_mem _⟩
  obtain ⟨V, hVe, hGV, hlaV, htr, hPiV, h12, hVPi⟩ := amp_normal_glue haG hν1 hν2.le hν0 P HR₁ HR₂ HR₃
    hr hrs hra hS₃ hSs hSa hins hina hsep hlamS0.ne hdS hlamA hclust hranks honlys hranka honlya
    hVc hBc hVb hBb hF0D hLG
  -- the value `G_u(0) = βν`
  have hG1D : (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 ∈
      ouDomain haG := (Submodule.mem_prod.mp G.2).1
  have hGf : (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 ∈
      formDomain haG := mem_formDomain_of_ouDomain haG ⟨_, hG1D⟩
  obtain ⟨hGc', hGae, -, -⟩ := ouRep_spec haG hGf
  have hg : MemLp (fun x => ((β * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β +
      β * deriv (famA K K' ν) β / (2 * famA K K' ν β) *
        -(x * asmF' K K' β ν (mZero K K' β ν) x) : ℝ) : ℂ)) 2 (ouMeasure (famA K K' ν β)) := by
    have := (hfd.const_mul (β : ℂ)).add ((memLp_complex (hSG.cnFaU.memLp0 haG)).const_mul
      ((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ))
    refine this.congr_norm ?_ (ae_of_all _ fun x => ?_)
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hfd.aestronglyMeasurable.re.const_mul β).add
          ((aestronglyMeasurable_ouMeasure_of_continuousOn hSG.cnFaU.cont0).const_mul
            (β * deriv (famA K K' ν) β / (2 * famA K K' ν β)))
          |>.congr (ae_of_all _ fun x => by simp))
    · simp only [Pi.add_apply]
      push_cast; ring_nf
  have hG1 : (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 =
      hg.toLp _ := by
    rw [hGeq]
    simp only [Prod.fst_add, Prod.smul_fst]
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp,
      Lp.coeFn_add ((β : ℂ) • hfd.toLp _)
        (((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ) • hSG.cnFaU.toH haG),
      Lp.coeFn_smul (β : ℂ) (hfd.toLp _),
      Lp.coeFn_smul (((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ))
        (hSG.cnFaU.toH haG),
      hfd.coeFn_toLp, (memLp_complex (hSG.cnFaU.memLp0 haG)).coeFn_toLp] with x e1 e2 e3 e4 e5 e6
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5]
    have e6' : ((hSG.cnFaU.toH haG : Lp ℂ 2 (ouMeasure (famA K K' ν β))) : ℝ → ℂ) x =
        ((-(x * asmF' K K' β ν (mZero K K' β ν) x) : ℝ) : ℂ) := e6
    rw [e6', smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hg0 : ouRep haG (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 0 = ((β * ν : ℝ) : ℂ) := by
    have hae : ouRep haG (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
        Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 =ᵐ[volume.restrict (Ioi 0)]
        fun x => ((β * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β +
          β * deriv (famA K K' ν) β / (2 * famA K K' ν β) *
            -(x * asmF' K K' β ν (mZero K K' β ν) x) : ℝ) : ℂ) := by
      refine (ouMeasure_ac (famA K K' ν β)).ae_le ?_
      refine hGae.symm.trans ?_
      rw [hG1]; exact hg.coeFn_toLp
    have hsa : 0 < Real.sqrt (famA K K' ν β) := Real.sqrt_pos.mpr haG
    refine eq_at_zero_of_ae hGc' (one_div_pos.mpr hsa) hae (C := (β + 1) / 16) fun x hx => ?_
    have h := (hGc β hβc x ⟨hx.1.le, hx.2.le⟩).1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (β + 1) * x ^ 2 / 16 := h
      _ = (β + 1) / 16 * x ^ 2 := by ring
  -- the norm of `F₀`
  obtain ⟨-, -, hF0b⟩ := hF0 β hβ₅ ν hνI
  have hnF1 : ‖hSG.cnF.toH haG‖ = Real.sqrt (∫ x in Ioi 0,
      asmF K K' β ν (mZero K K' β ν) x ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) :=
    toH_norm_eq haG hSG.cnF
  have hnF : ‖((hSG.cnF.toH haG, 0) : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ ≤
      C * (1 + (mZero K K' β ν).2.2.2.1) * Pstar (mZero K K' β ν).2.2.2.1 := by
    refine (norm_prod_le_iff.mpr ⟨le_rfl, by rw [norm_zero]; exact norm_nonneg _⟩).trans ?_
    refine (le_of_eq hnF1).trans ?_
    have := Real.sqrt_nonneg (∫ x in Ioi 0, (β * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x)
      β) ^ 2 * gw (mZero K K' β ν).2.2.2.1 x)
    linarith
  -- `P_s ≤ 2P_*`
  have hPs : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (abs_le.mp (hratio.trans (hscale β hβ₈))).2
    have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1
    linarith
  -- the upper bound for `G`
  have hnGup : ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ ≤
      KG * (famA K K' ν β + 1) ^ 2 * β := by
    rw [hGeq]; exact hGup β hβG haG hSG hfd hwd
  have ht := redInv_norm_le hr hR₃b
  -- the arithmetic
  obtain ⟨hVlow, hlam, hn, hVup, hGVr, hnr⟩ := amp_normal_arith
    (le_trans (by norm_num) ha400 : (1 : ℝ) ≤ famA K K' ν β) hβ0 hν1 hν2 hM0 hP1 hPβ hPs0 hPs
    hlamS hγ hKc hKF hC hlow hnGup hGV hlaV (norm_ge_sub _ _) (norm_le_add_sub _ _)
    (norm_nonneg _) hPis (norm_nonneg _) hPia (norm_nonneg _) ht (norm_nonneg _) hnF hsm htr hg0
  obtain ⟨hn0, hφl, hφu, hψb⟩ := phi_norm_arith (by linarith : (0 : ℝ) ≤ famA K K' ν β) hβ0
    hν1 hν2.le hn hVlow hVup hKG (norm_nonneg _) hPia hKc
  -- the normalized eigenvector
  obtain ⟨n, hndef⟩ : ∃ n : ℂ, n = ouRep haG (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 0 := ⟨_, rfl⟩
  rw [← hndef] at hn0 hφl hφu hψb hnr
  have hV1 : (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 ∈
      ouDomain haG := (Submodule.mem_prod.mp V.2).1
  have hφe : coupledOp haG hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) (n⁻¹ • V) =
      (lamA : ℂ) • ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) := by
    have h : coupledOp haG hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) (n⁻¹ • V) =
        n⁻¹ • coupledOp haG hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) V :=
      (coupledLin haG hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)).map_smul n⁻¹ V
    rw [h, hVe, Submodule.coe_smul, smul_comm]
  have hφ0 : ouRep haG ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
      Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 0 = 1 := by
    have e : ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))).1 =
        ((n⁻¹ • (⟨_, hV1⟩ : ouDomain haG) + (0 : ℂ) • (⟨_, hV1⟩ : ouDomain haG) :
          ouDomain haG) : Lp ℂ 2 (ouMeasure (famA K K' ν β))) := by
      simp only [Submodule.coe_smul, Prod.smul_fst, Submodule.coe_add, zero_smul, add_zero]
    rw [e, ouRep_lin haG _ _ _ _ le_rfl, zero_mul, add_zero, ← hndef]
    exact inv_mul_cancel₀ hn0
  have hnφ : ‖((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
      Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ =
      ‖(V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ / ‖n‖ := by
    rw [Submodule.coe_smul, norm_smul, norm_inv]; ring
  -- the dual row
  have hφne : ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
      Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) ≠ 0 := by
    intro h
    have := hφl
    rw [← hnφ, h, norm_zero] at this
    have : 0 < 1 / (12 * (famA K K' ν β + 1)) := by
      have : (0 : ℝ) < famA K K' ν β + 1 := by linarith
      positivity
    linarith
  have hPiφ : rieszP R₁ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2))
      ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
      ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) := by
    have e : ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
        n⁻¹ • (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) :=
      Submodule.coe_smul _ _
    rw [e]
    exact ((rieszP R₁ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2))).map_smul n⁻¹
        (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))).trans
      (congrArg (fun v => n⁻¹ • v) hPiV)
  obtain ⟨ψ, hψ1, hψP, hψn⟩ := rank_one_dual _ hranka hφne hPiφ
  have hPEc : Continuous P.E := by rw [hPE]; exact profE_continuous FA
  have hPFc : Continuous P.F := by
    have e : P.F = fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) := funext hPF
    rw [e]; exact profEF_continuous FA
  refine ⟨ha, P, R₁, lamA, n⁻¹ • V, ψ, hPE, hPμ, hPF, HR₁, honlya, hφe, hφ0, ?_, ?_, hψ1, hψP,
    ?_, ?_, ?_, hlamA, hSa, lam_le_one_arith hM0.le hP1 (by linarith) hC hKc hKF hlam hsm, ha400,
    hPEc, hPFc, ?_⟩
  · exact hφl.trans_eq hnφ.symm
  · exact le_mul_of_le_mul_of_le (hnφ.trans_le hφu) (by linarith) (by positivity)
  · have h1 : ‖rieszP R₁ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
        kumG ((mZero K K' β ν).2.2.2.1 / 2))‖ /
        ‖((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
          Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ ≤
        12 * Kc * (famA K K' ν β + 1) ^ 19 := by
      have e : ‖rieszP R₁ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
          kumG ((mZero K K' β ν).2.2.2.1 / 2))‖ = ‖rieszP R₂ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
          kumG ((mZero K K' β ν).2.2.2.1 / 2))‖ := congrArg norm h12
      rw [hnφ, e]; exact hψb
    exact le_mul_of_le_mul_of_le (hψn.trans h1) (by linarith) (by positivity)
  · rw [hPμ]; exact hlam
  · exact amp_phi_real haG hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) HR₁ hra hSa hlamA
      (n⁻¹ • V) hφe hφ0 ψ hψP
  · -- the family column `G` and its projection `Π_ampG = V = nφ_amp`, `ψ(G) = n`
    have e1 : ψ (((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))) =
        n⁻¹ * ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) :=
      map_smul ψ n⁻¹ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))
    have hψV : ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
        n := by
      have h1 : n⁻¹ * ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
          Lp ℂ 2 (ouMeasure (famA K K' ν β))) = 1 := e1.symm.trans hψ1
      have e2 : ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
          n * (n⁻¹ * ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) ×
            Lp ℂ 2 (ouMeasure (famA K K' ν β)))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      rw [e2, h1, mul_one]
    have hVG : (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
        ψ (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) •
          ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
            Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) :=
      hVPi.trans (hψP _)
    have hψG : ψ (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
        n := by
      have h2 : ψ (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
          ψ (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) *
            ψ (((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
              Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))) :=
        (congrArg ψ hVG).trans (map_smul ψ _ _)
      rw [hψ1, mul_one, hψV] at h2
      exact h2.symm
    have hnV : n • ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
        Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) =
        (V : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) := by
      rw [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    have hc1 : ‖ψ (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) -
        ((β * ν : ℝ) : ℂ)‖ ≤ β * (672 * C * (4 / 3 * Kc + 32 * KF + Kc + 1) *
          (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 * (famA K K' ν β + 1) ^ 21)) := by
      rw [hψG]; exact hnr
    have hc2 : ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) -
        ψ (G : Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β))) •
          ((n⁻¹ • V : (ouDomain haG).prod (ouDomain haG)) :
            Lp ℂ 2 (ouMeasure (famA K K' ν β)) × Lp ℂ 2 (ouMeasure (famA K K' ν β)))‖ ≤
        24 * C * (4 / 3 * Kc + 32 * KF) * β *
          (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 * (famA K K' ν β + 1) ^ 20) := by
      rw [hψG, hnV]; exact hGVr
    exact ⟨hSG, hfd, hwd, G, hGeq, hLG, hc1, hc2, hnGup⟩


set_option maxHeartbeats 64000000 in
/-- **Theorem `ampv4:theorem` for the constructed family**: for fixed `ν ∈ [1/2, 1)` and all large
`β`, the amplitude eigenvalue `λ_amp` (the only eigenvalue of `𝓛` in `|z| < 2aN₀/ℰ_a`) satisfies
`|λ_amp| ≤ KA(a + 1)²¹μ` (equation `ampv4:scale`) and has an eigenvector `φ_amp` with the physical
normalization `φ_amp,u(0) = 1` (value of the continuous representative) and
`1/(12(a + 1)) ≤ ‖φ_amp‖ ≤ KN(a + 1)²`; its dual row `ψ_amp` (`Π_amp = φ_amp ⊗ ψ_amp`,
`ψ_amp(φ_amp) = 1`) has `‖ψ_amp‖ ≤ KN(a + 1)¹⁹`. -/
theorem ampv4_normal_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN : ℝ, 0 ≤ KA ∧ 0 ≤ KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (lamA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) φ = (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) ≤ ‖(φ : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        ψ (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ g, rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
          kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
          ψ g • (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * P.μ ∧
        star (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φ ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith))) ∧
        |lamA| ≤ 1 ∧ 400 ≤ (mZero K K' β ν).2.2.2.1 ∧ Continuous P.E ∧ Continuous P.F := by
  obtain ⟨KA, KN, _K₁, _K₂, _KG, hKA, hKN, _, _, _, β₀, h⟩ :=
    ampv4_normal_family_ext hF hν1 hν2 hN₀
  refine ⟨KA, KN, hKA, hKN, β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, lamA, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, -⟩ := h β hβ
  exact ⟨ha, P, R, lamA, φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20⟩

end NormalFamily

end ThermoBlowup
