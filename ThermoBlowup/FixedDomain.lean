/-
# The fixed-domain realization of the drift-varying family (`ampparamv4:domain`)

In the fixed Gaussian space `𝓗 = L²(e^{-a₀x²/2})` the only unbounded varying coefficient of the
physical family is the drift: `∂² - a x∂ = 𝒜₁ - (a - a₀)x∂`. Here:

* `norm_dilOp_le`: `‖x∂u‖ ≤ (2/a)‖𝒜₁u‖` on the Hermite domain (`x∂` is `𝒜₁`-bounded);
* `𝒜₁` is closed on its Hermite domain (`ouGen_closed`, `FuelCommon.lean`);
* `ouGen_comp_bounded`, `dilOp_comp_bounded`: if a bounded operator maps into the domain, its
  compositions with `𝒜₁` and with `x∂` are bounded (closed graph theorem);
* `drift_family_branch`: for the coupled operator `𝓛` and the family
  `𝓛_β = 𝓛 - (a(β) - a₀)(x∂ ⊕ x∂) + M(β)` with `a` differentiable and `M(β)` bounded and
  differentiable, `M(β₀) = 0`, the relative difference `(𝓛_β - 𝓛)R(z₀)` is bounded and
  differentiable, so every simple Riesz branch of `𝓛` continues with
  `Π̇ = Π𝓛̇S + S𝓛̇Π`, `𝓛̇ = -ȧ(x∂ ⊕ x∂) + Ṁ` (`riesz_simple_branch`).
-/
import ThermoBlowup.RieszC1
import ThermoBlowup.FuelClassical

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

section Dil

variable {a : ℝ}

lemma norm_two_a_n (ha : 0 < a) (n : ℕ) : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
  rw [show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- `‖𝒜₁u‖² = 4a²∑n²|cₙ|²`. -/
lemma norm_sq_ouGen (ha : 0 < a) (u : ouDomain ha) :
    ‖ouGen ha u‖ ^ 2 = 4 * a ^ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 *
      ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr ha, ← tsum_mul_left]
  congr 1
  funext n
  rw [repr_ouGen, norm_neg, norm_mul, norm_two_a_n ha]
  ring

/-- `‖x∂u‖² ≤ 16∑n²|cₙ|²`. -/
lemma norm_sq_dilOp_le (ha : 0 < a) (u : ouDomain ha) :
    ‖dilOp ha u‖ ^ 2 ≤ 16 * ∑' n : ℕ, (n : ℝ) ^ 2 *
      ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 := by
  set c := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hc
  rw [norm_sq_eq_tsum_repr ha]
  simp_rw [repr_dilOp]
  have hs := summable_nsq ha u
  rw [← hc] at hs
  have hs1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hs
  have hR : Summable fun n : ℕ => 8 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
      8 * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2) := (hs.mul_left 8).add (hs1.mul_left 8)
  have hL : Summable fun n : ℕ => ‖dilCoeff c n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => norm_dilCoeff_sq_le c n) hR
  have htail : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    rw [hs.tsum_eq_zero_add]
    have h0 : 0 ≤ ((0 : ℕ) : ℝ) ^ 2 * ‖c 0‖ ^ 2 := by positivity
    linarith
  calc ∑' n : ℕ, ‖dilCoeff c n‖ ^ 2
      ≤ ∑' n : ℕ, (8 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
          8 * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2)) :=
        Summable.tsum_le_tsum (fun n => norm_dilCoeff_sq_le c n) hL hR
    _ = 8 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 +
          8 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
        rw [Summable.tsum_add (hs.mul_left 8) (hs1.mul_left 8), tsum_mul_left, tsum_mul_left]
    _ ≤ 16 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by linarith

/-- **`x∂` is `𝒜₁`-bounded**: `‖x∂u‖ ≤ (2/a)‖𝒜₁u‖` on the Hermite domain. -/
theorem norm_dilOp_le (ha : 0 < a) (u : ouDomain ha) : ‖dilOp ha u‖ ≤ 2 / a * ‖ouGen ha u‖ := by
  have h1 := norm_sq_dilOp_le ha u
  have h2 := norm_sq_ouGen ha u
  have hsq : ‖dilOp ha u‖ ^ 2 ≤ (2 / a * ‖ouGen ha u‖) ^ 2 := by
    rw [mul_pow, h2, div_pow]
    have ha2 : (0 : ℝ) < a ^ 2 := by positivity
    calc ‖dilOp ha u‖ ^ 2 ≤ 16 * ∑' n : ℕ, (n : ℝ) ^ 2 *
          ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 := h1
      _ = 2 ^ 2 / a ^ 2 * (4 * a ^ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 *
          ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2) := by
          field_simp
          ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

lemma dilOp_add (ha : 0 < a) (u v : ouDomain ha) : dilOp ha (u + v) = dilOp ha u + dilOp ha v := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [map_add, lp.coeFn_add, Pi.add_apply, repr_dilOp, repr_dilOp, repr_dilOp,
    Submodule.coe_add, map_add]
  simp only [dilCoeff, lp.coeFn_add, Pi.add_apply]
  ring

lemma dilOp_smul (ha : 0 < a) (k : ℂ) (u : ouDomain ha) : dilOp ha (k • u) = k • dilOp ha u := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, repr_dilOp, repr_dilOp, Submodule.coe_smul,
    map_smul]
  simp only [dilCoeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **`𝒜₁S` is bounded when the bounded operator `S` maps into the domain** (closed graph). -/
theorem ouGen_comp_bounded (ha : 0 < a) (S : X →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hS : ∀ g, S g ∈ ouDomain ha) :
    ∃ G : X →L[ℂ] Lp ℂ 2 (ouMeasure a), ∀ g, G g = ouGen ha ⟨S g, hS g⟩ := by
  let f : X →ₗ[ℂ] Lp ℂ 2 (ouMeasure a) :=
    { toFun := fun g => ouGen ha ⟨S g, hS g⟩
      map_add' := fun g k => by
        rw [← ouGen_add]
        congr 1
        exact Subtype.ext (map_add S g k)
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← ouGen_smul]
        congr 1
        exact Subtype.ext (map_smul S c g) }
  have hcl : IsClosed (f.graph : Set (X × Lp ℂ 2 (ouMeasure a))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq hlim
    have h1 : Tendsto (fun k => (seq k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
    have h2 : Tendsto (fun k => (seq k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
    have hS1 : Tendsto (fun k => S (seq k).1) atTop (𝓝 (S p.1)) := (S.continuous.tendsto _).comp h1
    have hgr : ∀ k, (seq k).2 = ouGen ha ⟨S (seq k).1, hS _⟩ := fun k => by
      have := hseq k
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at this
      exact this
    have h2' : Tendsto (fun k => ouGen ha ⟨S (seq k).1, hS _⟩) atTop (𝓝 p.2) := by
      simpa only [← hgr] using h2
    obtain ⟨hv, hgen⟩ := ouGen_closed ha (u := fun k => ⟨S (seq k).1, hS _⟩) hS1 h2'
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    show p.2 = ouGen ha ⟨S p.1, hS p.1⟩
    rw [← hgen]
  exact ⟨⟨f, f.continuous_of_isClosed_graph hcl⟩, fun g => rfl⟩

/-- **`x∂S` is bounded when the bounded operator `S` maps into the domain.** -/
theorem dilOp_comp_bounded (ha : 0 < a) (S : X →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hS : ∀ g, S g ∈ ouDomain ha) :
    ∃ L : X →L[ℂ] Lp ℂ 2 (ouMeasure a), ∀ g, L g = dilOp ha ⟨S g, hS g⟩ := by
  obtain ⟨G, hG⟩ := ouGen_comp_bounded ha S hS
  let f : X →ₗ[ℂ] Lp ℂ 2 (ouMeasure a) :=
    { toFun := fun g => dilOp ha ⟨S g, hS g⟩
      map_add' := fun g k => by
        rw [← dilOp_add]
        congr 1
        exact Subtype.ext (map_add S g k)
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← dilOp_smul]
        congr 1
        exact Subtype.ext (map_smul S c g) }
  refine ⟨f.mkContinuous (2 / a * ‖G‖) fun g => ?_, fun g => rfl⟩
  calc ‖f g‖ = ‖dilOp ha ⟨S g, hS g⟩‖ := rfl
    _ ≤ 2 / a * ‖ouGen ha ⟨S g, hS g⟩‖ := norm_dilOp_le ha _
    _ = 2 / a * ‖G g‖ := by rw [hG]
    _ ≤ 2 / a * (‖G‖ * ‖g‖) := by gcongr; exact G.le_opNorm g
    _ = 2 / a * ‖G‖ * ‖g‖ := by ring

/-- The dilation `x∂ ⊕ x∂` on the product of the Hermite domains. -/
noncomputable def dilProd (ha : 0 < a) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) where
  toFun w := (dilOp ha ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp w.2).1⟩,
    dilOp ha ⟨(w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp w.2).2⟩)
  map_add' w w' := by
    rw [Prod.mk_add_mk, ← dilOp_add, ← dilOp_add]
    rfl
  map_smul' k w := by
    rw [RingHom.id_apply, Prod.smul_mk, ← dilOp_smul, ← dilOp_smul]
    rfl

/-- **`(x∂ ⊕ x∂)S` is bounded when the bounded operator `S` maps into the product domain.** -/
theorem dilProd_comp_bounded (ha : 0 < a)
    (S : X →L[ℂ] Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (hS : ∀ g, S g ∈ (ouDomain ha).prod (ouDomain ha)) :
    ∃ L : X →L[ℂ] Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ∀ g, L g = dilProd ha ⟨S g, hS g⟩ := by
  obtain ⟨L₁, h₁⟩ := dilOp_comp_bounded ha
    ((ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))).comp S)
    (fun g => (Submodule.mem_prod.mp (hS g)).1)
  obtain ⟨L₂, h₂⟩ := dilOp_comp_bounded ha
    ((ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))).comp S)
    (fun g => (Submodule.mem_prod.mp (hS g)).2)
  refine ⟨L₁.prod L₂, fun g => ?_⟩
  rw [ContinuousLinearMap.prod_apply, h₁, h₂]
  rfl

end Dil

section Family

variable {a ν : ℝ}

local notation "𝓗𝓗" => Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)

/-- **The drift-varying family on the fixed domain** (`ampparamv4:domain`):
`𝓛_b = 𝓛 - (a(b) - a)(x∂ ⊕ x∂) + M(b)`, with `𝓛` the coupled operator at the base drift `a`
(the weight of the fixed space) and `M(b)` a bounded perturbation (the multiplier part). -/
noncomputable def driftFamily (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm βm γm ρm : Mult)
    (aβ : ℝ → ℝ) (M : ℝ → (𝓗𝓗 →L[ℂ] 𝓗𝓗)) (b : ℝ) : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] 𝓗𝓗 :=
  coupledLin ha hν1 hν2 Vm βm γm ρm - ((aβ b - a : ℝ) : ℂ) • dilProd ha +
    ((M b : 𝓗𝓗 →L[ℂ] 𝓗𝓗) : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗).comp ((ouDomain ha).prod (ouDomain ha)).subtype

/-- **Lemma `ampparamv4:domain` for the coupled operator**: the drift-varying family
`𝓛_b = 𝓛 - (a(b) - a)(x∂ ⊕ x∂) + M(b)` (`a(·)` and `M(·)` differentiable at `β₀`,
`a(β₀) = a`, `M(β₀) = 0`) has a bounded relative difference `K_b = (𝓛_b - 𝓛)R(z₀)`; its
perturbed resolvents realize `𝓛_b` on the fixed domain; near `β₀` a simple eigenvalue keeps a
rank-one Riesz projection, and `Π̇ = Π𝓛̇S + S𝓛̇Π` with `𝓛̇ = -ȧ(x∂ ⊕ x∂) + Ṁ`. -/
theorem drift_family_branch (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm βm γm ρm : Mult)
    {R : ℂ → (𝓗𝓗 →L[ℂ] 𝓗𝓗)} {U : Set ℂ}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm βm γm ρm) U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {aβ : ℝ → ℝ} {ad : ℝ} {M : ℝ → (𝓗𝓗 →L[ℂ] 𝓗𝓗)} {Md : 𝓗𝓗 →L[ℂ] 𝓗𝓗} {β₀ : ℝ}
    (haβ : HasDerivAt aβ ad β₀) (ha0 : aβ β₀ = a) (hM : HasDerivAt M Md β₀) (hM0 : M β₀ = 0) :
    ∃ K : ℝ → (𝓗𝓗 →L[ℂ] 𝓗𝓗),
      (∀ b g, K b g = driftFamily ha hν1 hν2 Vm βm γm ρm aβ M b ⟨R z₀ g, HR.mem z₀ hz₀ g⟩ -
          coupledLin ha hν1 hν2 Vm βm γm ρm ⟨R z₀ g, HR.mem z₀ hz₀ g⟩) ∧
      (∀ b, IsResolventOn (driftFamily ha hν1 hν2 Vm βm γm ρm aβ M b)
        {z | z ∈ U ∧ IsUnit (1 - relComp R (K b) z₀ z)} (pertRes R (K b) z₀)) ∧
      (∀ᶠ b in 𝓝 β₀, sphere lam r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K b) z₀ z)} ∧
        Module.finrank ℂ (LinearMap.range (rieszP (pertRes R (K b) z₀) lam r : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗)) =
          1) ∧
      ∃ Pd : 𝓗𝓗 →L[ℂ] 𝓗𝓗, HasDerivAt (fun b => rieszP (pertRes R (K b) z₀) lam r) Pd β₀ ∧
        ∀ g (h₁ : cauchyRes R lam r lam g ∈ (ouDomain ha).prod (ouDomain ha))
          (h₂ : rieszP R lam r g ∈ (ouDomain ha).prod (ouDomain ha)),
          Pd g = rieszP R lam r ((-(ad : ℂ) • dilProd ha +
              ((Md : 𝓗𝓗 →L[ℂ] 𝓗𝓗) : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗).comp ((ouDomain ha).prod (ouDomain ha)).subtype)
                ⟨cauchyRes R lam r lam g, h₁⟩) +
            cauchyRes R lam r lam ((-(ad : ℂ) • dilProd ha +
              ((Md : 𝓗𝓗 →L[ℂ] 𝓗𝓗) : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗).comp ((ouDomain ha).prod (ouDomain ha)).subtype)
                ⟨rieszP R lam r g, h₂⟩) := by
  obtain ⟨L, hL⟩ := dilProd_comp_bounded ha (R z₀) (HR.mem z₀ hz₀)
  have hA₀ : ∀ g, ((((-ad : ℝ) : ℂ)) • L + Md * R z₀) g = (-(ad : ℂ) • dilProd ha +
      ((Md : 𝓗𝓗 →L[ℂ] 𝓗𝓗) : 𝓗𝓗 →ₗ[ℂ] 𝓗𝓗).comp ((ouDomain ha).prod (ouDomain ha)).subtype)
        ⟨R z₀ g, HR.mem z₀ hz₀ g⟩ := by
    intro g
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hL,
      ContinuousLinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
    push_cast
    rfl
  have hK : ∀ b g, ((((-(aβ b - a)) : ℝ) : ℂ) • L + M b * R z₀) g =
      driftFamily ha hν1 hν2 Vm βm γm ρm aβ M b ⟨R z₀ g, HR.mem z₀ hz₀ g⟩ -
        coupledLin ha hν1 hν2 Vm βm γm ρm ⟨R z₀ g, HR.mem z₀ hz₀ g⟩ := by
    intro b g
    rw [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hL,
      ContinuousLinearMap.mul_apply]
    push_cast
    module
  have hc : HasDerivAt (fun b => (((-(aβ b - a)) : ℝ) : ℂ)) (((-ad : ℝ) : ℂ)) β₀ :=
    (haβ.sub_const a).neg.ofReal_comp
  have hKd : HasDerivAt (fun b => (((-(aβ b - a)) : ℝ) : ℂ) • L + M b * R z₀)
      ((((-ad : ℝ) : ℂ)) • L + Md * R z₀) β₀ :=
    (hc.smul_const L).add (hM.mul_const (R z₀))
  have hT0 : driftFamily ha hν1 hν2 Vm βm γm ρm aβ M β₀ = coupledLin ha hν1 hν2 Vm βm γm ρm := by
    rw [driftFamily, ha0, hM0, sub_self, Complex.ofReal_zero, zero_smul, sub_zero,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp, add_zero]
  obtain ⟨h1, h2, Pd, h3, h4⟩ := riesz_simple_branch HR hU hRd hcpt hr hS hrank hdisc hz₀ hA₀
    (Tβ := driftFamily ha hν1 hν2 Vm βm γm ρm aβ M) hK hKd hT0
  exact ⟨fun b => (((-(aβ b - a)) : ℝ) : ℂ) • L + M b * R z₀, hK, h1, h2, Pd, h3, h4⟩

end Family

end ThermoBlowup
