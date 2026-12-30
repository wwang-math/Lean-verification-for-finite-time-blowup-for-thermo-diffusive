/-
# Concrete Kernel Identifications and Dyadic Inversion (Milestones M4–M5)

This file formalizes Milestones M4 and M5 of Task K:

* **M4 (Concrete realized operators)**: specializes the abstract identification theorems of
  `KernelIdent.lean` (M3) to:
  1. the realized frozen augmented operator `augOp` (`SemigroupAug.lean`,
     `augmented_isSectorial_nonEig`) — `augmented_kernel_ident_op_of_resolvent` and the bundle
     `augmented_kernel_ident` (reduced and full kernel identification and the Laplace formula;
     Lemma `fimiv7:identification`, Lemma `uc8:laplace`, Equation `uc8:laplaceformula`);
  2. the realized coupled operator `coupledLin` (`SemigroupReal.lean`,
     `coupledLin_isSectorial_of_resolvent` / `coupledLin_isSectorial`) — `coupledLin_kernel_ident`,
     `coupledLin_kernel_ident_op`, `coupledLin_stable_kernel_ident`,
     `coupledLin_stable_kernel_ident_op`, `coupledLin_laplace_formula_op` and the existential
     bundle `coupledLin_kernel_ident_exists`.
* **M5 (Identification with `Dyadic.dyadic_inversion` and `Dyadic.band_inversion`)**:
  1. Continuity on `t ≠ 0` of the explicit `Dyadic.Kline` kernel (`continuousAt_Kline`,
     `continuousAt_dyadicKernel`): by the Weierstrass M-test (`continuousOn_tsum`) applied to
     `Dyadic.LineHyp.norm_bandInv_le_inv`; the explicit dyadic kernel `dyadicKernel a (b * a) M`
     is integrable with transform `M (ω * I)` (`dyadicKernel_spec`).
  2. Identification (`band_inversion_ident_semigroup_op`, `dyadic_inversion_ident_semigroup_op`,
     `dyadic_inversion_ident_semigroup`, `band_inversion_ident_stable_op`): the explicit dyadic
     kernel equals the semigroup kernel (`semigroupKernelOp`, `semigroupKernel`,
     `causalKernelOp`) **at every `t ≠ 0`**; any black-box kernel of `band_inversion` agrees with it
     almost everywhere, and the pointwise bound `|t| e^{b a |t|} ‖K t‖ ≤ …` (at every `t ≠ 0`) and
     all exponential time-moment bounds transfer to the semigroup kernel
     (`transfer_band_bounds`).
-/
import ThermoBlowup.KernelIdent
import ThermoBlowup.SemigroupAug
import ThermoBlowup.DyadicInversion

open Complex Metric Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped Real

namespace ThermoBlowup.KernelIdent

open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal ThermoBlowup.Dyadic

/-! ### Section 4 (M4): Concrete realizations (`augOp` and `coupledLin`) -/

section M4

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! #### M4a: The realized frozen augmented operator `augOp` (`SemigroupAug.lean`) -/

/-- **M4 (Full two-sided kernel identification for `augOp`, operator-valued — Lemma
`fimiv7:identification`, Lemma `uc8:laplace`)**: given the global resolvent `RB` of `augOp` on
`nonEig (augOp ...)`, an eigenvalue-free circle `C(c₁, r₁)` outside which eigenvalues lie in
`Re μ ≤ -c` (`c > 0`), the imaginary axis in `nonEig (augOp ...)`, and a splitting of
`rieszP RB c₁ r₁` over simple positive real eigenvalues `lam j`, any integrable operator-valued
kernel `K` with Fourier transform `RB (ω' * I)` agrees a.e. with `semigroupKernelOp`, equals
`S_B(t)(1 - Π)` at every continuity point `t > 0`, and equals `-∑ j, e^{lam j * t} P j` at every
continuity point `t < 0`. -/
theorem augmented_kernel_ident_op_of_resolvent (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P_f : ℂ)
    {RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ} {ωB θB MB : ℝ}
    (hS : IsSectorial (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f)
      (nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f)) RB ωB θB MB)
    {c₁ : ℂ} {r₁ c : ℝ} (hr₁ : 0 < r₁)
    (hcirc : sphere c₁ r₁ ⊆ nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f))
    (heig_out : ∀ (u : augDom ha) (μ : ℂ), (u : (𝓗 × 𝓗) × ℂ) ≠ 0 →
      augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f u = μ • (u : (𝓗 × 𝓗) × ℂ) →
      r₁ < dist μ c₁ → μ.re ≤ -c)
    (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ nonEig (augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f))
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {Pj : ι → ((𝓗 × 𝓗) × ℂ) →L[ℂ] ((𝓗 × 𝓗) × ℂ)}
    (hsum : rieszP RB c₁ r₁ = ∑ j, Pj j)
    (heig_P : ∀ j (x : (𝓗 × 𝓗) × ℂ), ∃ h : Pj j x ∈ augDom ha,
      augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x)
    {K : ℝ → ((𝓗 × 𝓗) × ℂ) →L[ℂ] ((𝓗 × 𝓗) × ℂ)} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = RB ((ω' : ℂ) * I)) :
    K =ᵐ[volume] semigroupKernelOp RB ωB θB c₁ r₁ lam Pj ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • Pj j)) :=
  kernel_ident_op_of_eigen hS hr₁ hcirc (mem_nonEig_of_location heig_out) hc himag hlam hsum
    heig_P hK hF

/-- **M4 (Complete kernel identification bundle for the realized frozen augmented operator `augOp`
— Lemma `fimiv7:identification`, Lemma `uc8:laplace`, Equation `uc8:laplaceformula`)**: pulls the
global compact sectorial resolvent `RB` of `augOp` from `augmented_isSectorial_nonEig` and yields:
1. reduced/stable kernel identification (`K_Q(t) = S_B(t)(1 - Π) 1_{t > 0}`);
2. full two-sided kernel identification (operator- and vector-valued:
   `K(t) = S_B(t)(1 - Π) 1_{t > 0} - ∑ j, e^{lam j * t} P j 1_{t < 0}`);
3. the Laplace-plus-poles identity `RB z = ∫_0^∞ e^{-zt} S_B(t)(1 - Π) dt + ∑ j, (z - lam j)⁻¹ P j`
   for every `z ∈ nonEig (augOp ...)` with `Re z > -c` and `z ≠ lam j`. -/
theorem augmented_kernel_ident (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (hcR : ∀ z, IsCompactOperator (R z))
    (c₀ : ℂ) (r₀ : ℝ) (a_art : ℂ) (ℓ : 𝓗 × 𝓗 →L[ℂ] ℂ)
    (F : (ouDomain ha).prod (ouDomain ha)) (P_f : ℂ) :
    let B := augOp ha hν1 hν2 Vm β γ ρ R c₀ r₀ a_art ℓ F P_f
    ∃ (RB : ℂ → (𝓗 × 𝓗) × ℂ →L[ℂ] (𝓗 × 𝓗) × ℂ) (ωB θB MB : ℝ),
      IsSectorial B (nonEig B) RB ωB θB MB ∧
      (∀ z, IsCompactOperator (RB z)) ∧
      DifferentiableOn ℂ RB (nonEig B) ∧
      IsOpen (nonEig B) ∧
      (∀ (c₁ : ℂ) (r₁ c : ℝ), 0 < r₁ → 0 < c → sphere c₁ r₁ ⊆ nonEig B →
        (∀ (u : augDom ha) (μ : ℂ), (u : (𝓗 × 𝓗) × ℂ) ≠ 0 →
          B u = μ • (u : (𝓗 × 𝓗) × ℂ) → r₁ < dist μ c₁ → μ.re ≤ -c) →
        -- (1) Reduced/stable kernel identification (operator-valued)
        (∀ (KQ : ℝ → ((𝓗 × 𝓗) × ℂ) →L[ℂ] ((𝓗 × 𝓗) × ℂ)), Integrable KQ →
          (∀ ω' : ℝ, ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • KQ t =
            reducedRes RB c₁ r₁ ((ω' : ℂ) * I)) →
          KQ =ᵐ[volume] causalKernelOp RB ωB θB c₁ r₁ ∧
          (∀ t : ℝ, 0 < t → ContinuousAt KQ t →
            KQ t = semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁)) ∧
          (∀ t : ℝ, t < 0 → ContinuousAt KQ t → KQ t = 0)) ∧
        -- (2) Full two-sided kernel identification and Laplace formula
        (∀ (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ nonEig B)
          {ι : Type} [Fintype ι] (lam : ι → ℝ), (∀ j, 0 < lam j) →
          ∀ (Pj : ι → ((𝓗 × 𝓗) × ℂ) →L[ℂ] ((𝓗 × 𝓗) × ℂ)),
          rieszP RB c₁ r₁ = ∑ j, Pj j →
          (∀ j (x : (𝓗 × 𝓗) × ℂ), ∃ h : Pj j x ∈ augDom ha,
            B ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x) →
          (∀ (K : ℝ → ((𝓗 × 𝓗) × ℂ) →L[ℂ] ((𝓗 × 𝓗) × ℂ)), Integrable K →
            (∀ ω' : ℝ, ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
              RB ((ω' : ℂ) * I)) →
            K =ᵐ[volume] semigroupKernelOp RB ωB θB c₁ r₁ lam Pj ∧
            (∀ t : ℝ, 0 < t → ContinuousAt K t →
              K t = semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁)) ∧
            (∀ t : ℝ, t < 0 → ContinuousAt K t →
              K t = -(∑ j, Real.exp (lam j * t) • Pj j))) ∧
          (∀ (x : (𝓗 × 𝓗) × ℂ) (K : ℝ → (𝓗 × 𝓗) × ℂ), Integrable K →
            (∀ ω' : ℝ, ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
              RB ((ω' : ℂ) * I) x) →
            K =ᵐ[volume] semigroupKernel RB ωB θB c₁ r₁ lam Pj x ∧
            (∀ t : ℝ, 0 < t → ContinuousAt K t →
              K t = semigroup RB ωB θB t ((1 - rieszP RB c₁ r₁) x)) ∧
            (∀ t : ℝ, t < 0 → ContinuousAt K t →
              K t = -(∑ j, Real.exp (lam j * t) • Pj j x))) ∧
          (∀ z : ℂ, -c < z.re → z ∈ nonEig B → (∀ j, z ≠ (lam j : ℂ)) →
            RB z =
              (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
                (semigroup RB ωB θB t * (1 - rieszP RB c₁ r₁))) +
              ∑ j, (z - (lam j : ℂ))⁻¹ • Pj j))) := by
  intro B
  obtain ⟨RB, ωB, θB, MB, hS, hcB, hdB, hUB⟩ :=
    augmented_isSectorial_nonEig ha hν1 hν2 Vm β γ ρ hU HR hcR c₀ r₀ a_art ℓ F P_f
  refine ⟨RB, ωB, θB, MB, hS, hcB, hdB, hUB, fun c₁ r₁ c hr₁ hc hcirc heig_out => ?_⟩
  have hspec := mem_nonEig_of_location heig_out
  refine ⟨fun KQ hKQ hFQ => stable_kernel_ident_op hS hr₁ hcirc hspec hc hKQ hFQ,
    fun himag ι _ lam hlam Pj hsum heig_P => ?_⟩
  exact ⟨fun K hK hF => kernel_ident_op_of_eigen hS hr₁ hcirc hspec hc himag hlam hsum heig_P hK hF,
    fun x K hK hF => kernel_ident_of_eigen hS hr₁ hcirc hspec hc himag hlam hsum heig_P x hK hF,
    fun z hz hzU hzlam => laplace_formula_op_of_riesz hS hr₁ hcirc hspec hsum heig_P hz hzU hzlam⟩

/-! #### M4b: The realized coupled operator `coupledLin` (`SemigroupReal.lean`) -/

/-- **M4 (Reduced/stable kernel identification for `coupledLin`, vector-valued — Corollary
`frozenallv4:kernel`, Lemma `uc8:laplace`)**. -/
theorem coupledLin_stable_kernel_ident (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hcirc : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig_out : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c)
    (hc : 0 < c) (x : 𝓗 × 𝓗) {K : ℝ → 𝓗 × 𝓗} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        reducedRes R c₀ r₀ ((ω' : ℂ) * I) x) :
    let ωc := coupledShift a Vm β γ ρ
    K =ᵐ[volume] causalKernel R ωc (3 * π / 4) c₀ r₀ x ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ωc (3 * π / 4) t ((1 - rieszP R c₀ r₀) x)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t → K t = 0) := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  exact stable_kernel_ident hS hr₀ hcirc (mem_nonEig_of_location heig_out) hc x hK hF

/-- **M4 (Reduced/stable kernel identification for `coupledLin`, operator-valued — Corollary
`frozenallv4:kernel`, Lemma `uc8:laplace`)**. -/
theorem coupledLin_stable_kernel_ident_op (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hcirc : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig_out : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c)
    (hc : 0 < c) {K : ℝ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t =
        reducedRes R c₀ r₀ ((ω' : ℂ) * I)) :
    let ωc := coupledShift a Vm β γ ρ
    K =ᵐ[volume] causalKernelOp R ωc (3 * π / 4) c₀ r₀ ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ωc (3 * π / 4) t * (1 - rieszP R c₀ r₀)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t → K t = 0) := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  exact stable_kernel_ident_op hS hr₀ hcirc (mem_nonEig_of_location heig_out) hc hK hF

/-- **M4 (Full two-sided kernel identification for `coupledLin`, vector-valued — Lemma
`uc8:laplace`, Lemma `fimiv7:identification`)**. -/
theorem coupledLin_kernel_ident (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hcirc : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig_out : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c)
    (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {Pj : ι → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hsum : rieszP R c₀ r₀ = ∑ j, Pj j)
    (heig_P : ∀ j (x : 𝓗 × 𝓗), ∃ h : Pj j x ∈ (ouDomain ha).prod (ouDomain ha),
      coupledLin ha hν1 hν2 Vm β γ ρ ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x)
    (x : 𝓗 × 𝓗) {K : ℝ → 𝓗 × 𝓗} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I) x) :
    let ωc := coupledShift a Vm β γ ρ
    K =ᵐ[volume] semigroupKernel R ωc (3 * π / 4) c₀ r₀ lam Pj x ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ωc (3 * π / 4) t ((1 - rieszP R c₀ r₀) x)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • Pj j x)) := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  exact kernel_ident_of_eigen hS hr₀ hcirc (mem_nonEig_of_location heig_out) hc himag hlam hsum
    heig_P x hK hF

/-- **M4 (Full two-sided kernel identification for `coupledLin`, operator-valued — Lemma
`uc8:laplace`, Lemma `fimiv7:identification`)**. -/
theorem coupledLin_kernel_ident_op (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hcirc : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig_out : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c)
    (hc : 0 < c)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {Pj : ι → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hsum : rieszP R c₀ r₀ = ∑ j, Pj j)
    (heig_P : ∀ j (x : 𝓗 × 𝓗), ∃ h : Pj j x ∈ (ouDomain ha).prod (ouDomain ha),
      coupledLin ha hν1 hν2 Vm β γ ρ ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x)
    {K : ℝ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} (hK : Integrable K)
    (hF : ∀ ω' : ℝ,
      ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I)) :
    let ωc := coupledShift a Vm β γ ρ
    K =ᵐ[volume] semigroupKernelOp R ωc (3 * π / 4) c₀ r₀ lam Pj ∧
    (∀ t : ℝ, 0 < t → ContinuousAt K t →
      K t = semigroup R ωc (3 * π / 4) t * (1 - rieszP R c₀ r₀)) ∧
    (∀ t : ℝ, t < 0 → ContinuousAt K t →
      K t = -(∑ j, Real.exp (lam j * t) • Pj j)) := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  exact kernel_ident_op_of_eigen hS hr₀ hcirc (mem_nonEig_of_location heig_out) hc himag hlam hsum
    heig_P hK hF

/-- **M4 (Equation `uc8:laplaceformula` for `coupledLin`, operator-valued)**. -/
theorem coupledLin_laplace_formula_op (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hU : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀)
    (hcirc : sphere c₀ r₀ ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (heig_out : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 Vm β γ ρ u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {Pj : ι → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (hsum : rieszP R c₀ r₀ = ∑ j, Pj j)
    (heig_P : ∀ j (x : 𝓗 × 𝓗), ∃ h : Pj j x ∈ (ouDomain ha).prod (ouDomain ha),
      coupledLin ha hν1 hν2 Vm β γ ρ ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x)
    {z : ℂ} (hz : -c < z.re) (hzU : z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hzlam : ∀ j, z ≠ (lam j : ℂ)) :
    let ωc := coupledShift a Vm β γ ρ
    R z =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
        (semigroup R ωc (3 * π / 4) t * (1 - rieszP R c₀ r₀))) +
      ∑ j, (z - (lam j : ℂ))⁻¹ • Pj j := by
  have hS := coupledLin_isSectorial_of_resolvent ha hν1 hν2 Vm β γ ρ hU HR
  exact laplace_formula_op_of_riesz hS hr₀ hcirc (mem_nonEig_of_location heig_out) hsum heig_P
    hz hzU hzlam

/-- **M4 (Existential kernel identification bundle for `coupledLin`)**: pulls the global compact
sectorial resolvent `R` directly from `coupledLin_isSectorial`. -/
theorem coupledLin_kernel_ident_exists (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) :
    let L := coupledLin ha hν1 hν2 Vm β γ ρ
    let ωc := coupledShift a Vm β γ ρ
    ∃ R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗,
      IsSectorial L (nonEig L) R ωc (3 * π / 4) 36 ∧
      (∀ z, IsCompactOperator (R z)) ∧
      ∀ (c₀ : ℂ) (r₀ c : ℝ), 0 < r₀ → 0 < c → sphere c₀ r₀ ⊆ nonEig L →
        (∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
          L u = μ • (u : 𝓗 × 𝓗) → r₀ < dist μ c₀ → μ.re ≤ -c) →
        (∀ ω' : ℝ, (ω' : ℂ) * I ∈ nonEig L) →
        ∀ {ι : Type} [Fintype ι] (lam : ι → ℝ), (∀ j, 0 < lam j) →
          ∀ (Pj : ι → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗),
          rieszP R c₀ r₀ = ∑ j, Pj j →
          (∀ j (x : 𝓗 × 𝓗), ∃ h : Pj j x ∈ (ouDomain ha).prod (ouDomain ha),
            L ⟨Pj j x, h⟩ = (lam j : ℂ) • Pj j x) →
          ∀ (K : ℝ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗), Integrable K →
            (∀ ω' : ℝ, ∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * I)) • K t = R ((ω' : ℂ) * I)) →
            K =ᵐ[volume] semigroupKernelOp R ωc (3 * π / 4) c₀ r₀ lam Pj ∧
            (∀ t : ℝ, 0 < t → ContinuousAt K t →
              K t = semigroup R ωc (3 * π / 4) t * (1 - rieszP R c₀ r₀)) ∧
            (∀ t : ℝ, t < 0 → ContinuousAt K t →
              K t = -(∑ j, Real.exp (lam j * t) • Pj j)) := by
  intro L ωc
  obtain ⟨R, hS, hcpt⟩ := coupledLin_isSectorial ha hν1 hν2 Vm β γ ρ
  refine ⟨R, hS, hcpt, fun c₀ r₀ c hr₀ hc hcirc heig_out himag ι _ lam hlam Pj hsum heig_P K hK hF => ?_⟩
  exact kernel_ident_op_of_eigen hS hr₀ hcirc (mem_nonEig_of_location heig_out) hc himag hlam
    hsum heig_P hK hF

end M4

/-! ### Section 5 (M5): Identification with `Dyadic.band_inversion` and `Dyadic.dyadic_inversion` -/

section M5

/-! #### M5a: Continuity of `Dyadic.Kline` and the explicit dyadic kernel on `t ≠ 0` -/

section DyadicContinuity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **M5 (Continuity of `Dyadic.Kline` on `t ≠ 0`)**: under `LineHyp` and summable `bandWeight`,
the band series `Kline a σ M t = ∑' j, bandInv a σ M j t` converges uniformly on `{t | |t₀|/2 < |t|}`
by the Weierstrass M-test (`continuousOn_tsum`), hence is continuous at every `t₀ ≠ 0`. -/
theorem continuousAt_Kline {a σ : ℝ} {M : ℂ → F} {B L : ℕ → ℝ}
    (H : LineHyp a σ M B L) (ha : 0 < a) (hB : ∀ j, 0 ≤ B j) (hL : ∀ j, 0 < L j)
    (hLR : ∀ j, L j ≤ rad a j) (hW : Summable (bandWeight a B L)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (Kline a σ M) t₀ := by
  obtain ⟨C1, hC10, hC1⟩ := exists_chi1_bound
  obtain ⟨C2, hC20, hC2⟩ := exists_chi2_bound
  have hcc : 0 < cchi C1 C2 := cchi_pos hC10 hC20
  have ht₀pos : 0 < |t₀| := abs_pos.mpr ht₀
  set s : Set ℝ := {t : ℝ | |t₀| / 2 < |t|}
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_abs
  have ht₀s : t₀ ∈ s := by
    show |t₀| / 2 < |t₀|
    linarith
  have hu : Summable fun j => cchi C1 C2 * bandWeight a B L j / |t₀| :=
    (hW.mul_left (cchi C1 C2)).div_const |t₀|
  have hcont_on : ContinuousOn (Kline a σ M) s := by
    refine continuousOn_tsum (fun j => (H.continuous_bandInv j).continuousOn) hu fun j t ht => ?_
    have ht_gt : |t₀| / 2 < |t| := ht
    have ht_ne : t ≠ 0 := abs_pos.mp (by linarith)
    have hbd := H.norm_bandInv_le_inv ha hB hL hLR hC1 hC2 j ht_ne
    have hnum_nonneg : 0 ≤ cchi C1 C2 * bandWeight a B L j :=
      mul_nonneg hcc.le (bandWeight_nonneg ha hB hL j)
    have hden : |t₀| ≤ 2 * |t| := by linarith
    exact hbd.trans (div_le_div_of_nonneg_left hnum_nonneg ht₀pos hden)
  exact hcont_on.continuousAt (hs_open.mem_nhds ht₀s)

/-- The explicit two-sided dyadic kernel from `DyadicInversion.lean`:
`e^{-s t} • Kline a (-s) M t` for `t > 0` and `e^{s t} • Kline a s M t` for `t ≤ 0`. -/
noncomputable def dyadicKernel (a s : ℝ) (M : ℂ → F) (t : ℝ) : F :=
  if 0 < t then ((Real.exp (-(s * t)) : ℝ) : ℂ) • Kline a (-s) M t
  else ((Real.exp (s * t) : ℝ) : ℂ) • Kline a s M t

/-- **M5 (Continuity of `dyadicKernel` on `t ≠ 0`)**. -/
theorem continuousAt_dyadicKernel {a s : ℝ} {M : ℂ → F} {B L : ℕ → ℝ}
    (Hm : LineHyp a (-s) M B L) (Hp : LineHyp a s M B L)
    (ha : 0 < a) (hB : ∀ j, 0 ≤ B j) (hL : ∀ j, 0 < L j) (hLR : ∀ j, L j ≤ rad a j)
    (hW : Summable (bandWeight a B L)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ContinuousAt (dyadicKernel a s M) t₀ := by
  rcases lt_or_gt_of_ne ht₀ with hlt | hgt
  · have hev : dyadicKernel a s M =ᶠ[𝓝 t₀]
        fun t => ((Real.exp (s * t) : ℝ) : ℂ) • Kline a s M t := by
      filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)] with t ht
      have hnot : ¬ (0 < t) := not_lt.mpr (le_of_lt ht.out)
      simp only [dyadicKernel, hnot, ↓reduceIte]
    have hc : ContinuousAt (fun t => ((Real.exp (s * t) : ℝ) : ℂ) • Kline a s M t) t₀ :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.smul
        (continuousAt_Kline Hp ha hB hL hLR hW ht₀)
    exact hc.congr hev.symm
  · have hev : dyadicKernel a s M =ᶠ[𝓝 t₀]
        fun t => ((Real.exp (-(s * t)) : ℝ) : ℂ) • Kline a (-s) M t := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      simp only [dyadicKernel, ht.out, ↓reduceIte]
    have hc : ContinuousAt (fun t => ((Real.exp (-(s * t)) : ℝ) : ℂ) • Kline a (-s) M t) t₀ :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg))).continuousAt.smul
        (continuousAt_Kline Hm ha hB hL hLR hW ht₀)
    exact hc.congr hev.symm

/-- Helper constructing `LineHyp` on `σ = ±s` from the hypotheses of `band_inversion`. -/
lemma mkLineHyp_of_band {a s : ℝ} {M : ℂ → F} {B L : ℕ → ℝ} {U : Set ℂ}
    (hs : 0 < s) (hU : IsOpen U) (hsub : ∀ z : ℂ, |z.re| ≤ s → z ∈ U)
    (hM : DifferentiableOn ℂ M U)
    (hband : ∀ σ ∈ ({-s, s} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
      ‖M (σ + ω * I)‖ ≤ B j ∧ ‖deriv M (σ + ω * I)‖ ≤ B j / L j ∧
      ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ^ 2)
    {σ : ℝ} (hσ : σ ∈ ({-s, s} : Set ℝ)) : LineHyp a σ M B L := by
  have hM1 : DifferentiableOn ℂ (deriv M) U := hM.deriv hU
  have hM2 : DifferentiableOn ℂ (deriv (deriv M)) U := hM1.deriv hU
  have hσs : |σ| ≤ s := by
    rcases hσ with rfl | rfl
    · rw [abs_neg, abs_of_pos hs]
    · rw [abs_of_pos hs]
  have hline : ∀ η : ℝ, (σ : ℂ) + η * I ∈ U := fun η => hsub _ (by simpa using hσs)
  refine ⟨fun η => hM.differentiableAt (hU.mem_nhds (hline η)),
    fun η => hM1.differentiableAt (hU.mem_nhds (hline η)), ?_,
    fun j η hη => (hband σ hσ j η hη).1,
    fun j η hη => (hband σ hσ j η hη).2.1,
    fun j η hη => (hband σ hσ j η hη).2.2⟩
  exact continuous_iff_continuousAt.2 fun η =>
    ContinuousAt.comp (f := fun η : ℝ => (σ : ℂ) + η * I) (x := η)
      (hM2.differentiableAt (hU.mem_nhds (hline η))).continuousAt
      (by fun_prop : Continuous fun η : ℝ => (σ : ℂ) + η * I).continuousAt

/-- **M5 (Integrability and Fourier transform of `dyadicKernel`)**: under the hypotheses of
`Dyadic.band_inversion`, the explicit kernel `dyadicKernel a (b * a) M` is integrable, continuous
at every `t ≠ 0`, and has angular-frequency Fourier transform `M (ω * I)` for every real `ω`. -/
theorem dyadicKernel_spec {a b Bd : ℝ} {B L : ℕ → ℝ} {M : ℂ → F} {U : Set ℂ}
    (ha : 0 < a) (hb : 0 < b) (hB : ∀ j, 0 ≤ B j) (hL : ∀ j, 0 < L j)
    (hLR : ∀ j, L j ≤ rad a j) (hW : Summable (bandWeight a B L))
    (hU : IsOpen U) (hsub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) (hM : DifferentiableOn ℂ M U)
    (hBd : ∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ Bd)
    (hband : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ band a j,
      ‖M (σ + ω * I)‖ ≤ B j ∧ ‖deriv M (σ + ω * I)‖ ≤ B j / L j ∧
      ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ^ 2) :
    Integrable (dyadicKernel a (b * a) M) ∧
    (∀ t : ℝ, t ≠ 0 → ContinuousAt (dyadicKernel a (b * a) M) t) ∧
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • dyadicKernel a (b * a) M t =
      M ((ω : ℂ) * I)) := by
  obtain ⟨C1, _, hC1⟩ := exists_chi1_bound
  obtain ⟨C2, _, hC2⟩ := exists_chi2_bound
  set s := b * a with hsdef
  have hs : 0 < s := mul_pos hb ha
  have hBs : Summable B := by
    refine Summable.of_nonneg_of_le hB (fun j => ?_) hW
    unfold bandWeight
    have h1 : 1 ≤ rad a j / L j := by rw [le_div_iff₀ (hL j), one_mul]; exact hLR j
    nlinarith [hB j]
  have Hm := mkLineHyp_of_band hs hU hsub hM hband (σ := -s) (by simp)
  have Hp := mkLineHyp_of_band hs hU hsub hM hband (σ := s) (by simp)
  have iKm := Hm.integrable_Kline ha hB hL hLR hC1 hC2 hW
  have iKp := Hp.integrable_Kline ha hB hL hLR hC1 hC2 hW
  have hpos_int : IntegrableOn (dyadicKernel a s M) (Ioi 0) := by
    have h1 : IntegrableOn (fun t => ((Real.exp (-(s * t)) : ℝ) : ℂ) • Kline a (-s) M t)
        (Ioi 0) := by
      refine iKm.norm.integrableOn.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
          iKm.aestronglyMeasurable).restrict
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with t ht
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [dyadicKernel, ht.out, ↓reduceIte]
  have hneg_int : IntegrableOn (dyadicKernel a s M) (Iic 0) := by
    have h1 : IntegrableOn (fun t => ((Real.exp (s * t) : ℝ) : ℂ) • Kline a s M t) (Iic 0) := by
      refine iKp.norm.integrableOn.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.smul
          iKp.aestronglyMeasurable).restrict
      · rw [ae_restrict_iff' measurableSet_Iic]
        filter_upwards with t ht
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [mem_Iic.mp ht]))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Iic
    have hnot : ¬ (0 < t) := not_lt.mpr ht.out
    simp only [dyadicKernel, hnot, ↓reduceIte]
  have hKint : Integrable (dyadicKernel a s M) := by
    have := hneg_int.union hpos_int
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hKint, fun t ht => continuousAt_dyadicKernel Hm Hp ha hB hL hLR hW ht, fun ω => ?_⟩
  have hFint : Integrable fun t : ℝ =>
      Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • dyadicKernel a s M t := by
    refine hKint.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
        hKint.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hFint.integrableOn hFint.integrableOn]
  have h1 : (∫ t in Ioi (0 : ℝ), Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • dyadicKernel a s M t) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(((s : ℂ) + (ω : ℂ) * I) * (t : ℂ))) •
        Kline a (-s) M t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [dyadicKernel, ht.out, ↓reduceIte]
    rw [smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 : (∫ t in Iic (0 : ℝ), Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • dyadicKernel a s M t) =
      ∫ t in Iic (0 : ℝ), Complex.exp (((s : ℂ) - (ω : ℂ) * I) * (t : ℂ)) • Kline a s M t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have hnot : ¬ (0 < t) := not_lt.mpr ht.out
    simp only [dyadicKernel, hnot, ↓reduceIte]
    rw [smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hzp : 0 < ((s : ℂ) + (ω : ℂ) * I).re := by simp [hs]
  have hzm : 0 < ((s : ℂ) - (ω : ℂ) * I).re := by simp [hs]
  rw [h1, h2, Hm.laplace_Kline_pos ha hB hL hLR hW hBs hC1 hC2 hzp,
    Hp.laplace_Kline_neg ha hB hL hLR hW hBs hC1 hC2 hzm]
  have hwp : ∀ η : ℝ, ((s : ℂ) + (ω : ℂ) * I - (η : ℂ) * I)⁻¹ =
      ((s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I)⁻¹ := fun η => by congr 1; ring
  have hwm : ∀ η : ℝ, ((s : ℂ) - (ω : ℂ) * I + (η : ℂ) * I)⁻¹ =
      ((s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I)⁻¹ := fun η => by congr 1; ring
  simp_rw [hwp, hwm]
  have hneg : ∀ η : ℝ, M (((-s : ℝ) : ℂ) + (η : ℂ) * I) = M (-(s : ℂ) + (η : ℂ) * I) := fun η => by
    push_cast; rfl
  simp_rw [hneg]
  have hηI : ∀ η : ℝ, ‖(η : ℂ) * I‖ = |η| := fun η => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hbp : ∀ η : ℝ, ‖((s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I)⁻¹‖ ≤
      (1 + (1 + ‖(s : ℂ) - (ω : ℂ) * I‖) / |((s : ℂ) - (ω : ℂ) * I).re|) / (1 + |η|) := by
    intro η
    apply norm_inv_le_aux (by simp; exact hs.ne') (by simp)
    rw [← hηI]
    calc ‖(η : ℂ) * I‖ = ‖((s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I) - ((s : ℂ) - (ω : ℂ) * I)‖ := by
          congr 1; ring
      _ ≤ ‖(s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I‖ + ‖(s : ℂ) - (ω : ℂ) * I‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hbm : ∀ η : ℝ, ‖((s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I)⁻¹‖ ≤
      (1 + (1 + ‖(s : ℂ) + (ω : ℂ) * I‖) / |((s : ℂ) + (ω : ℂ) * I).re|) / (1 + |η|) := by
    intro η
    apply norm_inv_le_aux (by simp; exact hs.ne') (by simp)
    rw [← hηI]
    calc ‖(η : ℂ) * I‖ = ‖((s : ℂ) + (ω : ℂ) * I) - ((s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I)‖ := by
          congr 1; ring
      _ ≤ ‖(s : ℂ) + (ω : ℂ) * I‖ + ‖(s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I‖ := norm_sub_le _ _
  have hcp : Continuous fun η : ℝ => ((s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I)⁻¹ :=
    (continuous_const.add (by fun_prop)).inv₀ (fun η h => by
      have := congrArg Complex.re h; simp at this; linarith)
  have hcm : Continuous fun η : ℝ => ((s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I)⁻¹ :=
    (continuous_const.sub (by fun_prop)).inv₀ (fun η h => by
      have := congrArg Complex.re h; simp at this; linarith)
  have hIp : Integrable fun η : ℝ => ((s : ℂ) + ((η : ℂ) - (ω : ℂ)) * I)⁻¹ • M ((s : ℂ) + η * I) :=
    Hp.integrable_weighted_smul ha hB hBs hcp hbp
  have hIm : Integrable fun η : ℝ =>
      ((s : ℂ) - ((η : ℂ) - (ω : ℂ)) * I)⁻¹ • M (-(s : ℂ) + η * I) := by
    refine (Hm.integrable_weighted_smul ha hB hBs hcm hbm).congr
      (Eventually.of_forall fun η => ?_)
    simp only [Complex.ofReal_neg]
  have hcauchy := strip_cauchy hs hU (fun z hz => hsub z hz) hM (fun z hz => hBd z hz) ω
    (hIp.add hIm)
  rw [integral_add hIp hIm] at hcauchy
  rw [← smul_add, hcauchy, smul_smul]
  have hpi : ((2 * π : ℝ) : ℂ)⁻¹ * (2 * π : ℂ) = 1 := by
    push_cast; field_simp
  rw [hpi, one_smul]

end DyadicContinuity

/-! #### M5b: Identification of `band_inversion` / `dyadic_inversion` kernels with the semigroup -/

section DyadicSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {D_dom : Submodule ℂ E} {T : D_dom →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
variable {ω θ M_sec : ℝ}

/-- Helper: if `K` satisfies the `band_inversion` pointwise & moment bounds and `K =ᵐ[volume] G`
with `G` continuous on `{0}ᶜ`, then `G` inherits the pointwise bound at EVERY `t ≠ 0` and all
exponential moment bounds. -/
lemma transfer_band_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b c_d C Wsum : ℝ} {K G : ℝ → F}
    (hae : K =ᵐ[volume] G) (hGcont : ∀ t : ℝ, t ≠ 0 → ContinuousAt G t)
    (hpt : ∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * Wsum)
    (hWint : Integrable (fun t => Real.exp (b * a * |t|) * ‖K t‖))
    (hWle : ∫ t, Real.exp (b * a * |t|) * ‖K t‖ ≤ C * Wsum)
    (hmom : ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖K t‖) ∧
      ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K t‖ ≤
        C * (q.factorial / ((b - c_d) * a) ^ q) * Wsum) :
    (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖G t‖ ≤ C * Wsum) ∧
    Integrable (fun t => Real.exp (b * a * |t|) * ‖G t‖) ∧
    ∫ t, Real.exp (b * a * |t|) * ‖G t‖ ≤ C * Wsum ∧
    ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖G t‖) ∧
      ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖G t‖ ≤
        C * (q.factorial / ((b - c_d) * a) ^ q) * Wsum := by
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hpt_ae : ∀ᵐ t : ℝ ∂volume, |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * Wsum := by
    filter_upwards [hae_ne] with t ht
    exact hpt t ht
  refine ⟨fun t ht => ?_, ?_, ?_, fun q => ?_⟩
  · have hcw : ContinuousAt (fun τ : ℝ => |τ| * Real.exp (b * a * |τ|)) t :=
      (continuous_abs.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousAt
    exact weighted_norm_le_of_ae_eq_of_continuousAt hae (hGcont t ht) hcw hpt_ae
  · refine hWint.congr ?_
    filter_upwards [hae] with t ht
    rw [ht]
  · have heq : (∫ t, Real.exp (b * a * |t|) * ‖G t‖) = ∫ t, Real.exp (b * a * |t|) * ‖K t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [ht]
    rw [heq]
    exact hWle
  · refine ⟨(hmom q).1.congr ?_, ?_⟩
    · filter_upwards [hae] with t ht
      rw [ht]
    · have heq : (∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖G t‖) =
          ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K t‖ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [ht]
      rw [heq]
      exact (hmom q).2

/-- **M5 (Pointwise identification of `dyadicKernel` with `semigroupKernelOp`, and full
`band_inversion` bounds on `semigroupKernelOp`)**: if the operator-valued resolvent `R` of a
sectorial operator `T` satisfies both the M3 spectral hypotheses and the strip/band hypotheses of
`Dyadic.band_inversion`, then:
1. the explicit continuous-on-`{0}ᶜ` dyadic kernel `dyadicKernel a (b * a) R` equals
   `semigroupKernelOp R ω θ c₀ r₀ lam P` **at every `t ≠ 0`** (`S(t)(1 - Π)` for `t > 0` and
   `-∑ j, e^{lam j * t} P j` for `t < 0`);
2. any black-box kernel `K` with Fourier transform `R(ω'i)` agrees with `semigroupKernelOp` a.e.;
3. `semigroupKernelOp` itself satisfies the exact pointwise bound (at EVERY `t ≠ 0`) and all
   weighted `L¹` time moment bounds of `Dyadic.band_inversion`! -/
theorem band_inversion_ident_semigroup_op :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {D_dom : Submodule ℂ E} {T : D_dom →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
        {ω θ M_sec : ℝ} (hS : IsSectorial T U R ω θ M_sec)
        {c₀ : ℂ} {r₀ c : ℝ} (_ : 0 < r₀) (_ : sphere c₀ r₀ ⊆ U)
        (_ : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (_ : 0 < c)
        {ι : Type*} [Fintype ι] {lam : ι → ℝ} (_ : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
        (_ : rieszP R c₀ r₀ = ∑ j, P j)
        (_ : ∀ j (x : E), ∃ h : P j x ∈ D_dom, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
        {a b c_d Bd : ℝ} {B L : ℕ → ℝ} {U_s : Set ℂ}
        (_ : 0 < a) (_ : 0 < c_d) (_ : c_d < b) (_ : ∀ j, 0 ≤ B j) (_ : ∀ j, 0 < L j)
        (_ : ∀ j, L j ≤ rad a j) (_ : Summable (bandWeight a B L))
        (_ : IsOpen U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_s)
        (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
        (_ : DifferentiableOn ℂ R U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → ‖R z‖ ≤ Bd)
        (_ : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω' ∈ band a j,
          ‖R (σ + ω' * I)‖ ≤ B j ∧ ‖deriv R (σ + ω' * I)‖ ≤ B j / L j ∧
          ‖deriv (deriv R) (σ + ω' * I)‖ ≤ B j / L j ^ 2),
        let K_semi := semigroupKernelOp R ω θ c₀ r₀ lam P
        (∀ t : ℝ, t ≠ 0 → dyadicKernel a (b * a) R t = K_semi t) ∧
        (∀ t : ℝ, t ≠ 0 →
          |t| * Real.exp (b * a * |t|) * ‖K_semi t‖ ≤ C * ∑' j, bandWeight a B L j) ∧
        Integrable (fun t => Real.exp (b * a * |t|) * ‖K_semi t‖) ∧
        ∫ t, Real.exp (b * a * |t|) * ‖K_semi t‖ ≤ C * ∑' j, bandWeight a B L j ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖ ≤
            C * (q.factorial / ((b - c_d) * a) ^ q) * ∑' j, bandWeight a B L j := by
  obtain ⟨C, hC, hband_inv⟩ := band_inversion
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ D_dom T U R ω θ M_sec hS c₀ r₀ c hr₀ hcirc hspec hc ι _ lam hlam P hsum heig
    a b c_d Bd B L U_s ha hcd hcb hB hL hLR hW hUs hsub_s hsub_U hRdiff hBd hband
  have hb : 0 < b := lt_trans hcd hcb
  have himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U := fun ω' =>
    hsub_U ((ω' : ℂ) * I) (by simp; positivity)
  -- Explicit continuous dyadic kernel matches `semigroupKernelOp` at every `t ≠ 0`
  obtain ⟨hDint, hDcont, hDF⟩ :=
    dyadicKernel_spec ha hb hB hL hLR hW hUs hsub_s hRdiff hBd hband
  obtain ⟨_, hpos, hneg⟩ :=
    kernel_ident_op_of_eigen hS hr₀ hcirc hspec hc himag hlam hsum heig hDint hDF
  have hpt_eq : ∀ t : ℝ, t ≠ 0 →
      dyadicKernel a (b * a) R t = semigroupKernelOp R ω θ c₀ r₀ lam P t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [hneg t hlt (hDcont t ht), semigroupKernelOp_neg R ω θ c₀ r₀ lam P hlt]
    · rw [hpos t hgt (hDcont t ht), semigroupKernelOp_pos R ω θ c₀ r₀ lam P hgt]
  -- Black-box `band_inversion` kernel agrees a.e. with `semigroupKernelOp` and transfers bounds
  obtain ⟨K, hKint, hKF, hKpt, hKWint, hKWle, hKmom⟩ :=
    hband_inv ha hcd hcb hB hL hLR hW hUs hsub_s hRdiff hBd hband
  obtain ⟨hae, _, _⟩ :=
    kernel_ident_op_of_eigen hS hr₀ hcirc hspec hc himag hlam hsum heig hKint hKF
  have htrans := transfer_band_bounds hae
    (fun t ht => continuousAt_semigroupKernelOp hS c₀ r₀ lam P ht) hKpt hKWint hKWle hKmom
  exact ⟨hpt_eq, htrans⟩

/-- **M5 (Identification of `Dyadic.dyadic_inversion` with the two-sided semigroup kernel,
operator-valued)**: specialization of `band_inversion_ident_semigroup_op` to `L j = rad a j` and
`B j = D * A j` (`Dyadic.dyadic_inversion`). -/
theorem dyadic_inversion_ident_semigroup_op :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {D_dom : Submodule ℂ E} {T : D_dom →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
        {ω θ M_sec : ℝ} (hS : IsSectorial T U R ω θ M_sec)
        {c₀ : ℂ} {r₀ c : ℝ} (_ : 0 < r₀) (_ : sphere c₀ r₀ ⊆ U)
        (_ : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (_ : 0 < c)
        {ι : Type*} [Fintype ι] {lam : ι → ℝ} (_ : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
        (_ : rieszP R c₀ r₀ = ∑ j, P j)
        (_ : ∀ j (x : E), ∃ h : P j x ∈ D_dom, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
        {a b c_d D Bd : ℝ} {A : ℕ → ℝ} {U_s : Set ℂ}
        (_ : 0 < a) (_ : 0 < c_d) (_ : c_d < b) (_ : 0 ≤ D) (_ : ∀ j, 0 ≤ A j) (_ : Summable A)
        (_ : IsOpen U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_s)
        (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
        (_ : DifferentiableOn ℂ R U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → ‖R z‖ ≤ Bd)
        (_ : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω' ∈ band a j,
          ‖R (σ + ω' * I)‖ ≤ D * A j ∧ ‖deriv R (σ + ω' * I)‖ ≤ D * A j / rad a j ∧
          ‖deriv (deriv R) (σ + ω' * I)‖ ≤ D * A j / rad a j ^ 2),
        let K_semi := semigroupKernelOp R ω θ c₀ r₀ lam P
        (∀ t : ℝ, t ≠ 0 → dyadicKernel a (b * a) R t = K_semi t) ∧
        (∀ t : ℝ, t ≠ 0 →
          |t| * Real.exp (b * a * |t|) * ‖K_semi t‖ ≤ C * D * ∑' j, A j) ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖ ≤
            C * (q.factorial / ((b - c_d) * a) ^ q) * D * ∑' j, A j := by
  obtain ⟨C, hC, hmain⟩ := band_inversion_ident_semigroup_op
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ D_dom T U R ω θ M_sec hS c₀ r₀ c hr₀ hcirc hspec hc ι _ lam hlam P hsum heig
    a b c_d D Bd A U_s ha hcd hcb hD hA hAs hUs hsub_s hsub_U hRdiff hBd hband
  have hw : bandWeight a (fun j => D * A j) (rad a) = fun j => D * A j := by
    ext j; unfold bandWeight; rw [div_self (rad_pos ha j).ne', mul_one]
  have hsumW : ∑' j, bandWeight a (fun j => D * A j) (rad a) j = D * ∑' j, A j := by
    rw [hw, tsum_mul_left]
  obtain ⟨hpt_eq, hpt_bd, _, _, hmom⟩ :=
    hmain hS hr₀ hcirc hspec hc hlam hsum heig ha hcd hcb
      (fun j => mul_nonneg hD (hA j)) (rad_pos ha) (fun _ => le_rfl)
      (by rw [hw]; exact hAs.mul_left D) hUs hsub_s hsub_U hRdiff hBd hband
  refine ⟨hpt_eq, fun t ht => ?_, fun q => ⟨(hmom q).1, ?_⟩⟩
  · have h := hpt_bd t ht; rw [hsumW] at h; linarith
  · have h := (hmom q).2; rw [hsumW] at h; linarith

/-- **M5 (Identification of `Dyadic.dyadic_inversion` with the two-sided semigroup kernel,
vector-valued `M(z) = R(z) x`)**: if `M(z) = R(z) x` satisfies the hypotheses of `dyadic_inversion`,
then the explicit dyadic kernel `dyadicKernel a (b * a) (fun z => R z x)` equals
`semigroupKernel R ω θ c₀ r₀ lam P x` at **every `t ≠ 0`**, and `semigroupKernel` inherits the
pointwise and exponential time moment bounds of `dyadic_inversion`. -/
theorem dyadic_inversion_ident_semigroup :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {D_dom : Submodule ℂ E} {T : D_dom →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
        {ω θ M_sec : ℝ} (hS : IsSectorial T U R ω θ M_sec)
        {c₀ : ℂ} {r₀ c : ℝ} (_ : 0 < r₀) (_ : sphere c₀ r₀ ⊆ U)
        (_ : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (_ : 0 < c)
        {ι : Type*} [Fintype ι] {lam : ι → ℝ} (_ : ∀ j, 0 < lam j) {P : ι → E →L[ℂ] E}
        (_ : rieszP R c₀ r₀ = ∑ j, P j)
        (_ : ∀ j (x : E), ∃ h : P j x ∈ D_dom, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
        (x : E) {a b c_d D Bd : ℝ} {A : ℕ → ℝ} {U_s : Set ℂ}
        (_ : 0 < a) (_ : 0 < c_d) (_ : c_d < b) (_ : 0 ≤ D) (_ : ∀ j, 0 ≤ A j) (_ : Summable A)
        (_ : IsOpen U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_s)
        (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
        (_ : DifferentiableOn ℂ (fun z => R z x) U_s)
        (_ : ∀ z : ℂ, |z.re| ≤ b * a → ‖R z x‖ ≤ Bd)
        (_ : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω' ∈ band a j,
          ‖R (σ + ω' * I) x‖ ≤ D * A j ∧
          ‖deriv (fun z => R z x) (σ + ω' * I)‖ ≤ D * A j / rad a j ∧
          ‖deriv (deriv (fun z => R z x)) (σ + ω' * I)‖ ≤ D * A j / rad a j ^ 2),
        let K_semi := semigroupKernel R ω θ c₀ r₀ lam P x
        (∀ t : ℝ, t ≠ 0 → dyadicKernel a (b * a) (fun z => R z x) t = K_semi t) ∧
        (∀ t : ℝ, t ≠ 0 →
          |t| * Real.exp (b * a * |t|) * ‖K_semi t‖ ≤ C * D * ∑' j, A j) ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_semi t‖ ≤
            C * (q.factorial / ((b - c_d) * a) ^ q) * D * ∑' j, A j := by
  obtain ⟨C, hC, hband_inv⟩ := band_inversion
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ D_dom T U R ω θ M_sec hS c₀ r₀ c hr₀ hcirc hspec hc ι _ lam hlam P hsum heig
    x a b c_d D Bd A U_s ha hcd hcb hD hA hAs hUs hsub_s hsub_U hRdiff hBd hband
  have hb : 0 < b := lt_trans hcd hcb
  have himag : ∀ ω' : ℝ, (ω' : ℂ) * I ∈ U := fun ω' =>
    hsub_U ((ω' : ℂ) * I) (by simp; positivity)
  have hw : bandWeight a (fun j => D * A j) (rad a) = fun j => D * A j := by
    ext j; unfold bandWeight; rw [div_self (rad_pos ha j).ne', mul_one]
  have hsumW : ∑' j, bandWeight a (fun j => D * A j) (rad a) j = D * ∑' j, A j := by
    rw [hw, tsum_mul_left]
  have hWsum : Summable (bandWeight a (fun j => D * A j) (rad a)) := by
    rw [hw]; exact hAs.mul_left D
  obtain ⟨hDint, hDcont, hDF⟩ :=
    dyadicKernel_spec ha hb (fun j => mul_nonneg hD (hA j)) (rad_pos ha) (fun _ => le_rfl)
      hWsum hUs hsub_s hRdiff hBd hband
  obtain ⟨_, hpos, hneg⟩ :=
    kernel_ident_of_eigen hS hr₀ hcirc hspec hc himag hlam hsum heig x hDint hDF
  have hpt_eq : ∀ t : ℝ, t ≠ 0 →
      dyadicKernel a (b * a) (fun z => R z x) t = semigroupKernel R ω θ c₀ r₀ lam P x t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [hneg t hlt (hDcont t ht), semigroupKernel_neg R ω θ c₀ r₀ lam P x hlt]
    · rw [hpos t hgt (hDcont t ht), semigroupKernel_pos R ω θ c₀ r₀ lam P x hgt]
  obtain ⟨K, hKint, hKF, hKpt, hKWint, hKWle, hKmom⟩ :=
    hband_inv ha hcd hcb (fun j => mul_nonneg hD (hA j)) (rad_pos ha) (fun _ => le_rfl)
      hWsum hUs hsub_s hRdiff hBd hband
  obtain ⟨hae, _, _⟩ :=
    kernel_ident_of_eigen hS hr₀ hcirc hspec hc himag hlam hsum heig x hKint hKF
  obtain ⟨hGpt, _, _, hGmom⟩ := transfer_band_bounds hae
    (fun t ht => continuousAt_semigroupKernel hS c₀ r₀ lam P x ht) hKpt hKWint hKWle hKmom
  refine ⟨hpt_eq, fun t ht => ?_, fun q => ⟨(hGmom q).1, ?_⟩⟩
  · have h := hGpt t ht; rw [hsumW] at h; linarith
  · have h := (hGmom q).2; rw [hsumW] at h; linarith

/-- **M5 (Reduced kernel `K_Q` identification with `band_inversion` — Corollary
`frozenallv4:kernel` and Lemma `uc8:laplace`)**: if the reduced resolvent `R_Q(z) = reducedRes R c₀ r₀ z`
satisfies the hypotheses of `Dyadic.band_inversion` (as in Corollary `frozenallv4:kernel` with
`B_j = N(a) R_j^{-3/4}`, `L_j = R_j^{3/4}`), then the explicit dyadic kernel `dyadicKernel a (b * a) R_Q`
equals `causalKernelOp R ω θ c₀ r₀` (`S(t)(1 - Π)` for `t > 0`, `0` for `t < 0`) at **every
`t ≠ 0`**, and `causalKernelOp` satisfies all pointwise and exponential moment bounds of
`band_inversion`. -/
theorem band_inversion_ident_stable_op :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {D_dom : Submodule ℂ E} {T : D_dom →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
        {ω θ M_sec : ℝ} (hS : IsSectorial T U R ω θ M_sec)
        {c₀ : ℂ} {r₀ c : ℝ} (_ : 0 < r₀) (_ : sphere c₀ r₀ ⊆ U)
        (_ : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (_ : 0 < c)
        {a b c_d Bd : ℝ} {B L : ℕ → ℝ} {U_s : Set ℂ}
        (_ : 0 < a) (_ : 0 < c_d) (_ : c_d < b) (_ : ∀ j, 0 ≤ B j) (_ : ∀ j, 0 < L j)
        (_ : ∀ j, L j ≤ rad a j) (_ : Summable (bandWeight a B L))
        (_ : IsOpen U_s) (_ : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U_s)
        (_ : DifferentiableOn ℂ (reducedRes R c₀ r₀) U_s)
        (_ : ∀ z : ℂ, |z.re| ≤ b * a → ‖reducedRes R c₀ r₀ z‖ ≤ Bd)
        (_ : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω' ∈ band a j,
          ‖reducedRes R c₀ r₀ (σ + ω' * I)‖ ≤ B j ∧
          ‖deriv (reducedRes R c₀ r₀) (σ + ω' * I)‖ ≤ B j / L j ∧
          ‖deriv (deriv (reducedRes R c₀ r₀)) (σ + ω' * I)‖ ≤ B j / L j ^ 2),
        let K_Q := causalKernelOp R ω θ c₀ r₀
        (∀ t : ℝ, t ≠ 0 → dyadicKernel a (b * a) (reducedRes R c₀ r₀) t = K_Q t) ∧
        (∀ t : ℝ, t ≠ 0 →
          |t| * Real.exp (b * a * |t|) * ‖K_Q t‖ ≤ C * ∑' j, bandWeight a B L j) ∧
        Integrable (fun t => Real.exp (b * a * |t|) * ‖K_Q t‖) ∧
        ∫ t, Real.exp (b * a * |t|) * ‖K_Q t‖ ≤ C * ∑' j, bandWeight a B L j ∧
        ∀ q : ℕ, Integrable (fun t => |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_Q t‖) ∧
          ∫ t, |t| ^ q * Real.exp (c_d * a * |t|) * ‖K_Q t‖ ≤
            C * (q.factorial / ((b - c_d) * a) ^ q) * ∑' j, bandWeight a B L j := by
  obtain ⟨C, hC, hband_inv⟩ := band_inversion
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ D_dom T U R ω θ M_sec hS c₀ r₀ c hr₀ hcirc hspec hc
    a b c_d Bd B L U_s ha hcd hcb hB hL hLR hW hUs hsub_s hRdiff hBd hband
  have hb : 0 < b := lt_trans hcd hcb
  obtain ⟨hDint, hDcont, hDF⟩ :=
    dyadicKernel_spec ha hb hB hL hLR hW hUs hsub_s hRdiff hBd hband
  obtain ⟨_, hpos, hneg⟩ :=
    stable_kernel_ident_op hS hr₀ hcirc hspec hc hDint hDF
  have hpt_eq : ∀ t : ℝ, t ≠ 0 →
      dyadicKernel a (b * a) (reducedRes R c₀ r₀) t = causalKernelOp R ω θ c₀ r₀ t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [hneg t hlt (hDcont t ht), causalKernelOp_nonpos R ω θ c₀ r₀ (le_of_lt hlt)]
    · rw [hpos t hgt (hDcont t ht), causalKernelOp_pos R ω θ c₀ r₀ hgt]
  obtain ⟨K, hKint, hKF, hKpt, hKWint, hKWle, hKmom⟩ :=
    hband_inv ha hcd hcb hB hL hLR hW hUs hsub_s hRdiff hBd hband
  obtain ⟨hae, _, _⟩ := stable_kernel_ident_op hS hr₀ hcirc hspec hc hKint hKF
  have htrans := transfer_band_bounds hae
    (fun t ht => continuousAt_causalKernelOp hS c₀ r₀ ht) hKpt hKWint hKWle hKmom
  exact ⟨hpt_eq, htrans⟩

end DyadicSemigroup

end M5

end ThermoBlowup.KernelIdent
