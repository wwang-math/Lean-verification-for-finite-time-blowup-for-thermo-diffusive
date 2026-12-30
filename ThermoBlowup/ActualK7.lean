/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A, File 7: Outer Own-Pole Dilation, Uniform Gaussian Moments,
# Diagonal Connections, and Full Physical Outer Rows & Projections
(`outerdiagv4:inverse`, `outerdiagv4:moments`, `outerdiagv4:theorem`, `outerdiagv4:fullrows`)

Lifts all four results of Section `outerdiagv4` (`paper.txt` lines 18515–18878) to unconditional
constructed-family headline theorems (`hF : ColdFamily K K'`) instantiated on the canonical named
objects `Actual.Rown1/2/F`, `Actual.RownD1/2/F`, `Actual.gamma1/2/F`, `Actual.burnOp`, and Track R's
`Canon.Phi1/2/F`, `Canon.Phi1dom/2dom/Fdom`, `Canon.ell1/2/F`, `Canon.ell1dom/2dom/Fdom`,
`Canon.riesz1/2/F`, `Canon.Pi1/2/F`, `Canon.Pb`, `Canon.a`:

1. **Section 1 (`outerdiagv4_inverse_actual`, Lemma `outerdiagv4:inverse`)**:
   Defines the named bounded extensions `Actual.RownD1`, `Actual.RownD2`, `Actual.RownDF` of
   `Actual.Rown_j ∘ D` via `Actual.opDilCLM` with exact characterization and uniqueness on
   `(ouDomain ha)²`; proves the source bounds `‖Rown1 ∘ Cr‖ + ‖Rown2 ∘ Cr‖ ≤ N(a)`,
   `‖RownF ∘ Cr‖ ≤ N(a) / Pb`, and the right dilation bounds `‖RownD1‖ + ‖RownD2‖ ≤ N(a) * Pb`,
   `‖RownDF‖ ≤ N(a)` via the adjoint graph estimate `rown_adjoint_dilation_at`.
2. **Section 2 (`outerdiagv4_moments_actual`, Lemma `outerdiagv4:moments`)**:
   Proves uniform Dirichlet form bounds for outer eigenfunctions, classical real ODEs on `Ioi 0`,
   the polynomial physical tail envelope via `HotFuelFamily.hot_fuel_profile_family (Astar := 10)`
   and `Wave2.outerdiagv4_physical_tail`, and uniform Gaussian moments of EVERY order `k : ℕ`:
   `‖(1 + x)^k Φ_j‖_{X²} ≤ N_k(a) n_j` (`j = 1, 2, f`) with a single `k`-independent `β_min`.
3. **Section 3 (`outerdiagv4_theorem_actual`, Theorem `outerdiagv4:theorem`)**:
   Defines the named real diagonal connections `Actual.gamma1`, `Actual.gamma2`, `Actual.gammaF`
   (`γ_j = ℓ_j Φ̇_j`), bounds the complementary column derivatives `W_j = (I - Π_j) Φ̇_j` directly
   via `ActualK6.left_action_profile_bundle` + `rown_adjoint_dilation_at` + `ActualK6a.rown_star_comm`,
   and proves `‖γ₁‖ + ‖γ₂‖ ≤ N(a) Pb`, `‖γ_f‖ ≤ N(a)`, `‖Φ̇_j‖_{X²} ≤ N(a) Pb n_j` (`j = 1, 2`),
   `‖Φ̇_f‖_{X²} ≤ N(a) n_f`.
4. **Section 4 (`outerdiagv4_fullrows_actual`, Corollary `outerdiagv4:fullrows`)**:
   Combines `outerrowsv4_derivative_actual`, `outerdiagv4_theorem_actual`, and `Hc1.hm_j.hdiff_cancel`
   / `hdiff_proj` to prove `n_j ‖ℓ̇_j‖ + ‖Π̇_j‖ ≤ N(a) Pb` (`j = 1, 2`) and
   `n_f ‖ℓ̇_f‖ + ‖Π̇_f‖ ≤ N(a)`.
-/
import ThermoBlowup.ActualK6
import ThermoBlowup.ActualK1

open MeasureTheory Set Filter Topology Metric Complex Real
open ThermoBlowup ThermoBlowup.Canon ThermoBlowup.Wave2
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Actual

/-! ### Elementary Hilbert-Product Norm Helpers on `H2 a` -/

section HilbHelpers

lemma prod_norm_le_hilbNorm {a : ℝ} (v : H2 a) : ‖v‖ ≤ hilbNorm v := by
  rw [Prod.norm_def]; unfold hilbNorm hilbNormSq
  refine max_le ?_ ?_
  · rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith only [sq_nonneg ‖v.2‖]
  · rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith only [sq_nonneg ‖v.1‖]

lemma hilbNorm_le_sqrt_two_mul_norm {a : ℝ} (v : H2 a) : hilbNorm v ≤ Real.sqrt 2 * ‖v‖ := by
  unfold hilbNorm hilbNormSq
  have h1 : ‖v.1‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  have h2 : ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
  calc Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)
      ≤ Real.sqrt (2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith only [h1, h2])
    _ = Real.sqrt 2 * ‖v‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg v)]

lemma hilbNorm_smul {a : ℝ} (c : ℂ) (v : H2 a) : hilbNorm (c • v) = ‖c‖ * hilbNorm v := by
  unfold hilbNorm hilbNormSq
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

lemma hilbNorm_add_le {a : ℝ} (u v : H2 a) : hilbNorm (u + v) ≤ hilbNorm u + hilbNorm v := by
  unfold hilbNorm hilbNormSq
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ ≤
      Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
  have h1 : ‖(u + v).1‖ ^ 2 ≤ (‖u.1‖ + ‖v.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.1 v.1) 2
  have h2 : ‖(u + v).2‖ ^ 2 ≤ (‖u.2‖ + ‖v.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.2 v.2) 2
  have hsq : (Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) + Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) ^ 2 =
      (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) + (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) +
      2 * (Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) * Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  nlinarith only [h1, h2, hcs, hsq]

lemma norm_hilbInner_le {a : ℝ} (u v : H2 a) :
    ‖inner ℂ u.1 v.1 + inner ℂ u.2 v.2‖ ≤ hilbNorm u * hilbNorm v := by
  have hcs : ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ ≤ hilbNorm u * hilbNorm v := by
    unfold hilbNorm hilbNormSq
    rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]
  exact (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm u.1 v.1) (norm_inner_le_norm u.2 v.2)).trans hcs)

end HilbHelpers

/-! ### Section 1: Named Extensions `Actual.RownD1/2/F`, Adjoint Dilation Graph, and `outerdiagv4_inverse_actual` (`outerdiagv4:inverse`) -/

section OuterDiagInverseActual

variable (K K' : ℝ → ℝ → ℝ)

/-- Total bounded extension of `T ∘ (-dilProd ha)` from `(ouDomain ha)²` to `H2 a` (equals the
unique continuous linear extension whenever one exists, and `0` otherwise). -/
noncomputable def opDilCLM {a : ℝ} (ha : 0 < a) (T : H2 a →L[ℂ] H2 a) : H2 a →L[ℂ] H2 a := by
  classical
  exact if h : ∃ S : H2 a →L[ℂ] H2 a, ∀ u : (ouDomain ha).prod (ouDomain ha),
      S (u : H2 a) = T (-dilProd ha u) then h.choose else 0

/-- Canonical bounded extension of `𝓡₁ ∘ D` on `X_β²`. -/
noncomputable def RownD1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  opDilCLM ha (Actual.Rown1 K K' ν β hν1 hν2 ha)

/-- Canonical bounded extension of `𝓡₂ ∘ D` on `X_β²`. -/
noncomputable def RownD2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  opDilCLM ha (Actual.Rown2 K K' ν β hν1 hν2 ha)

/-- Canonical bounded extension of `𝓡_f ∘ D` on `X_β²`. -/
noncomputable def RownDF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  opDilCLM ha (Actual.RownF K K' ν β hν1 hν2 ha ρ_f)

variable {K K'}

/-- **Characterization and uniqueness of `opDilCLM`**: whenever a bounded extension `S₀` of
`T ∘ (-dilProd ha)` exists on `(ouDomain ha)²`, `opDilCLM ha T` equals `S₀` and is the unique
continuous linear operator agreeing with `T ∘ (-dilProd ha)` on `(ouDomain ha)²`. -/
lemma opDilCLM_spec_and_unique {a : ℝ} (ha : 0 < a) {T S₀ : H2 a →L[ℂ] H2 a}
    (hS₀ : ∀ u : (ouDomain ha).prod (ouDomain ha), S₀ (u : H2 a) = T (-dilProd ha u)) :
    opDilCLM ha T = S₀ ∧
    (∀ u : (ouDomain ha).prod (ouDomain ha), opDilCLM ha T (u : H2 a) = T (-dilProd ha u)) ∧
    (∀ S : H2 a →L[ℂ] H2 a,
      (∀ u : (ouDomain ha).prod (ouDomain ha), S (u : H2 a) = T (-dilProd ha u)) →
      S = opDilCLM ha T) := by
  classical
  have hdense : Dense (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (H2 a)) : Set (H2 a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.ouDomain_dense ha) (SemigroupReal.ouDomain_dense ha)
  have huniq : ∀ S₁ S₂ : H2 a →L[ℂ] H2 a,
      (∀ u : (ouDomain ha).prod (ouDomain ha), S₁ (u : H2 a) = S₂ (u : H2 a)) → S₁ = S₂ := fun S₁ S₂ h =>
    ContinuousLinearMap.ext fun g =>
      congrFun (Continuous.ext_on hdense S₁.continuous S₂.continuous fun x hx => h ⟨x, hx⟩) g
  have hex : ∃ S : H2 a →L[ℂ] H2 a, ∀ u : (ouDomain ha).prod (ouDomain ha),
      S (u : H2 a) = T (-dilProd ha u) := ⟨S₀, hS₀⟩
  have hspec : ∀ u : (ouDomain ha).prod (ouDomain ha), opDilCLM ha T (u : H2 a) = T (-dilProd ha u) := by
    unfold opDilCLM; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  have heq : opDilCLM ha T = S₀ := huniq _ _ fun u => (hspec u).trans (hS₀ u).symm
  exact ⟨heq, hspec, fun S hS => huniq S _ fun u => (hS u).trans (hspec u).symm⟩

set_option maxHeartbeats 1200000 in
/-- Point-level adjoint dilation graph bound for any own-pole reduced inverse `T` satisfying the left
inverse identity `T (Canon.L u - lam • u) = u - P u` on `(ouDomain ha)²`:
1. For every `h : H2 a`, both components of `prodAdjoint T h` belong to `ouDomain ha` and obey
   `‖D* (prodAdjoint T h).1‖ + ‖D* (prodAdjoint T h).2‖ ≤ M_gr * ‖h‖`;
2. Consequently `opDilCLM ha T` extends `T ∘ (-dilProd ha)` to `H2 a` with `‖opDilCLM ha T‖ ≤ 2 * M_gr`.
Reused in Section 3 (`outerdiagv4_theorem_actual`). -/
lemma rown_adjoint_dilation_at {ν β lam Ps Cq_m : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a K K' ν β) (ha800 : 800 ≤ Canon.a K K' ν β)
    (hc_prof : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hPs0 : 0 < Ps) (hCq0 : 0 ≤ Cq_m) (hμ1 : |(Canon.prof K K' ν β).μ| ≤ 1)
    (hE_le : ∀ x, 0 < x → (Canon.prof K K' ν β).E x ≤ Ps ^ 2)
    (hF_le : ∀ x, 0 < x → (Canon.prof K K' ν β).F x ^ 2 ≤
      (100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Ps) ^ 2 * (Canon.prof K K' ν β).E x)
    (T P : H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β))
    (hleft : ∀ u : (ouDomain ha).prod (ouDomain ha),
      T (Canon.L K K' ν β hν1 hν2.le ha u - (lam : ℂ) • (u : H2 (Canon.a K K' ν β))) =
        (u : H2 (Canon.a K K' ν β)) - P (u : H2 (Canon.a K K' ν β))) :
    let a := Canon.a K K' ν β
    let Cr : XSpace a →L[ℂ] H2 a := Actual.burnOp K K' ν β
    let M_gr : ℝ := 32 * ‖T‖ + 28 / a *
      ((|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * ‖T.comp Cr‖)
    (∀ h : H2 a,
      ∃ (hp1 : (prodAdjoint T h).1 ∈ ouDomain ha) (hp2 : (prodAdjoint T h).2 ∈ ouDomain ha),
        ‖DstarOp ha ⟨(prodAdjoint T h).1, hp1⟩‖ + ‖DstarOp ha ⟨(prodAdjoint T h).2, hp2⟩‖ ≤
          M_gr * ‖h‖) ∧
    (∀ u : (ouDomain ha).prod (ouDomain ha), opDilCLM ha T (u : H2 a) = T (-dilProd ha u)) ∧
    ‖opDilCLM ha T‖ ≤ 2 * M_gr := by
  intro a Cr M_gr
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  let Pr := Canon.prof K K' ν β
  have hCr_eq : Cr = R10.burnSource ν Pr := burnOp_eq_canon_burnSource hc_prof
  -- Bounded multipliers `SE` (norm `≤ Ps`) and `SF` (norm `≤ cF = 100 (1 + Cq_m) (a+1)^7 Ps`)
  let cF : ℝ := 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps
  have hcF0 : 0 ≤ cF := by dsimp only [cF]; positivity
  have hE_pos : ∀ x : ℝ, 0 < Pr.E x := fun x => by
    rw [hc_prof.1]; unfold profE; exact Real.exp_pos _
  have hSE_bd : ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a)‖ ≤ Ps := by
    let SE_cut : Mult := ⟨fun x => if 0 < x then Real.sqrt (Pr.E x) else 0,
      Measurable.ite measurableSet_Ioi (Real.continuous_sqrt.measurable.comp Pr.hE) measurable_const,
      Ps, hPs0.le, fun x => by
        split_ifs with hx
        · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hPs0.le]; exact hE_le x hx
        · rw [abs_zero]; exact hPs0.le⟩
    have heq : (Pr.SE.op : XSpace a →L[ℂ] XSpace a) = SE_cut.op := by
      refine ContinuousLinearMap.ext fun u => Lp.ext ?_
      filter_upwards [Pr.SE.op_ae (μ := ouMeasure a) u, SE_cut.op_ae (μ := ouMeasure a) u,
        ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x h1 h2 hx
      rw [h1, h2]; simp [SE_cut, CoupledProfile.SE, hx]
    rw [heq]; exact SE_cut.norm_op_le
  let SF : Mult := ⟨fun x => if 0 < x then Pr.F x / Real.sqrt (Pr.E x) else 0,
    Measurable.ite measurableSet_Ioi (Pr.hF.div (Real.continuous_sqrt.measurable.comp Pr.hE)) measurable_const,
    cF, hcF0, fun x => by
      split_ifs with hx
      · have hsq_le : (Pr.F x / Real.sqrt (Pr.E x)) ^ 2 ≤ cF ^ 2 := by
          rw [div_pow, Real.sq_sqrt (hE_pos x).le, div_le_iff₀ (hE_pos x)]
          exact hF_le x hx
        rw [← sq_abs] at hsq_le
        exact le_of_pow_le_pow_left₀ two_ne_zero hcF0 hsq_le
      · rw [abs_zero]; exact hcF0⟩
  have hSF_bd : ‖(SF.op : XSpace a →L[ℂ] XSpace a)‖ ≤ cF := SF.norm_op_le
  have hBm_eq : ∀ u : XSpace a, (Pr.Bm.op : XSpace a →L[ℂ] XSpace a) u = -(SF.op (Pr.SE.op u)) := fun u => by
    apply Lp.ext
    filter_upwards [Pr.Bm.op_ae (μ := ouMeasure a) u,
      SF.op_ae (μ := ouMeasure a) (Pr.SE.op u), Pr.SE.op_ae (μ := ouMeasure a) u,
      Lp.coeFn_neg (SF.op (Pr.SE.op u)),
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x h1 h2 h3 h4 hx
    rw [h1, h4, Pi.neg_apply, h2, h3]
    change (-(Pr.F x) : ℂ) * u x = -(((if 0 < x then Pr.F x / Real.sqrt (Pr.E x) else 0 : ℝ) : ℂ) *
      (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * u x))
    rw [show (if 0 < x then Pr.F x / Real.sqrt (Pr.E x) else 0) = Pr.F x / Real.sqrt (Pr.E x) from by simp [hx],
      ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hE_pos x)).ne']
    ring
  have hRm_eq : ∀ u : XSpace a, ((Pr.Rm hν0).op : XSpace a →L[ℂ] XSpace a) u =
      ((ν⁻¹ : ℝ) : ℂ) • SF.op (Pr.SE.op u) := fun u => by
    apply Lp.ext
    filter_upwards [(Pr.Rm hν0).op_ae (μ := ouMeasure a) u,
      SF.op_ae (μ := ouMeasure a) (Pr.SE.op u), Pr.SE.op_ae (μ := ouMeasure a) u,
      Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (SF.op (Pr.SE.op u)),
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x h1 h2 h3 h4 hx
    rw [h1, h4, Pi.smul_apply, h2, h3, smul_eq_mul]
    change ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * u x = ((ν⁻¹ : ℝ) : ℂ) *
      (((if 0 < x then Pr.F x / Real.sqrt (Pr.E x) else 0 : ℝ) : ℂ) *
        (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * u x))
    rw [show (if 0 < x then Pr.F x / Real.sqrt (Pr.E x) else 0) = Pr.F x / Real.sqrt (Pr.E x) from by simp [hx],
      ← mul_assoc (((Pr.F x / Real.sqrt (Pr.E x) : ℝ) : ℂ)), ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hE_pos x)).ne']
    push_cast; ring
  -- Adjoint operators `Tadj`, `Padj`, and burning adjoint `gBurn`
  let Tadj := prodAdjoint T
  let Padj := prodAdjoint P
  let B : XSpace a →L[ℂ] H2 a := T.comp Cr
  let fst := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let snd := ContinuousLinearMap.snd ℂ (XSpace a) (XSpace a)
  let B1 : XSpace a →L[ℂ] XSpace a := fst.comp B
  let B2 : XSpace a →L[ℂ] XSpace a := snd.comp B
  let gBurn : H2 a →L[ℂ] XSpace a :=
    (ContinuousLinearMap.adjoint B1).comp fst + (ContinuousLinearMap.adjoint B2).comp snd
  have hgBurn_eq : ∀ h : H2 a,
      (Pr.SE.op : XSpace a →L[ℂ] XSpace a) (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2) = gBurn h := fun h => by
    apply ext_inner_left ℂ; intro w
    rw [← mult_inner_symm Pr.SE w, inner_add_right, inner_neg_right, inner_smul_right]
    have h1 : inner ℂ (Pr.SE.op w) (Tadj h).1 = -inner ℂ (-(Pr.SE.op w)) (Tadj h).1 := by
      rw [inner_neg_left, neg_neg]
    have h2 : ((ν⁻¹ : ℝ) : ℂ) * inner ℂ (Pr.SE.op w) (Tadj h).2 =
        inner ℂ ((ν : ℂ)⁻¹ • Pr.SE.op w) (Tadj h).2 := by
      rw [inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have hLHS : -(inner ℂ (Pr.SE.op w) (Tadj h).1) + ((ν⁻¹ : ℝ) : ℂ) * inner ℂ (Pr.SE.op w) (Tadj h).2 =
        inner ℂ (Cr w).1 (Tadj h).1 + inner ℂ (Cr w).2 (Tadj h).2 := by
      rw [h1, neg_neg, h2, hCr_eq]; rfl
    rw [hLHS]
    change inner ℂ (Cr w).1 (prodAdjoint T h).1 + inner ℂ (Cr w).2 (prodAdjoint T h).2 = _
    rw [prodAdjoint_inner T (Cr w) h]
    simp only [gBurn, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, B1, B2, B, fst, snd]
  have hgBurn_bd : ∀ h : H2 a, ‖gBurn h‖ ≤ 2 * ‖B‖ * ‖h‖ := fun h => by
    have hB1 : ‖ContinuousLinearMap.adjoint B1‖ ≤ ‖B‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w => (norm_fst_le (B w)).trans (B.le_opNorm w)
    have hB2 : ‖ContinuousLinearMap.adjoint B2‖ ≤ ‖B‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w => (norm_snd_le (B w)).trans (B.le_opNorm w)
    have hdef : gBurn h = ContinuousLinearMap.adjoint B1 h.1 + ContinuousLinearMap.adjoint B2 h.2 := rfl
    rw [hdef]
    have ha1' := ((ContinuousLinearMap.adjoint B1).le_opNorm h.1).trans
      (mul_le_mul hB1 (norm_fst_le h) (norm_nonneg _) (norm_nonneg _))
    have ha2' := ((ContinuousLinearMap.adjoint B2).le_opNorm h.2).trans
      (mul_le_mul hB2 (norm_snd_le h) (norm_nonneg _) (norm_nonneg _))
    exact (norm_add_le _ _).trans (by linarith only [ha1', ha2'])
  -- Free adjoint source vectors `f1 h`, `f2 h`
  let f1 : H2 a → XSpace a := fun h =>
    ((lam - Pr.μ : ℝ) : ℂ) • (Tadj h).1 - Pr.SE.op (gBurn h) + (h.1 - (Padj h).1)
  let f2 : H2 a → XSpace a := fun h =>
    (lam : ℂ) • (Tadj h).2 - SF.op (gBurn h) + (h.2 - (Padj h).2)
  have hadj1 : ∀ (h : H2 a) (u₁ : ouDomain ha),
      inner ℂ (freeOp ha hν1 hν2.le u₁) (Tadj h).1 = inner ℂ (u₁ : XSpace a) (f1 h) := fun h u₁ => by
    let u : (ouDomain ha).prod (ouDomain ha) :=
      ⟨((u₁ : XSpace a), 0), Submodule.mem_prod.mpr ⟨u₁.2, (ouDomain ha).zero_mem⟩⟩
    have hpair : inner ℂ (Canon.L K K' ν β hν1 hν2.le ha u - (lam : ℂ) • (u : H2 a)).1 (Tadj h).1 +
        inner ℂ (Canon.L K K' ν β hν1 hν2.le ha u - (lam : ℂ) • (u : H2 a)).2 (Tadj h).2 =
        inner ℂ (u : H2 a).1 (h.1 - (Padj h).1) + inner ℂ (u : H2 a).2 (h.2 - (Padj h).2) := by
      rw [prodAdjoint_inner T, hleft u, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_left,
        inner_sub_right, inner_sub_right]
      have hP := prodAdjoint_inner P (u : H2 a) h
      linear_combination hP
    have hL1 : (Canon.L K K' ν β hν1 hν2.le ha u).1 = freeOp ha hν1 hν2.le u₁ + Pr.Vm.op (u₁ : XSpace a) := by
      show commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁ + Pr.Bm.op 0 = _
      rw [map_zero, add_zero, commonOp, freeOp]; rfl
    have hL2 : (Canon.L K K' ν β hν1 hν2.le ha u).2 = (Pr.Cm hν0).op (u₁ : XSpace a) := by
      show ouGen ha ⟨0, (ouDomain ha).zero_mem⟩ + ((Pr.Cm hν0).op (u₁ : XSpace a) + (Pr.Rm hν0).op 0) = _
      have h0 : ouGen ha ⟨0, (ouDomain ha).zero_mem⟩ = 0 := by
        have hz0 : (0 : ℂ) • (⟨0, (ouDomain ha).zero_mem⟩ : ouDomain ha) = ⟨0, (ouDomain ha).zero_mem⟩ :=
          Subtype.ext (zero_smul _ _)
        have := ouGen_smul ha (0 : ℂ) ⟨0, (ouDomain ha).zero_mem⟩
        rw [hz0, zero_smul] at this; exact this
      rw [h0, map_zero, zero_add, add_zero]
    have hu1 : (u : H2 a).1 = (u₁ : XSpace a) := rfl
    have hu2 : (u : H2 a).2 = 0 := rfl
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, hu1, hu2, smul_zero,
      sub_zero, hL1, hL2, inner_zero_left, add_zero] at hpair
    rw [inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      mult_inner_symm Pr.Vm, mult_inner_symm (Pr.Cm hν0)] at hpair
    have hcomb : (Pr.Vm.op : XSpace a →L[ℂ] XSpace a) (Tadj h).1 +
        ((Pr.Cm hν0).op : XSpace a →L[ℂ] XSpace a) (Tadj h).2 =
        (Pr.μ : ℂ) • (Tadj h).1 + Pr.SE.op (gBurn h) := by
      rw [← hgBurn_eq h]; apply Lp.ext
      filter_upwards [Lp.coeFn_add (Pr.Vm.op (Tadj h).1) ((Pr.Cm hν0).op (Tadj h).2),
        Pr.Vm.op_ae (μ := ouMeasure a) (Tadj h).1, (Pr.Cm hν0).op_ae (μ := ouMeasure a) (Tadj h).2,
        Lp.coeFn_add ((Pr.μ : ℂ) • (Tadj h).1)
          (Pr.SE.op (Pr.SE.op (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2))),
        Lp.coeFn_smul (Pr.μ : ℂ) (Tadj h).1,
        Pr.SE.op_ae (μ := ouMeasure a) (Pr.SE.op (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2)),
        Pr.SE.op_ae (μ := ouMeasure a) (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2),
        Lp.coeFn_add (-(Tadj h).1) (((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2),
        Lp.coeFn_neg (Tadj h).1, Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (Tadj h).2] with x
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, h5, Pi.smul_apply, h6, h7, h8,
        Pi.add_apply, h9, Pi.neg_apply, h10, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      change ((Pr.μ - Pr.E x : ℝ) : ℂ) * ((Tadj h).1 : ℝ → ℂ) x +
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ((Tadj h).2 : ℝ → ℂ) x =
          (Pr.μ : ℂ) * ((Tadj h).1 : ℝ → ℂ) x +
          (Real.sqrt (Pr.E x) : ℂ) * ((Real.sqrt (Pr.E x) : ℂ) *
            (-((Tadj h).1 : ℝ → ℂ) x + ((ν⁻¹ : ℝ) : ℂ) * ((Tadj h).2 : ℝ → ℂ) x))
      have hsqE : (Real.sqrt (Pr.E x) : ℂ) * (Real.sqrt (Pr.E x) : ℂ) = (Pr.E x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Pr.hE0 x)]
      rw [← mul_assoc (Real.sqrt (Pr.E x) : ℂ), hsqE]; push_cast; ring
    have hinner_comb : inner ℂ (u₁ : XSpace a) (Pr.Vm.op (Tadj h).1) +
        inner ℂ (u₁ : XSpace a) ((Pr.Cm hν0).op (Tadj h).2) =
        (Pr.μ : ℂ) * inner ℂ (u₁ : XSpace a) (Tadj h).1 + inner ℂ (u₁ : XSpace a) (Pr.SE.op (gBurn h)) := by
      rw [← inner_add_right, hcomb, inner_add_right, inner_smul_right]
    rw [inner_sub_right] at hpair
    simp only [f1, inner_add_right, inner_sub_right, inner_smul_right, Complex.ofReal_sub]
    linear_combination hpair - hinner_comb
  have hadj2 : ∀ (h : H2 a) (u₂ : ouDomain ha),
      inner ℂ (freeOp ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl u₂) (Tadj h).2 =
        inner ℂ (u₂ : XSpace a) (f2 h) := fun h u₂ => by
    rw [freeOp_one]
    let u : (ouDomain ha).prod (ouDomain ha) :=
      ⟨(0, (u₂ : XSpace a)), Submodule.mem_prod.mpr ⟨(ouDomain ha).zero_mem, u₂.2⟩⟩
    have hpair : inner ℂ (Canon.L K K' ν β hν1 hν2.le ha u - (lam : ℂ) • (u : H2 a)).1 (Tadj h).1 +
        inner ℂ (Canon.L K K' ν β hν1 hν2.le ha u - (lam : ℂ) • (u : H2 a)).2 (Tadj h).2 =
        inner ℂ (u : H2 a).1 (h.1 - (Padj h).1) + inner ℂ (u : H2 a).2 (h.2 - (Padj h).2) := by
      rw [prodAdjoint_inner T, hleft u, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_left,
        inner_sub_right, inner_sub_right]
      have hP := prodAdjoint_inner P (u : H2 a) h
      linear_combination hP
    have hL1 : (Canon.L K K' ν β hν1 hν2.le ha u).1 = Pr.Bm.op (u₂ : XSpace a) := by
      show commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨0, (ouDomain ha).zero_mem⟩ +
          Pr.Bm.op (u₂ : XSpace a) = _
      have h0 : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨0, (ouDomain ha).zero_mem⟩ = 0 := by
        have hz0 : (0 : ℂ) • (⟨0, (ouDomain ha).zero_mem⟩ : ouDomain ha) = ⟨0, (ouDomain ha).zero_mem⟩ :=
          Subtype.ext (zero_smul _ _)
        have := commonOp_smul ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (0 : ℂ)
          ⟨0, (ouDomain ha).zero_mem⟩
        rw [hz0, zero_smul] at this; exact this
      rw [h0, zero_add]
    have hL2 : (Canon.L K K' ν β hν1 hν2.le ha u).2 = ouGen ha u₂ + (Pr.Rm hν0).op (u₂ : XSpace a) := by
      show ouGen ha u₂ + ((Pr.Cm hν0).op 0 + (Pr.Rm hν0).op (u₂ : XSpace a)) = _
      rw [map_zero, zero_add]
    have hu1 : (u : H2 a).1 = 0 := rfl
    have hu2 : (u : H2 a).2 = (u₂ : XSpace a) := rfl
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, hu1, hu2, smul_zero,
      sub_zero, hL1, hL2, inner_zero_left, zero_add] at hpair
    rw [inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      mult_inner_symm Pr.Bm, mult_inner_symm (Pr.Rm hν0)] at hpair
    have hcomb : (Pr.Bm.op : XSpace a →L[ℂ] XSpace a) (Tadj h).1 +
        ((Pr.Rm hν0).op : XSpace a →L[ℂ] XSpace a) (Tadj h).2 = SF.op (gBurn h) := by
      rw [← hgBurn_eq h, map_add (Pr.SE.op : XSpace a →L[ℂ] XSpace a),
        map_neg (Pr.SE.op : XSpace a →L[ℂ] XSpace a), map_smul (Pr.SE.op : XSpace a →L[ℂ] XSpace a),
        map_add (SF.op : XSpace a →L[ℂ] XSpace a), map_neg (SF.op : XSpace a →L[ℂ] XSpace a),
        map_smul (SF.op : XSpace a →L[ℂ] XSpace a), hBm_eq, hRm_eq]
    have hinner_comb : inner ℂ (u₂ : XSpace a) (Pr.Bm.op (Tadj h).1) +
        inner ℂ (u₂ : XSpace a) ((Pr.Rm hν0).op (Tadj h).2) =
        inner ℂ (u₂ : XSpace a) (SF.op (gBurn h)) := by
      rw [← inner_add_right, hcomb]
    rw [inner_sub_right] at hpair
    simp only [f2, inner_add_right, inner_sub_right, inner_smul_right]
    linear_combination hpair - hinner_comb
  -- Apply `free_adjoint_graph` to both components
  have hgr : ∀ h : H2 a,
      ∃ (hp1 : (Tadj h).1 ∈ ouDomain ha) (hp2 : (Tadj h).2 ∈ ouDomain ha),
        ‖DstarOp ha ⟨(Tadj h).1, hp1⟩‖ + ‖DstarOp ha ⟨(Tadj h).2, hp2⟩‖ ≤ M_gr * ‖h‖ := fun h => by
    obtain ⟨hp1, -, hD1, -⟩ := free_adjoint_graph ha hν1 hν2.le (Tadj h).1 (f1 h) (hadj1 h)
    obtain ⟨hp2, -, hD2, -⟩ := free_adjoint_graph ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl (Tadj h).2 (f2 h) (hadj2 h)
    refine ⟨hp1, hp2, ?_⟩
    have hTadj_h : ‖Tadj h‖ ≤ 2 * ‖T‖ * ‖h‖ :=
      (Tadj.le_opNorm h).trans (mul_le_mul_of_nonneg_right (norm_prodAdjoint_le T) (norm_nonneg h))
    have hPadj_h : ‖Padj h‖ ≤ 2 * ‖P‖ * ‖h‖ :=
      (Padj.le_opNorm h).trans (mul_le_mul_of_nonneg_right (norm_prodAdjoint_le P) (norm_nonneg h))
    have ht1 : ‖(Tadj h).1‖ ≤ 2 * ‖T‖ * ‖h‖ := (norm_fst_le _).trans hTadj_h
    have ht2 : ‖(Tadj h).2‖ ≤ 2 * ‖T‖ * ‖h‖ := (norm_snd_le _).trans hTadj_h
    have hPs_le_cF : Ps ≤ cF := by
      dsimp only [cF]
      have h1 : (1 : ℝ) ≤ 100 * (1 + Cq_m) * (a + 1) ^ 7 := by
        have : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1_add
        nlinarith only [this, hCq0]
      nlinarith only [h1, hPs0]
    have hf1_bd : ‖f1 h‖ ≤ (2 * (|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + 2 * cF * ‖B‖) * ‖h‖ := by
      have ha' : ‖((lam - Pr.μ : ℝ) : ℂ) • (Tadj h).1‖ ≤ 2 * (|lam| + 1) * ‖T‖ * ‖h‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hlm : |lam - Pr.μ| ≤ |lam| + 1 := (abs_sub lam Pr.μ).trans (by linarith only [hμ1])
        calc |lam - Pr.μ| * ‖(Tadj h).1‖ ≤ (|lam| + 1) * (2 * ‖T‖ * ‖h‖) :=
              mul_le_mul hlm ht1 (norm_nonneg _) (by positivity)
          _ = 2 * (|lam| + 1) * ‖T‖ * ‖h‖ := by ring
      have hb' : ‖Pr.SE.op (gBurn h)‖ ≤ 2 * cF * ‖B‖ * ‖h‖ := by
        have h1 := ((Pr.SE.op : XSpace a →L[ℂ] XSpace a).le_opNorm (gBurn h)).trans
          (mul_le_mul hSE_bd (hgBurn_bd h) (norm_nonneg _) hPs0.le)
        calc _ ≤ Ps * (2 * ‖B‖ * ‖h‖) := h1
          _ ≤ cF * (2 * ‖B‖ * ‖h‖) := mul_le_mul_of_nonneg_right hPs_le_cF (by positivity)
          _ = 2 * cF * ‖B‖ * ‖h‖ := by ring
      have hc' : ‖h.1 - (Padj h).1‖ ≤ (1 + 2 * ‖P‖) * ‖h‖ := by
        calc ‖h.1 - (Padj h).1‖ ≤ ‖h.1‖ + ‖(Padj h).1‖ := norm_sub_le _ _
          _ ≤ ‖h‖ + 2 * ‖P‖ * ‖h‖ := add_le_add (norm_fst_le h) ((norm_fst_le _).trans hPadj_h)
          _ = (1 + 2 * ‖P‖) * ‖h‖ := by ring
      calc ‖f1 h‖ ≤ ‖((lam - Pr.μ : ℝ) : ℂ) • (Tadj h).1 - Pr.SE.op (gBurn h)‖ + ‖h.1 - (Padj h).1‖ := norm_add_le _ _
        _ ≤ (‖((lam - Pr.μ : ℝ) : ℂ) • (Tadj h).1‖ + ‖Pr.SE.op (gBurn h)‖) + ‖h.1 - (Padj h).1‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := by linarith only [ha', hb', hc']
    have hf2_bd : ‖f2 h‖ ≤ (2 * (|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + 2 * cF * ‖B‖) * ‖h‖ := by
      have ha' : ‖(lam : ℂ) • (Tadj h).2‖ ≤ 2 * (|lam| + 1) * ‖T‖ * ‖h‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |lam| * ‖(Tadj h).2‖ ≤ (|lam| + 1) * (2 * ‖T‖ * ‖h‖) :=
              mul_le_mul (by linarith only) ht2 (norm_nonneg _) (by positivity)
          _ = 2 * (|lam| + 1) * ‖T‖ * ‖h‖ := by ring
      have hb' : ‖SF.op (gBurn h)‖ ≤ 2 * cF * ‖B‖ * ‖h‖ := by
        have h1 := ((SF.op : XSpace a →L[ℂ] XSpace a).le_opNorm (gBurn h)).trans
          (mul_le_mul hSF_bd (hgBurn_bd h) (norm_nonneg _) hcF0)
        linarith only [h1]
      have hc' : ‖h.2 - (Padj h).2‖ ≤ (1 + 2 * ‖P‖) * ‖h‖ := by
        calc ‖h.2 - (Padj h).2‖ ≤ ‖h.2‖ + ‖(Padj h).2‖ := norm_sub_le _ _
          _ ≤ ‖h‖ + 2 * ‖P‖ * ‖h‖ := add_le_add (norm_snd_le h) ((norm_snd_le _).trans hPadj_h)
          _ = (1 + 2 * ‖P‖) * ‖h‖ := by ring
      calc ‖f2 h‖ ≤ ‖(lam : ℂ) • (Tadj h).2 - SF.op (gBurn h)‖ + ‖h.2 - (Padj h).2‖ := norm_add_le _ _
        _ ≤ (‖(lam : ℂ) • (Tadj h).2‖ + ‖SF.op (gBurn h)‖) + ‖h.2 - (Padj h).2‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := by linarith only [ha', hb', hc']
    have hdiv0 : 0 ≤ 7 / a := div_nonneg (by norm_num) ha.le
    have hf_sum : 7 / a * ‖f1 h‖ + 7 / a * ‖f2 h‖ ≤
        28 / a * ((|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + cF * ‖B‖) * ‖h‖ := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hf1_bd hf2_bd) hdiv0
      have h2 : 7 / a * ((2 * (|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + 2 * cF * ‖B‖) * ‖h‖ +
          (2 * (|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + 2 * cF * ‖B‖) * ‖h‖) =
          28 / a * ((|lam| + 1) * ‖T‖ + (1 / 2) * (1 + 2 * ‖P‖) + cF * ‖B‖) * ‖h‖ := by ring
      have h3 : (1 / 2 : ℝ) * (1 + 2 * ‖P‖) ≤ 1 + 2 * ‖P‖ := by linarith only [norm_nonneg P]
      have h4 : 28 / a * ((|lam| + 1) * ‖T‖ + (1 / 2) * (1 + 2 * ‖P‖) + cF * ‖B‖) * ‖h‖ ≤
          28 / a * ((|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + cF * ‖B‖) * ‖h‖ := by gcongr
      linarith only [h1, h2, h4]
    have hM_expand : M_gr * ‖h‖ = 32 * ‖T‖ * ‖h‖ +
        28 / a * ((|lam| + 1) * ‖T‖ + (1 + 2 * ‖P‖) + cF * ‖B‖) * ‖h‖ := by
      dsimp only [M_gr, cF, B]; ring
    linarith only [hD1, hD2, ht1, ht2, hf_sum, hM_expand]
  -- Build bounded adjoint operator `Gclm : H2 a →L[ℂ] H2 a` with `Gclm h = (D* (Tadj h).1, D* (Tadj h).2)`
  let Gfun : H2 a → H2 a := fun h =>
    (DstarOp ha ⟨(Tadj h).1, (hgr h).choose⟩, DstarOp ha ⟨(Tadj h).2, (hgr h).choose_spec.choose⟩)
  have hG_inner1 : ∀ (u₁ : ouDomain ha) (h : H2 a),
      inner ℂ (u₁ : XSpace a) (Gfun h).1 = inner ℂ (-dilOp ha u₁) (Tadj h).1 := fun u₁ h =>
    (DstarOp_adjoint ha u₁ ⟨(Tadj h).1, (hgr h).choose⟩).symm
  have hG_inner2 : ∀ (u₂ : ouDomain ha) (h : H2 a),
      inner ℂ (u₂ : XSpace a) (Gfun h).2 = inner ℂ (-dilOp ha u₂) (Tadj h).2 := fun u₂ h =>
    (DstarOp_adjoint ha u₂ ⟨(Tadj h).2, (hgr h).choose_spec.choose⟩).symm
  have hG_ext : ∀ x y : XSpace a, (∀ u : ouDomain ha, inner ℂ (u : XSpace a) x = inner ℂ (u : XSpace a) y) →
      x = y := fun x y hxy => by
    apply ext_inner_left ℂ; intro w
    have hcl : IsClosed {v : XSpace a | inner ℂ v x = inner ℂ v y} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hmem : w ∈ closure (ouDomain ha : Set (XSpace a)) := by
      rw [(SemigroupReal.ouDomain_dense ha).closure_eq]; exact mem_univ w
    exact hcl.closure_subset_iff.mpr (fun v hv => hxy ⟨v, hv⟩) hmem
  let Glin : H2 a →ₗ[ℂ] H2 a :=
    { toFun := Gfun
      map_add' := fun h h' => Prod.ext
        (hG_ext _ _ fun u₁ => by
          rw [hG_inner1, map_add, Prod.fst_add, Prod.fst_add, inner_add_right, inner_add_right,
            ← hG_inner1, ← hG_inner1])
        (hG_ext _ _ fun u₂ => by
          rw [hG_inner2, map_add, Prod.snd_add, Prod.snd_add, inner_add_right, inner_add_right,
            ← hG_inner2, ← hG_inner2])
      map_smul' := fun c h => Prod.ext
        (hG_ext _ _ fun u₁ => by
          rw [RingHom.id_apply, Prod.smul_fst, hG_inner1, map_smul, Prod.smul_fst,
            inner_smul_right, inner_smul_right, ← hG_inner1])
        (hG_ext _ _ fun u₂ => by
          rw [RingHom.id_apply, Prod.smul_snd, hG_inner2, map_smul, Prod.smul_snd,
            inner_smul_right, inner_smul_right, ← hG_inner2]) }
  have hMgr0 : 0 ≤ M_gr := by dsimp only [M_gr]; positivity
  let Gclm : H2 a →L[ℂ] H2 a := LinearMap.mkContinuous Glin M_gr fun h => by
    change ‖Gfun h‖ ≤ M_gr * ‖h‖
    have hbd := (hgr h).choose_spec.choose_spec
    rw [Prod.norm_def]
    exact max_le (by linarith only [hbd, norm_nonneg (DstarOp ha ⟨(Tadj h).2, (hgr h).choose_spec.choose⟩)])
      (by linarith only [hbd, norm_nonneg (DstarOp ha ⟨(Tadj h).1, (hgr h).choose⟩)])
  have hGclm_norm : ‖Gclm‖ ≤ M_gr := LinearMap.mkContinuous_norm_le Glin hMgr0 _
  -- Take Hilbert adjoint `S₀ = prodAdjoint Gclm`: satisfies `S₀ u = T (-dilProd ha u)` and `‖S₀‖ ≤ 2 M_gr`
  let S₀ : H2 a →L[ℂ] H2 a := prodAdjoint Gclm
  have hS₀_eq : ∀ u : (ouDomain ha).prod (ouDomain ha), S₀ (u : H2 a) = T (-dilProd ha u) := fun u => by
    have hpair : ∀ h : H2 a,
        inner ℂ (S₀ (u : H2 a)).1 h.1 + inner ℂ (S₀ (u : H2 a)).2 h.2 =
          inner ℂ (T (-dilProd ha u)).1 h.1 + inner ℂ (T (-dilProd ha u)).2 h.2 := fun h => by
      have h1 := prodAdjoint_inner Gclm h (u : H2 a)
      have h1' : inner ℂ (S₀ (u : H2 a)).1 h.1 + inner ℂ (S₀ (u : H2 a)).2 h.2 =
          inner ℂ (u : H2 a).1 (Gclm h).1 + inner ℂ (u : H2 a).2 (Gclm h).2 := by
        have hc := congrArg conj h1
        rw [map_add, map_add, inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm] at hc
        exact hc
      rw [h1']
      change inner ℂ (u : H2 a).1 (Gfun h).1 + inner ℂ (u : H2 a).2 (Gfun h).2 = _
      rw [hG_inner1 ⟨(u : H2 a).1, (Submodule.mem_prod.mp u.2).1⟩ h,
        hG_inner2 ⟨(u : H2 a).2, (Submodule.mem_prod.mp u.2).2⟩ h]
      exact prodAdjoint_inner T (-dilProd ha u) h
    refine Prod.ext (ext_inner_right ℂ fun h₁ => ?_) (ext_inner_right ℂ fun h₂ => ?_)
    · simpa only [inner_zero_right, add_zero] using hpair (h₁, 0)
    · simpa only [inner_zero_right, zero_add] using hpair (0, h₂)
  obtain ⟨hOp_eq, hOp_spec, _⟩ := opDilCLM_spec_and_unique ha hS₀_eq
  have hOp_norm : ‖opDilCLM ha T‖ ≤ 2 * M_gr := by
    rw [hOp_eq]
    exact (norm_prodAdjoint_le Gclm).trans (mul_le_mul_of_nonneg_left hGclm_norm zero_le_two)
  exact ⟨hgr, hOp_spec, hOp_norm⟩

set_option maxHeartbeats 3200000 in
/-- **Shared outer own-pole inverse & adjoint dilation bundle** (reused in `outerdiagv4_inverse_actual`
and `outerdiagv4_theorem_actual`): simultaneously exports source bounds `‖Rown_j ∘ Cr‖`, right dilation
bounds `‖RownD_j‖`, adjoint domain membership & `D*` bounds for `prodAdjoint Rown_j`, and realness
`Rown_j (star g) = star (Rown_j g)`, together with `outer_static_and_C1_bundle` on the SAME `ρ_f`. -/
theorem outer_inverse_and_static_bundle (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_inv D_inv β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_inv ∧ 0 ≤ D_inv ∧
          ∀ β ≥ β_min,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Ps := Canon.Ps K K' ν β
              let Pb := Canon.Pb K K' ν β
              let Cr := Actual.burnOp K K' ν β
              let N := C_inv * (a + 1) ^ D_inv
              800 ≤ a ∧ 1 ≤ Ps ∧ 1 ≤ Pb ∧
              (1 / 2 : ℝ) * Pb ≤ Ps ∧ Ps ≤ 2 * Pb ∧
              -- (1) Source bounds (`outerdiagv4:frameinverse`, `outerdiagv4:fastinverse`)
              ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N ∧
              ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N / Pb ∧
              -- (2) Exact dilation characterizations & right dilation norm bounds
              (∀ u : (ouDomain ha).prod (ouDomain ha),
                Actual.RownD1 K K' ν β hν1 hν2.le ha (u : H2 a) =
                  Actual.Rown1 K K' ν β hν1 hν2.le ha (-dilProd ha u) ∧
                Actual.RownD2 K K' ν β hν1 hν2.le ha (u : H2 a) =
                  Actual.Rown2 K K' ν β hν1 hν2.le ha (-dilProd ha u) ∧
                Actual.RownDF K K' ν β hν1 hν2.le ha ρ_f (u : H2 a) =
                  Actual.RownF K K' ν β hν1 hν2.le ha ρ_f (-dilProd ha u)) ∧
              ‖Actual.RownD1 K K' ν β hν1 hν2.le ha‖ +
                ‖Actual.RownD2 K K' ν β hν1 hν2.le ha‖ ≤ N * Pb ∧
              ‖Actual.RownDF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N ∧
              -- (3) Pointwise adjoint `D*` bounds for `prodAdjoint (Rown1/2/F)` (reused in `outerdiagv4:theorem`)
              (∀ h : H2 a,
                ∃ (hp1 : (prodAdjoint (Actual.Rown1 K K' ν β hν1 hν2.le ha) h).1 ∈ ouDomain ha)
                  (hp2 : (prodAdjoint (Actual.Rown1 K K' ν β hν1 hν2.le ha) h).2 ∈ ouDomain ha),
                  ‖DstarOp ha ⟨_, hp1⟩‖ + ‖DstarOp ha ⟨_, hp2⟩‖ ≤ N * Pb * ‖h‖) ∧
              (∀ h : H2 a,
                ∃ (hp1 : (prodAdjoint (Actual.Rown2 K K' ν β hν1 hν2.le ha) h).1 ∈ ouDomain ha)
                  (hp2 : (prodAdjoint (Actual.Rown2 K K' ν β hν1 hν2.le ha) h).2 ∈ ouDomain ha),
                  ‖DstarOp ha ⟨_, hp1⟩‖ + ‖DstarOp ha ⟨_, hp2⟩‖ ≤ N * Pb * ‖h‖) ∧
              (∀ h : H2 a,
                ∃ (hp1 : (prodAdjoint (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f) h).1 ∈ ouDomain ha)
                  (hp2 : (prodAdjoint (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f) h).2 ∈ ouDomain ha),
                  ‖DstarOp ha ⟨_, hp1⟩‖ + ‖DstarOp ha ⟨_, hp2⟩‖ ≤ N * ‖h‖) ∧
              -- (4) Realness of `Rown1/2/F` + static bounds + `OuterC1At` on the SAME `ρ_f`
              IsCanonProf K K' ν β (Canon.prof K K' ν β) ∧
              |Canon.lamF K K' ν β| ≤ 8 * innerOmega1 ν * Pb ^ 2 ∧
              ‖(Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N * Pb ^ 2 ∧
              (∀ g, Actual.RownF K K' ν β hν1 hν2.le ha ρ_f g ∈ (ouDomain ha).prod (ouDomain ha)) ∧
              (∀ g : H2 a,
                Actual.Rown1 K K' ν β hν1 hν2.le ha (star g) = star (Actual.Rown1 K K' ν β hν1 hν2.le ha g) ∧
                Actual.Rown2 K K' ν β hν1 hν2.le ha (star g) = star (Actual.Rown2 K K' ν β hν1 hν2.le ha g) ∧
                Actual.RownF K K' ν β hν1 hν2.le ha ρ_f (star g) = star (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f g)) ∧
              ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ + ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ ≤ N ∧
              ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N / Pb ^ 2 ∧
              ‖Canon.ell1 K K' ν β hν1 hν2.le ha‖ + ‖Canon.ell2 K K' ν β hν1 hν2.le ha‖ ≤ N * Real.sqrt Pb ∧
              ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N * Pb ∧
              (∃ δ : ℝ, OuterC1At K K' (ρ_f := ρ_f) β hν1 hν2 ha δ) := by
  obtain ⟨ε₁, hε₁, hst_bun⟩ := outer_static_and_C1_bundle hF
  obtain ⟨ε₂, hε₂, hfr_bun⟩ := frame_circle_burning_bundle hF
  obtain ⟨ε₃, hε₃, hfive_bun⟩ := Canon.frozenallv4_five_family' hF
  obtain ⟨ε₄, hε₄, hfast_bun⟩ := Canon.fasttransferv4_theorem_family' hF
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun {ν} hL1 hL2 => ?_⟩
  have hL_1 : ν⁻¹ < 1 + ε₁ := by linarith only [hL2, (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₁ ε₂)]
  have hL_2 : ν⁻¹ < 1 + ε₂ := by linarith only [hL2, (min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₁ ε₂)]
  have hL_3 : ν⁻¹ < 1 + ε₃ := by linarith only [hL2, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₃ ε₄)]
  have hL_4 : ν⁻¹ < 1 + ε₄ := by linarith only [hL2, (min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₃ ε₄)]
  obtain ⟨hν1, hν2, ρ_f, C_st, D_st, β_st, hΩ₁, hρ_f, hρ_lt, hCst1, hDst0, hst_all⟩ := hst_bun hL1 hL_1
  obtain ⟨_, _, C_fr, D_fr, β_fr, hCfr1, hDfr0, hfr_all⟩ := hfr_bun hL1 hL_2
  obtain ⟨_, _, _, _, _, KN_5, DN_5, β_5, _, _, _, _, _, hKN5, _, _, _, _, _, hfive_all⟩ := hfive_bun hL1 hL_3
  obtain ⟨_, _, ρ_f', _, CN_f, _, β_fast, _, hρ_f', _, _, hCNf, _, _, hfast_all⟩ :=
    hfast_bun hL1 hL_4 (c_strip := 1 / 32) (by norm_num) (by norm_num) (A₀ := 6) (by norm_num)
  obtain ⟨Cq_m, hCqm0, β_lp, hlp_all⟩ := left_action_profile_bundle hF hν1 hν2
  obtain ⟨_, _, _, _, _, _, β_cs, hcs_all⟩ := Canon.canon_central_static_family hF hν1 hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let C_base : ℝ := max (max C_st C_fr) (max KN_5 1)
  let D_base : ℝ := max (max D_st D_fr) (DN_5 : ℝ)
  have hCb1 : 1 ≤ C_base := le_trans (le_max_right _ _) (le_max_right _ _)
  have hDb0 : 0 ≤ D_base := le_trans hDst0 ((le_max_left _ _).trans (le_max_left _ _))
  let C_inv : ℝ := max (200000 * (1 + Cq_m) * (1 + innerOmega1 ν) * C_base) 1
  let D_inv : ℝ := D_base + 8
  have hCinv1 : 1 ≤ C_inv := le_max_right _ _
  have hDinv0 : 0 ≤ D_inv := by dsimp only [D_inv]; positivity
  -- Threshold where `CN_f * a^44 / Ps ≤ min ρ_f ρ_f' / 2`, hence `|lamF / Ps^2 - Ω₁| ≤ ρ_min / 2`
  let ρ_min : ℝ := min ρ_f ρ_f'
  have hρ_min : 0 < ρ_min := lt_min hρ_f hρ_f'
  obtain ⟨A_thr, hA_thr⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (4 * CN_f / ρ_min + 1) (1 / 4) 44 (by norm_num))
  obtain ⟨β_fc, hfc_all⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max A_thr 800))
  refine ⟨hν1, hν2, ρ_f, C_inv, D_inv,
    max (max (max β_st β_fr) (max β_5 β_fast)) (max (max β_lp β_cs) β_fc),
    hΩ₁, hρ_f, hρ_lt, hCinv1, hDinv0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_st, hβ_fr⟩, ⟨hβ_5, hβ_fast⟩⟩, ⟨⟨hβ_lp, hβ_cs⟩, hβ_fc⟩⟩ := hβ
  obtain ⟨ha_ex, hst_β⟩ := hst_all β hβ_st
  refine ⟨ha_ex, fun ha => ?_⟩
  let a := Canon.a K K' ν β
  let Ps := Canon.Ps K K' ν β
  let Pb := Canon.Pb K K' ν β
  let Pr := Canon.prof K K' ν β
  let L := Canon.L K K' ν β hν1 hν2.le ha
  let R := Canon.res K K' ν β hν1 hν2.le ha
  let Cr : XSpace a →L[ℂ] H2 a := Actual.burnOp K K' ν β
  let N_st := C_st * (a + 1) ^ D_st
  let N_fr := C_fr * (a + 1) ^ D_fr
  let N_b := C_base * (a + 1) ^ D_base
  let N := C_inv * (a + 1) ^ D_inv
  obtain ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, hCr_bd,
    hlam1_abs, hlam2_abs, hlamF_abs,
    hRown12_bd, hRownF_bd, _, hellCrF, hell12, hellF, _, _, _, hRownF_mem, ⟨δ, Hc1⟩⟩ := hst_β ha
  obtain ⟨_, _, _, _, _, _, hfr_j⟩ := (hfr_all β hβ_fr).2 ha
  obtain ⟨_, _, hE_le, hF_le, _⟩ := hlp_all β hβ_lp ha
  obtain ⟨_, _, _, _, hμpos, hμle1, _⟩ := (hcs_all β hβ_cs).2 ha
  obtain ⟨_, _, _, _, hS_neg5, _, hA1_5, h12_5, _, hexh_5,
    _, _, _, _, _, _, _, _,
    _, _, _, _, _, hd2_5, _, _,
    _, _, _, _, hsum_P5, _⟩ := (hfive_all β hβ_5).2 ha
  obtain ⟨_, _, _, _, _, h6a2_lamF, hlamF_asy, _⟩ := (hfast_all β hβ_fast).2 ha
  obtain ⟨HR, hRd, hRopen, hcpt⟩ := Canon.res_spec hν1 hν2.le ha
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hμ_abs : |Pr.μ| ≤ 1 := by rw [hc_prof.2.1, abs_of_pos hμpos]; exact hμle1
  have hNst_le : N_st ≤ N_b := mul_le_mul ((le_max_left C_st C_fr).trans (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_left D_st D_fr).trans (le_max_left _ _)))
    (by positivity) (by positivity)
  have hNfr_le : N_fr ≤ N_b := mul_le_mul ((le_max_right C_st C_fr).trans (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_right D_st D_fr).trans (le_max_left _ _)))
    (by positivity) (by positivity)
  have hNb1 : 1 ≤ N_b := by
    simpa only [one_mul] using mul_le_mul hCb1 (Real.one_le_rpow ha1_add hDb0) zero_le_one (by positivity)
  have hNb_le_N : N_b ≤ N := by
    have hC : C_base ≤ C_inv := by
      have h1 : 200000 * (1 + Cq_m) * (1 + innerOmega1 ν) * C_base ≤ C_inv := le_max_left _ _
      have h2 : (1 : ℝ) ≤ 200000 * (1 + Cq_m) * (1 + innerOmega1 ν) := by nlinarith only [hCqm0, hΩ₁]
      nlinarith only [h1, h2, hCb1]
    have hD : (a + 1) ^ D_base ≤ (a + 1) ^ D_inv :=
      Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_inv]; linarith only)
    exact mul_le_mul hC hD (by positivity) (by positivity)
  -- (1a) Frame source bounds `‖Rown1 ∘ Cr‖, ‖Rown2 ∘ Cr‖ ≤ 3 N_fr` via `regPart_spec` + `ownpole_bound_of_circle`
  have hRCr_fr : ∀ j : Fin 2,
      ‖((![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j).comp Cr‖ ≤
        3 * N_fr := fun j => by
    obtain ⟨_, hSp, hdisc, hPeq, hReq, hrk, _, _, _, _, _, _, _, _, _, hRCr, _, hPCr⟩ := hfr_j j
    set lamj := (![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β] : Fin 2 → ℝ) j
    let r_fr : ℝ := (3 / 16 : ℝ) * a
    have hrpos : 0 < r_fr := by dsimp only [r_fr]; positivity
    have hrk' : Module.finrank ℂ (LinearMap.range (rieszP R (lamj : ℂ) r_fr : H2 a →ₗ[ℂ] H2 a)) = 1 := by
      rw [← hPeq]; exact hrk
    obtain ⟨hreg_DC, hreg_eq, hreg_val⟩ := regPart_spec HR hRopen hRd hcpt hrpos hSp hrk' hdisc
    let compR : (H2 a →L[ℂ] H2 a) →L[ℂ] (XSpace a →L[ℂ] H2 a) :=
      (ContinuousLinearMap.compL ℂ (XSpace a) (H2 a) (H2 a)).flip Cr
    have hH_DC : DiffContOnCl ℂ (fun ζ => (regPart R (lamj : ℂ) r_fr ζ).comp Cr) (ball (lamj : ℂ) r_fr) :=
      ⟨fun ζ hζ => (compR.differentiableAt.comp_differentiableWithinAt ζ (hreg_DC.differentiableOn ζ hζ)),
        compR.continuous.comp_continuousOn hreg_DC.continuousOn⟩
    have hH_sph : ∀ ζ ∈ sphere (lamj : ℂ) r_fr,
        (regPart R (lamj : ℂ) r_fr ζ).comp Cr =
          (R ζ).comp Cr - (ζ - (lamj : ℂ))⁻¹ •
            ((![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j).comp Cr :=
      fun ζ hζ => by
        have hne : ζ ≠ (lamj : ℂ) := fun h0 => by
          have := mem_sphere.mp hζ; rw [h0, dist_self] at this; linarith only [hrpos, this]
        have hPeq' : (![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j =
            rieszP R (lamj : ℂ) r_fr := hPeq
        rw [hreg_eq ζ (mem_sphere.mp hζ).le hne, ← hPeq']
        apply ContinuousLinearMap.ext; intro g
        simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply]; rfl
    have hH_val : (regPart R (lamj : ℂ) r_fr (lamj : ℂ)).comp Cr =
        -(((![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j).comp Cr) := by
      have hReq' : (![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j =
          -cauchyRes R (lamj : ℂ) r_fr (lamj : ℂ) := hReq
      rw [hreg_val, hReq']
      apply ContinuousLinearMap.ext; intro g
      simp only [ContinuousLinearMap.comp_apply, neg_apply, neg_neg]; rfl
    have hbd := ownpole_bound_of_circle hrpos hH_DC hH_sph hRCr hH_val
    have hdiv : ‖((![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j).comp Cr‖ / r_fr ≤ N_fr := by
      have h1 : (3 / 16 : ℝ) * a * N_fr / Real.sqrt Ps / r_fr = N_fr / Real.sqrt Ps := by
        dsimp only [r_fr]; field_simp [ha.ne']
      calc _ ≤ ((3 / 16 : ℝ) * a * N_fr / Real.sqrt Ps) / r_fr := div_le_div_of_nonneg_right hPCr hrpos.le
        _ = N_fr / Real.sqrt Ps := h1
        _ ≤ N_fr := div_le_self (by positivity) (Real.one_le_sqrt.mpr hPs1)
    linarith only [hbd, hdiv]
  have hR1Cr : ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ 3 * N_b :=
    (hRCr_fr 0).trans (by linarith only [hNfr_le])
  have hR2Cr : ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ 3 * N_b :=
    (hRCr_fr 1).trans (by linarith only [hNfr_le])
  -- (1b) Fast source bound `‖RownF ∘ Cr‖ ≤ 4 N_b / Pb`
  have hRownF_nb : ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N_b / Pb ^ 2 :=
    hRownF_bd.trans (div_le_div_of_nonneg_right hNst_le (sq_nonneg Pb))
  have hRFCr : ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ 4 * N_b / Pb := by
    calc ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖
        ≤ ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ * ‖Cr‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N_b / Pb ^ 2) * (4 * Pb) := mul_le_mul hRownF_nb hCr_bd (norm_nonneg _) (by positivity)
      _ = 4 * N_b / Pb := by field_simp [hPb0.ne']
  -- Left-inverse identities, realness, and projection norm bounds for `Rown1, Rown2, RownF`
  have hP12_nb : ‖Canon.riesz1 K K' ν β hν1 hν2.le ha‖ ≤ N_b ∧ ‖Canon.riesz2 K K' ν β hν1 hν2.le ha‖ ≤ N_b := by
    have hKN : KN_5 * (a + 1) ^ DN_5 ≤ N_b := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul ((le_max_left KN_5 1).trans (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_le ha1_add (le_max_right _ _)) (by positivity) (by positivity)
    exact ⟨by linarith only [hsum_P5, hKN, norm_nonneg (Canon.rieszS K K' ν β hν1 hν2.le ha),
        norm_nonneg (Canon.rieszA K K' ν β hν1 hν2.le ha), norm_nonneg (Canon.riesz2 K K' ν β hν1 hν2.le ha)],
      by linarith only [hsum_P5, hKN, norm_nonneg (Canon.rieszS K K' ν β hν1 hν2.le ha),
        norm_nonneg (Canon.rieszA K K' ν β hν1 hν2.le ha), norm_nonneg (Canon.riesz1 K K' ν β hν1 hν2.le ha)]⟩
  have hRown_props_fr : ∀ j : Fin 2,
      (∀ u : (ouDomain ha).prod (ouDomain ha),
        (![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j
          (L u - ((![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β] : Fin 2 → ℝ) j : ℂ) • (u : H2 a)) =
          (u : H2 a) -
            (![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j (u : H2 a)) ∧
      (∀ g : H2 a,
        (![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j (star g) =
          star ((![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j g)) := fun j => by
    obtain ⟨_, hSp, hdisc, hPeq, hReq, hrk, _⟩ := hfr_j j
    set lamj := (![Canon.lam1 K K' ν β, Canon.lam2 K K' ν β] : Fin 2 → ℝ) j
    let r_fr : ℝ := (3 / 16 : ℝ) * a
    have hrpos : 0 < r_fr := by dsimp only [r_fr]; positivity
    have hrk' : Module.finrank ℂ (LinearMap.range (rieszP R (lamj : ℂ) r_fr : H2 a →ₗ[ℂ] H2 a)) = 1 := by
      rw [← hPeq]; exact hrk
    have honly : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : H2 a) ≠ 0 → L u = μ • (u : H2 a) →
        dist μ (lamj : ℂ) < r_fr → μ = (lamj : ℂ) := fun u μ hu_ne hu_eig hμd => by
      by_contra hne; exact hu_ne (hdisc μ hμd.le hne u hu_eig)
    have hphi_ne_eig : ∃ φ : (ouDomain ha).prod (ouDomain ha), (φ : H2 a) ≠ 0 ∧ L φ = (lamj : ℂ) • (φ : H2 a) := by
      fin_cases j
      · obtain ⟨_, _, _, hphie, _, _, _, _, hmn, _, _, _⟩ := Hc1.hm1.hball β (Metric.mem_ball_self Hc1.hδ)
        rw [Hc1.hm1.hphi_0, Canon.Ldom_self, dom0Incl_dom0OfDom] at hphie
        rw [Hc1.hm1.hphi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hmn
        have hne : (Canon.phi1 K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := fun h0 => by
          rw [h0] at hmn; unfold hilbNormSq at hmn; simp at hmn
        exact ⟨Canon.phi1 K K' ν β hν1 hν2.le ha, hne, hphie⟩
      · obtain ⟨_, _, _, hphie, _, _, _, _, hmn, _, _, _⟩ := Hc1.hm2.hball β (Metric.mem_ball_self Hc1.hδ)
        rw [Hc1.hm2.hphi_0, Canon.Ldom_self, dom0Incl_dom0OfDom] at hphie
        rw [Hc1.hm2.hphi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hmn
        have hne : (Canon.phi2 K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := fun h0 => by
          rw [h0] at hmn; unfold hilbNormSq at hmn; simp at hmn
        exact ⟨Canon.phi2 K K' ν β hν1 hν2.le ha, hne, hphie⟩
    obtain ⟨φ, hφ_ne, hφ_eig⟩ := hphi_ne_eig
    have hPeq' : (![Canon.riesz1 K K' ν β hν1 hν2.le ha, Canon.riesz2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j =
        rieszP R (lamj : ℂ) r_fr := hPeq
    have hReq' : (![Actual.Rown1 K K' ν β hν1 hν2.le ha, Actual.Rown2 K K' ν β hν1 hν2.le ha] : Fin 2 → H2 a →L[ℂ] H2 a) j =
        -cauchyRes R (lamj : ℂ) r_fr (lamj : ℂ) := hReq
    have hPstar : ∀ g : H2 a, rieszP R (lamj : ℂ) r_fr (star g) = star (rieszP R (lamj : ℂ) r_fr g) := fun g => by
      rw [← hPeq']; fin_cases j
      · exact Hc1.hm1.hPi_star0 g
      · exact Hc1.hm2.hPi_star0 g
    have hsp := rown_spec_and_unique HR hRopen hRd hcpt hrpos hSp hrk' (by rwa [dist_self]) honly hφ_ne hφ_eig
    have hst := rown_star_comm hν1 hν2.le ha hrpos hSp hrk' (by rwa [dist_self]) honly hφ_ne hφ_eig hPstar
    dsimp only [R] at hReq' hPeq'
    rw [← hReq', ← hPeq'] at hsp
    rw [← hReq'] at hst
    exact ⟨hsp.2.2.2.1, hst⟩
  have hRownF_props :
      (∀ u : (ouDomain ha).prod (ouDomain ha),
        Actual.RownF K K' ν β hν1 hν2.le ha ρ_f (L u - (Canon.lamF K K' ν β : ℂ) • (u : H2 a)) =
          (u : H2 a) - Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f (u : H2 a)) ∧
      (∀ g : H2 a,
        Actual.RownF K K' ν β hν1 hν2.le ha ρ_f (star g) =
          star (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f g)) ∧
      ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N_b * (a + 1) := by
    let cF : ℂ := ((Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ)
    let rF : ℝ := ρ_f * Ps ^ 2
    have hP2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
    have hrF : 0 < rF := mul_pos hρ_f hP2
    have hlamF_close : |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| ≤ ρ_min / 2 := by
      have ha_ge : max A_thr 800 ≤ a := hfc_all β hβ_fc
      have hpoly := hA_thr a ((le_max_left A_thr 800).trans ha_ge)
      have hexp_Ps : Real.exp (a / 4) ≤ Ps := by
        obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
        have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
        have he4 : 8 ≤ Real.exp (a / 4) := by have := Real.add_one_le_exp (a / 4); linarith only [this, ha800]
        have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by rw [← Real.exp_add]; congr 1; ring
        nlinarith only [hPs_lo_Pb, hPlo, hsa, he4, hsq, Real.exp_pos (a / 4)]
      have h1 : (4 * CN_f / ρ_min) * a ^ 44 ≤ Ps := by
        have ha_pow : a ^ 44 ≤ (a + 1) ^ 44 := pow_le_pow_left₀ ha.le (by linarith only) 44
        have h2 : (4 * CN_f / ρ_min) * a ^ 44 ≤ (4 * CN_f / ρ_min + 1) * (a + 1) ^ 44 :=
          mul_le_mul (by linarith) ha_pow (pow_nonneg ha.le 44) (by positivity)
        have h3 : Real.exp ((1 / 4 : ℝ) * a) = Real.exp (a / 4) := by congr 1; ring
        rw [h3] at hpoly
        exact h2.trans (hpoly.trans hexp_Ps)
      have h2 : CN_f * a ^ 44 / Ps ≤ ρ_min / 2 := by
        rw [div_le_iff₀ hPs0]
        have h3 := mul_le_mul_of_nonneg_left h1 hρ_min.le
        have h4 : ρ_min * ((4 * CN_f / ρ_min) * a ^ 44) = 4 * CN_f * a ^ 44 := by field_simp [hρ_min.ne']
        rw [h4] at h3; nlinarith only [h3, hCNf, pow_nonneg ha.le 44]
      exact hlamF_asy.trans h2
    have hdisc_F' : ∀ z : ℂ, dist z cF ≤ rF → z ≠ (Canon.lamF K K' ν β : ℂ) → z ∈ nonEig L := fun z hzd hzne => by
      have hre : (3 / 4 : ℝ) * innerOmega1 ν * Ps ^ 2 ≤ z.re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - cF)).trans (by simpa [dist_eq_norm] using hzd))).1
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        have hr_lt : rF < (innerOmega1 ν / 4) * Ps ^ 2 := mul_lt_mul_of_pos_right hρ_lt hP2
        linarith only [h1, hr_lt]
      have hlam_hi : Canon.lamF K K' ν β ≤ (5 / 4 : ℝ) * innerOmega1 ν * Ps ^ 2 := by
        have h2 := (abs_le.mp hlamF_close).2
        have h3 : ρ_min / 2 ≤ innerOmega1 ν / 4 := by
          have hle : ρ_min ≤ ρ_f := min_le_left ρ_f ρ_f'; linarith only [hle, hρ_lt, hΩ₁]
        have h4 : Canon.lamF K K' ν β / Ps ^ 2 ≤ (5 / 4 : ℝ) * innerOmega1 ν := by linarith only [h2, h3]
        rwa [div_le_iff₀ hP2] at h4
      have hzre_big : (18 / 5 : ℝ) * a ^ 2 ≤ z.re := by nlinarith only [hre, hlam_hi, h6a2_lamF]
      have h2_hi : Canon.lam2 K K' ν β < 17 * a / 8 := by
        rw [dist_eq_norm, show (Canon.lam2 K K' ν β : ℂ) - 2 * (a : ℂ) = ((Canon.lam2 K K' ν β - 2 * a : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd2_5
        linarith only [(abs_lt.mp hd2_5).2]
      by_contra hnot
      rcases (hexh_5 z (by nlinarith only [hzre_big, ha800])).mp hnot with rfl | rfl | rfl | rfl | rfl
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, hS_neg5, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, hA1_5, h12_5, h2_hi, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, h12_5, h2_hi, ha800]
      · rw [Complex.ofReal_re] at hzre_big; nlinarith only [hzre_big, h2_hi, ha800]
      · exact hzne rfl
    have hdist_lamF : dist (Canon.lamF K K' ν β : ℂ) cF < rF := by
      rw [dist_eq_norm, show (Canon.lamF K K' ν β : ℂ) - cF = ((Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν : ℝ) : ℂ) by
          dsimp only [cF]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν| =
          Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by
        calc |Canon.lamF K K' ν β - Ps ^ 2 * innerOmega1 ν|
            = |Ps ^ 2 * (Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν)| := by
                congr 1; rw [mul_sub, mul_div_cancel₀ _ hP2.ne']
          _ = |Ps ^ 2| * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := abs_mul _ _
          _ = Ps ^ 2 * |Canon.lamF K K' ν β / Ps ^ 2 - innerOmega1 ν| := by rw [abs_of_pos hP2]
      rw [h1]; have hle : ρ_min ≤ ρ_f := min_le_left ρ_f ρ_f'
      dsimp only [rF]; nlinarith only [hlamF_close, hle, hρ_f, hP2]
    have hSpF : sphere cF rF ⊆ nonEig L := fun z hz =>
      hdisc_F' z (mem_sphere.mp hz).le (fun h0 => by have := mem_sphere.mp hz; rw [h0] at this; linarith only [this, hdist_lamF])
    have honlyF : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (u : H2 a) ≠ 0 → L u = μ • (u : H2 a) →
        dist μ cF < rF → μ = (Canon.lamF K K' ν β : ℂ) := fun u μ hu_ne hu_eig hμd => by
      by_contra hne; exact hu_ne (hdisc_F' μ hμd.le hne u hu_eig)
    obtain ⟨_, _, _, hphiFe, _, hfacF_raw, hbiF_raw, _, hmnF, _, _, _⟩ := Hc1.hmF.hball β (Metric.mem_ball_self Hc1.hδ)
    rw [Hc1.hmF.hphi_0, Canon.Ldom_self, dom0Incl_dom0OfDom] at hphiFe
    rw [Hc1.hmF.hphi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hmnF
    have hphiF_hn : hilbNorm (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) = 1 := by
      unfold hilbNorm; rw [hmnF, Real.sqrt_one]
    have hphiF_ne : (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := fun h0 => by
      rw [h0] at hmnF; unfold hilbNormSq at hmnF; simp at hmnF
    have hfacF : ∀ g : H2 a, Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f g =
        Canon.ellF K K' ν β hν1 hν2.le ha ρ_f g • (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) := fun g => by
      have h2 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) Hc1.hmF.hPi_0
      simp only [ContinuousLinearMap.comp_apply] at h2
      change rieszP R cF rF g = _
      rw [← h2, hfacF_raw g, (dom0Incl ha).map_smul, Hc1.hmF.hell_0, Hc1.hmF.hPhi_0, dom0Incl_dom0OfDom]; rfl
    have hbiF : Canon.ellF K K' ν β hν1 hν2.le ha ρ_f (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) = 1 := by
      rw [Hc1.hmF.hell_0, Hc1.hmF.hPhi_0, dom0Incl_dom0OfDom] at hbiF_raw; exact hbiF_raw
    have hrkF : Module.finrank ℂ (LinearMap.range (Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f : H2 a →ₗ[ℂ] H2 a)) = 1 := by
      have hPhiF_ne : (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a) ≠ 0 := fun h0 => by
        exact hphiF_ne ((smul_eq_zero.mp h0).resolve_left
          (Complex.ofReal_ne_zero.mpr (outerScaleF_pos ha hPb0).ne'))
      have hrange : LinearMap.range (Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f : H2 a →ₗ[ℂ] H2 a) =
          Submodule.span ℂ {(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)} := by
        apply le_antisymm
        · rintro _ ⟨g, rfl⟩; change Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f g ∈ _
          rw [hfacF g]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [Submodule.span_singleton_le_iff_mem]
          exact ⟨(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a), by change Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f _ = _; rw [hfacF, hbiF, one_smul]⟩
      rw [hrange, finrank_span_singleton hPhiF_ne]
    have hPF_norm : ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N_b * (a + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      rw [hfacF g, norm_smul]
      have hsc_le : ‖(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)‖ ≤ a ^ (1 / 4 : ℝ) * Pb ^ (-(1 : ℝ)) := by
        have hph_n : ‖(Canon.phiF K K' ν β hν1 hν2.le ha : H2 a)‖ ≤ 1 :=
          (prod_norm_le_hilbNorm _).trans hphiF_hn.le
        change ‖((outerScaleF a Pb : ℝ) : ℂ) • (Canon.phiF K K' ν β hν1 hν2.le ha : H2 a)‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (outerScaleF_pos ha hPb0)]
        exact mul_le_of_le_one_right (outerScaleF_pos ha hPb0).le hph_n
      have heF_g : ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f g‖ ≤ N_st * Pb * ‖g‖ :=
        ((Canon.ellF K K' ν β hν1 hν2.le ha ρ_f).le_opNorm g).trans (mul_le_mul_of_nonneg_right hellF (norm_nonneg g))
      have ha14 : a ^ (1 / 4 : ℝ) ≤ a + 1 := by
        calc a ^ (1 / 4 : ℝ) ≤ (a + 1) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ha.le (by linarith only) (by norm_num)
          _ ≤ (a + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1_add (by norm_num)
          _ = a + 1 := Real.rpow_one _
      calc ‖Canon.ellF K K' ν β hν1 hν2.le ha ρ_f g‖ * ‖(Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a)‖
          ≤ (N_st * Pb * ‖g‖) * (a ^ (1 / 4 : ℝ) * Pb ^ (-(1 : ℝ))) :=
            mul_le_mul heF_g hsc_le (norm_nonneg _) (by positivity)
        _ = N_st * a ^ (1 / 4 : ℝ) * (Pb * Pb ^ (-(1 : ℝ))) * ‖g‖ := by ring
        _ = N_st * a ^ (1 / 4 : ℝ) * ‖g‖ := by
            rw [Real.rpow_neg hPb0.le, Real.rpow_one, mul_inv_cancel₀ hPb0.ne', mul_one]
        _ ≤ N_b * (a + 1) * ‖g‖ := by gcongr
    have hsp := rown_spec_and_unique HR hRopen hRd hcpt hrF hSpF hrkF hdist_lamF honlyF hphiF_ne hphiFe
    have hst := rown_star_comm hν1 hν2.le ha hrF hSpF hrkF hdist_lamF honlyF hphiF_ne hphiFe Hc1.hmF.hPi_star0
    exact ⟨hsp.2.2.2.1, hst, hPF_norm⟩
  -- Apply `rown_adjoint_dilation_at` to `Rown1`, `Rown2`, and `RownF`
  obtain ⟨hgr1, hD1_eq, hD1_n⟩ := rown_adjoint_dilation_at hν1 hν2 ha ha800 hc_prof hPs0 hCqm0.le
    hμ_abs hE_le hF_le (Actual.Rown1 K K' ν β hν1 hν2.le ha) (Canon.riesz1 K K' ν β hν1 hν2.le ha) (hRown_props_fr 0).1
  obtain ⟨hgr2, hD2_eq, hD2_n⟩ := rown_adjoint_dilation_at hν1 hν2 ha ha800 hc_prof hPs0 hCqm0.le
    hμ_abs hE_le hF_le (Actual.Rown2 K K' ν β hν1 hν2.le ha) (Canon.riesz2 K K' ν β hν1 hν2.le ha) (hRown_props_fr 1).1
  obtain ⟨hgrF, hDF_eq, hDF_n⟩ := rown_adjoint_dilation_at hν1 hν2 ha ha800 hc_prof hPs0 hCqm0.le
    hμ_abs hE_le hF_le (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f) (Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f) hRownF_props.1
  -- Collapse the 3 `M_gr` bounds into `(1 / 4) * N * Pb` (frames) and `(1 / 2) * N` (fast)
  have hR1_nb : ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ ≤ N_b :=
    (by linarith only [hRown12_bd, norm_nonneg (Actual.Rown2 K K' ν β hν1 hν2.le ha)] : _ ≤ N_st).trans hNst_le
  have hR2_nb : ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ ≤ N_b :=
    (by linarith only [hRown12_bd, norm_nonneg (Actual.Rown1 K K' ν β hν1 hν2.le ha)] : _ ≤ N_st).trans hNst_le
  have hpow7 : (a + 1) ^ 7 * (a + 1) ^ D_base ≤ (a + 1) ^ D_inv := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [ha1])]
    exact Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_inv]; push_cast; linarith only)
  have hpow8 : (a + 1) ^ (8 : ℕ) * (a + 1) ^ D_base = (a + 1) ^ D_inv := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [ha1])]; congr 1; dsimp only [D_inv]; push_cast; ring
  have hMgr_fr_le : ∀ {lam rT rP rCr : ℝ},
      |lam| ≤ 3 * a → 0 ≤ rT → rT ≤ N_b → 0 ≤ rP → rP ≤ N_b → 0 ≤ rCr → rCr ≤ 3 * N_b →
      32 * rT + 28 / a * ((|lam| + 1) * rT + (1 + 2 * rP) + 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * rCr) ≤
        (1 / 4 : ℝ) * N * Pb := fun {lam rT rP rCr} hlam _ hrT _ hrP _ hrCr => by
    have hdiv1 : 28 / a ≤ 28 := div_le_self (by norm_num) ha1
    have hlam_a : (|lam| + 1) / a ≤ 4 := by rw [div_le_iff₀ ha]; linarith only [hlam, ha1]
    have ht1 : 32 * rT ≤ 32 * N_b * Pb := by
      calc 32 * rT ≤ 32 * N_b := by linarith only [hrT]
        _ ≤ 32 * N_b * Pb := le_mul_of_one_le_right (by positivity) hPb1
    have ht2 : 28 / a * ((|lam| + 1) * rT) ≤ 112 * N_b * Pb := by
      calc 28 / a * ((|lam| + 1) * rT) = 28 * ((|lam| + 1) / a) * rT := by ring
        _ ≤ 28 * 4 * N_b := by gcongr
        _ = 112 * N_b := by ring
        _ ≤ 112 * N_b * Pb := le_mul_of_one_le_right (by positivity) hPb1
    have ht3 : 28 / a * (1 + 2 * rP) ≤ 84 * N_b * Pb := by
      have h3N : 1 + 2 * rP ≤ 3 * N_b := by linarith only [hrP, hNb1]
      calc 28 / a * (1 + 2 * rP) ≤ 28 * (3 * N_b) := mul_le_mul hdiv1 h3N (by positivity) (by norm_num)
        _ = 84 * N_b := by ring
        _ ≤ 84 * N_b * Pb := le_mul_of_one_le_right (by positivity) hPb1
    have ht4 : 28 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * rCr) ≤
        16800 * (1 + Cq_m) * (a + 1) ^ 7 * N_b * Pb := by
      calc 28 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * rCr)
          ≤ 28 * (100 * (1 + Cq_m) * (a + 1) ^ 7 * (2 * Pb) * (3 * N_b)) := by gcongr
        _ = 16800 * (1 + Cq_m) * (a + 1) ^ 7 * N_b * Pb := by ring
    have h1a7 : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1_add
    have hcoeff : (32 + 112 + 84 + 16800 * (1 + Cq_m)) * C_base ≤ (1 / 4 : ℝ) * C_inv := by
      have h1 : 200000 * (1 + Cq_m) * (1 + innerOmega1 ν) * C_base ≤ C_inv := le_max_left _ _
      have h2 : 32 + 112 + 84 + 16800 * (1 + Cq_m) ≤ 50000 * (1 + Cq_m) * (1 + innerOmega1 ν) := by
        nlinarith only [hCqm0, hΩ₁]
      nlinarith only [h1, h2, hCb1]
    calc _ ≤ (32 + 112 + 84) * N_b * Pb + 16800 * (1 + Cq_m) * (a + 1) ^ 7 * N_b * Pb := by linarith only [ht1, ht2, ht3, ht4]
      _ ≤ (32 + 112 + 84) * ((a + 1) ^ 7 * N_b) * Pb + 16800 * (1 + Cq_m) * (a + 1) ^ 7 * N_b * Pb := by
          gcongr; exact le_mul_of_one_le_left (by positivity) h1a7
      _ = (32 + 112 + 84 + 16800 * (1 + Cq_m)) * C_base * ((a + 1) ^ 7 * (a + 1) ^ D_base) * Pb := by dsimp only [N_b]; ring
      _ ≤ ((1 / 4 : ℝ) * C_inv) * (a + 1) ^ D_inv * Pb := by gcongr
      _ = (1 / 4 : ℝ) * N * Pb := by dsimp only [N]; ring
  have hMgr1 : 32 * ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ +
      28 / a * ((|Canon.lam1 K K' ν β| + 1) * ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ +
        (1 + 2 * ‖Canon.riesz1 K K' ν β hν1 hν2.le ha‖) +
        100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp Cr‖) ≤
      (1 / 4 : ℝ) * N * Pb :=
    hMgr_fr_le (by linarith only [hlam1_abs, ha800]) (norm_nonneg _) hR1_nb (norm_nonneg _) hP12_nb.1 (norm_nonneg _) hR1Cr
  have hMgr2 : 32 * ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ +
      28 / a * ((|Canon.lam2 K K' ν β| + 1) * ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ +
        (1 + 2 * ‖Canon.riesz2 K K' ν β hν1 hν2.le ha‖) +
        100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp Cr‖) ≤
      (1 / 4 : ℝ) * N * Pb :=
    hMgr_fr_le hlam2_abs (norm_nonneg _) hR2_nb (norm_nonneg _) hP12_nb.2 (norm_nonneg _) hR2Cr
  have hMgrF : 32 * ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ +
      28 / a * ((|Canon.lamF K K' ν β| + 1) * ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ +
        (1 + 2 * ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖) +
        100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖) ≤
      (1 / 2 : ℝ) * N := by
    have hPb2_ge1 : (1 : ℝ) ≤ Pb ^ 2 := one_le_pow₀ hPb1
    have hdiv1 : 28 / a ≤ 28 := div_le_self (by norm_num) ha1
    have ht1 : 32 * ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ 32 * N_b := by
      calc _ ≤ 32 * (N_b / Pb ^ 2) := mul_le_mul_of_nonneg_left hRownF_nb (by norm_num)
        _ ≤ 32 * N_b := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hPb2_ge1) (by norm_num)
    have ht2 : 28 / a * ((|Canon.lamF K K' ν β| + 1) * ‖Actual.RownF K K' ν β hν1 hν2.le ha ρ_f‖) ≤
        28 * (8 * innerOmega1 ν + 1) * N_b := by
      have hlam_sum : |Canon.lamF K K' ν β| + 1 ≤ (8 * innerOmega1 ν + 1) * Pb ^ 2 := by
        nlinarith only [hlamF_abs, hPb2_ge1]
      calc _ ≤ 28 * (((8 * innerOmega1 ν + 1) * Pb ^ 2) * (N_b / Pb ^ 2)) := by gcongr
        _ = 28 * (8 * innerOmega1 ν + 1) * N_b := by field_simp [hPb0.ne']
    have ht3 : 28 / a * (1 + 2 * ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖) ≤ 168 * N_b := by
      have h3N : 1 + 2 * ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ 3 * N_b * (a + 1) := by
        have h1 : (1 : ℝ) ≤ N_b * (a + 1) := by nlinarith only [hNb1, ha1_add]
        linarith only [hRownF_props.2.2, h1]
      have ha_div : (a + 1) / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith only [ha1]
      calc 28 / a * (1 + 2 * ‖Canon.rieszF K K' ν β hν1 hν2.le ha ρ_f‖)
          ≤ 28 / a * (3 * N_b * (a + 1)) := mul_le_mul_of_nonneg_left h3N (by positivity)
        _ = 84 * ((a + 1) / a) * N_b := by ring
        _ ≤ 84 * 2 * N_b := by gcongr
        _ = 168 * N_b := by ring
    have ht4 : 28 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖) ≤
        22400 * (1 + Cq_m) * (a + 1) ^ 7 * N_b := by
      calc _ ≤ 28 * (100 * (1 + Cq_m) * (a + 1) ^ 7 * (2 * Pb) * (4 * N_b / Pb)) := by gcongr
        _ = 22400 * (1 + Cq_m) * (a + 1) ^ 7 * N_b := by field_simp [hPb0.ne']; ring
    have h1a7 : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1_add
    have hcoeff : (32 + 28 * (8 * innerOmega1 ν + 1) + 168 + 22400 * (1 + Cq_m)) * C_base ≤ (1 / 2 : ℝ) * C_inv := by
      have h1 : 200000 * (1 + Cq_m) * (1 + innerOmega1 ν) * C_base ≤ C_inv := le_max_left _ _
      have h2 : 32 + 28 * (8 * innerOmega1 ν + 1) + 168 + 22400 * (1 + Cq_m) ≤
          100000 * (1 + Cq_m) * (1 + innerOmega1 ν) := by nlinarith only [hCqm0, hΩ₁]
      nlinarith only [h1, h2, hCb1]
    calc _ ≤ (32 + 28 * (8 * innerOmega1 ν + 1) + 168) * N_b + 22400 * (1 + Cq_m) * (a + 1) ^ 7 * N_b := by
            linarith only [ht1, ht2, ht3, ht4]
      _ ≤ (32 + 28 * (8 * innerOmega1 ν + 1) + 168) * ((a + 1) ^ 7 * N_b) + 22400 * (1 + Cq_m) * (a + 1) ^ 7 * N_b := by
            gcongr; exact le_mul_of_one_le_left (by positivity) h1a7
      _ = (32 + 28 * (8 * innerOmega1 ν + 1) + 168 + 22400 * (1 + Cq_m)) * C_base * ((a + 1) ^ 7 * (a + 1) ^ D_base) := by
            dsimp only [N_b]; ring
      _ ≤ ((1 / 2 : ℝ) * C_inv) * (a + 1) ^ D_inv := by gcongr
      _ = (1 / 2 : ℝ) * N := by dsimp only [N]; ring
  have h6Nb_le_N : 6 * N_b ≤ N := by
    have hC : 6 * C_base ≤ C_inv := by
      have h1 : 200000 * (1 + Cq_m) * (1 + innerOmega1 ν) * C_base ≤ C_inv := le_max_left _ _
      have hprod : (1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν) := by nlinarith only [hCqm0, hΩ₁]
      nlinarith only [h1, hprod, hCb1]
    have hD : (a + 1) ^ D_base ≤ (a + 1) ^ D_inv :=
      Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_inv]; linarith only)
    calc 6 * N_b = (6 * C_base) * (a + 1) ^ D_base := by dsimp only [N_b]; ring
      _ ≤ C_inv * (a + 1) ^ D_inv := mul_le_mul hC hD (by positivity) (by positivity)
  have hN_nn : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb,
    by change ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp Cr‖ + ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N; linarith only [hR1Cr, hR2Cr, h6Nb_le_N],
    hRFCr.trans (div_le_div_of_nonneg_right (by linarith only [h6Nb_le_N, hNb1]) hPb0.le),
    fun u => ⟨hD1_eq u, hD2_eq u, hDF_eq u⟩,
    by
      change ‖opDilCLM ha (Actual.Rown1 K K' ν β hν1 hν2.le ha)‖ + ‖opDilCLM ha (Actual.Rown2 K K' ν β hν1 hν2.le ha)‖ ≤ N * Pb
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hD1_n hD2_n
      linarith only [hD1_n, hD2_n, hMgr1, hMgr2],
    by
      change ‖opDilCLM ha (Actual.RownF K K' ν β hν1 hν2.le ha ρ_f)‖ ≤ N
      linarith only [hDF_n, hMgrF],
    fun h => let ⟨hp1, hp2, hb⟩ := hgr1 h
      ⟨hp1, hp2, hb.trans (mul_le_mul_of_nonneg_right (by
        simp only [Matrix.cons_val_zero]
        exact (hMgr1 : 32 * ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ +
            28 / Canon.a K K' ν β * ((|Canon.lam1 K K' ν β| + 1) * ‖Actual.Rown1 K K' ν β hν1 hν2.le ha‖ +
              (1 + 2 * ‖Canon.riesz1 K K' ν β hν1 hν2.le ha‖) +
              100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Ps * ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp (Actual.burnOp K K' ν β)‖) ≤
            (1 / 4 : ℝ) * N * Pb).trans (by change (1 / 4 : ℝ) * N * Pb ≤ N * Pb; nlinarith only [hN_nn, hPb0])) (norm_nonneg h))⟩,
    fun h => let ⟨hp1, hp2, hb⟩ := hgr2 h
      ⟨hp1, hp2, hb.trans (mul_le_mul_of_nonneg_right (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hMgr2 : 32 * ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ +
            28 / Canon.a K K' ν β * ((|Canon.lam2 K K' ν β| + 1) * ‖Actual.Rown2 K K' ν β hν1 hν2.le ha‖ +
              (1 + 2 * ‖Canon.riesz2 K K' ν β hν1 hν2.le ha‖) +
              100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Ps * ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp (Actual.burnOp K K' ν β)‖) ≤
            (1 / 4 : ℝ) * N * Pb).trans (by change (1 / 4 : ℝ) * N * Pb ≤ N * Pb; nlinarith only [hN_nn, hPb0])) (norm_nonneg h))⟩,
    fun h => let ⟨hp1, hp2, hb⟩ := hgrF h
      ⟨hp1, hp2, hb.trans (mul_le_mul_of_nonneg_right (by
        change _ ≤ N; linarith only [hMgrF, hN_nn]) (norm_nonneg h))⟩,
    hc_prof, hlamF_abs,
    hellCrF.trans (mul_le_mul_of_nonneg_right (hNst_le.trans hNb_le_N) (sq_nonneg Pb)),
    hRownF_mem,
    fun g => ⟨(hRown_props_fr 0).2 g, (hRown_props_fr 1).2 g, hRownF_props.2.1 g⟩,
    hRown12_bd.trans (hNst_le.trans hNb_le_N),
    hRownF_nb.trans (div_le_div_of_nonneg_right hNb_le_N (sq_nonneg Pb)),
    hell12.trans (mul_le_mul_of_nonneg_right (hNst_le.trans hNb_le_N) (Real.sqrt_nonneg Pb)),
    hellF.trans (mul_le_mul_of_nonneg_right (hNst_le.trans hNb_le_N) hPb0.le),
    ⟨δ, Hc1⟩⟩

/-- **Track A Item 4a — Lemma `outerdiagv4:inverse` (`paper.txt` lines 18531–18611)** instantiated
on the constructed `ColdFamily K K'` and named canonical operators `Actual.Rown1/2/F`,
`Actual.RownD1/2/F`, `Actual.burnOp`, `Canon.Pb`, `Canon.a`.

Existential binders: ONLY the real constants `ε_star, ρ_f, C_inv, D_inv, β_min` and proofs `hν1, hν2`. -/
theorem outerdiagv4_inverse_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_inv D_inv β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_inv ∧ 0 ≤ D_inv ∧
          ∀ β ≥ β_min,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β),
              let a := Canon.a K K' ν β
              let Pb := Canon.Pb K K' ν β
              let Cr := Actual.burnOp K K' ν β
              let N := C_inv * (a + 1) ^ D_inv
              -- (1) Source bounds (`outerdiagv4:frameinverse`, `outerdiagv4:fastinverse`)
              ‖(Actual.Rown1 K K' ν β hν1 hν2.le ha).comp Cr‖ +
                ‖(Actual.Rown2 K K' ν β hν1 hν2.le ha).comp Cr‖ ≤ N ∧
              ‖(Actual.RownF K K' ν β hν1 hν2.le ha ρ_f).comp Cr‖ ≤ N / Pb ∧
              -- (2) Exact dilation characterizations on `(ouDomain ha)²`
              (∀ u : (ouDomain ha).prod (ouDomain ha),
                Actual.RownD1 K K' ν β hν1 hν2.le ha (u : H2 a) =
                  Actual.Rown1 K K' ν β hν1 hν2.le ha (-dilProd ha u) ∧
                Actual.RownD2 K K' ν β hν1 hν2.le ha (u : H2 a) =
                  Actual.Rown2 K K' ν β hν1 hν2.le ha (-dilProd ha u) ∧
                Actual.RownDF K K' ν β hν1 hν2.le ha ρ_f (u : H2 a) =
                  Actual.RownF K K' ν β hν1 hν2.le ha ρ_f (-dilProd ha u)) ∧
              -- (3) Right dilation norm bounds (`outerdiagv4:frameinverse`, `outerdiagv4:fastinverse`)
              ‖Actual.RownD1 K K' ν β hν1 hν2.le ha‖ +
                ‖Actual.RownD2 K K' ν β hν1 hν2.le ha‖ ≤ N * Pb ∧
              ‖Actual.RownDF K K' ν β hν1 hν2.le ha ρ_f‖ ≤ N := by
  obtain ⟨ε_star, hε, hbun⟩ := outer_inverse_and_static_bundle hF
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, C_inv, D_inv, β_min, hΩ₁, hρ_f, hρ_lt, hCinv1, hDinv0, hall⟩ := hbun hL1 hL2
  refine ⟨hν1, hν2, ρ_f, C_inv, D_inv, β_min, hΩ₁, hρ_f, hρ_lt, hCinv1, hDinv0, fun β hβ => ?_⟩
  obtain ⟨ha_ex, hat⟩ := hall β hβ
  refine ⟨ha_ex, fun ha => ?_⟩
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hat ha
  exact ⟨h1, h2, h3, h4, h5⟩

end OuterDiagInverseActual

/-! ### Section 2: Uniform Gaussian Moments of Outer Columns (`outerdiagv4_moments_actual`, `outerdiagv4:moments`) -/

section OuterDiagMomentsActual

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- Pointwise Dirichlet form-norm control and boundary value bound at `x = 3` for any real
eigenmode `U ∈ (ouDomain ha)²` of `Canon.L` with eigenvalue `lam`. -/
private lemma outer_eigen_bd_at_three {ν β lam Ps Pb Cq_m : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a K K' ν β) (ha800 : 800 ≤ Canon.a K K' ν β)
    (_hc_prof : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hPs0 : 0 < Ps) (hPb1 : 1 ≤ Pb) (hPs_hi : Ps ≤ 2 * Pb) (hCq0 : 0 ≤ Cq_m)
    (hμ1 : |(Canon.prof K K' ν β).μ| ≤ 1)
    (hE_le : ∀ x, 0 < x → (Canon.prof K K' ν β).E x ≤ Ps ^ 2)
    (hF_le : ∀ x, 0 < x → (Canon.prof K K' ν β).F x ^ 2 ≤
      (100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Ps) ^ 2 * (Canon.prof K K' ν β).E x)
    (hlam_hi : |lam| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2)
    (hΩ0 : 0 ≤ innerOmega1 ν)
    (hPb_eq : Pb = Pstar (Canon.a K K' ν β))
    (U : (ouDomain ha).prod (ouDomain ha))
    (hU_eig : Canon.L K K' ν β hν1 hν2.le ha U = (lam : ℂ) • (U : H2 (Canon.a K K' ν β))) :
    let a := Canon.a K K' ν β
    let K_bd : ℝ := 20000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7
    ‖ouRep ha (U : H2 a).1 3‖ ≤ K_bd * Pb ^ 10 * hilbNorm (U : H2 a) ∧
    ‖ouRep ha (U : H2 a).2 3‖ ≤ K_bd * Pb ^ 10 * hilbNorm (U : H2 a) := by
  intro a K_bd
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hPb2_ge1 : (1 : ℝ) ≤ Pb ^ 2 := one_le_pow₀ hPb1
  let Pr := Canon.prof K K' ν β
  let u₁ : ouDomain ha := ⟨(U : H2 a).1, (Submodule.mem_prod.mp U.2).1⟩
  let u₂ : ouDomain ha := ⟨(U : H2 a).2, (Submodule.mem_prod.mp U.2).2⟩
  let cF : ℝ := 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps
  have hcF0 : 0 ≤ cF := by dsimp only [cF]; positivity
  -- Tight operator-norm bounds on `Vm, Bm, Cm, Rm` on `ouMeasure a` (supported on `Ioi 0`)
  have hmult_Ioi : ∀ (M : Mult) (c : ℝ), 0 ≤ c → (∀ x, 0 < x → |M.f x| ≤ c) →
      ‖(M.op : XSpace a →L[ℂ] XSpace a)‖ ≤ c := fun M c hc0 hbd => by
    let Mc : Mult := ⟨fun x => if 0 < x then M.f x else 0,
      Measurable.ite measurableSet_Ioi M.meas measurable_const, c, hc0, fun x => by
        split_ifs with hx; exact hbd x hx; rw [abs_zero]; exact hc0⟩
    have heq : (M.op : XSpace a →L[ℂ] XSpace a) = Mc.op :=
      ContinuousLinearMap.ext fun v => Lp.ext (by
        filter_upwards [M.op_ae (μ := ouMeasure a) v, Mc.op_ae (μ := ouMeasure a) v,
          ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x h1 h2 hx
        rw [h1, h2]; simp [Mc, hx])
    rw [heq]; exact Mc.norm_op_le
  have hVm_bd : ‖(Pr.Vm.op : XSpace a →L[ℂ] XSpace a)‖ ≤ 1 + Ps ^ 2 :=
    hmult_Ioi Pr.Vm (1 + Ps ^ 2) (by positivity) fun x hx => by
      change |Pr.μ - Pr.E x| ≤ _
      exact (abs_sub Pr.μ (Pr.E x)).trans (by rw [abs_of_nonneg (Pr.hE0 x)]; linarith only [hμ1, hE_le x hx])
  have hBm_bd : ‖(Pr.Bm.op : XSpace a →L[ℂ] XSpace a)‖ ≤ cF * Ps :=
    hmult_Ioi Pr.Bm (cF * Ps) (by positivity) fun x hx => by
      change |-Pr.F x| ≤ cF * Ps
      rw [abs_neg]
      have hsq : |Pr.F x| ^ 2 ≤ (cF * Ps) ^ 2 := by
        rw [sq_abs, mul_pow]
        exact (hF_le x hx).trans (mul_le_mul_of_nonneg_left (hE_le x hx) (sq_nonneg cF))
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hCm_bd : ‖((Pr.Cm hν0).op : XSpace a →L[ℂ] XSpace a)‖ ≤ 2 * Ps ^ 2 :=
    hmult_Ioi (Pr.Cm hν0) (2 * Ps ^ 2) (by positivity) fun x hx => by
      change |ν⁻¹ * Pr.E x| ≤ 2 * Ps ^ 2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (Pr.hE0 x)]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      exact mul_le_mul hνi (hE_le x hx) (Pr.hE0 x) zero_le_two
  have hRm_bd : ‖((Pr.Rm hν0).op : XSpace a →L[ℂ] XSpace a)‖ ≤ 2 * cF * Ps :=
    hmult_Ioi (Pr.Rm hν0) (2 * cF * Ps) (by positivity) fun x hx => by
      change |ν⁻¹ * Pr.F x| ≤ 2 * cF * Ps
      rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have hF_bd : |Pr.F x| ≤ cF * Ps := by
        have hsq : |Pr.F x| ^ 2 ≤ (cF * Ps) ^ 2 := by
          rw [sq_abs, mul_pow]
          exact (hF_le x hx).trans (mul_le_mul_of_nonneg_left (hE_le x hx) (sq_nonneg cF))
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      calc ν⁻¹ * |Pr.F x| ≤ 2 * (cF * Ps) := mul_le_mul hνi hF_bd (abs_nonneg _) zero_le_two
        _ = 2 * cF * Ps := by ring
  -- Bound `‖u₁‖, ‖u₂‖ ≤ hilbNorm U`
  have hu1_hn : ‖(u₁ : XSpace a)‖ ≤ hilbNorm (U : H2 a) := (norm_fst_le (U : H2 a)).trans (prod_norm_le_hilbNorm _)
  have hu2_hn : ‖(u₂ : XSpace a)‖ ≤ hilbNorm (U : H2 a) := (norm_snd_le (U : H2 a)).trans (prod_norm_le_hilbNorm _)
  have hhn0 : 0 ≤ hilbNorm (U : H2 a) := Real.sqrt_nonneg _
  -- Component 2: `ouGen ha u₂ = lam • u₂ - Cm u₁ - Rm u₂` → `√(formNormSq u₂)`
  have hou2_eq : ouGen ha u₂ = (lam : ℂ) • (u₂ : XSpace a) - (Pr.Cm hν0).op (u₁ : XSpace a) -
      (Pr.Rm hν0).op (u₂ : XSpace a) := by
    have hsnd := congrArg Prod.snd hU_eig
    change ouGen ha u₂ + ((Pr.Cm hν0).op (u₁ : XSpace a) + (Pr.Rm hν0).op (u₂ : XSpace a)) =
      (lam : ℂ) • (u₂ : XSpace a) at hsnd
    rw [← hsnd]; abel
  have hM2_val : ‖ouGen ha u₂‖ ≤ (|lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a) := by
    rw [hou2_eq]
    have h1 : ‖(lam : ℂ) • (u₂ : XSpace a)‖ ≤ |lam| * hilbNorm (U : H2 a) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hu2_hn (abs_nonneg _)
    have h2 : ‖(Pr.Cm hν0).op (u₁ : XSpace a)‖ ≤ 2 * Ps ^ 2 * hilbNorm (U : H2 a) :=
      ((Pr.Cm hν0).op.le_opNorm _).trans (mul_le_mul hCm_bd hu1_hn (norm_nonneg _) (by positivity))
    have h3 : ‖(Pr.Rm hν0).op (u₂ : XSpace a)‖ ≤ 2 * cF * Ps * hilbNorm (U : H2 a) :=
      ((Pr.Rm hν0).op.le_opNorm _).trans (mul_le_mul hRm_bd hu2_hn (norm_nonneg _) (by positivity))
    have htri := (norm_sub_le ((lam : ℂ) • (u₂ : XSpace a) - (Pr.Cm hν0).op (u₁ : XSpace a))
      ((Pr.Rm hν0).op (u₂ : XSpace a))).trans
      (add_le_add (norm_sub_le ((lam : ℂ) • (u₂ : XSpace a)) ((Pr.Cm hν0).op (u₁ : XSpace a))) le_rfl)
    linarith only [htri, h1, h2, h3]
  have hfm2 : Real.sqrt (formNormSq ha (u₂ : XSpace a)) ≤
      (1 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a) := by
    have h1 := BurnRows.formNormSq_le_norm_sq_add_ouGen_sq ha u₂
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have ha' : ‖(u₂ : XSpace a)‖ ^ 2 ≤ hilbNorm (U : H2 a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu2_hn 2
    have hb' : ‖ouGen ha u₂‖ ^ 2 ≤ ((|lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hM2_val 2
    have hM0 : 0 ≤ (|lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a) := by positivity
    have hsq_exp : ((1 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a)) ^ 2 =
        hilbNorm (U : H2 a) ^ 2 + 2 * hilbNorm (U : H2 a) * ((|lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a)) +
        ((|lam| + 2 * Ps ^ 2 + 2 * cF * Ps) * hilbNorm (U : H2 a)) ^ 2 := by ring
    nlinarith only [h1, ha', hb', hM0, hhn0, hsq_exp]
  -- Component 1: `u₁ = freeRes 1 w₁ = ouRes 1 y` with `‖y‖ ≤ 4 ‖w₁‖`, so `ouGen u₁ = u₁ - y`
  have hfree1_eq : SemigroupReal.freeOpLin ha hν1 hν2.le u₁ =
      (lam : ℂ) • (u₁ : XSpace a) - Pr.Vm.op (u₁ : XSpace a) - Pr.Bm.op (u₂ : XSpace a) := by
    have hfst := congrArg Prod.fst hU_eig
    change (SemigroupReal.freeOpLin ha hν1 hν2.le u₁ + Pr.Vm.op (u₁ : XSpace a)) + Pr.Bm.op (u₂ : XSpace a) =
      (lam : ℂ) • (u₁ : XSpace a) at hfst
    rw [← hfst]; abel
  let w₁ : XSpace a := (1 : ℂ) • (u₁ : XSpace a) - SemigroupReal.freeOpLin ha hν1 hν2.le u₁
  have hw1_bd : ‖w₁‖ ≤ (2 + |lam| + Ps ^ 2 + cF * Ps) * hilbNorm (U : H2 a) := by
    dsimp only [w₁]; rw [one_smul, hfree1_eq]
    have h1 : ‖(u₁ : XSpace a)‖ ≤ hilbNorm (U : H2 a) := hu1_hn
    have h2 : ‖(lam : ℂ) • (u₁ : XSpace a)‖ ≤ |lam| * hilbNorm (U : H2 a) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hu1_hn (abs_nonneg _)
    have h3 : ‖Pr.Vm.op (u₁ : XSpace a)‖ ≤ (1 + Ps ^ 2) * hilbNorm (U : H2 a) :=
      (Pr.Vm.op.le_opNorm _).trans (mul_le_mul hVm_bd hu1_hn (norm_nonneg _) (by positivity))
    have h4 : ‖Pr.Bm.op (u₂ : XSpace a)‖ ≤ cF * Ps * hilbNorm (U : H2 a) :=
      (Pr.Bm.op.le_opNorm _).trans (mul_le_mul hBm_bd hu2_hn (norm_nonneg _) (by positivity))
    have htri1 := norm_sub_le (u₁ : XSpace a) ((lam : ℂ) • (u₁ : XSpace a) - Pr.Vm.op (u₁ : XSpace a) - Pr.Bm.op (u₂ : XSpace a))
    have htri2 := (norm_sub_le ((lam : ℂ) • (u₁ : XSpace a) - Pr.Vm.op (u₁ : XSpace a)) (Pr.Bm.op (u₂ : XSpace a))).trans
      (add_le_add (norm_sub_le ((lam : ℂ) • (u₁ : XSpace a)) (Pr.Vm.op (u₁ : XSpace a))) le_rfl)
    linarith only [htri1, htri2, h1, h2, h3, h4]
  have h1_sec : (1 : ℂ) ∈ Sectorial.sector 0 (3 * Real.pi / 4) := by
    refine ⟨by norm_num, ?_⟩; simp [Complex.arg_one]; positivity
  have h1_free : (1 : ℂ) ∈ SemigroupReal.freeOpen :=
    SemigroupReal.sector_three_pi_div_four_subset_freeOpen h1_sec
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  let y₁ : XSpace a := hermOp ha (Ring.inverse (1 + SemigroupReal.freeShiftOp ha hν1 hν2.le 1)) w₁
  have hy1_bd : ‖y₁‖ ≤ 4 * ‖w₁‖ := by
    have hop : ‖hermOp ha (Ring.inverse (1 + SemigroupReal.freeShiftOp ha hν1 hν2.le 1))‖ ≤ 4 :=
      (norm_hermOp_le ha _).trans
        (SemigroupReal.norm_inverse_one_add_le_four (SemigroupReal.norm_freeShiftOp_le_sector ha hν1 hν2.le h1_sec))
    exact ((hermOp ha _).le_opNorm w₁).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg w₁))
  have hu1_ouRes : SemigroupReal.ouRes ha 1 y₁ = (u₁ : XSpace a) := by
    have h := (SemigroupReal.freeRes_isResolventOn ha hν1 hν2.le).left 1 h1_free u₁
    exact h
  have hou1_eq : ouGen ha u₁ = (u₁ : XSpace a) - y₁ := by
    have hr := (SemigroupReal.ouRes_isResolventOn ha).right 1 h1_slit y₁
    have hsub : (⟨SemigroupReal.ouRes ha 1 y₁, (SemigroupReal.ouRes_isResolventOn ha).mem 1 h1_slit y₁⟩ : ouDomain ha) = u₁ :=
      Subtype.ext hu1_ouRes
    rw [hsub, hu1_ouRes, one_smul] at hr
    change (u₁ : XSpace a) - ouGen ha u₁ = y₁ at hr
    rw [← hr]; abel
  have hfm1 : Real.sqrt (formNormSq ha (u₁ : XSpace a)) ≤
      (2 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a) := by
    have h1 := BurnRows.formNormSq_le_norm_sq_add_ouGen_sq ha u₁
    have hou1_bd : ‖ouGen ha u₁‖ ≤ (1 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a) := by
      rw [hou1_eq]
      have htri := norm_sub_le (u₁ : XSpace a) y₁
      linarith only [htri, hu1_hn, hy1_bd, hw1_bd]
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have ha' : ‖(u₁ : XSpace a)‖ ^ 2 ≤ hilbNorm (U : H2 a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu1_hn 2
    have hb' : ‖ouGen ha u₁‖ ^ 2 ≤ ((1 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hou1_bd 2
    have hM0 : 0 ≤ (1 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a) := by positivity
    have hsq_exp : ((2 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a)) ^ 2 =
        hilbNorm (U : H2 a) ^ 2 + 2 * hilbNorm (U : H2 a) * ((1 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a)) +
        ((1 + 4 * (2 + |lam| + Ps ^ 2 + cF * Ps)) * hilbNorm (U : H2 a)) ^ 2 := by ring
    nlinarith only [h1, ha', hb', hM0, hhn0, hsq_exp]
  -- Evaluate `norm_ouRep_le` at `x = 3`, using `exp (4 a) ≤ Pb ^ 8`
  have hexp4a : Real.exp (a * (3 + 1 : ℝ) ^ 2 / 4) ≤ Pb ^ 8 := by
    have h1 : Real.exp (a / 2) ≤ Pb := by
      rw [hPb_eq]
      have hPlo := (Pstar_bounds ha1).1
      have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
      exact (le_mul_of_one_le_left (Real.exp_pos _).le hsa).trans hPlo
    have h4a : Real.exp (a * (3 + 1 : ℝ) ^ 2 / 4) = Real.exp (a / 2) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h4a]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1 8
  -- Collapse coefficient `2 * √2 * (3 + 4 * (2 + |lam| + 2 Ps^2 + 2 cF Ps)) ≤ K_bd * Pb^2`
  have hcoeff_bd : 2 * Real.sqrt 2 * (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps)) ≤ K_bd * Pb ^ 2 := by
    have hs2 : 2 * Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith only [this]
    have hPs2_le : Ps ^ 2 ≤ 4 * Pb ^ 2 := by nlinarith only [hPs_hi, hPs0, hPb0]
    have hcF_Ps : cF * Ps ≤ 400 * (1 + Cq_m) * (a + 1) ^ 7 * Pb ^ 2 := by
      dsimp only [cF]
      calc 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * Ps = 100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps ^ 2 := by ring
        _ ≤ 100 * (1 + Cq_m) * (a + 1) ^ 7 * (4 * Pb ^ 2) := by gcongr
        _ = 400 * (1 + Cq_m) * (a + 1) ^ 7 * Pb ^ 2 := by ring
    have h1a7 : (1 : ℝ) ≤ (a + 1) ^ 7 := one_le_pow₀ ha1_add
    have hinner : 3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps) ≤
        4000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
      have h1 : (11 : ℝ) ≤ 11 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
        have : (1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
          have : (1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν) := by nlinarith only [hCq0, hΩ0]
          have : (1 : ℝ) ≤ (a + 1) ^ 7 * Pb ^ 2 := by nlinarith only [h1a7, hPb2_ge1]
          nlinarith only [‹(1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν)›, this]
        linarith only [this]
      have h2 : 4 * |lam| ≤ 32 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
        have h1' : (1 : ℝ) ≤ (1 + Cq_m) * (a + 1) ^ 7 := by nlinarith only [hCq0, h1a7]
        calc 4 * |lam| ≤ 4 * (8 * (1 + innerOmega1 ν) * Pb ^ 2) := mul_le_mul_of_nonneg_left hlam_hi (by norm_num)
          _ = 32 * (1 + innerOmega1 ν) * Pb ^ 2 := by ring
          _ ≤ 32 * ((1 + Cq_m) * (a + 1) ^ 7) * (1 + innerOmega1 ν) * Pb ^ 2 := by gcongr; nlinarith only [h1']
          _ = 32 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by ring
      have h3 : 8 * Ps ^ 2 ≤ 32 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
        have : (1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 := by
          have : (1 : ℝ) ≤ (1 + Cq_m) * (1 + innerOmega1 ν) := by nlinarith only [hCq0, hΩ0]
          nlinarith only [this, h1a7]
        calc 8 * Ps ^ 2 ≤ 8 * (4 * Pb ^ 2) := by linarith only [hPs2_le]
          _ = 32 * 1 * Pb ^ 2 := by ring
          _ ≤ 32 * ((1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7) * Pb ^ 2 := by gcongr
          _ = 32 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by ring
      have h4 : 8 * (cF * Ps) ≤ 3200 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by
        calc 8 * (cF * Ps) ≤ 8 * (400 * (1 + Cq_m) * (a + 1) ^ 7 * Pb ^ 2) := by linarith only [hcF_Ps]
          _ = 3200 * (1 + Cq_m) * 1 * (a + 1) ^ 7 * Pb ^ 2 := by ring
          _ ≤ 3200 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by gcongr; linarith only [hΩ0]
      linarith only [h1, h2, h3, h4]
    calc 2 * Real.sqrt 2 * (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps))
        ≤ 3 * (4000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2) :=
          mul_le_mul hs2 hinner (by positivity) (by norm_num)
      _ ≤ K_bd * Pb ^ 2 := by
          have hnn : 0 ≤ (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7 * Pb ^ 2 := by positivity
          dsimp only [K_bd]; linarith only [hnn]
  have hPb10 : K_bd * Pb ^ 2 * hilbNorm (U : H2 a) * Pb ^ 8 = K_bd * Pb ^ 10 * hilbNorm (U : H2 a) := by ring
  constructor
  · have hb := norm_ouRep_le ha (mem_formDomain_of_ouDomain ha u₁) (by norm_num : (0 : ℝ) ≤ 3)
    have hsum : ‖(u₁ : XSpace a)‖ + Real.sqrt (formNormSq ha (u₁ : XSpace a)) ≤
        (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps)) * hilbNorm (U : H2 a) := by
      have : 0 ≤ (Ps ^ 2 + cF * Ps) * hilbNorm (U : H2 a) := by positivity
      linarith only [hu1_hn, hfm1, this]
    calc ‖ouRep ha (U : H2 a).1 3‖
        ≤ 2 * Real.sqrt 2 * (‖(u₁ : XSpace a)‖ + Real.sqrt (formNormSq ha (u₁ : XSpace a))) *
            Real.exp (a * (3 + 1 : ℝ) ^ 2 / 4) := hb
      _ ≤ 2 * Real.sqrt 2 * ((3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps)) * hilbNorm (U : H2 a)) * Pb ^ 8 := by
            gcongr
      _ = (2 * Real.sqrt 2 * (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps))) * hilbNorm (U : H2 a) * Pb ^ 8 := by ring
      _ ≤ (K_bd * Pb ^ 2) * hilbNorm (U : H2 a) * Pb ^ 8 := by gcongr
      _ = K_bd * Pb ^ 10 * hilbNorm (U : H2 a) := hPb10
  · have hb := norm_ouRep_le ha (mem_formDomain_of_ouDomain ha u₂) (by norm_num : (0 : ℝ) ≤ 3)
    have hsum : ‖(u₂ : XSpace a)‖ + Real.sqrt (formNormSq ha (u₂ : XSpace a)) ≤
        (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps)) * hilbNorm (U : H2 a) := by
      have : 0 ≤ (9 + 3 * |lam| + 6 * Ps ^ 2 + 6 * cF * Ps) * hilbNorm (U : H2 a) := by positivity
      linarith only [hu2_hn, hfm2, this]
    calc ‖ouRep ha (U : H2 a).2 3‖
        ≤ 2 * Real.sqrt 2 * (‖(u₂ : XSpace a)‖ + Real.sqrt (formNormSq ha (u₂ : XSpace a))) *
            Real.exp (a * (3 + 1 : ℝ) ^ 2 / 4) := hb
      _ ≤ 2 * Real.sqrt 2 * ((3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps)) * hilbNorm (U : H2 a)) * Pb ^ 8 := by
            gcongr
      _ = (2 * Real.sqrt 2 * (3 + 4 * (2 + |lam| + 2 * Ps ^ 2 + 2 * cF * Ps))) * hilbNorm (U : H2 a) * Pb ^ 8 := by ring
      _ ≤ (K_bd * Pb ^ 2) * hilbNorm (U : H2 a) * Pb ^ 8 := by gcongr
      _ = K_bd * Pb ^ 10 * hilbNorm (U : H2 a) := hPb10

/-- Classical real ODEs on `Ioi 0` for any real eigenmode `U ∈ (ouDomain ha)²` of `Canon.L` at a
fixed profile `β`. -/
private lemma outer_eigen_classical_odes {ν β lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β)
    (hc_prof : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hE_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β ξ = ProfileC1.refE K K' ν β ξ)
    (hR_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν β ξ = ProfileC1.refR K K' ν β ξ)
    (U : (ouDomain ha).prod (ouDomain ha))
    (hU_star : star (U : H2 (Canon.a K K' ν β)) = (U : H2 (Canon.a K K' ν β)))
    (hU_eig : Canon.L K K' ν β hν1 hν2 ha U = (lam : ℂ) • (U : H2 (Canon.a K K' ν β))) :
    let a := Canon.a K K' ν β
    let u : ℝ → ℝ := fun x => (ouRep ha (U : H2 a).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (U : H2 a).2 x).re
    (∀ x ≥ 0, ouRep ha (U : H2 a).1 x = (u x : ℂ) ∧ ouRep ha (U : H2 a).2 x = (v x : ℂ)) ∧
    ContinuousOn u (Ici 0) ∧ ContinuousOn v (Ici 0) ∧
    (∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x ∧
      ν * deriv (deriv u) x - a * x * deriv u x -
          (lam - Canon.mu K K' ν β + ProfileC1.refE K K' ν β x) * u x +
          (ProfileC1.refE K K' ν β x * (-ProfileC1.refF K K' ν β x)) * v x = 0 ∧
      deriv (deriv v) x - a * x * deriv v x -
          (lam - ProfileC1.refR K K' ν β x) * v x +
          (ν⁻¹ * ProfileC1.refE K K' ν β x) * u x = 0) := by
  intro a u v
  have hν0 : 0 < ν := by linarith only [hν1]
  let Pr := Canon.prof K K' ν β
  let u₁ : ouDomain ha := ⟨(U : H2 a).1, (Submodule.mem_prod.mp U.2).1⟩
  let u₂ : ouDomain ha := ⟨(U : H2 a).2, (Submodule.mem_prod.mp U.2).2⟩
  have hstar1 : star (u₁ : XSpace a) = u₁ := congrArg Prod.fst hU_star
  have hstar2 : star (u₂ : XSpace a) = u₂ := congrArg Prod.snd hU_star
  have hu_real : ∀ x ≥ 0, ouRep ha (u₁ : XSpace a) x = (u x : ℂ) := fun x hx => ouRep_eq_re_of_star ha u₁ hstar1 hx
  have hv_real : ∀ x ≥ 0, ouRep ha (u₂ : XSpace a) x = (v x : ℂ) := fun x hx => ouRep_eq_re_of_star ha u₂ hstar2 hx
  let u' : ℝ → ℝ := fun x => (ouRepD ha u₁ x).re
  let v' : ℝ → ℝ := fun x => (ouRepD ha u₂ x).re
  have hu'_real : ∀ x > 0, ouRepD ha u₁ x = (u' x : ℂ) := fun x hx => by
    have h1 := (ouRep_domain ha u₁).2.2.1 x hx
    have h2 : HasDerivAt (fun s => (u s : ℂ)) (u' x : ℂ) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).ofReal_comp
    have hev : ouRep ha (u₁ : XSpace a) =ᶠ[𝓝 x] fun s => (u s : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with s hs using hu_real s (mem_Ioi.mp hs).le
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hv'_real : ∀ x > 0, ouRepD ha u₂ x = (v' x : ℂ) := fun x hx => by
    have h1 := (ouRep_domain ha u₂).2.2.1 x hx
    have h2 : HasDerivAt (fun s => (v s : ℂ)) (v' x : ℂ) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).ofReal_comp
    have hev : ouRep ha (u₂ : XSpace a) =ᶠ[𝓝 x] fun s => (v s : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with s hs using hv_real s (mem_Ioi.mp hs).le
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  let ι : ℝ → Ici (0 : ℝ) := fun x => ⟨max x 0, le_max_right x 0⟩
  have hι_c : Continuous ι := (continuous_id.max continuous_const).subtype_mk fun x => le_max_right x 0
  let E_b : ℝ → ℝ := fun x => ProfileC1.refEBcf K K' ν β (ι x)
  let R_b : ℝ → ℝ := fun x => ProfileC1.refRBcf K K' ν β (ι x)
  have hEb_c : Continuous E_b := (ProfileC1.refEBcf K K' ν β).continuous.comp hι_c
  have hRb_c : Continuous R_b := (ProfileC1.refRBcf K K' ν β).continuous.comp hι_c
  have hEb_eq : ∀ x ≥ 0, E_b x = ProfileC1.refE K K' ν β x := fun x hx => by
    simp only [E_b, ι, max_eq_left hx, hE_val ⟨x, hx⟩]
  have hRb_eq : ∀ x ≥ 0, R_b x = ProfileC1.refR K K' ν β x := fun x hx => by
    simp only [R_b, ι, max_eq_left hx, hR_val ⟨x, hx⟩]
  have hfm1 : u₁.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha u₁
  have hfm2 : u₂.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha u₂
  have h1_lp : (ν : ℂ) • ouGen ha u₁ =
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u₁ +
      ((lam : ℂ) • u₁.1 - Pr.Vm.op u₁.1 - Pr.Bm.op u₂.1) := by
    have hfst := congrArg Prod.fst hU_eig
    change commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁ + Pr.Bm.op u₂.1 =
      (lam : ℂ) • u₁.1 at hfst
    rw [commonOp_eq_dil ha hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁] at hfst
    have hVm_op : mulOp Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁.1 = Pr.Vm.op u₁.1 := rfl
    rw [hVm_op] at hfst; rw [← hfst]; abel
  have h2_lp : ouGen ha u₂ = (lam : ℂ) • u₂.1 - (Pr.Cm hν0).op u₁.1 - (Pr.Rm hν0).op u₂.1 := by
    have hsnd := congrArg Prod.snd hU_eig
    change ouGen ha u₂ + ((Pr.Cm hν0).op u₁.1 + (Pr.Rm hν0).op u₂.1) = (lam : ℂ) • u₂.1 at hsnd
    rw [← hsnd]; abel
  let g1 : ℝ → ℂ := fun x =>
    ((ν⁻¹ : ℝ) : ℂ) * ((((1 - ν) * a : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha u₁ x) +
      (((lam - Canon.mu K K' ν β + E_b x : ℝ) : ℂ) * ouRep ha u₁.1 x +
        ((ν * R_b x : ℝ) : ℂ) * ouRep ha u₂.1 x))
  let g2 : ℝ → ℂ := fun x =>
    ((lam - R_b x : ℝ) : ℂ) * ouRep ha u₂.1 x - ((ν⁻¹ * E_b x : ℝ) : ℂ) * ouRep ha u₁.1 x
  have hg1_c : ContinuousOn g1 (Ici 0) :=
    continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
      (ouRep_domain ha u₁).1)).add
      (((Complex.continuous_ofReal.comp (continuous_const.add hEb_c)).continuousOn.mul (ouRep_spec ha hfm1).1).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul hRb_c)).continuousOn.mul (ouRep_spec ha hfm2).1)))
  have hg2_c : ContinuousOn g2 (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hRb_c)).continuousOn.mul (ouRep_spec ha hfm2).1).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul hEb_c)).continuousOn.mul (ouRep_spec ha hfm1).1)
  have h1_ae : (ouGen ha u₁ : ℝ → ℂ) =ᵐ[ouMeasure a] g1 := by
    have hnu_inv : ouGen ha u₁ = ((ν⁻¹ : ℝ) : ℂ) • ((ν : ℂ) • ouGen ha u₁) := by
      rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hν0.ne'), one_smul]
    rw [hnu_inv, h1_lp]
    filter_upwards [Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u₁ +
        ((lam : ℂ) • u₁.1 - Pr.Vm.op u₁.1 - Pr.Bm.op u₂.1)),
      Lp.coeFn_add ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u₁) ((lam : ℂ) • u₁.1 - Pr.Vm.op u₁.1 - Pr.Bm.op u₂.1),
      Lp.coeFn_smul (((1 - ν) * a : ℝ) : ℂ) (dilOp ha u₁),
      Lp.coeFn_sub ((lam : ℂ) • u₁.1 - Pr.Vm.op u₁.1) (Pr.Bm.op u₂.1),
      Lp.coeFn_sub ((lam : ℂ) • u₁.1) (Pr.Vm.op u₁.1),
      Lp.coeFn_smul (lam : ℂ) u₁.1,
      dilOp_ae ha u₁, Pr.Vm.op_ae (μ := ouMeasure a) u₁.1, Pr.Bm.op_ae (μ := ouMeasure a) u₂.1,
      (ouRep_spec ha hfm1).2.1, (ouRep_spec ha hfm2).2.1,
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x
      hsm hadd hsmD hsub1 hsub2 hsmL hdil hVm hBm hu1 hu2 hx
    rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hsmD, Pi.smul_apply, hsub1, Pi.sub_apply,
      hsub2, Pi.sub_apply, hsmL, Pi.smul_apply, hdil, hVm, hBm, hu1, hu2]
    simp only [smul_eq_mul]
    have hVmf : Pr.Vm.f x = Canon.mu K K' ν β - E_b x := by
      change Pr.μ - Pr.E x = _; rw [hc_prof.1, hc_prof.2.1, hEb_eq x hx.le]
      unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
    have hBmf : Pr.Bm.f x = -(ν * R_b x) := by
      change -(Pr.F x) = _; rw [congrFun hc_prof.2.2 x, hRb_eq x hx.le]
      simp only [profE, ProfileC1.refR, ProfileC1.refW, ProfileC1.refF, max_eq_left hx.le]
      field_simp [hν0.ne']
    rw [hVmf, hBmf]; dsimp only [g1]; push_cast; ring
  have h2_ae : (ouGen ha u₂ : ℝ → ℂ) =ᵐ[ouMeasure a] g2 := by
    rw [h2_lp]
    filter_upwards [Lp.coeFn_sub ((lam : ℂ) • u₂.1 - (Pr.Cm hν0).op u₁.1) ((Pr.Rm hν0).op u₂.1),
      Lp.coeFn_sub ((lam : ℂ) • u₂.1) ((Pr.Cm hν0).op u₁.1),
      Lp.coeFn_smul (lam : ℂ) u₂.1,
      (Pr.Cm hν0).op_ae (μ := ouMeasure a) u₁.1, (Pr.Rm hν0).op_ae (μ := ouMeasure a) u₂.1,
      (ouRep_spec ha hfm1).2.1, (ouRep_spec ha hfm2).2.1,
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x
      hsub1 hsub2 hsmL hCm hRm hu1 hu2 hx
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsmL, Pi.smul_apply, hCm, hRm, hu1, hu2]
    simp only [smul_eq_mul]
    have hCmf : (Pr.Cm hν0).f x = ν⁻¹ * E_b x := by
      change ν⁻¹ * Pr.E x = _; rw [hc_prof.1, hEb_eq x hx.le]
      unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
    have hRmf : (Pr.Rm hν0).f x = R_b x := by
      change ν⁻¹ * Pr.F x = _; rw [congrFun hc_prof.2.2 x, hRb_eq x hx.le]
      simp only [profE, ProfileC1.refR, ProfileC1.refW, ProfileC1.refF, max_eq_left hx.le, one_div]; ring
    rw [hCmf, hRmf]; dsimp only [g2]; push_cast; ring
  refine ⟨fun x hx => ⟨hu_real x hx, hv_real x hx⟩,
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha hfm1).1,
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha hfm2).1, fun x hx => ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hu_hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ouRep_domain ha u₁).2.2.1 t ht)
  have hv_hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ouRep_domain ha u₂).2.2.1 t ht)
  have hdu_ev : deriv u =ᶠ[𝓝 x] u' := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using (hu_hd t ht).deriv
  have hdv_ev : deriv v =ᶠ[𝓝 x] v' := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using (hv_hd t ht).deriv
  have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (ouGen_classical ha u₁ hg1_c h1_ae hx0)
  have hd2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (ouGen_classical ha u₂ hg2_c h2_ae hx0)
  have hd1' : HasDerivAt (deriv u) ((((a * x : ℝ) : ℂ) * ouRepD ha u₁ x + g1 x).re) x :=
    hd1.congr_of_eventuallyEq hdu_ev
  have hd2' : HasDerivAt (deriv v) ((((a * x : ℝ) : ℂ) * ouRepD ha u₂ x + g2 x).re) x :=
    hd2.congr_of_eventuallyEq hdv_ev
  refine ⟨(hu_hd x hx).differentiableAt, hd1'.differentiableAt,
    (hv_hd x hx).differentiableAt, hd2'.differentiableAt, ?_, ?_⟩
  · rw [(hu_hd x hx).deriv, hd1'.deriv]
    have hre1 : ((((a * x : ℝ) : ℂ) * ouRepD ha u₁ x + g1 x).re) =
        ν⁻¹ * (a * x * u' x + (lam - Canon.mu K K' ν β + E_b x) * u x + (ν * R_b x) * v x) := by
      dsimp only [g1]
      rw [hu'_real x hx0, hu_real x hx0.le, hv_real x hx0.le]
      have h1 : (((a * x : ℝ) : ℂ) * (u' x : ℂ) +
          ((ν⁻¹ : ℝ) : ℂ) * ((((1 - ν) * a : ℝ) : ℂ) * ((x : ℂ) * (u' x : ℂ)) +
            (((lam - Canon.mu K K' ν β + E_b x : ℝ) : ℂ) * (u x : ℂ) +
              ((ν * R_b x : ℝ) : ℂ) * (v x : ℂ)))) =
          ((a * x * u' x + ν⁻¹ * (((1 - ν) * a) * (x * u' x) +
            ((lam - Canon.mu K K' ν β + E_b x) * u x + (ν * R_b x) * v x)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.ofReal_re]
      field_simp [hν0.ne']; ring
    have hEf : ν * R_b x = ProfileC1.refE K K' ν β x * ProfileC1.refF K K' ν β x := by
      rw [hRb_eq x hx0.le]; unfold ProfileC1.refR ProfileC1.refE; field_simp [hν0.ne']
    rw [hre1, hEb_eq x hx0.le, hEf]
    field_simp [hν0.ne']; ring
  · rw [(hv_hd x hx).deriv, hd2'.deriv]
    have hre2 : ((((a * x : ℝ) : ℂ) * ouRepD ha u₂ x + g2 x).re) =
        a * x * v' x + (lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x := by
      dsimp only [g2]
      rw [hv'_real x hx0, hu_real x hx0.le, hv_real x hx0.le]
      have h1 : (((a * x : ℝ) : ℂ) * (v' x : ℂ) +
          (((lam - R_b x : ℝ) : ℂ) * (v x : ℂ) - ((ν⁻¹ * E_b x : ℝ) : ℂ) * (u x : ℂ))) =
          ((a * x * v' x + ((lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.ofReal_re]; ring
    rw [hre2, hEb_eq x hx0.le, hRb_eq x hx0.le]; ring

set_option maxHeartbeats 1600000 in
/-- Point-level polynomial physical tail and uniform Gaussian moments of EVERY order `k : ℕ` for any
real outer eigenmode `U ∈ (ouDomain ha)²` of `Canon.L` with `400 ≤ lam ≤ 8 (1 + Ω₁) Pb²` and
`hilbNorm U = n > 0`. -/
private lemma outer_eigen_moments_at {ν β lam Ps Pb Cq_m n : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a K K' ν β) (ha800 : 800 ≤ Canon.a K K' ν β)
    (hc_prof : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hPs0 : 0 < Ps) (hPb8 : (10 : ℝ) ^ 8 ≤ Pb) (hPs_hi : Ps ≤ 2 * Pb) (hCq0 : 0 ≤ Cq_m)
    (hμ_pos : 0 < Canon.mu K K' ν β) (hμ_le1 : Canon.mu K K' ν β ≤ 1)
    (hE_le : ∀ x, 0 < x → (Canon.prof K K' ν β).E x ≤ Ps ^ 2)
    (hF_le : ∀ x, 0 < x → (Canon.prof K K' ν β).F x ^ 2 ≤
      (100 * (1 + Cq_m) * (Canon.a K K' ν β + 1) ^ 7 * Ps) ^ 2 * (Canon.prof K K' ν β).E x)
    (hE_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β ξ = ProfileC1.refE K K' ν β ξ)
    (hR_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν β ξ = ProfileC1.refR K K' ν β ξ)
    (hPb_eq : Pb = Pstar (Canon.a K K' ν β))
    (hα_pos : 0 < Canon.mu K K' ν β / Canon.a K K' ν β)
    (hα_le : Canon.mu K K' ν β / Canon.a K K' ν β ≤ 1 / 4)
    (hhot : ∀ x ≥ (3 : ℝ),
      Pb ^ 2 / (50 * x ^ 2) ≤ ProfileC1.refE K K' ν β x ∧
      ProfileC1.refE K K' ν β x ≤ 6 * Pb ^ 2 / x ^ 2 ∧
      0 ≤ ProfileC1.refR K K' ν β x ∧
      ProfileC1.refR K K' ν β x ≤ Pb ^ (-(10 : ℝ)) * x ^ (-2 + Canon.mu K K' ν β / Canon.a K K' ν β))
    (hΩ0 : 0 ≤ innerOmega1 ν)
    (hlam_lo : 400 ≤ lam) (hlam_hi : |lam| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2)
    (hn_pos : 0 < n)
    (U : (ouDomain ha).prod (ouDomain ha))
    (hU_star : star (U : H2 (Canon.a K K' ν β)) = (U : H2 (Canon.a K K' ν β)))
    (hU_eig : Canon.L K K' ν β hν1 hν2.le ha U = (lam : ℂ) • (U : H2 (Canon.a K K' ν β)))
    (hU_norm : hilbNorm (U : H2 (Canon.a K K' ν β)) = n)
    (k : ℕ) :
    let a := Canon.a K K' ν β
    let K_bd : ℝ := 20000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7
    let C_m : ℝ := (Wave2.outerdiagv4_moments (cP := 1 / 4) (B := 13) (R_0 := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).choose
    IntegrableOn (fun x => (1 + x) ^ (2 * k) *
      (‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume ∧
    ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) *
      (‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2) * gw a x ≤
      ((1 + 6) ^ (2 * k) + C_m * K_bd ^ 2 * (1 / 4 : ℝ) ^ (-(26 : ℝ)) * a ^ (26 : ℝ)) * n ^ 2 := by
  intro a K_bd C_m
  have hν0 : 0 < ν := by linarith only [hν1]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hPb1 : 1 ≤ Pb := by linarith only [hPb8]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hμ1 : |(Canon.prof K K' ν β).μ| ≤ 1 := by rw [hc_prof.2.1, abs_of_pos hμ_pos]; exact hμ_le1
  have hKbd_pos : 0 < K_bd := by dsimp only [K_bd]; positivity
  -- Boundary bound at `x = 3` and classical real ODEs on `Ioi 0`
  obtain ⟨hbd1_c, hbd2_c⟩ := outer_eigen_bd_at_three hν1 hν2 ha ha800 hc_prof hPs0 hPb1 hPs_hi
    hCq0 hμ1 hE_le hF_le hlam_hi hΩ0 hPb_eq U hU_eig
  rw [hU_norm] at hbd1_c hbd2_c
  obtain ⟨hreal, hu_c, hv_c, hode⟩ := outer_eigen_classical_odes hν1 hν2.le ha hc_prof hE_val hR_val U hU_star hU_eig
  let u : ℝ → ℝ := fun x => (ouRep ha (U : H2 a).1 x).re
  let v : ℝ → ℝ := fun x => (ouRep ha (U : H2 a).2 x).re
  have hu_norm_eq : ∀ x ≥ 0, ‖ouRep ha (U : H2 a).1 x‖ = |u x| := fun x hx => by
    rw [(hreal x hx).1, Complex.norm_real, Real.norm_eq_abs]
  have hv_norm_eq : ∀ x ≥ 0, ‖ouRep ha (U : H2 a).2 x‖ = |v x| := fun x hx => by
    rw [(hreal x hx).2, Complex.norm_real, Real.norm_eq_abs]
  have hsq_eq : ∀ x ≥ 0, ‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2 =
      u x ^ 2 + v x ^ 2 := fun x hx => by
    rw [hu_norm_eq x hx, hv_norm_eq x hx, sq_abs, sq_abs]
  -- `L²(ouMeasure a)` integrability and integral `= n^2`
  have hu1_fm : (U : H2 a).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨(U : H2 a).1, (Submodule.mem_prod.mp U.2).1⟩
  have hu2_fm : (U : H2 a).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨(U : H2 a).2, (Submodule.mem_prod.mp U.2).2⟩
  have hgw_exp : ∀ x : ℝ, gw a x = Real.exp (-(a * x ^ 2 / 2)) := fun x => by unfold gw; congr 1; ring
  have hint_comp : ∀ (w : XSpace a), w ∈ formDomain ha →
      IntegrableOn (fun x => ‖ouRep ha w x‖ ^ 2 * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) volume := fun w hw => by
    have hm : Integrable (fun x => ‖ouRep ha w x‖ ^ 2) (ouMeasure a) :=
      ((Lp.memLp w).ae_eq (ouRep_spec ha hw).2.1).integrable_norm_pow two_ne_zero
    have hm' : IntegrableOn (fun x => ‖ouRep ha w x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) volume := by
      unfold ouMeasure at hm
      exact (integrable_withDensity_iff (measurable_ouDensity _)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm
    refine hm'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw, hgw_exp]
  have hint_Ioi : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) volume := by
    have hsum := (hint_comp (U : H2 a).1 hu1_fm).add (hint_comp (U : H2 a).2 hu2_fm)
    refine hsum.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; rw [← add_mul, hsq_eq x (mem_Ioi.mp hx).le]
  have hint_Ici : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2))) (Ici 0) volume :=
    hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_val : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)) = n ^ 2 := by
    have hmn := Canon.movingNormSq_self ha (dom0OfDom ha U)
    rw [dom0Incl_dom0OfDom] at hmn
    have hhn_sq : hilbNormSq (U : H2 a) = n ^ 2 := by
      rw [← hU_norm]; unfold hilbNorm; exact (Real.sq_sqrt (by unfold hilbNormSq; positivity)).symm
    rw [hhn_sq] at hmn
    rw [← hmn]; unfold Canon.movingNormSq
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [dom0Incl_dom0OfDom, hsq_eq x (mem_Ioi.mp hx).le, hgw_exp]
  -- Physical tail envelope on `[3, ∞)` via `Wave2.outerdiagv4_physical_tail`
  let A_t : ℝ := K_bd * Pb ^ 10 * n
  let Cv_t : ℝ := Pb ^ 3 * A_t
  have hAt_pos : 0 < A_t := by dsimp only [A_t]; positivity
  have hCvt_pos : 0 < Cv_t := by dsimp only [Cv_t]; positivity
  have htail := Wave2.outerdiagv4_physical_tail (a := a) (ν := ν) (lam := lam) (μ := Canon.mu K K' ν β)
    (xh := 3) (A := A_t) (Cv := Cv_t)
    (by linarith only [ha800]) hν1 hν2.le (by norm_num) hAt_pos hCvt_pos
    (by linarith only [hlam_lo]) (by linarith only [hlam_lo, hμ_le1])
    (u := u) (v := v) (E := ProfileC1.refE K K' ν β)
    (f := fun x => -ProfileC1.refF K K' ν β x) (r := ProfileC1.refR K K' ν β)
    (U := Ioi 0) isOpen_Ioi (fun x hx => by change (0 : ℝ) < x; linarith only [mem_Ici.mp hx])
    hu_c hv_c
    (fun x hx => (hode x hx).1) (fun x hx => (hode x (by change (0 : ℝ) < x; linarith only [mem_Ioi.mp hx])).2.1)
    (fun x hx => (hode x hx).2.2.1) (fun x hx => (hode x (by change (0 : ℝ) < x; linarith only [mem_Ioi.mp hx])).2.2.2.1)
    (fun x hx => (hode x (by change (0 : ℝ) < x; linarith only [mem_Ioi.mp hx])).2.2.2.2.1)
    (fun x hx => (hode x (by change (0 : ℝ) < x; linarith only [mem_Ioi.mp hx])).2.2.2.2.2)
    (fun x _ => (Real.exp_pos _).le)
    (fun x hx => by
      have hx3 : (3 : ℝ) ≤ x := (mem_Ioi.mp hx).le
      have hx1 : (1 : ℝ) ≤ x := by linarith only [hx3]
      have hx0 : 0 < x := by linarith only [hx3]
      obtain ⟨hE_lo, _, hr0, hr_hi⟩ := hhot x hx3
      have hEf_abs : |ProfileC1.refE K K' ν β x * (-ProfileC1.refF K K' ν β x)| ≤ ProfileC1.refR K K' ν β x := by
        have h1 : ProfileC1.refE K K' ν β x * (-ProfileC1.refF K K' ν β x) = -(ν * ProfileC1.refR K K' ν β x) := by
          unfold ProfileC1.refR ProfileC1.refE; field_simp [hν0.ne']
        rw [h1, abs_neg, abs_of_nonneg (mul_nonneg hν0.le hr0)]
        exact mul_le_of_le_one_left hr0 hν2.le
      have hPb_fac : Pb ^ (-(10 : ℝ)) * Pb ^ (3 : ℝ) ≤ Pb ^ 2 / 100 := by
        have h1 : Pb ^ (-(10 : ℝ)) * Pb ^ (3 : ℝ) = Pb ^ (-(7 : ℝ)) := by
          rw [← Real.rpow_add hPb0]; norm_num
        rw [h1, Real.rpow_neg hPb0.le, le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        have h2 : Pb ^ (-(7 : ℝ)) = (Pb ^ (7 : ℝ))⁻¹ := Real.rpow_neg hPb0.le 7
        rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hPb0 7)]
        have hP7 : (1 : ℝ) ≤ Pb ^ (7 : ℝ) := Real.one_le_rpow hPb1 (by norm_num)
        have hP2 : (100 : ℝ) ≤ Pb ^ 2 := by nlinarith only [hPb8]
        nlinarith only [hP7, hP2]
      have hx_fac : x ^ (-2 + Canon.mu K K' ν β / a) ≤ x ^ (-(2 : ℝ)) * (1 + x) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_add hx0]
        gcongr
        calc x ^ (Canon.mu K K' ν β / a) ≤ (1 + x) ^ (Canon.mu K K' ν β / a) :=
              Real.rpow_le_rpow hx0.le (by linarith only) hα_pos.le
          _ ≤ (1 + x) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) hα_le
      have hx_inv2 : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
        rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc |ProfileC1.refE K K' ν β x * (-ProfileC1.refF K K' ν β x)| * Cv_t
          ≤ ProfileC1.refR K K' ν β x * (Pb ^ (3 : ℝ) * A_t) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_right hEf_abs hCvt_pos.le
        _ ≤ (Pb ^ (-(10 : ℝ)) * x ^ (-2 + Canon.mu K K' ν β / a)) * (Pb ^ (3 : ℝ) * A_t) := by gcongr
        _ = (Pb ^ (-(10 : ℝ)) * Pb ^ (3 : ℝ)) * x ^ (-2 + Canon.mu K K' ν β / a) * A_t := by ring
        _ ≤ (Pb ^ 2 / 100) * (x ^ (-(2 : ℝ)) * (1 + x) ^ ((1 : ℝ) / 4)) * A_t := by gcongr
        _ = (1 / 2) * (Pb ^ 2 / (50 * x ^ 2)) * (A_t * (1 + x) ^ ((1 : ℝ) / 4)) := by
              rw [hx_inv2]; field_simp [hx0.ne']; ring
        _ ≤ (1 / 2) * ProfileC1.refE K K' ν β x * (A_t * (1 + x) ^ ((1 : ℝ) / 4)) := by gcongr)
    (fun x hx => by
      have hx3 : (3 : ℝ) ≤ x := (mem_Ioi.mp hx).le
      have hx1 : (1 : ℝ) ≤ x := by linarith only [hx3]
      have hx0 : 0 < x := by linarith only [hx3]
      obtain ⟨_, hE_hi, hr0, hr_hi⟩ := hhot x hx3
      have hr_le1 : ProfileC1.refR K K' ν β x ≤ 1 := by
        have hP : Pb ^ (-(10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPb1 (by norm_num)
        have hX : x ^ (-2 + Canon.mu K K' ν β / a) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hα_le])
        exact hr_hi.trans ((mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hx0.le _)).trans (by rw [one_mul]; exact hX))
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have hp0_le : (1 + x) ^ ((1 : ℝ) / 4) ≤ x ^ 2 := by
        have h1 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by norm_num)
        rw [Real.rpow_one] at h1
        nlinarith only [h1, hx3]
      have hterm2 : |ν⁻¹ * ProfileC1.refE K K' ν β x| * (A_t * (1 + x) ^ ((1 : ℝ) / 4)) ≤ 12 * Cv_t := by
        have hE0 : 0 ≤ ProfileC1.refE K K' ν β x := (Real.exp_pos _).le
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) hE0)]
        have h1 : ν⁻¹ * ProfileC1.refE K K' ν β x ≤ 12 * Pb ^ 2 / x ^ 2 := by
          calc ν⁻¹ * ProfileC1.refE K K' ν β x ≤ 2 * (6 * Pb ^ 2 / x ^ 2) :=
                mul_le_mul hνi hE_hi (Real.exp_pos _).le zero_le_two
            _ = 12 * Pb ^ 2 / x ^ 2 := by ring
        calc (ν⁻¹ * ProfileC1.refE K K' ν β x) * (A_t * (1 + x) ^ ((1 : ℝ) / 4))
            ≤ (12 * Pb ^ 2 / x ^ 2) * (A_t * x ^ 2) := by gcongr
          _ = 12 * Pb ^ 2 * A_t := by field_simp [hx0.ne']
          _ ≤ 12 * (Pb ^ 3 * A_t) := by
                have hP23 : Pb ^ 2 ≤ Pb ^ 3 := pow_le_pow_right₀ hPb1 (by norm_num)
                nlinarith only [hP23, hAt_pos]
          _ = 12 * Cv_t := rfl
      have hterm1 : ProfileC1.refR K K' ν β x * Cv_t ≤ Cv_t := mul_le_of_le_one_left hCvt_pos.le hr_le1
      nlinarith only [hterm1, hterm2, hlam_lo, hCvt_pos])
    (by
      rw [← hu_norm_eq 3 (by norm_num)]
      have h14 : (1 : ℝ) ≤ (1 + 3 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
      exact hbd1_c.trans (le_mul_of_one_le_right hAt_pos.le h14))
    (by
      rw [← hv_norm_eq 3 (by norm_num)]
      have hP3 : (1 : ℝ) ≤ Pb ^ 3 := one_le_pow₀ hPb1
      exact hbd2_c.trans (le_mul_of_one_le_left hAt_pos.le hP3))
    hint_Ici
  -- Apply `Wave2.outerdiagv4_moments` with `cP = 1/4`, `B = 13`, `R_0 = 6`
  have hPb_upper : Pb ≤ (1 / (1 / 4 : ℝ)) * a * Real.exp (a / 2) := by
    rw [hPb_eq]
    have hP_hi := (Pstar_bounds ha1).2
    have hsq : Real.sqrt a ≤ a := by rw [Real.sqrt_le_left ha.le]; nlinarith only [ha1]
    have h14 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [h14]
    exact hP_hi.trans (by nlinarith only [hsq, Real.exp_pos (a / 2)])
  have htail_B : ∀ x, (6 : ℝ) ≤ x →
      |u x| ≤ K_bd * Pb ^ (13 : ℝ) * n * (1 + x) ^ ((1 : ℝ) / 4) ∧ |v x| ≤ K_bd * Pb ^ (13 : ℝ) * n := fun x hx => by
    obtain ⟨hu_b, hv_b⟩ := htail x (by linarith only [hx])
    have hP13 : Pb ^ (13 : ℝ) = Pb ^ 13 := by
      rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hAt_le : A_t ≤ K_bd * Pb ^ (13 : ℝ) * n := by
      rw [hP13]; dsimp only [A_t]
      have hP3 : Pb ^ 10 ≤ Pb ^ 13 := pow_le_pow_right₀ hPb1 (by norm_num)
      gcongr
    have hCvt_eq : Cv_t = K_bd * Pb ^ (13 : ℝ) * n := by rw [hP13]; dsimp only [Cv_t, A_t]; ring
    exact ⟨hu_b.trans (mul_le_mul_of_nonneg_right hAt_le (by positivity)), hv_b.trans hCvt_eq.le⟩
  have hm_spec := (Wave2.outerdiagv4_moments (cP := 1 / 4) (B := 13) (R_0 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).choose_spec
  obtain ⟨hm_int, hm_le⟩ := hm_spec.2 ha1 hPb1 hKbd_pos.le hn_pos.le hPb_upper
    hint_val.le hint_Ioi
    ((hu_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((hv_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    htail_B
  have hcongr_fn : EqOn (fun x => (1 + x) ^ (2 * k) * (u x ^ 2 + v x ^ 2) * Real.exp (-(a * x ^ 2 / 2)))
      (fun x => (1 + x) ^ (2 * k) * (‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2) * gw a x)
      (Ioi 0) := fun x hx => by
    dsimp only; rw [hsq_eq x (mem_Ioi.mp hx).le, hgw_exp]
  refine ⟨hm_int.congr_fun hcongr_fn measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_fn]
  have hpow_eq : ((1 + 6) ^ (2 * k) + C_m * K_bd ^ 2 * (1 / 4 : ℝ) ^ (-(2 : ℝ) * 13) * a ^ (2 * (13 : ℝ))) * n ^ 2 =
      ((1 + 6) ^ (2 * k) + C_m * K_bd ^ 2 * (1 / 4 : ℝ) ^ (-(26 : ℝ)) * a ^ (26 : ℝ)) * n ^ 2 := by
    norm_num
  exact hm_le.trans hpow_eq.le

set_option maxHeartbeats 2400000 in
/-- **Track A Item 4b — Lemma `outerdiagv4:moments` (`paper.txt` lines 18613–18622)** instantiated
on the constructed `ColdFamily K K'` and named canonical columns `Canon.Phi1/2/F`, with a single
`k`-independent threshold `β_min`.

Existential binders: ONLY the constants `ε_star, β_min : ℝ`, the constant sequences
`C_mom, D_mom : ℕ → ℝ`, and proofs `hν1, hν2`. -/
theorem outerdiagv4_moments_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ (C_mom D_mom : ℕ → ℝ) (β_min : ℝ),
          (∀ k : ℕ, 1 ≤ C_mom k ∧ 0 ≤ D_mom k) ∧
          ∀ β ≥ β_min,
            0 < Canon.a K K' ν β ∧
            ∀ (ha : 0 < Canon.a K K' ν β) (k : ℕ),
              let a := Canon.a K K' ν β
              let Pb := Canon.Pb K K' ν β
              let N_k := C_mom k * (a + 1) ^ D_mom k
              (IntegrableOn (fun x => (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume ∧
               Real.sqrt (∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.Phi1 K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) ≤
                 N_k * outerScale1 a Pb) ∧
              (IntegrableOn (fun x => (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume ∧
               Real.sqrt (∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.Phi2 K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) ≤
                 N_k * outerScale2 a Pb) ∧
              (IntegrableOn (fun x => (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume ∧
               Real.sqrt (∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) *
                  (‖ouRep ha (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a).1 x‖ ^ 2 +
                   ‖ouRep ha (Canon.PhiF K K' ν β hν1 hν2.le ha : H2 a).2 x‖ ^ 2) * gw a x) ≤
                 N_k * outerScaleF a Pb) := by
  obtain ⟨ε₁, hε₁, hst_bun⟩ := outer_static_and_C1_bundle hF
  obtain ⟨ε₂, hε₂, hfive_bun⟩ := Canon.frozenallv4_five_family' hF
  obtain ⟨ε₃, hε₃, hfast_bun⟩ := Canon.fasttransferv4_theorem_family' hF
  obtain ⟨β_hot, hhot_all⟩ := hot_fuel_profile_family hF (Astar := 10) (by norm_num)
  obtain ⟨β_s8, hs8_all⟩ := ProfileC1.assemblev3_step8_Linfty_C1 hF
  obtain ⟨β_Z, hZ_all⟩ := mZero_spec hF
  obtain ⟨β_R, hR_all⟩ := rel_facts hF
  refine ⟨min (min ε₁ ε₂) ε₃, lt_min (lt_min hε₁ hε₂) hε₃, fun {ν} hL1 hL2 => ?_⟩
  have hL_1 : ν⁻¹ < 1 + ε₁ := by linarith only [hL2, (min_le_left (min ε₁ ε₂) ε₃).trans (min_le_left ε₁ ε₂)]
  have hL_2 : ν⁻¹ < 1 + ε₂ := by linarith only [hL2, (min_le_left (min ε₁ ε₂) ε₃).trans (min_le_right ε₁ ε₂)]
  have hL_3 : ν⁻¹ < 1 + ε₃ := by linarith only [hL2, min_le_right (min ε₁ ε₂) ε₃]
  obtain ⟨hν1, hν2, ρ_f, _, _, β_st, hΩ₁, _, _, _, _, hst_all⟩ := hst_bun hL1 hL_1
  obtain ⟨_, _, _, _, _, _, _, β_5, _, _, _, _, _, _, _, _, _, _, _, hfive_all⟩ := hfive_bun hL1 hL_2
  obtain ⟨_, _, _, _, _, _, β_fast, _, _, _, _, _, _, _, hfast_all⟩ :=
    hfast_bun hL1 hL_3 (c_strip := 1 / 32) (by norm_num) (by norm_num) (A₀ := 6) (by norm_num)
  obtain ⟨Cq_m, hCqm0, β_lp, hlp_all⟩ := left_action_profile_bundle hF hν1 hν2
  obtain ⟨_, _, _, _, _, _, β_cs, hcs_all⟩ := Canon.canon_central_static_family hF hν1 hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let C_m_seq : ℕ → ℝ := fun k => (Wave2.outerdiagv4_moments (cP := 1 / 4) (B := 13) (R_0 := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).choose
  let C_mom : ℕ → ℝ := fun k =>
    max ((7 : ℝ) ^ k + Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν))) 1
  let D_mom : ℕ → ℝ := fun _ => 20
  let β_min : ℝ := max (max (max β_st β_5) (max β_fast β_lp))
    (max (max β_cs β_hot) (max (max β_s8 β_Z) β_R))
  refine ⟨hν1, hν2, C_mom, D_mom, β_min, fun k => ⟨le_max_right _ _, by norm_num⟩, fun β hβ => ?_⟩
  simp only [β_min, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_st, hβ_5⟩, ⟨hβ_fast, hβ_lp⟩⟩, ⟨⟨hβ_cs, hβ_hot⟩, ⟨⟨hβ_s8, hβ_Z⟩, hβ_R⟩⟩⟩ := hβ
  obtain ⟨ha_ex, hst_β⟩ := hst_all β hβ_st
  refine ⟨ha_ex, fun ha k => ?_⟩
  let a := Canon.a K K' ν β
  let Ps := Canon.Ps K K' ν β
  let Pb := Canon.Pb K K' ν β
  obtain ⟨ha800, hPs1, hPb1, _, hPs_hi_Pb, hc_prof, _,
    hlam1_abs, hlam2_abs, hlamF_abs, _, _, _, _, _, _, _, _, _, _, ⟨δ, Hc1⟩⟩ := hst_β ha
  obtain ⟨_, _, hE_le, hF_le, _⟩ := hlp_all β hβ_lp ha
  obtain ⟨_, _, _, _, hμ_pos, hμ_le1, _, _, _, _, _⟩ := (hcs_all β hβ_cs).2 ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hd1_5, _, _, _, hd2_5, _, _, _, _, _, _, _, _⟩ := (hfive_all β hβ_5).2 ha
  obtain ⟨_, _, _, _, _, h6a2_lamF, _⟩ := (hfast_all β hβ_fast).2 ha
  obtain ⟨hy, hy0⟩ := hZ_all β hβ_Z ν hνI
  obtain ⟨F_rel, -⟩ := hR_all β hβ_R ν hνI _ hy hy0
  obtain ⟨hα_pos, hα_le, hhot_raw⟩ := hhot_all β hβ_hot ν hνI
  have hER_val := (hs8_all ν hνI).2.2 β hβ_s8
  have hE_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β ξ = ProfileC1.refE K K' ν β ξ := fun ξ => (hER_val ξ).1
  have hR_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν β ξ = ProfileC1.refR K K' ν β ξ := fun ξ => (hER_val ξ).2
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hPb_eq : Pb = Pstar a := rfl
  have hPb8 : (10 : ℝ) ^ 8 ≤ Pb := F_rel.hPb
  -- Show `3 ≥ aR β y + 20 * 13 * log Pb / Pb`
  have hcut3 : aR β (mZero K K' β ν) + 20 * ((10 : ℝ) + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ 3 := by
    have hR2 : aR β (mZero K K' β ν) < 2 := F_rel.hR2
    have hlog_le : Real.log Pb ≤ 2 * Real.sqrt Pb := by
      have hsq : Real.log Pb = 2 * Real.log (Real.sqrt Pb) := by
        rw [Real.log_sqrt hPb0.le]; ring
      rw [hsq]
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hPb0)
      linarith only [this]
    have hsqP : (10 : ℝ) ^ 4 ≤ Real.sqrt Pb := by
      rw [Real.le_sqrt (by norm_num) hPb0.le]; norm_num at hPb8 ⊢; linarith only [hPb8]
    have hfrac : 20 * ((10 : ℝ) + 3) * Real.log Pb / Pb ≤ 1 := by
      rw [div_le_iff₀ hPb0]
      have hPb_sq : Real.sqrt Pb * Real.sqrt Pb = Pb := Real.mul_self_sqrt hPb0.le
      nlinarith only [hlog_le, hsqP, hPb_sq]
    change aR β (mZero K K' β ν) + 20 * ((10 : ℝ) + 3) * Real.log Pb / Pb ≤ 3
    linarith only [hR2, hfrac]
  have hhot : ∀ x ≥ (3 : ℝ),
      Pb ^ 2 / (50 * x ^ 2) ≤ ProfileC1.refE K K' ν β x ∧
      ProfileC1.refE K K' ν β x ≤ 6 * Pb ^ 2 / x ^ 2 ∧
      0 ≤ ProfileC1.refR K K' ν β x ∧
      ProfileC1.refR K K' ν β x ≤ Pb ^ (-(10 : ℝ)) * x ^ (-2 + Canon.mu K K' ν β / a) := fun x hx => by
    obtain ⟨h1, h2, _, _, h5, h6, _⟩ := hhot_raw x (hcut3.trans hx)
    exact ⟨h1, h2, h5, h6⟩
  -- Eigenvalue bounds `400 ≤ lam_j` and `|lam_j| ≤ 8 (1 + Ω₁) Pb²`
  have ha_le_2Pb : a ≤ 2 * Pb := by
    have h1 := (Pstar_bounds ha1).1
    have h2 : a / 2 + 1 ≤ Real.exp (a / 2) := by linarith only [Real.add_one_le_exp (a / 2)]
    have h3 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    change √a * Real.exp (a / 2) ≤ Pb at h1
    nlinarith only [h1, h2, h3, Real.exp_pos (a / 2)]
  have hPb2_ge_Pb : Pb ≤ Pb ^ 2 := by nlinarith only [hPb1]
  have hlam1_lo : 400 ≤ Canon.lam1 K K' ν β := by
    rw [dist_eq_norm, show (Canon.lam1 K K' ν β : ℂ) - (a : ℂ) = ((Canon.lam1 K K' ν β - a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hd1_5
    linarith only [(abs_lt.mp hd1_5).1, ha800]
  have hlam2_lo : 400 ≤ Canon.lam2 K K' ν β := by
    rw [dist_eq_norm, show (Canon.lam2 K K' ν β : ℂ) - 2 * (a : ℂ) = ((Canon.lam2 K K' ν β - 2 * a : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hd2_5
    linarith only [(abs_lt.mp hd2_5).1, ha800]
  have hlamF_lo : 400 ≤ Canon.lamF K K' ν β := by nlinarith only [h6a2_lamF, ha800]
  have hlam1_hi : |Canon.lam1 K K' ν β| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2 := by
    nlinarith only [hlam1_abs, ha_le_2Pb, hPb2_ge_Pb, hΩ₁, sq_nonneg Pb]
  have hlam2_hi : |Canon.lam2 K K' ν β| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2 := by
    nlinarith only [hlam2_abs, ha_le_2Pb, hPb2_ge_Pb, hΩ₁, sq_nonneg Pb]
  have hlamF_hi : |Canon.lamF K K' ν β| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2 := by
    nlinarith only [hlamF_abs, sq_nonneg Pb]
  -- Collapse helper from `outer_eigen_moments_at` to `Real.sqrt (∫ ...) ≤ C_mom k * (a + 1) ^ 20 * n`
  have hcollapse : ∀ {lam n : ℝ} {U : (ouDomain ha).prod (ouDomain ha)},
      400 ≤ lam → |lam| ≤ 8 * (1 + innerOmega1 ν) * Pb ^ 2 → 0 < n →
      star (U : H2 a) = (U : H2 a) →
      Canon.L K K' ν β hν1 hν2.le ha U = (lam : ℂ) • (U : H2 a) →
      hilbNorm (U : H2 a) = n →
      IntegrableOn (fun x => (1 + x) ^ (2 * k) *
        (‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume ∧
      Real.sqrt (∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) *
        (‖ouRep ha (U : H2 a).1 x‖ ^ 2 + ‖ouRep ha (U : H2 a).2 x‖ ^ 2) * gw a x) ≤
        C_mom k * (a + 1) ^ D_mom k * n := by
    intro lam n U hlo hhi hn hst heig hnorm
    obtain ⟨hint, hle⟩ := outer_eigen_moments_at hν1 hν2 ha ha800 hc_prof hPs0 hPb8 hPs_hi_Pb hCqm0.le
      hμ_pos hμ_le1 hE_le hF_le hE_val hR_val hPb_eq hα_pos hα_le hhot hΩ₁.le hlo hhi hn U hst heig hnorm k
    refine ⟨hint, ?_⟩
    have hCm_pos : 0 < C_m_seq k := (Wave2.outerdiagv4_moments (cP := 1 / 4) (B := 13) (R_0 := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) k).choose_spec.1
    have h14_eq : (1 / 4 : ℝ) ^ (-(26 : ℝ)) = ((4 : ℝ) ^ 13) ^ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have ha26 : a ^ (26 : ℝ) ≤ (a + 1) ^ 26 := by
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ ha.le (by linarith only) 26
    have h20 : (a + 1) ^ D_mom k = (a + 1) ^ (20 : ℕ) := by
      dsimp only [D_mom]; rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1a20 : (1 : ℝ) ≤ (a + 1) ^ (20 : ℕ) := one_le_pow₀ ha1_add
    have hsq_le : ((1 + 6) ^ (2 * k) + C_m_seq k *
        (20000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7) ^ 2 *
        (1 / 4 : ℝ) ^ (-(26 : ℝ)) * a ^ (26 : ℝ)) * n ^ 2 ≤
        (C_mom k * (a + 1) ^ D_mom k * n) ^ 2 := by
      have hS1 : (1 + 6 : ℝ) ^ (2 * k) = ((7 : ℝ) ^ k) ^ 2 := by
        rw [show (1 + 6 : ℝ) = 7 by norm_num, mul_comm 2 k, pow_mul]
      have hS2 : C_m_seq k * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7) ^ 2 *
          (1 / 4 : ℝ) ^ (-(26 : ℝ)) * a ^ (26 : ℝ) ≤
          (Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) * (a + 1) ^ (20 : ℕ)) ^ 2 := by
        rw [h14_eq]
        have hsqC : Real.sqrt (C_m_seq k) ^ 2 = C_m_seq k := Real.sq_sqrt hCm_pos.le
        have hpow40 : ((a + 1) ^ 7) ^ 2 * a ^ (26 : ℝ) ≤ ((a + 1) ^ (20 : ℕ)) ^ 2 := by
          calc ((a + 1) ^ 7) ^ 2 * a ^ (26 : ℝ) ≤ ((a + 1) ^ 7) ^ 2 * (a + 1) ^ 26 := by gcongr
            _ = ((a + 1) ^ (20 : ℕ)) ^ 2 := by ring
        calc C_m_seq k * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν) * (a + 1) ^ 7) ^ 2 * ((4 : ℝ) ^ 13) ^ 2 * a ^ (26 : ℝ)
            = C_m_seq k * ((4 : ℝ) ^ 13) ^ 2 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) ^ 2 *
                (((a + 1) ^ 7) ^ 2 * a ^ (26 : ℝ)) := by ring
          _ ≤ C_m_seq k * ((4 : ℝ) ^ 13) ^ 2 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) ^ 2 *
                ((a + 1) ^ (20 : ℕ)) ^ 2 := by gcongr
          _ = Real.sqrt (C_m_seq k) ^ 2 * ((4 : ℝ) ^ 13) ^ 2 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) ^ 2 *
                ((a + 1) ^ (20 : ℕ)) ^ 2 := by rw [hsqC]
          _ = (Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) * (a + 1) ^ (20 : ℕ)) ^ 2 := by ring
      have hS_sum : (7 : ℝ) ^ k + Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) *
          (a + 1) ^ (20 : ℕ) ≤ C_mom k * (a + 1) ^ (20 : ℕ) := by
        have hle_max : (7 : ℝ) ^ k + Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) ≤ C_mom k :=
          le_max_left _ _
        have h7 : (7 : ℝ) ^ k ≤ (7 : ℝ) ^ k * (a + 1) ^ (20 : ℕ) := le_mul_of_one_le_right (by positivity) h1a20
        nlinarith only [hle_max, h7, h1a20]
      have hsq_add : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ z → x ^ 2 + y ^ 2 ≤ z ^ 2 := fun x y z hx hy hxyz => by
        nlinarith only [hx, hy, hxyz]
      have hinner := hsq_add ((7 : ℝ) ^ k)
        (Real.sqrt (C_m_seq k) * (4 : ℝ) ^ 13 * (20000 * (1 + Cq_m) * (1 + innerOmega1 ν)) * (a + 1) ^ (20 : ℕ))
        (C_mom k * (a + 1) ^ (20 : ℕ)) (by positivity) (by positivity) hS_sum
      rw [h20, hS1]; conv_rhs => rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hS2).trans hinner) (sq_nonneg n)
    rw [Real.sqrt_le_iff]
    exact ⟨by have : 1 ≤ C_mom k := le_max_right _ _; positivity, hle.trans hsq_le⟩
  -- Extract realness, eigen-equation, and norm for `Phi1`, `Phi2`, `PhiF` from `Hc1`
  have hmode : ∀ {c : ℂ} {r : ℝ} {lam_fn n_fn : ℝ → ℝ}
      {phi₀ : (ouDomain ha).prod (ouDomain ha)}
      {phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat)}
      (hm : SingleOuterModeAt K K' β hν1 hν2 ha c r lam_fn n_fn phi₀ phi_nat δ)
      (hn : 0 < n_fn β),
      star ((((n_fn β : ℝ) : ℂ) • phi₀ : (ouDomain ha).prod (ouDomain ha)) : H2 a) =
        ((((n_fn β : ℝ) : ℂ) • phi₀ : (ouDomain ha).prod (ouDomain ha)) : H2 a) ∧
      Canon.L K K' ν β hν1 hν2.le ha (((n_fn β : ℝ) : ℂ) • phi₀) =
        (lam_fn β : ℂ) • ((((n_fn β : ℝ) : ℂ) • phi₀ : (ouDomain ha).prod (ouDomain ha)) : H2 a) ∧
      hilbNorm ((((n_fn β : ℝ) : ℂ) • phi₀ : (ouDomain ha).prod (ouDomain ha)) : H2 a) = n_fn β := by
    intro c r lam_fn n_fn phi₀ phi_nat hm hn
    obtain ⟨_, hPhi_st, _, _, hPhi_eig, _, _, _, _, hPhi_mn, _, _⟩ := hm.hball β (Metric.mem_ball_self hm.hδ)
    rw [hm.hPhi_0] at hPhi_st hPhi_eig hPhi_mn
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg (dom0Incl ha) hPhi_st
      rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom] at h1; exact h1
    · rw [Canon.Ldom_self, dom0Incl_dom0OfDom] at hPhi_eig; exact hPhi_eig
    · rw [Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hPhi_mn
      unfold hilbNorm; rw [hPhi_mn, Real.sqrt_sq hn.le]
  obtain ⟨hst1, heig1, hnorm1⟩ := hmode Hc1.hm1 (outerScale1_pos ha hPb0)
  obtain ⟨hst2, heig2, hnorm2⟩ := hmode Hc1.hm2 (outerScale2_pos ha hPb0)
  obtain ⟨hstF, heigF, hnormF⟩ := hmode Hc1.hmF (outerScaleF_pos ha hPb0)
  exact ⟨hcollapse hlam1_lo hlam1_hi (outerScale1_pos ha hPb0) hst1 heig1 hnorm1,
    hcollapse hlam2_lo hlam2_hi (outerScale2_pos ha hPb0) hst2 heig2 hnorm2,
    hcollapse hlamF_lo hlamF_hi (outerScaleF_pos ha hPb0) hstF heigF hnormF⟩

end OuterDiagMomentsActual

/-! ### Section 3: Named Diagonal Connections `Actual.gamma1/2/F` and Full Column Derivatives (`outerdiagv4_theorem_actual`, `outerdiagv4:theorem`) -/

section OuterDiagTheoremActual

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical first frame diagonal connection `γ₁ = ℓ₁ Φ̇₁`. -/
noncomputable def gamma1 (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : ℂ :=
  Canon.ell1 K K' ν β₀ hν1 hν2 ha₀
    (dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2 ha₀) β₀))

/-- Canonical second frame diagonal connection `γ₂ = ℓ₂ Φ̇₂`. -/
noncomputable def gamma2 (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : ℂ :=
  Canon.ell2 K K' ν β₀ hν1 hν2 ha₀
    (dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2 ha₀) β₀))

/-- Canonical fast diagonal connection `γ_f = ℓ_f Φ̇_f`. -/
noncomputable def gammaF (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ρ_f : ℝ) : ℂ :=
  Canon.ellF K K' ν β₀ hν1 hν2 ha₀ ρ_f
    (dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2 ha₀ ρ_f) β₀))

variable {K K'}

/-- Point-level Hilbert-norm bound on the complementary column derivative
`W = -T (β₀ • LdomDeriv β₀ w)` obtained by testing `W` against `h_test = W / ‖W‖_{X²}` and
invoking `ActualK6.left_action_profile_bundle` on the scaled linear functional `g ↦ scale⁻¹ ⟨h_test, T g⟩`. -/
private lemma comp_col_deriv_bound {ν β₀ Cq_m scale K_g K_n K_b : ℝ} {k_g k_n k_b : ℕ}
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hCq0 : 0 ≤ Cq_m) (hscale : 0 < scale) (hPs0 : 0 < Canon.Ps K K' ν β₀)
    (hKg0 : 0 ≤ K_g) (hKn0 : 0 ≤ K_n) (hKb0 : 0 ≤ K_b)
    (hlp : ∀ {K_g' K_n' K_b' : ℝ} {k_g' k_n' k_b' : ℕ},
      0 ≤ K_g' → 0 ≤ K_n' → 0 ≤ K_b' →
      ∀ {ψ : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ},
      (∀ g : H2 (Canon.a K K' ν β₀), ψ (star g) = conj (ψ g)) →
      ∀ (hwu : Canon.rieszRowU ψ ∈ ouDomain ha₀) (hwv : Canon.rieszRowV ψ ∈ ouDomain ha₀),
      ‖ψ‖ ≤ K_n' * (Canon.a K K' ν β₀ + 1) ^ k_n' →
      ‖DstarOp ha₀ ⟨Canon.rieszRowU ψ, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV ψ, hwv⟩‖ ≤
        K_g' * (Canon.a K K' ν β₀ + 1) ^ k_g' →
      ‖ψ.comp (Actual.burnOp K K' ν β₀)‖ ≤ K_b' * (Canon.a K K' ν β₀ + 1) ^ k_b' / Canon.Ps K K' ν β₀ →
      ∀ (w : dom0Submodule ha₀),
      ‖ψ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        ((21 / 10) * K_g' + 11 * K_n' + 3 * 10 ^ 9 * (1 + Cq_m) * K_b') *
          (Canon.a K K' ν β₀ + 1) ^ (max (max k_g' k_n') (k_b' + 9)) * ‖dom0Incl ha₀ w‖)
    (T : H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀))
    (hT_star : ∀ g, T (star g) = star (T g))
    (hT_n : ‖T‖ ≤ K_n * (Canon.a K K' ν β₀ + 1) ^ k_n * scale)
    (hT_Cr : ‖T.comp (Actual.burnOp K K' ν β₀)‖ ≤ K_b * (Canon.a K K' ν β₀ + 1) ^ k_b * (scale / Canon.Ps K K' ν β₀))
    (hT_adj : ∀ h : H2 (Canon.a K K' ν β₀),
      ∃ (hp1 : (prodAdjoint T h).1 ∈ ouDomain ha₀) (hp2 : (prodAdjoint T h).2 ∈ ouDomain ha₀),
        ‖DstarOp ha₀ ⟨_, hp1⟩‖ + ‖DstarOp ha₀ ⟨_, hp2⟩‖ ≤
          K_g * (Canon.a K K' ν β₀ + 1) ^ k_g * scale * ‖h‖)
    (w : dom0Submodule ha₀)
    (W : H2 (Canon.a K K' ν β₀))
    (hW_eq : W = -T (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w))
    (hW_star : star W = W) :
    hilbNorm W ≤
      ((21 / 10) * K_g + 11 * (2 * K_n) + 3 * 10 ^ 9 * (1 + Cq_m) * (2 * K_b)) *
        (Canon.a K K' ν β₀ + 1) ^ (max (max k_g k_n) (k_b + 9)) * scale * ‖dom0Incl ha₀ w‖ := by
  let a := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let Cr := Actual.burnOp K K' ν β₀
  by_cases hW0 : hilbNorm W = 0
  · rw [hW0]; positivity
  have hrW_pos : 0 < hilbNorm W := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hW0)
  let rW : ℝ := hilbNorm W
  let h_test : H2 a := ((rW⁻¹ : ℝ) : ℂ) • W
  have hh_hn : hilbNorm h_test = 1 := by
    dsimp only [h_test]
    rw [hilbNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrW_pos),
      inv_mul_cancel₀ hrW_pos.ne']
  have hh_n : ‖h_test‖ ≤ 1 := by rw [← hh_hn]; exact prod_norm_le_hilbNorm h_test
  have hh_star : star h_test = h_test := by
    dsimp only [h_test]; rw [Prod_Lp_star_smul, Complex.conj_ofReal, hW_star]
  let sc : ℂ := (scale⁻¹ : ℝ)
  have hsc_pos : 0 < scale⁻¹ := inv_pos.mpr hscale
  have hsc_conj : conj sc = sc := Complex.conj_ofReal _
  let fst := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let snd := ContinuousLinearMap.snd ℂ (XSpace a) (XSpace a)
  let ψ : H2 a →L[ℂ] ℂ :=
    sc • ((innerSL ℂ h_test.1).comp (fst.comp T) + (innerSL ℂ h_test.2).comp (snd.comp T))
  have hψ_val : ∀ g : H2 a, ψ g = sc * (inner ℂ h_test.1 (T g).1 + inner ℂ h_test.2 (T g).2) := fun _ => rfl
  have hψ_star : ∀ g : H2 a, ψ (star g) = conj (ψ g) := fun g => by
    rw [hψ_val, hψ_val, hT_star g, map_mul, hsc_conj, map_add]
    congr 1
    have h1 : inner ℂ h_test.1 (star (T g)).1 = conj (inner ℂ h_test.1 (T g).1) := by
      have hst1 : star h_test.1 = h_test.1 := congrArg Prod.fst hh_star
      calc inner ℂ h_test.1 (star (T g)).1 = inner ℂ (star h_test.1) (star (T g).1) := by rw [hst1]; rfl
        _ = conj (inner ℂ h_test.1 (star (star (T g).1))) := inner_star_eq_conj h_test.1 (star (T g).1)
        _ = conj (inner ℂ h_test.1 (T g).1) := by rw [star_star]
    have h2 : inner ℂ h_test.2 (star (T g)).2 = conj (inner ℂ h_test.2 (T g).2) := by
      have hst2 : star h_test.2 = h_test.2 := congrArg Prod.snd hh_star
      calc inner ℂ h_test.2 (star (T g)).2 = inner ℂ (star h_test.2) (star (T g).2) := by rw [hst2]; rfl
        _ = conj (inner ℂ h_test.2 (star (star (T g).2))) := inner_star_eq_conj h_test.2 (star (T g).2)
        _ = conj (inner ℂ h_test.2 (T g).2) := by rw [star_star]
    rw [h1, h2]
  have hψ_adj : ∀ g : H2 a, ψ g =
      inner ℂ (sc • (prodAdjoint T h_test).1) g.1 + inner ℂ (sc • (prodAdjoint T h_test).2) g.2 := fun g => by
    have h1 := congrArg conj (prodAdjoint_inner T g h_test)
    rw [map_add, map_add, inner_conj_symm, inner_conj_symm, inner_conj_symm, inner_conj_symm] at h1
    rw [hψ_val, ← h1, mul_add, inner_smul_left, inner_smul_left, hsc_conj]
  have hru : Canon.rieszRowU ψ = sc • (prodAdjoint T h_test).1 := by
    apply ext_inner_right ℂ; intro g₁
    have h1 := (Canon.rieszRow_spec ψ (g₁, 0)).symm.trans (hψ_adj (g₁, 0))
    simpa only [inner_zero_right, add_zero] using h1
  have hrv : Canon.rieszRowV ψ = sc • (prodAdjoint T h_test).2 := by
    apply ext_inner_right ℂ; intro g₂
    have h2 := (Canon.rieszRow_spec ψ (0, g₂)).symm.trans (hψ_adj (0, g₂))
    simpa only [inner_zero_right, zero_add] using h2
  obtain ⟨hp1, hp2, hD_bd⟩ := hT_adj h_test
  have hwu : Canon.rieszRowU ψ ∈ ouDomain ha₀ := by rw [hru]; exact (ouDomain ha₀).smul_mem sc hp1
  have hwv : Canon.rieszRowV ψ ∈ ouDomain ha₀ := by rw [hrv]; exact (ouDomain ha₀).smul_mem sc hp2
  have hDg_ψ : ‖DstarOp ha₀ ⟨Canon.rieszRowU ψ, hwu⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV ψ, hwv⟩‖ ≤
      K_g * (a + 1) ^ k_g := by
    have hDu : DstarOp ha₀ ⟨Canon.rieszRowU ψ, hwu⟩ = sc • DstarOp ha₀ ⟨(prodAdjoint T h_test).1, hp1⟩ := by
      have hsub : (⟨Canon.rieszRowU ψ, hwu⟩ : ouDomain ha₀) = sc • ⟨(prodAdjoint T h_test).1, hp1⟩ := Subtype.ext hru
      rw [hsub]; exact DstarOp_smul ha₀ sc _
    have hDv : DstarOp ha₀ ⟨Canon.rieszRowV ψ, hwv⟩ = sc • DstarOp ha₀ ⟨(prodAdjoint T h_test).2, hp2⟩ := by
      have hsub : (⟨Canon.rieszRowV ψ, hwv⟩ : ouDomain ha₀) = sc • ⟨(prodAdjoint T h_test).2, hp2⟩ := Subtype.ext hrv
      rw [hsub]; exact DstarOp_smul ha₀ sc _
    rw [hDu, hDv, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos, ← mul_add]
    have hD1 : ‖DstarOp ha₀ ⟨(prodAdjoint T h_test).1, hp1⟩‖ + ‖DstarOp ha₀ ⟨(prodAdjoint T h_test).2, hp2⟩‖ ≤
        K_g * (a + 1) ^ k_g * scale :=
      hD_bd.trans (mul_le_of_le_one_right (by positivity) hh_n)
    calc scale⁻¹ * (‖DstarOp ha₀ ⟨(prodAdjoint T h_test).1, hp1⟩‖ + ‖DstarOp ha₀ ⟨(prodAdjoint T h_test).2, hp2⟩‖)
        ≤ scale⁻¹ * (K_g * (a + 1) ^ k_g * scale) := mul_le_mul_of_nonneg_left hD1 hsc_pos.le
      _ = K_g * (a + 1) ^ k_g := by field_simp [hscale.ne']
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
  have hψ_le_Tg : ∀ g : H2 a, ‖ψ g‖ ≤ scale⁻¹ * (2 * ‖T g‖) := fun g => by
    rw [hψ_val, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
    have h1 := norm_hilbInner_le h_test (T g)
    rw [hh_hn, one_mul] at h1
    have h2 := h1.trans (hilbNorm_le_sqrt_two_mul_norm (T g))
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hs2_le2 (norm_nonneg _))) hsc_pos.le
  have hψ_n : ‖ψ‖ ≤ (2 * K_n) * (a + 1) ^ k_n := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have hTg : ‖T g‖ ≤ K_n * (a + 1) ^ k_n * scale * ‖g‖ :=
      (T.le_opNorm g).trans (mul_le_mul_of_nonneg_right hT_n (norm_nonneg g))
    calc ‖ψ g‖ ≤ scale⁻¹ * (2 * ‖T g‖) := hψ_le_Tg g
      _ ≤ scale⁻¹ * (2 * (K_n * (a + 1) ^ k_n * scale * ‖g‖)) := by gcongr
      _ = (2 * K_n) * (a + 1) ^ k_n * ‖g‖ := by field_simp [hscale.ne']
  have hψ_Cr : ‖ψ.comp Cr‖ ≤ (2 * K_b) * (a + 1) ^ k_b / Ps := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hTCrv : ‖T (Cr v)‖ ≤ K_b * (a + 1) ^ k_b * (scale / Ps) * ‖v‖ :=
      ((T.comp Cr).le_opNorm v).trans (mul_le_mul_of_nonneg_right hT_Cr (norm_nonneg v))
    calc ‖(ψ.comp Cr) v‖ ≤ scale⁻¹ * (2 * ‖T (Cr v)‖) := hψ_le_Tg (Cr v)
      _ ≤ scale⁻¹ * (2 * (K_b * (a + 1) ^ k_b * (scale / Ps) * ‖v‖)) := by gcongr
      _ = (2 * K_b) * (a + 1) ^ k_b / Ps * ‖v‖ := by field_simp [hscale.ne', hPs0.ne']
  have hact := hlp (K_g' := K_g) (K_n' := 2 * K_n) (K_b' := 2 * K_b)
    (k_g' := k_g) (k_n' := k_n) (k_b' := k_b)
    hKg0 (by positivity) (by positivity) hψ_star hwu hwv hψ_n hDg_ψ hψ_Cr w
  -- Evaluate `‖ψ (β₀ • LdomDeriv β₀ w)‖ = scale⁻¹ * hilbNorm W`
  have hLHS_norm : ‖ψ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ = scale⁻¹ * hilbNorm W := by
    have hTW : T (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w) = -W := by rw [hW_eq, neg_neg]
    rw [hψ_val, hTW, Prod.fst_neg, Prod.snd_neg, inner_neg_right, inner_neg_right]
    have hinner_eq : inner ℂ h_test.1 W.1 + inner ℂ h_test.2 W.2 = (rW : ℂ) := by
      dsimp only [h_test]
      have hin : ∀ z : XSpace a, inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        hin W.1, hin W.2, ← mul_add]
      have hsq : ((‖W.1‖ ^ 2 : ℝ) : ℂ) + ((‖W.2‖ ^ 2 : ℝ) : ℂ) = ((rW ^ 2 : ℝ) : ℂ) := by
        dsimp only [rW]; unfold hilbNorm hilbNormSq
        rw [Real.sq_sqrt (by positivity), Complex.ofReal_add]
      rw [hsq, ← Complex.ofReal_mul]
      congr 1; field_simp [hrW_pos.ne']
    have hval : sc * (-inner ℂ h_test.1 W.1 + -inner ℂ h_test.2 W.2) = -(sc * (rW : ℂ)) := by
      rw [← hinner_eq]; ring
    rw [hval, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hsc_pos, abs_of_pos hrW_pos]
  rw [hLHS_norm] at hact
  have hmul := mul_le_mul_of_nonneg_left hact hscale.le
  rw [← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul] at hmul
  exact hmul.trans (le_of_eq (by ring))

/-- Point-level diagonal connection and full column derivative bound for any single outer mode
from `hdiff_norm`, the `k = 1` Gaussian moment bound, and the complementary column derivative bound `W`. -/
private lemma diag_conn_and_col_bound {a n M_W M_mom a_dot n_dot : ℝ} (ha : 0 < a)
    (hn : 0 < n) (_hMW : 0 ≤ M_W) (_hMmom : 0 ≤ M_mom)
    (ha_dot : |a_dot| ≤ 21 / 10) (hn_dot : |n_dot| ≤ 3 * n)
    {Phi₀ Phi_d : H2 a} {P0 : H2 a →L[ℂ] H2 a} {ell0 : H2 a →L[ℂ] ℂ}
    (hPhi₀_hn : hilbNorm Phi₀ = n)
    (hPhi_d_star : star Phi_d = Phi_d)
    (hfac : ∀ g : H2 a, P0 g = ell0 g • Phi₀)
    (hell_star : ∀ g : H2 a, ell0 (star g) = conj (ell0 g))
    (hW_bd : hilbNorm (Phi_d - P0 Phi_d) ≤ M_W * n)
    (hmom_int : IntegrableOn (fun x => (1 + x) ^ 2 *
      (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x) (Ioi 0) volume)
    (hmom_le : Real.sqrt (∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 *
      (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x) ≤ M_mom * n)
    (hdiff_norm : 2 * (inner ℂ Phi₀.1 Phi_d.1 + inner ℂ Phi₀.2 Phi_d.2).re =
      2 * n * n_dot + (a_dot / 2) *
        ∫ x in Ioi (0 : ℝ), x ^ 2 * (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x) :
    conj (ell0 Phi_d) = ell0 Phi_d ∧
    ‖ell0 Phi_d‖ ≤ 3 + M_mom ^ 2 + M_W ∧
    hilbNorm Phi_d ≤ (3 + M_mom ^ 2 + 2 * M_W) * n := by
  let gamma : ℂ := ell0 Phi_d
  let W : H2 a := Phi_d - P0 Phi_d
  have hgam_real : conj gamma = gamma := by
    dsimp only [gamma]; rw [← hell_star Phi_d, hPhi_d_star]
  have hgam_eq : gamma = (gamma.re : ℂ) := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hgam_real
      simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith only [him]
  have hgam_norm : ‖gamma‖ = |gamma.re| := by
    conv_lhs => rw [hgam_eq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hPhid_decomp : Phi_d = W + gamma • Phi₀ := by
    dsimp only [W, gamma]; rw [hfac Phi_d]; abel
  have hinner_decomp : (inner ℂ Phi₀.1 Phi_d.1 + inner ℂ Phi₀.2 Phi_d.2).re =
      (inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re + gamma.re * n ^ 2 := by
    have hcomb : inner ℂ Phi₀.1 Phi_d.1 + inner ℂ Phi₀.2 Phi_d.2 =
        (inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2) + ((gamma.re * n ^ 2 : ℝ) : ℂ) := by
      have hin : ∀ z : XSpace a, inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [inner_self_eq_norm_sq_to_K]; simp
      conv_lhs =>
        rw [hPhid_decomp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          hin Phi₀.1, hin Phi₀.2, hgam_eq]
      have hsq : ((‖Phi₀.1‖ ^ 2 : ℝ) : ℂ) + ((‖Phi₀.2‖ ^ 2 : ℝ) : ℂ) = ((n ^ 2 : ℝ) : ℂ) := by
        rw [← hPhi₀_hn]; unfold hilbNorm hilbNormSq
        rw [Real.sq_sqrt (by positivity), Complex.ofReal_add]
      rw [Complex.ofReal_mul, ← hsq]; ring
    rw [hcomb, Complex.add_re, Complex.ofReal_re]
  -- Bound second moment `0 ≤ I_2 ≤ M_mom^2 * n^2`
  let I₂ : ℝ := ∫ x in Ioi (0 : ℝ), x ^ 2 * (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x
  have hI2_nonneg : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun x _ => by
    exact mul_nonneg (mul_nonneg (sq_nonneg x) (by positivity)) (gw_pos a x).le
  have hI2_le : I₂ ≤ M_mom ^ 2 * n ^ 2 := by
    have hle1 : I₂ ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 *
        (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x := by
      have hmeas : AEStronglyMeasurable (fun x => x ^ 2 * (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x)
          (volume.restrict (Ioi 0)) := by
        have h1 : AEStronglyMeasurable (fun x => (1 + x) ^ 2 * (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x)
            (volume.restrict (Ioi 0)) := hmom_int.aestronglyMeasurable
        have hrat : AEStronglyMeasurable (fun x : ℝ => x ^ 2 / (1 + x) ^ 2) (volume.restrict (Ioi 0)) :=
          ((continuousOn_pow 2).div ((continuousOn_const.add continuousOn_id).pow 2)
            fun x hx => by
              have hx0 : 0 < x := mem_Ioi.mp hx
              have h1x : 0 < 1 + x := by linarith only [hx0]
              change (1 + x) ^ 2 ≠ 0; positivity).aestronglyMeasurable measurableSet_Ioi
        refine (hrat.mul h1).congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
        have hx0 : 0 < x := mem_Ioi.mp hx
        have h1x : 0 < 1 + x := by linarith only [hx0]
        have h1x2 : (1 + x) ^ 2 ≠ 0 := by positivity
        simp only [Pi.mul_apply]; field_simp [h1x2]
      have hI2_int : IntegrableOn (fun x => x ^ 2 * (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x)
          (Ioi 0) volume := by
        refine hmom_int.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
        have hx0 : 0 < x := mem_Ioi.mp hx
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (by positivity)) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hx0.le (by linarith only [hx0]) 2) (by positivity)) (gw_pos a x).le
      exact setIntegral_mono_on hI2_int hmom_int measurableSet_Ioi fun x hx => by
        have hx0 : 0 < x := mem_Ioi.mp hx
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hx0.le (by linarith only [hx0]) 2) (by positivity)) (gw_pos a x).le
    have hsq_mom : ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 *
        (‖ouRep ha Phi₀.1 x‖ ^ 2 + ‖ouRep ha Phi₀.2 x‖ ^ 2) * gw a x ≤ (M_mom * n) ^ 2 :=
      (Real.sqrt_le_iff.mp hmom_le).2
    exact hle1.trans (by linarith only [hsq_mom, mul_pow M_mom n 2])
  -- Bound `|gamma.re|`
  have hW_inner : |(inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re| ≤ M_W * n ^ 2 := by
    calc |(inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re|
        ≤ ‖inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2‖ := Complex.abs_re_le_norm _
      _ ≤ hilbNorm Phi₀ * hilbNorm W := norm_hilbInner_le Phi₀ W
      _ ≤ n * (M_W * n) := by rw [hPhi₀_hn]; exact mul_le_mul_of_nonneg_left hW_bd hn.le
      _ = M_W * n ^ 2 := by ring
  have hgam_bd : ‖gamma‖ ≤ 3 + M_mom ^ 2 + M_W := by
    rw [hgam_norm]
    have hident : 2 * n ^ 2 * gamma.re =
        2 * n * n_dot + (a_dot / 2) * I₂ - 2 * (inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re := by
      linarith only [hdiff_norm, hinner_decomp]
    have h2n2 : 0 < 2 * n ^ 2 := by positivity
    have habs : |2 * n ^ 2 * gamma.re| ≤ 2 * n ^ 2 * (3 + M_mom ^ 2 + M_W) := by
      rw [hident]
      have h1 : |2 * n * n_dot| ≤ 6 * n ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hn]; nlinarith only [hn_dot, hn]
      have h2 : |(a_dot / 2) * I₂| ≤ 2 * M_mom ^ 2 * n ^ 2 := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hI2_nonneg]
        have ha2 : |a_dot| / 2 ≤ 2 := by linarith only [ha_dot]
        calc |a_dot| / 2 * I₂ ≤ 2 * (M_mom ^ 2 * n ^ 2) := mul_le_mul ha2 hI2_le hI2_nonneg zero_le_two
          _ = 2 * M_mom ^ 2 * n ^ 2 := by ring
      have h3 : |2 * (inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re| ≤ 2 * M_W * n ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos]; linarith only [hW_inner]
      have htri := (abs_sub (2 * n * n_dot + (a_dot / 2) * I₂)
        (2 * (inner ℂ Phi₀.1 W.1 + inner ℂ Phi₀.2 W.2).re)).trans
        (add_le_add (abs_add_le (2 * n * n_dot) ((a_dot / 2) * I₂)) le_rfl)
      linarith only [htri, h1, h2, h3]
    rw [abs_mul, abs_of_pos h2n2] at habs
    exact le_of_mul_le_mul_left habs h2n2
  -- Full column derivative bound `Phi_d = W + gamma • Phi₀`
  have hPhid_bd : hilbNorm Phi_d ≤ (3 + M_mom ^ 2 + 2 * M_W) * n := by
    rw [hPhid_decomp]
    calc hilbNorm (W + gamma • Phi₀)
        ≤ hilbNorm W + hilbNorm (gamma • Phi₀) := hilbNorm_add_le W (gamma • Phi₀)
      _ = hilbNorm W + ‖gamma‖ * n := by rw [hilbNorm_smul, hPhi₀_hn]
      _ ≤ M_W * n + (3 + M_mom ^ 2 + M_W) * n := add_le_add hW_bd (mul_le_mul_of_nonneg_right hgam_bd hn.le)
      _ = (3 + M_mom ^ 2 + 2 * M_W) * n := by ring
  exact ⟨hgam_real, hgam_bd, hPhid_bd⟩

set_option maxHeartbeats 2800000 in
/-- **Shared outer diagonal connection & column-derivative bundle** (reused in `outerdiagv4_theorem_actual`
and `outerdiagv4_fullrows_actual`): exports the `outerdiagv4:theorem` bounds together with the matching
`outer_inverse_and_static_bundle` data on the SAME `ρ_f`! -/
theorem outer_diag_theorem_bundle (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_th D_th β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_th ∧ 0 ≤ D_th ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              let a := Canon.a K K' ν β₀
              let Ps := Canon.Ps K K' ν β₀
              let Pb := Canon.Pb K K' ν β₀
              let Cr := Actual.burnOp K K' ν β₀
              let N := C_th * (a + 1) ^ D_th
              800 ≤ a ∧ 1 ≤ Ps ∧ 1 ≤ Pb ∧ (1 / 2 : ℝ) * Pb ≤ Ps ∧ Ps ≤ 2 * Pb ∧
              IsCanonProf K K' ν β₀ (Canon.prof K K' ν β₀) ∧
              |Canon.lamF K K' ν β₀| ≤ 8 * innerOmega1 ν * Pb ^ 2 ∧
              -- (1) Realness of diagonal connections
              conj (Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀) = Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀ ∧
              conj (Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀) = Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀ ∧
              conj (Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) = Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f ∧
              -- (2) Diagonal connection bounds (`outerdiagv4:connections`)
              ‖Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀‖ +
                ‖Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Pb ∧
              ‖Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N ∧
              -- (3) Full physical column derivative bounds (`outerdiagv4:framecolumns`, `outerdiagv4:fastcolumn`)
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) β₀)) ≤
                N * Pb * outerScale1 a Pb ∧
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) β₀)) ≤
                N * Pb * outerScale2 a Pb ∧
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)) ≤
                N * outerScaleF a Pb ∧
              -- (4) Matching static & `OuterC1At` data on the SAME `ρ_f` (for `outerdiagv4_fullrows_actual`)
              ‖Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N / Pb ^ 2 ∧
              ‖Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀‖ + ‖Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Real.sqrt Pb ∧
              ‖Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N * Pb ∧
              ‖(Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f).comp Cr‖ ≤ N * Pb ^ 2 ∧
              (∀ g, Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g ∈ (ouDomain ha₀).prod (ouDomain ha₀)) ∧
              (∃ δ : ℝ, OuterC1At K K' (ρ_f := ρ_f) β₀ hν1 hν2 ha₀ δ) := by
  obtain ⟨ε₁, hε₁, hinv_bun⟩ := outer_inverse_and_static_bundle hF
  obtain ⟨ε₂, hε₂, hmom_bun⟩ := outerdiagv4_moments_actual hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  have hL_1 : ν⁻¹ < 1 + ε₁ := by linarith only [hL2, min_le_left ε₁ ε₂]
  have hL_2 : ν⁻¹ < 1 + ε₂ := by linarith only [hL2, min_le_right ε₁ ε₂]
  obtain ⟨hν1, hν2, ρ_f, C_inv, D_inv, β_inv, hΩ₁, hρ_f, hρ_lt, hCinv1, hDinv0, hinv_all⟩ := hinv_bun hL1 hL_1
  obtain ⟨_, _, C_mom, D_mom, β_mom, hmom_pos, hmom_all⟩ := hmom_bun hL1 hL_2
  obtain ⟨Cq_m, hCqm0, β_lp, hlp_all⟩ := left_action_profile_bundle hF hν1 hν2
  -- Ceiling integer exponent `k_inv ≥ D_inv` for `comp_col_deriv_bound`
  let k_inv : ℕ := Nat.ceil D_inv
  have hDinv_le_k : D_inv ≤ (k_inv : ℝ) := Nat.le_ceil D_inv
  let C_W : ℝ := ((21 / 10) * C_inv + 11 * (2 * C_inv) + 3 * 10 ^ 9 * (1 + Cq_m) * (2 * (2 * C_inv)))
  let k_W : ℕ := k_inv + 9
  let C_m1 : ℝ := C_mom 1
  let D_m1 : ℝ := D_mom 1
  have hCm1 : 1 ≤ C_m1 := (hmom_pos 1).1
  have hDm1 : 0 ≤ D_m1 := (hmom_pos 1).2
  let C_th : ℝ := max (2 * (3 + C_m1 ^ 2 + 2 * C_W) + C_inv) 1
  let D_th : ℝ := max (max (2 * D_m1) (k_W : ℝ)) D_inv
  have hCth1 : 1 ≤ C_th := le_max_right _ _
  have hDth0 : 0 ≤ D_th := le_trans hDinv0 (le_max_right _ _)
  refine ⟨hν1, hν2, ρ_f, C_th, D_th, max (max β_inv β_mom) β_lp,
    hΩ₁, hρ_f, hρ_lt, hCth1, hDth0, fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_inv, hβ_mom⟩, hβ_lp⟩ := hβ₀
  obtain ⟨ha_ex, hinv_β⟩ := hinv_all β₀ hβ_inv
  refine ⟨ha_ex, fun ha₀ => ?_⟩
  let a := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let Pb := Canon.Pb K K' ν β₀
  let Cr := Actual.burnOp K K' ν β₀
  let N_inv := C_inv * (a + 1) ^ D_inv
  let N := C_th * (a + 1) ^ D_th
  obtain ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb,
    hR12Cr, hRFCr, _, _, _, hgr1, hgr2, hgrF,
    hc_prof, hlamF_abs, hellCrF, hRownF_mem, hRown_star,
    hRown12_bd, hRownF_bd, hell12, hellF, ⟨δ, Hc1⟩⟩ := hinv_β ha₀
  obtain ⟨⟨hmom1_int, hmom1_le⟩, ⟨hmom2_int, hmom2_le⟩, ⟨hmomF_int, hmomF_le⟩⟩ :=
    (hmom_all β₀ hβ_mom).2 ha₀ 1
  obtain ⟨_, _, _, _, hlp_use⟩ := hlp_all β₀ hβ_lp ha₀
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hNinv_le_nat : N_inv ≤ C_inv * (a + 1) ^ k_inv := by
    dsimp only [N_inv]; rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1_add hDinv_le_k) (by positivity)
  have hNinv_le_N : N_inv ≤ N := by
    have hC : C_inv ≤ C_th := by
      have h1 : 2 * (3 + C_m1 ^ 2 + 2 * C_W) + C_inv ≤ C_th := le_max_left _ _
      have hCW0 : 0 ≤ C_W := by dsimp only [C_W]; positivity
      nlinarith only [h1, hCW0, sq_nonneg C_m1]
    have hD : (a + 1) ^ D_inv ≤ (a + 1) ^ D_th :=
      Real.rpow_le_rpow_of_exponent_le ha1_add (le_max_right _ _)
    exact mul_le_mul hC hD (by positivity) (by positivity)
  -- Mode-by-mode realness, norm, factorization, and `hdiff_col` extraction
  have hmode_W : ∀ {c : ℂ} {r : ℝ} {lam_fn n_fn : ℝ → ℝ}
      {phi₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
      {phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat)}
      (hm : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ c r lam_fn n_fn phi₀ phi_nat δ)
      (hn : 0 < n_fn β₀),
      let P0 := rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r
      let Phi₀ : H2 a := ((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)
      let ell0 : H2 a →L[ℂ] ℂ := rankOneDual P0 Phi₀
      let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
      let Phi_d : H2 a := dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)
      hilbNorm Phi₀ = n_fn β₀ ∧
      star Phi_d = Phi_d ∧
      star (Phi_d - P0 Phi_d) = Phi_d - P0 Phi_d ∧
      (∀ g : H2 a, P0 g = ell0 g • Phi₀) ∧
      (∀ g : H2 a, ell0 (star g) = conj (ell0 g)) := by
    intro c r lam_fn n_fn phi₀ phi_nat hm hn
    obtain ⟨_, _, hell_st_raw, _, _, hfac_raw, _, _, _, hPhi_mn, _, _⟩ := hm.hball β₀ (Metric.mem_ball_self hm.hδ)
    have hhn : hilbNorm (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) = n_fn β₀ := by
      rw [hm.hPhi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hPhi_mn
      have hsq : hilbNormSq (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) = n_fn β₀ ^ 2 := hPhi_mn
      unfold hilbNorm; rw [hsq, Real.sqrt_sq hn.le]
    let Phi_dom : ℝ → dom0Submodule ha₀ := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    have hPhid_st : star (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) = dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) := by
      have h1 := congrArg (dom0Incl ha₀) hm.hdiff_real
      rw [dom0Incl_dom0StarL] at h1; exact h1
    have hW_st : star (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) -
        rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀))) =
        dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) -
        rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) := by
      have hsub_eq : dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) -
          rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) =
          dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) +
          (-1 : ℂ) • rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) := by
        rw [neg_one_smul, sub_eq_add_neg]
      rw [hsub_eq, Prod_Lp_star_add, Prod_Lp_star_smul, map_neg, map_one, hPhid_st, ← hm.hPi_star0, hPhid_st]
    have hfac : ∀ g : H2 a, rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r g =
        rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) g •
          (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) := fun g => by
      have h1 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) hm.hPi_0
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1, hfac_raw g, (dom0Incl ha₀).map_smul, hm.hell_0, hm.hPhi_0, dom0Incl_dom0OfDom]; rfl
    have hell_st : ∀ g : H2 a,
        rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) (star g) =
        conj (rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) g) := fun g => by
      have h1 := hell_st_raw g; rw [hm.hell_0] at h1; exact h1
    exact ⟨hhn, hPhid_st, hW_st, hfac, hell_st⟩
  obtain ⟨hPhi1_hn, hPhid1_st, hW1_st, hfac1, hell1_st⟩ := hmode_W Hc1.hm1 (outerScale1_pos ha₀ hPb0)
  obtain ⟨hPhi2_hn, hPhid2_st, hW2_st, hfac2, hell2_st⟩ := hmode_W Hc1.hm2 (outerScale2_pos ha₀ hPb0)
  obtain ⟨hPhiF_hn, hPhidF_st, hWF_st, hfacF, hellF_st⟩ := hmode_W Hc1.hmF (outerScaleF_pos ha₀ hPb0)
  -- Bound `hilbNorm W_j` for `j = 1, 2, f` via `comp_col_deriv_bound`
  have hkW_eq : max (max k_inv k_inv) (k_inv + 9) = k_W := by dsimp only [k_W]; omega
  have hPbPs : (1 : ℝ) ≤ 2 * (Pb / Ps) := by rw [mul_div_assoc', le_div_iff₀ hPs0]; linarith only [hPs_hi_Pb]
  have hinvPs : (1 / Pb : ℝ) ≤ 2 * (1 / Ps) := by
    rw [show 2 * (1 / Ps) = 2 / Ps by ring, div_le_div_iff₀ hPb0 hPs0]; linarith only [hPs_hi_Pb]
  have hCW0 : 0 ≤ C_W := by dsimp only [C_W]; positivity
  have hW1_bd : hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) β₀) -
      Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) β₀))) ≤
      C_W * (a + 1) ^ k_W * Pb * outerScale1 a Pb := by
    have h1 := comp_col_deriv_bound (K_g := C_inv) (K_n := C_inv) (K_b := 2 * C_inv)
      (k_g := k_inv) (k_n := k_inv) (k_b := k_inv) ha₀ hCqm0.le hPb0 hPs0
      (by positivity) (by positivity) (by positivity) (fun {_ _ _ _ _ _} => hlp_use)
      (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀) (fun g => (hRown_star g).1)
      ((by linarith only [hRown12_bd, norm_nonneg (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀)] : _ ≤ N_inv).trans
        (hNinv_le_nat.trans (le_mul_of_one_le_right (by positivity) hPb1)))
      ((by linarith only [hR12Cr, norm_nonneg ((Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀).comp Cr)] : _ ≤ N_inv).trans
        (hNinv_le_nat.trans (by
          have hnn : 0 ≤ C_inv * (a + 1) ^ k_inv := by positivity
          calc C_inv * (a + 1) ^ k_inv ≤ C_inv * (a + 1) ^ k_inv * (2 * (Pb / Ps)) := le_mul_of_one_le_right hnn hPbPs
            _ = (2 * C_inv) * (a + 1) ^ k_inv * (Pb / Ps) := by ring)))
      (fun h => let ⟨hp1, hp2, hb⟩ := hgr1 h; ⟨hp1, hp2, hb.trans (by gcongr)⟩)
      (dom0OfDom ha₀ (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀)) _ Hc1.hm1.hdiff_col hW1_st
    rw [hkW_eq, dom0Incl_dom0OfDom] at h1
    have hnorm1 : ‖(Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 a)‖ ≤ outerScale1 a Pb := by
      rw [← hPhi1_hn]; exact prod_norm_le_hilbNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm1 (by positivity))
  have hW2_bd : hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) β₀) -
      Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) β₀))) ≤
      C_W * (a + 1) ^ k_W * Pb * outerScale2 a Pb := by
    have h1 := comp_col_deriv_bound (K_g := C_inv) (K_n := C_inv) (K_b := 2 * C_inv)
      (k_g := k_inv) (k_n := k_inv) (k_b := k_inv) ha₀ hCqm0.le hPb0 hPs0
      (by positivity) (by positivity) (by positivity) (fun {_ _ _ _ _ _} => hlp_use)
      (Actual.Rown2 K K' ν β₀ hν1 hν2.le ha₀) (fun g => (hRown_star g).2.1)
      ((by linarith only [hRown12_bd, norm_nonneg (Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀)] : _ ≤ N_inv).trans
        (hNinv_le_nat.trans (le_mul_of_one_le_right (by positivity) hPb1)))
      ((by linarith only [hR12Cr, norm_nonneg ((Actual.Rown1 K K' ν β₀ hν1 hν2.le ha₀).comp Cr)] : _ ≤ N_inv).trans
        (hNinv_le_nat.trans (by
          have hnn : 0 ≤ C_inv * (a + 1) ^ k_inv := by positivity
          calc C_inv * (a + 1) ^ k_inv ≤ C_inv * (a + 1) ^ k_inv * (2 * (Pb / Ps)) := le_mul_of_one_le_right hnn hPbPs
            _ = (2 * C_inv) * (a + 1) ^ k_inv * (Pb / Ps) := by ring)))
      (fun h => let ⟨hp1, hp2, hb⟩ := hgr2 h; ⟨hp1, hp2, hb.trans (by gcongr)⟩)
      (dom0OfDom ha₀ (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀)) _ Hc1.hm2.hdiff_col hW2_st
    rw [hkW_eq, dom0Incl_dom0OfDom] at h1
    have hnorm2 : ‖(Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 a)‖ ≤ outerScale2 a Pb := by
      rw [← hPhi2_hn]; exact prod_norm_le_hilbNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm2 (by positivity))
  have hWF_bd : hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀) -
      Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f (dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀))) ≤
      C_W * (a + 1) ^ k_W * outerScaleF a Pb := by
    have h1 := comp_col_deriv_bound (K_g := C_inv) (K_n := C_inv) (K_b := 2 * C_inv)
      (k_g := k_inv) (k_n := k_inv) (k_b := k_inv) ha₀ hCqm0.le zero_lt_one hPs0
      (by positivity) (by positivity) (by positivity) (fun {_ _ _ _ _ _} => hlp_use)
      (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) (fun g => (hRown_star g).2.2)
      (hRownF_bd.trans ((div_le_self (by positivity) (one_le_pow₀ hPb1)).trans (by rw [mul_one]; exact hNinv_le_nat)))
      (hRFCr.trans (by
        have h1 : N_inv / Pb ≤ C_inv * (a + 1) ^ k_inv / Pb := div_le_div_of_nonneg_right hNinv_le_nat hPb0.le
        have h2 : C_inv * (a + 1) ^ k_inv / Pb = C_inv * (a + 1) ^ k_inv * (1 / Pb) := by ring
        have h3 : (2 * C_inv) * (a + 1) ^ k_inv * (1 / Ps) = C_inv * (a + 1) ^ k_inv * (2 * (1 / Ps)) := by ring
        rw [h2] at h1; rw [h3]
        exact h1.trans (mul_le_mul_of_nonneg_left hinvPs (by positivity))))
      (fun h => let ⟨hp1, hp2, hb⟩ := hgrF h; ⟨hp1, hp2, hb.trans (by rw [mul_one]; gcongr)⟩)
      (dom0OfDom ha₀ (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀)) _ Hc1.hmF.hdiff_col hWF_st
    rw [hkW_eq, mul_one, dom0Incl_dom0OfDom] at h1
    have hnormF : ‖(Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ : H2 a)‖ ≤ outerScaleF a Pb := by
      rw [← hPhiF_hn]; exact prod_norm_le_hilbNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left hnormF (by positivity))
  -- Apply `diag_conn_and_col_bound` to all 3 modes
  have hA_vel_abs : |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 21 / 10 :=
    abs_le.mpr ⟨by linarith only [Hc1.hA_vel.1], Hc1.hA_vel.2⟩
  have hmom_pow2 : ∀ (s : ℝ), (1 + s) ^ (2 * 1) = (1 + s) ^ 2 := fun _ => by norm_num
  have h1_int' : IntegrableOn (fun x => (1 + x) ^ 2 *
      (‖ouRep ha₀ (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x‖ ^ 2 +
       ‖ouRep ha₀ (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume := hmom1_int
  have h2_int' : IntegrableOn (fun x => (1 + x) ^ 2 *
      (‖ouRep ha₀ (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x‖ ^ 2 +
       ‖ouRep ha₀ (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume := hmom2_int
  have hF_int' : IntegrableOn (fun x => (1 + x) ^ 2 *
      (‖ouRep ha₀ (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x‖ ^ 2 +
       ‖ouRep ha₀ (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x‖ ^ 2) * gw a x) (Ioi 0) volume := hmomF_int
  obtain ⟨hg1_st, hg1_bd, hPd1_bd⟩ := diag_conn_and_col_bound ha₀ (outerScale1_pos ha₀ hPb0)
    (by positivity) (by positivity) hA_vel_abs Hc1.hn1_vel hPhi1_hn hPhid1_st hfac1 hell1_st
    hW1_bd h1_int' hmom1_le Hc1.hm1.hdiff_norm
  obtain ⟨hg2_st, hg2_bd, hPd2_bd⟩ := diag_conn_and_col_bound ha₀ (outerScale2_pos ha₀ hPb0)
    (by positivity) (by positivity) hA_vel_abs Hc1.hn2_vel hPhi2_hn hPhid2_st hfac2 hell2_st
    hW2_bd h2_int' hmom2_le Hc1.hm2.hdiff_norm
  obtain ⟨hgF_st, hgF_bd, hPdF_bd⟩ := diag_conn_and_col_bound ha₀ (outerScaleF_pos ha₀ hPb0)
    (by positivity) (by positivity) hA_vel_abs Hc1.hnF_vel hPhiF_hn hPhidF_st hfacF hellF_st
    hWF_bd hF_int' hmomF_le Hc1.hmF.hdiff_norm
  -- Collapse polynomial factors into `N / 2` (so sums of two frames are `≤ N * Pb`)
  have hpoly_le : 3 + (C_m1 * (a + 1) ^ D_m1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W) ≤ (1 / 2 : ℝ) * N := by
    have h1aD : (1 : ℝ) ≤ (a + 1) ^ D_th := Real.one_le_rpow ha1_add hDth0
    have hD1 : ((a + 1) ^ D_m1) ^ 2 ≤ (a + 1) ^ D_th := by
      rw [← Real.rpow_natCast ((a + 1) ^ D_m1) 2, ← Real.rpow_mul (by linarith only [ha1]),
        show D_m1 * ((2 : ℕ) : ℝ) = 2 * D_m1 by push_cast; ring]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_left _ _).trans (le_max_left _ _))
    have hD2 : (a + 1) ^ k_W ≤ (a + 1) ^ D_th := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_right _ _).trans (le_max_left _ _))
    have hC : 3 + C_m1 ^ 2 + 2 * C_W ≤ (1 / 2 : ℝ) * C_th := by
      have h1 : 2 * (3 + C_m1 ^ 2 + 2 * C_W) + C_inv ≤ C_th := le_max_left _ _
      linarith only [h1, hCinv1]
    calc 3 + (C_m1 * (a + 1) ^ D_m1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W)
        = 3 * 1 + C_m1 ^ 2 * ((a + 1) ^ D_m1) ^ 2 + (2 * C_W) * (a + 1) ^ k_W := by ring
      _ ≤ 3 * (a + 1) ^ D_th + C_m1 ^ 2 * (a + 1) ^ D_th + (2 * C_W) * (a + 1) ^ D_th := by gcongr
      _ = (3 + C_m1 ^ 2 + 2 * C_W) * (a + 1) ^ D_th := by ring
      _ ≤ ((1 / 2 : ℝ) * C_th) * (a + 1) ^ D_th := by gcongr
      _ = (1 / 2 : ℝ) * N := by dsimp only [N]; ring
  have hpoly_Pb : 3 + (C_m1 * (a + 1) ^ D_m1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W * Pb) ≤ (1 / 2 : ℝ) * N * Pb := by
    have h1 : 3 + (C_m1 * (a + 1) ^ D_m1) ^ 2 ≤ (3 + (C_m1 * (a + 1) ^ D_m1) ^ 2) * Pb :=
      le_mul_of_one_le_right (by positivity) hPb1
    have h2 : (3 + (C_m1 * (a + 1) ^ D_m1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W)) * Pb ≤ ((1 / 2 : ℝ) * N) * Pb :=
      mul_le_mul_of_nonneg_right hpoly_le hPb0.le
    linarith only [h1, h2]
  have hN0 : 0 ≤ N := by dsimp only [N]; positivity
  have hNPb0 : 0 ≤ N * Pb := by positivity
  have hCW_term : 0 ≤ C_W * (a + 1) ^ k_W := by positivity
  have hCW_Pb : 0 ≤ C_W * (a + 1) ^ k_W * Pb := by positivity
  have hpoly_le' : 3 + (C_mom 1 * (Canon.a K K' ν β₀ + 1) ^ D_mom 1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W) ≤ (1 / 2 : ℝ) * N := hpoly_le
  have hpoly_Pb' : 3 + (C_mom 1 * (Canon.a K K' ν β₀ + 1) ^ D_mom 1) ^ 2 + 2 * (C_W * (a + 1) ^ k_W * Pb) ≤ (1 / 2 : ℝ) * N * Pb := hpoly_Pb
  refine ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, hlamF_abs,
    hg1_st, hg2_st, hgF_st,
    by
      have h1 : ‖Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ (1 / 2 : ℝ) * N * Pb :=
        hg1_bd.trans (by linarith only [hpoly_Pb', hCW_Pb])
      have h2 : ‖Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ (1 / 2 : ℝ) * N * Pb :=
        hg2_bd.trans (by linarith only [hpoly_Pb', hCW_Pb])
      change ‖Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀‖ + ‖Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Pb
      linarith only [h1, h2],
    hgF_bd.trans (by change _ ≤ N; linarith only [hpoly_le', hN0, hCW_term]),
    hPd1_bd.trans (mul_le_mul_of_nonneg_right (by change _ ≤ N * Pb; linarith only [hpoly_Pb', hNPb0]) (outerScale1_pos ha₀ hPb0).le),
    hPd2_bd.trans (mul_le_mul_of_nonneg_right (by change _ ≤ N * Pb; linarith only [hpoly_Pb', hNPb0]) (outerScale2_pos ha₀ hPb0).le),
    hPdF_bd.trans (mul_le_mul_of_nonneg_right (by change _ ≤ N; linarith only [hpoly_le', hN0]) (outerScaleF_pos ha₀ hPb0).le),
    hRownF_bd.trans (div_le_div_of_nonneg_right hNinv_le_N (sq_nonneg Pb)),
    hell12.trans (mul_le_mul_of_nonneg_right hNinv_le_N (Real.sqrt_nonneg Pb)),
    hellF.trans (mul_le_mul_of_nonneg_right hNinv_le_N hPb0.le),
    hellCrF.trans (mul_le_mul_of_nonneg_right hNinv_le_N (sq_nonneg Pb)),
    hRownF_mem, ⟨δ, Hc1⟩⟩

/-- **Track A Item 4c — Theorem `outerdiagv4:theorem` (`paper.txt` lines 18767–18781)** instantiated
on the constructed `ColdFamily K K'` and named canonical diagonal connections `Actual.gamma1/2/F`
and physical moving columns `Canon.Phi1dom/2dom/Fdom`.

Existential binders: ONLY the real constants `ε_star, ρ_f, C_th, D_th, β_min` and proofs `hν1, hν2`. -/
theorem outerdiagv4_theorem_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_th D_th β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_th ∧ 0 ≤ D_th ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              let a := Canon.a K K' ν β₀
              let Pb := Canon.Pb K K' ν β₀
              let N := C_th * (a + 1) ^ D_th
              -- Realness of diagonal connections
              conj (Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀) = Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀ ∧
              conj (Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀) = Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀ ∧
              conj (Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) = Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f ∧
              -- Diagonal connections (`outerdiagv4:connections`)
              ‖Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀‖ +
                ‖Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N * Pb ∧
              ‖Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖ ≤ N ∧
              -- Full physical column derivatives (`outerdiagv4:framecolumns`, `outerdiagv4:fastcolumn`)
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) β₀)) ≤
                N * Pb * outerScale1 a Pb ∧
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) β₀)) ≤
                N * Pb * outerScale2 a Pb ∧
              hilbNorm (dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)) ≤
                N * outerScaleF a Pb := by
  obtain ⟨ε_star, hε, hbun⟩ := outer_diag_theorem_bundle hF
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, C_th, D_th, β_min, hΩ₁, hρ_f, hρ_lt, hCth1, hDth0, hall⟩ := hbun hL1 hL2
  refine ⟨hν1, hν2, ρ_f, C_th, D_th, β_min, hΩ₁, hρ_f, hρ_lt, hCth1, hDth0, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha_ex, hat⟩ := hall β₀ hβ₀
  refine ⟨ha_ex, fun ha₀ => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _, _, _⟩ := hat ha₀
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end OuterDiagTheoremActual

/-! ### Section 4: Full Physical Outer Rows and Projections (`outerdiagv4_fullrows_actual`, `outerdiagv4:fullrows`) -/

section OuterDiagFullRowsActual

variable {K K' : ℝ → ℝ → ℝ}

/-- Point-level full physical row derivative and projection derivative bounds from the
differentiated biorthogonality (`hcancel`), complementary row bound (`hcomp`), diagonal connection
bound (`hgam`), and full column derivative bound (`hPhid`). -/
private lemma full_row_and_proj_bound {a n M_comp M_gam M_ell M_col : ℝ}
    (hn : 0 < n) (hMc : 0 ≤ M_comp) (hMg : 0 ≤ M_gam) (hMe : 0 ≤ M_ell) (hMcol : 0 ≤ M_col)
    {Phi₀ Phi_d : H2 a} {P0 Pi_d : H2 a →L[ℂ] H2 a} {ell0 ell_d : H2 a →L[ℂ] ℂ}
    (hfac : ∀ g : H2 a, P0 g = ell0 g • Phi₀)
    (hcancel : ell_d Phi₀ + ell0 Phi_d = 0)
    (hproj : ∀ g : H2 a, Pi_d g = ell_d g • Phi₀ + ell0 g • Phi_d)
    (hcomp : ‖ell_d.comp (ContinuousLinearMap.id ℂ (H2 a) - P0)‖ ≤ M_comp)
    (hPhi₀_n : ‖Phi₀‖ ≤ n) (hPhid_n : ‖Phi_d‖ ≤ M_col * n)
    (hgam : ‖ell0 Phi_d‖ ≤ M_gam) (hell : ‖ell0‖ ≤ M_ell) :
    n * ‖ell_d‖ ≤ n * (M_comp + M_gam * M_ell) ∧
    ‖Pi_d‖ ≤ n * (M_comp + M_gam * M_ell) + M_ell * (M_col * n) := by
  have hell_d_bd : ‖ell_d‖ ≤ M_comp + M_gam * M_ell := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have hdecomp : ell_d g = ell_d.comp (ContinuousLinearMap.id ℂ (H2 a) - P0) g - ell0 Phi_d * ell0 g := by
      have h1 : ell_d.comp (ContinuousLinearMap.id ℂ (H2 a) - P0) g = ell_d g - ell0 g * ell_d Phi₀ := by
        change ell_d (g - P0 g) = _
        rw [hfac g, map_sub, map_smul, smul_eq_mul]
      have h2 : ell_d Phi₀ = -ell0 Phi_d := eq_neg_of_add_eq_zero_left hcancel
      rw [h1, h2]; ring
    rw [hdecomp]
    have ht1 : ‖ell_d.comp (ContinuousLinearMap.id ℂ (H2 a) - P0) g‖ ≤ M_comp * ‖g‖ :=
      ((ell_d.comp (ContinuousLinearMap.id ℂ (H2 a) - P0)).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hcomp (norm_nonneg g))
    have ht2 : ‖ell0 Phi_d * ell0 g‖ ≤ (M_gam * M_ell) * ‖g‖ := by
      rw [norm_mul]
      have hg : ‖ell0 g‖ ≤ M_ell * ‖g‖ := (ell0.le_opNorm g).trans (mul_le_mul_of_nonneg_right hell (norm_nonneg g))
      calc ‖ell0 Phi_d‖ * ‖ell0 g‖ ≤ M_gam * (M_ell * ‖g‖) := mul_le_mul hgam hg (norm_nonneg _) hMg
        _ = (M_gam * M_ell) * ‖g‖ := by ring
    exact (norm_sub_le _ _).trans (by linarith only [ht1, ht2])
  have hPi_d_bd : ‖Pi_d‖ ≤ n * (M_comp + M_gam * M_ell) + M_ell * (M_col * n) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    rw [hproj g]
    have ht1 : ‖ell_d g • Phi₀‖ ≤ n * (M_comp + M_gam * M_ell) * ‖g‖ := by
      rw [norm_smul]
      have hg : ‖ell_d g‖ ≤ (M_comp + M_gam * M_ell) * ‖g‖ :=
        (ell_d.le_opNorm g).trans (mul_le_mul_of_nonneg_right hell_d_bd (norm_nonneg g))
      calc ‖ell_d g‖ * ‖Phi₀‖ ≤ ((M_comp + M_gam * M_ell) * ‖g‖) * n :=
            mul_le_mul hg hPhi₀_n (norm_nonneg _) (by positivity)
        _ = n * (M_comp + M_gam * M_ell) * ‖g‖ := by ring
    have ht2 : ‖ell0 g • Phi_d‖ ≤ (M_ell * (M_col * n)) * ‖g‖ := by
      rw [norm_smul]
      have hg : ‖ell0 g‖ ≤ M_ell * ‖g‖ := (ell0.le_opNorm g).trans (mul_le_mul_of_nonneg_right hell (norm_nonneg g))
      calc ‖ell0 g‖ * ‖Phi_d‖ ≤ (M_ell * ‖g‖) * (M_col * n) :=
            mul_le_mul hg hPhid_n (norm_nonneg _) (by positivity)
        _ = (M_ell * (M_col * n)) * ‖g‖ := by ring
    exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
  exact ⟨mul_le_mul_of_nonneg_left hell_d_bd hn.le, hPi_d_bd⟩

set_option maxHeartbeats 2800000 in
/-- **Track A Item 4d — Corollary `outerdiagv4:fullrows` (`paper.txt` lines 18838–18869)**
instantiated on the constructed `ColdFamily K K'` and named moving physical outer dual rows
`Canon.ell1dom/2dom/Fdom` and spectral projections `Canon.Pi1/2/F`:
- `n_j ‖ℓ̇_j‖ + ‖Π̇_j‖ ≤ N(a) P_b` (`j = 1, 2`),
- `n_f ‖ℓ̇_f‖ + ‖Π̇_f‖ ≤ N(a)` (no positive power of `P_b`).

Existential binders: ONLY the real constants `ε_star, ρ_f, C_fr, D_fr, β_min` and proofs `hν1, hν2`. -/
theorem outerdiagv4_fullrows_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f C_fr D_fr β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          1 ≤ C_fr ∧ 0 ≤ D_fr ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              let a := Canon.a K K' ν β₀
              let Pb := Canon.Pb K K' ν β₀
              let N := C_fr * (a + 1) ^ D_fr
              -- Frame modes (`j = 1, 2`)
              outerScale1 a Pb * ‖β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ +
                ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
                  N * Pb ∧
              outerScale2 a Pb * ‖β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ +
                ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
                  N * Pb ∧
              -- Fast mode (`j = f`, zero power of `Pb`)
              outerScaleF a Pb * ‖β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀‖ +
                ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)) β₀‖ ≤
                  N := by
  obtain ⟨ε₁, hε₁, hth_bun⟩ := outer_diag_theorem_bundle hF
  obtain ⟨ε₂, hε₂, hder_bun⟩ := outerrowsv4_derivative_actual hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  have hL_1 : ν⁻¹ < 1 + ε₁ := by linarith only [hL2, min_le_left ε₁ ε₂]
  have hL_2 : ν⁻¹ < 1 + ε₂ := by linarith only [hL2, min_le_right ε₁ ε₂]
  obtain ⟨hν1, hν2, ρ_f, C_th, D_th, β_th, hΩ₁, hρ_f, hρ_lt, hCth1, hDth0, hth_all⟩ := hth_bun hL1 hL_1
  obtain ⟨_, _, _, C_der, D_der, β_der, _, _, _, hCder1, hDder0, hder_all⟩ := hder_bun hL1 hL_2
  obtain ⟨Cq_m, hCqm0, β_lp, hlp_all⟩ := left_action_profile_bundle hF hν1 hν2
  obtain ⟨_, _, _, _, _, _, β_cs, hcs_all⟩ := Canon.canon_central_static_family hF hν1 hν2
  -- Polynomial constants for the fast complementary row derivative on the SAME `ρ_f`
  let k_th : ℕ := Nat.ceil D_th
  have hDth_le_k : D_th ≤ (k_th : ℝ) := Nat.le_ceil D_th
  let K_g_F : ℝ := (16 + 14 * (8 * innerOmega1 ν + 1) + 14 * 200 * (1 + Cq_m)) * C_th
  let k_g_F : ℕ := k_th + 7
  let C_lF : ℝ := (21 / 10) * K_g_F + 11 * (8 * C_th) + 3 * 10 ^ 9 * (1 + Cq_m) * (8 * C_th)
  let k_lF : ℕ := k_th + 9
  let C_compF : ℝ := C_lF * C_th
  let D_compF : ℝ := (k_lF : ℝ) + D_th
  let C_fr : ℝ := max (2 * C_der + 2 * C_compF + 3 * C_th ^ 2) 1
  let D_fr : ℝ := max (max D_der (D_compF + 1)) (2 * D_th + 1)
  have hCfr1 : 1 ≤ C_fr := le_max_right _ _
  have hDfr0 : 0 ≤ D_fr := le_trans (by positivity : (0 : ℝ) ≤ 2 * D_th + 1) (le_max_right _ _)
  refine ⟨hν1, hν2, ρ_f, C_fr, D_fr, max (max β_th β_der) (max β_lp β_cs),
    hΩ₁, hρ_f, hρ_lt, hCfr1, hDfr0, fun β₀ hβ₀ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ₀
  obtain ⟨⟨hβ_th, hβ_der⟩, ⟨hβ_lp, hβ_cs⟩⟩ := hβ₀
  obtain ⟨ha_ex, hth_β⟩ := hth_all β₀ hβ_th
  refine ⟨ha_ex, fun ha₀ => ?_⟩
  let a := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let Pb := Canon.Pb K K' ν β₀
  let Cr := Actual.burnOp K K' ν β₀
  let N_th := C_th * (a + 1) ^ D_th
  let N_der := C_der * (a + 1) ^ D_der
  let N := C_fr * (a + 1) ^ D_fr
  obtain ⟨ha800, hPs1, hPb1, hPs_lo_Pb, hPs_hi_Pb, hc_prof, hlamF_abs,
    _, _, _, hgam12, hgamF, hPhid1, hPhid2, hPhidF,
    hRownF_bd, hell12, hellF, hellCrF, hRownF_mem, ⟨δ, Hc1⟩⟩ := hth_β ha₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcomp1, hcomp2, _⟩ := (hder_all β₀ hβ_der).2 ha₀
  obtain ⟨_, _, hE_le, hF_le, hlp_use⟩ := hlp_all β₀ hβ_lp ha₀
  obtain ⟨_, _, _, _, hμ_pos, hμ_le1, _⟩ := (hcs_all β₀ hβ_cs).2 ha₀
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha1_add : 1 ≤ a + 1 := by linarith only [ha1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPb0 : 0 < Pb := by linarith only [hPb1]
  have hμ_abs : |(Canon.prof K K' ν β₀).μ| ≤ 1 := by rw [hc_prof.2.1, abs_of_pos hμ_pos]; exact hμ_le1
  -- Mode-by-mode factorization, norm, and biorthogonality extraction
  have hmode_fr : ∀ {c : ℂ} {r : ℝ} {lam_fn n_fn : ℝ → ℝ}
      {phi₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
      {phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat)}
      (hm : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ c r lam_fn n_fn phi₀ phi_nat δ)
      (hn : 0 < n_fn β₀),
      let P0 := rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r
      let Phi₀ : H2 a := ((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)
      let ell0 : H2 a →L[ℂ] ℂ := rankOneDual P0 Phi₀
      (∀ g : H2 a, P0 g = ell0 g • Phi₀) ∧
      ‖Phi₀‖ ≤ n_fn β₀ ∧
      (∀ g : H2 a, ell0 (star g) = conj (ell0 g)) ∧
      (∀ w : (ouDomain ha₀).prod (ouDomain ha₀), ell0 (Canon.L K K' ν β₀ hν1 hν2.le ha₀ w) = (lam_fn β₀ : ℂ) * ell0 (w : H2 a)) := by
    intro c r lam_fn n_fn phi₀ phi_nat hm hn
    obtain ⟨_, _, hell_st_raw, _, _, hfac_raw, _, hleft_raw, _, hPhi_mn, _, _⟩ := hm.hball β₀ (Metric.mem_ball_self hm.hδ)
    have hhn : hilbNorm (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) = n_fn β₀ := by
      rw [hm.hPhi_0, Canon.movingNormSq_self, dom0Incl_dom0OfDom] at hPhi_mn
      have hsq : hilbNormSq (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 a)) = n_fn β₀ ^ 2 := hPhi_mn
      unfold hilbNorm; rw [hsq, Real.sqrt_sq hn.le]
    refine ⟨fun g => by
        have h1 := congrArg (fun A : H2 a →L[ℂ] H2 a => A g) hm.hPi_0
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [← h1, hfac_raw g, (dom0Incl ha₀).map_smul, hm.hell_0, hm.hPhi_0, dom0Incl_dom0OfDom]; rfl,
      (prod_norm_le_hilbNorm _).trans hhn.le,
      fun g => by have h1 := hell_st_raw g; rw [hm.hell_0] at h1; exact h1,
      fun w => by
        have h1 := hleft_raw (dom0OfDom ha₀ w)
        rw [hm.hell_0, Canon.Ldom_self, dom0Incl_dom0OfDom] at h1; exact h1⟩
  obtain ⟨hfac1, hPhi1_n, _, _⟩ := hmode_fr Hc1.hm1 (outerScale1_pos ha₀ hPb0)
  obtain ⟨hfac2, hPhi2_n, _, _⟩ := hmode_fr Hc1.hm2 (outerScale2_pos ha₀ hPb0)
  obtain ⟨hfacF, hPhiF_n, heF_star, heF_left⟩ := hmode_fr Hc1.hmF (outerScaleF_pos ha₀ hPb0)
  -- Step 1: Fast complementary row derivative bound `hcompF` on the EXACT SAME `ρ_f`
  have hcompF : ‖(β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀).comp
      (ContinuousLinearMap.id ℂ (H2 a) - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f)‖ ≤
      C_compF * (a + 1) ^ D_compF * Pb := by
    obtain ⟨hwuF, hwvF, hDgF⟩ := eigenrow_adjoint_graph_at hν1 hν2 ha₀ ha800 hc_prof hPs0 hCqm0.le hE_le hF_le
      hμ_abs heF_star heF_left (by positivity) (by positivity) hellF hellCrF
    have hNth_nat : N_th ≤ C_th * (a + 1) ^ k_th := by
      dsimp only [N_th]; rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1_add hDth_le_k) (by positivity)
    have hDgF' : ‖DstarOp ha₀ ⟨Canon.rieszRowU (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwuF⟩‖ +
        ‖DstarOp ha₀ ⟨Canon.rieszRowV (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwvF⟩‖ ≤
        K_g_F * (a + 1) ^ k_g_F * Pb ^ 3 := by
      have hPb2_ge1 : (1 : ℝ) ≤ Pb ^ 2 := one_le_pow₀ hPb1
      have hdiv1 : (14 : ℝ) / a ≤ 14 := div_le_self (by norm_num) ha1
      have hlam_p : |Canon.lamF K K' ν β₀| + 1 ≤ (8 * innerOmega1 ν + 1) * Pb ^ 2 := by nlinarith only [hlamF_abs, hPb2_ge1]
      have hk_le : (a + 1) ^ k_th ≤ (a + 1) ^ k_g_F := pow_le_pow_right₀ ha1_add (by dsimp only [k_g_F]; omega)
      have hpow7 : (a + 1) ^ 7 * (a + 1) ^ k_th ≤ (a + 1) ^ k_g_F := by
        rw [← pow_add]; exact pow_le_pow_right₀ ha1_add (by dsimp only [k_g_F]; omega)
      have ht1 : 16 * (N_th * Pb) ≤ 16 * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by
        have hPb13 : Pb ≤ Pb ^ 3 := by nlinarith only [hPb1, sq_nonneg Pb]
        calc 16 * (N_th * Pb) ≤ 16 * (C_th * (a + 1) ^ k_th * Pb ^ 3) := by gcongr
          _ ≤ 16 * (C_th * (a + 1) ^ k_g_F * Pb ^ 3) := by gcongr
          _ = 16 * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by ring
      have ht2 : 14 / a * ((|Canon.lamF K K' ν β₀| + 1) * (N_th * Pb)) ≤
          14 * (8 * innerOmega1 ν + 1) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by
        calc 14 / a * ((|Canon.lamF K K' ν β₀| + 1) * (N_th * Pb))
            ≤ 14 * (((8 * innerOmega1 ν + 1) * Pb ^ 2) * (C_th * (a + 1) ^ k_g_F * Pb)) := by
                have : N_th ≤ C_th * (a + 1) ^ k_g_F := hNth_nat.trans (by gcongr)
                gcongr
          _ = 14 * (8 * innerOmega1 ν + 1) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by ring
      have ht3 : 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * (N_th * Pb ^ 2)) ≤
          14 * 200 * (1 + Cq_m) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by
        calc 14 / a * (100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * (N_th * Pb ^ 2))
            ≤ 14 * (100 * (1 + Cq_m) * (a + 1) ^ 7 * (2 * Pb) * (C_th * (a + 1) ^ k_th * Pb ^ 2)) := by gcongr
          _ = 14 * 200 * (1 + Cq_m) * C_th * ((a + 1) ^ 7 * (a + 1) ^ k_th) * Pb ^ 3 := by ring
          _ ≤ 14 * 200 * (1 + Cq_m) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 := by gcongr
      have hsum : 16 * C_th * (a + 1) ^ k_g_F * Pb ^ 3 +
          14 * (8 * innerOmega1 ν + 1) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 +
          14 * 200 * (1 + Cq_m) * C_th * (a + 1) ^ k_g_F * Pb ^ 3 = K_g_F * (a + 1) ^ k_g_F * Pb ^ 3 := by
        dsimp only [K_g_F]; ring
      have hDgF_a : ‖DstarOp ha₀ ⟨Canon.rieszRowU (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwuF⟩‖ +
          ‖DstarOp ha₀ ⟨Canon.rieszRowV (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f), hwvF⟩‖ ≤
          16 * (N_th * Pb) + 14 / a * ((|Canon.lamF K K' ν β₀| + 1) * (N_th * Pb) +
            100 * (1 + Cq_m) * (a + 1) ^ 7 * Ps * (N_th * Pb ^ 2)) := hDgF
      linarith only [hDgF_a, ht1, ht2, ht3, hsum]
    -- Apply `hlp_use` to `Pb⁻³ • ellF`
    let sc : ℂ := ((Pb ^ 3)⁻¹ : ℝ)
    let e' : H2 a →L[ℂ] ℂ := sc • Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f
    have hPb3_pos : 0 < Pb ^ 3 := pow_pos hPb0 3
    have hsc_pos : 0 < (Pb ^ 3)⁻¹ := inv_pos.mpr hPb3_pos
    have hsc_conj : conj sc = sc := Complex.conj_ofReal _
    have heF_star' : ∀ g : H2 a, Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f (star g) =
        conj (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g) := heF_star
    have hstar' : ∀ g, e' (star g) = conj (e' g) := fun g => by
      change sc * Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f (star g) = conj (sc * Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g)
      rw [heF_star' g, map_mul, hsc_conj]
    have hwu_eq : Canon.rieszRowU e' = sc • Canon.rieszRowU (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) := by
      rw [Canon.rieszRowU_smul, hsc_conj]
    have hwv_eq : Canon.rieszRowV e' = sc • Canon.rieszRowV (Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) := by
      rw [Canon.rieszRowV_smul, hsc_conj]
    have hwu' : Canon.rieszRowU e' ∈ ouDomain ha₀ := by rw [hwu_eq]; exact (ouDomain ha₀).smul_mem sc hwuF
    have hwv' : Canon.rieszRowV e' ∈ ouDomain ha₀ := by rw [hwv_eq]; exact (ouDomain ha₀).smul_mem sc hwvF
    have he'_n : ‖e'‖ ≤ (8 * C_th) * (a + 1) ^ k_th := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
      have h1 : N_th * Pb ≤ (8 * C_th) * (a + 1) ^ k_th * Pb ^ 3 := by
        have hPb13 : Pb ≤ Pb ^ 3 := by nlinarith only [hPb1, sq_nonneg Pb]
        have hnn : 0 ≤ C_th * (a + 1) ^ k_th := by positivity
        calc N_th * Pb ≤ (C_th * (a + 1) ^ k_th) * Pb ^ 3 := by gcongr
          _ ≤ (8 * C_th) * (a + 1) ^ k_th * Pb ^ 3 := by nlinarith only [hnn, hPb3_pos]
      calc (Pb ^ 3)⁻¹ * ‖Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f‖
          ≤ (Pb ^ 3)⁻¹ * ((8 * C_th) * (a + 1) ^ k_th * Pb ^ 3) := mul_le_mul_of_nonneg_left (hellF.trans h1) hsc_pos.le
        _ = (8 * C_th) * (a + 1) ^ k_th := by field_simp [hPb3_pos.ne']
    have hDg' : ‖DstarOp ha₀ ⟨Canon.rieszRowU e', hwu'⟩‖ + ‖DstarOp ha₀ ⟨Canon.rieszRowV e', hwv'⟩‖ ≤
        K_g_F * (a + 1) ^ k_g_F := by
      have hDu : DstarOp ha₀ ⟨Canon.rieszRowU e', hwu'⟩ = sc • DstarOp ha₀ ⟨_, hwuF⟩ := by
        have hsub : (⟨Canon.rieszRowU e', hwu'⟩ : ouDomain ha₀) = sc • ⟨_, hwuF⟩ := Subtype.ext hwu_eq
        rw [hsub]; exact DstarOp_smul ha₀ sc _
      have hDv : DstarOp ha₀ ⟨Canon.rieszRowV e', hwv'⟩ = sc • DstarOp ha₀ ⟨_, hwvF⟩ := by
        have hsub : (⟨Canon.rieszRowV e', hwv'⟩ : ouDomain ha₀) = sc • ⟨_, hwvF⟩ := Subtype.ext hwv_eq
        rw [hsub]; exact DstarOp_smul ha₀ sc _
      rw [hDu, hDv, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos, ← mul_add]
      calc (Pb ^ 3)⁻¹ * _ ≤ (Pb ^ 3)⁻¹ * (K_g_F * (a + 1) ^ k_g_F * Pb ^ 3) := mul_le_mul_of_nonneg_left hDgF' hsc_pos.le
        _ = K_g_F * (a + 1) ^ k_g_F := by field_simp [hPb3_pos.ne']
    have hCr' : ‖e'.comp Cr‖ ≤ (8 * C_th) * (a + 1) ^ k_th / Ps := by
      have hcomp : e'.comp Cr = sc • ((Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f).comp Cr) := rfl
      rw [hcomp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
      have hPbPs : Pb ^ 2 ≤ 2 * (Pb ^ 3 / Ps) := by
        rw [mul_div_assoc', le_div_iff₀ hPs0]; nlinarith only [hPs_hi_Pb, sq_nonneg Pb, hPb0]
      have h1 : N_th * Pb ^ 2 ≤ (8 * C_th) * (a + 1) ^ k_th * (Pb ^ 3 / Ps) := by
        have hnn : 0 ≤ C_th * (a + 1) ^ k_th := by positivity
        have hdiv0 : 0 ≤ Pb ^ 3 / Ps := by positivity
        calc N_th * Pb ^ 2 ≤ (C_th * (a + 1) ^ k_th) * (2 * (Pb ^ 3 / Ps)) := by gcongr
          _ ≤ (8 * C_th) * (a + 1) ^ k_th * (Pb ^ 3 / Ps) := by nlinarith only [hnn, hdiv0]
      calc (Pb ^ 3)⁻¹ * ‖(Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f).comp Cr‖
          ≤ (Pb ^ 3)⁻¹ * ((8 * C_th) * (a + 1) ^ k_th * (Pb ^ 3 / Ps)) :=
            mul_le_mul_of_nonneg_left (hellCrF.trans h1) hsc_pos.le
        _ = (8 * C_th) * (a + 1) ^ k_th / Ps := by field_simp [hPb3_pos.ne', hPs0.ne']
    have hklF_eq : max (max k_g_F k_th) (k_th + 9) = k_lF := by dsimp only [k_g_F, k_lF]; omega
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    change ‖(β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)
      (g - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g)‖ ≤ _
    have hid : (β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀)
        (g - Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g) =
        -(Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f)
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g)) := by
      have h := Hc1.hmF.hdiff_row hRownF_mem g
      dsimp only at h; rw [Hc1.hmF.hell_0] at h; exact h
    rw [hid, norm_neg]
    have hact := hlp_use (K_g := K_g_F) (K_n := 8 * C_th) (K_b := 8 * C_th)
      (k_g := k_g_F) (k_n := k_th) (k_b := k_th)
      (by dsimp only [K_g_F]; positivity) (by positivity) (by positivity)
      hstar' hwu' hwv' he'_n hDg' hCr'
      (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g)
    rw [hklF_eq] at hact
    have hnorm_e' : ‖e' (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀
        (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g))‖ =
        (Pb ^ 3)⁻¹ * ‖Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g))‖ := by
      change ‖sc * Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g))‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
    rw [hnorm_e'] at hact
    have hmul := mul_le_mul_of_nonneg_left hact hPb3_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hPb3_pos.ne', one_mul] at hmul
    have hinc : dom0Incl ha₀ (dom0Lift ha₀ (Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) hRownF_mem g) =
        Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g :=
      congrArg (fun A : H2 a →L[ℂ] H2 a => A g) (dom0Incl_comp_dom0Lift ha₀ _ hRownF_mem)
    rw [hinc] at hmul
    have hRg : ‖Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g‖ ≤ N_th / Pb ^ 2 * ‖g‖ :=
      ((Actual.RownF K K' ν β₀ hν1 hν2.le ha₀ ρ_f).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRownF_bd (norm_nonneg g))
    have hClF0 : 0 ≤ C_lF := by dsimp only [C_lF, K_g_F]; positivity
    have hpowF : (a + 1) ^ k_lF * (a + 1) ^ D_th = (a + 1) ^ D_compF := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [ha1])]
    calc _ ≤ Pb ^ 3 * (C_lF * (a + 1) ^ k_lF * (N_th / Pb ^ 2 * ‖g‖)) :=
          hmul.trans (by dsimp only [C_lF]; gcongr)
      _ = (C_lF * C_th) * ((a + 1) ^ k_lF * (a + 1) ^ D_th) * Pb * ‖g‖ := by dsimp only [N_th]; field_simp [hPb0.ne']
      _ = C_compF * (a + 1) ^ D_compF * Pb * ‖g‖ := by rw [hpowF]
  -- Step 2: Apply `full_row_and_proj_bound` to `j = 1, 2, f` and collapse
  have hcancel1 : (β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀) (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀ = 0 := by
    have h := Hc1.hm1.hdiff_cancel; dsimp only at h; rw [Hc1.hm1.hell_0] at h; exact h
  have hcancel2 : (β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀) (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀ = 0 := by
    have h := Hc1.hm2.hdiff_cancel; dsimp only at h; rw [Hc1.hm2.hell_0] at h; exact h
  have hcancelF : (β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀) (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Actual.gammaF K K' ν β₀ hν1 hν2.le ha₀ ρ_f = 0 := by
    have h := Hc1.hmF.hdiff_cancel; dsimp only at h; rw [Hc1.hmF.hell_0] at h; exact h
  have hproj1 : ∀ g : H2 a, (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀) g =
      (β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀) g • (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ g • dom0Incl ha₀ (β₀ • deriv (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) β₀) := fun g => by
    have h := Hc1.hm1.hdiff_proj g; dsimp only at h; rw [Hc1.hm1.hell_0] at h; exact h
  have hproj2 : ∀ g : H2 a, (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀) g =
      (β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀) g • (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ g • dom0Incl ha₀ (β₀ • deriv (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) β₀) := fun g => by
    have h := Hc1.hm2.hdiff_proj g; dsimp only at h; rw [Hc1.hm2.hell_0] at h; exact h
  have hprojF : ∀ g : H2 a, (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)) β₀) g =
      (β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀) g • (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ : H2 a) +
      Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f g • dom0Incl ha₀ (β₀ • deriv (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀) := fun g => by
    have h := Hc1.hmF.hdiff_proj g; dsimp only at h; rw [Hc1.hmF.hell_0] at h; exact h
  have hgam1 : ‖Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_th * Pb := by
    linarith only [hgam12, norm_nonneg (Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀)]
  have hgam2 : ‖Actual.gamma2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_th * Pb := by
    linarith only [hgam12, norm_nonneg (Actual.gamma1 K K' ν β₀ hν1 hν2.le ha₀)]
  have hell1 : ‖Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_th * Real.sqrt Pb := by
    linarith only [hell12, norm_nonneg (Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀)]
  have hell2 : ‖Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀‖ ≤ N_th * Real.sqrt Pb := by
    linarith only [hell12, norm_nonneg (Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀)]
  obtain ⟨hrow1, hpi1⟩ := full_row_and_proj_bound (outerScale1_pos ha₀ hPb0)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hfac1 hcancel1 hproj1 hcomp1 hPhi1_n ((prod_norm_le_hilbNorm _).trans hPhid1) hgam1 hell1
  obtain ⟨hrow2, hpi2⟩ := full_row_and_proj_bound (outerScale2_pos ha₀ hPb0)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hfac2 hcancel2 hproj2 hcomp2 hPhi2_n ((prod_norm_le_hilbNorm _).trans hPhid2) hgam2 hell2
  obtain ⟨hrowF, hpiF⟩ := full_row_and_proj_bound (outerScaleF_pos ha₀ hPb0)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hfacF hcancelF hprojF hcompF hPhiF_n ((prod_norm_le_hilbNorm _).trans hPhidF) hgamF hellF
  -- Scale cancellations: `outerScale1 a Pb ≤ 1 / √Pb` and `outerScaleF a Pb * Pb = a^(1/4) ≤ a + 1`
  have ha_neg14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hPb_neg12 : Pb ^ (-(1 / 2 : ℝ)) = (Real.sqrt Pb)⁻¹ := by
    rw [Real.rpow_neg hPb0.le, ← Real.sqrt_eq_rpow]
  have hsc1_le : outerScale1 a Pb ≤ (Real.sqrt Pb)⁻¹ := by
    unfold outerScale1; rw [hPb_neg12]; exact mul_le_of_le_one_left (by positivity) ha_neg14
  have hsc1_le1 : outerScale1 a Pb ≤ 1 := hsc1_le.trans (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hPb1))
  have hsc1_sqPb : outerScale1 a Pb * Real.sqrt Pb ≤ 1 := by
    calc outerScale1 a Pb * Real.sqrt Pb ≤ (Real.sqrt Pb)⁻¹ * Real.sqrt Pb :=
          mul_le_mul_of_nonneg_right hsc1_le (Real.sqrt_nonneg Pb)
      _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hPb0).ne'
  have hscF_Pb : outerScaleF a Pb * Pb ≤ a + 1 := by
    unfold outerScaleF
    rw [mul_assoc, Real.rpow_neg hPb0.le, Real.rpow_one, inv_mul_cancel₀ hPb0.ne', mul_one]
    calc a ^ (1 / 4 : ℝ) ≤ (a + 1) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ha₀.le (by linarith only) (by norm_num)
      _ ≤ (a + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1_add (by norm_num)
      _ = a + 1 := Real.rpow_one _
  have hNder_le : 2 * N_der + 3 * N_th ^ 2 ≤ N := by
    have hD1 : (a + 1) ^ D_der ≤ (a + 1) ^ D_fr :=
      Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_left _ _).trans (le_max_left _ _))
    have hD2 : ((a + 1) ^ D_th) ^ 2 ≤ (a + 1) ^ D_fr := by
      rw [← Real.rpow_natCast ((a + 1) ^ D_th) 2, ← Real.rpow_mul (by linarith only [ha1]),
        show D_th * ((2 : ℕ) : ℝ) = 2 * D_th by push_cast; ring]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add (by dsimp only [D_fr]; linarith only [le_max_right (max D_der (D_compF + 1)) (2 * D_th + 1)])
    have hC : 2 * C_der + 3 * C_th ^ 2 ≤ C_fr := by
      have h1 : 2 * C_der + 2 * C_compF + 3 * C_th ^ 2 ≤ C_fr := le_max_left _ _
      have hCc0 : 0 ≤ C_compF := by dsimp only [C_compF, C_lF, K_g_F]; positivity
      linarith only [h1, hCc0]
    calc 2 * N_der + 3 * N_th ^ 2 = (2 * C_der) * (a + 1) ^ D_der + (3 * C_th ^ 2) * ((a + 1) ^ D_th) ^ 2 := by
            dsimp only [N_der, N_th]; ring
      _ ≤ (2 * C_der) * (a + 1) ^ D_fr + (3 * C_th ^ 2) * (a + 1) ^ D_fr := by gcongr
      _ = (2 * C_der + 3 * C_th ^ 2) * (a + 1) ^ D_fr := by ring
      _ ≤ C_fr * (a + 1) ^ D_fr := by gcongr
  have hNF_le : (2 * (C_compF * (a + 1) ^ D_compF) + 3 * N_th ^ 2) * (a + 1) ≤ N := by
    have hD1 : (a + 1) ^ D_compF * (a + 1) ≤ (a + 1) ^ D_fr := by
      rw [← Real.rpow_add_one (by linarith only [ha1])]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add ((le_max_right _ _).trans (le_max_left _ _))
    have hD2 : ((a + 1) ^ D_th) ^ 2 * (a + 1) ≤ (a + 1) ^ D_fr := by
      rw [← Real.rpow_natCast ((a + 1) ^ D_th) 2, ← Real.rpow_mul (by linarith only [ha1]),
        show D_th * ((2 : ℕ) : ℝ) = 2 * D_th by push_cast; ring, ← Real.rpow_add_one (by linarith only [ha1])]
      exact Real.rpow_le_rpow_of_exponent_le ha1_add (le_max_right _ _)
    have hC : 2 * C_compF + 3 * C_th ^ 2 ≤ C_fr := by
      have h1 : 2 * C_der + 2 * C_compF + 3 * C_th ^ 2 ≤ C_fr := le_max_left _ _
      linarith only [h1, hCder1]
    have hCc0 : 0 ≤ C_compF := by dsimp only [C_compF, C_lF, K_g_F]; positivity
    calc (2 * (C_compF * (a + 1) ^ D_compF) + 3 * N_th ^ 2) * (a + 1)
        = (2 * C_compF) * ((a + 1) ^ D_compF * (a + 1)) + (3 * C_th ^ 2) * (((a + 1) ^ D_th) ^ 2 * (a + 1)) := by
            dsimp only [N_th]; ring
      _ ≤ (2 * C_compF) * (a + 1) ^ D_fr + (3 * C_th ^ 2) * (a + 1) ^ D_fr := by gcongr
      _ = (2 * C_compF + 3 * C_th ^ 2) * (a + 1) ^ D_fr := by ring
      _ ≤ C_fr * (a + 1) ^ D_fr := by gcongr
  have hfr_collapse : 2 * (outerScale1 a Pb * (N_der * Pb + N_th * Pb * (N_th * Real.sqrt Pb))) +
      N_th * Real.sqrt Pb * (N_th * Pb * outerScale1 a Pb) ≤ N * Pb := by
    have ht1 : outerScale1 a Pb * (N_der * Pb) ≤ N_der * Pb :=
      mul_le_of_le_one_left (by positivity) hsc1_le1
    have ht2 : outerScale1 a Pb * (N_th * Pb * (N_th * Real.sqrt Pb)) ≤ N_th ^ 2 * Pb := by
      calc outerScale1 a Pb * (N_th * Pb * (N_th * Real.sqrt Pb))
          = (outerScale1 a Pb * Real.sqrt Pb) * (N_th ^ 2 * Pb) := by ring
        _ ≤ 1 * (N_th ^ 2 * Pb) := mul_le_mul_of_nonneg_right hsc1_sqPb (by positivity)
        _ = N_th ^ 2 * Pb := one_mul _
    have ht3 : N_th * Real.sqrt Pb * (N_th * Pb * outerScale1 a Pb) ≤ N_th ^ 2 * Pb := by
      calc N_th * Real.sqrt Pb * (N_th * Pb * outerScale1 a Pb)
          = (outerScale1 a Pb * Real.sqrt Pb) * (N_th ^ 2 * Pb) := by ring
        _ ≤ 1 * (N_th ^ 2 * Pb) := mul_le_mul_of_nonneg_right hsc1_sqPb (by positivity)
        _ = N_th ^ 2 * Pb := one_mul _
    calc _ ≤ (2 * N_der + 3 * N_th ^ 2) * Pb := by linarith only [ht1, ht2, ht3]
      _ ≤ N * Pb := mul_le_mul_of_nonneg_right hNder_le hPb0.le
  have hrow1' : outerScale1 a Pb * ‖β₀ • deriv (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤
      outerScale1 a Pb * (N_der * Pb + N_th * Pb * (N_th * Real.sqrt Pb)) := hrow1
  have hpi1' : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
      outerScale1 a Pb * (N_der * Pb + N_th * Pb * (N_th * Real.sqrt Pb)) +
        N_th * Real.sqrt Pb * (N_th * Pb * outerScale1 a Pb) := hpi1
  have hrow2' : outerScale1 a Pb * ‖β₀ • deriv (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤
      outerScale1 a Pb * (N_der * Pb + N_th * Pb * (N_th * Real.sqrt Pb)) := hrow2
  have hpi2' : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
      outerScale1 a Pb * (N_der * Pb + N_th * Pb * (N_th * Real.sqrt Pb)) +
        N_th * Real.sqrt Pb * (N_th * Pb * outerScale1 a Pb) := hpi2
  have hrowF' : outerScaleF a Pb * ‖β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀‖ ≤
      outerScaleF a Pb * (C_compF * (a + 1) ^ D_compF * Pb + N_th * (N_th * Pb)) := hrowF
  have hpiF' : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)) β₀‖ ≤
      outerScaleF a Pb * (C_compF * (a + 1) ^ D_compF * Pb + N_th * (N_th * Pb)) +
        N_th * Pb * (N_th * outerScaleF a Pb) := hpiF
  refine ⟨by change outerScale1 a Pb * _ + _ ≤ N * Pb; linarith only [hrow1', hpi1', hfr_collapse],
    by change outerScale1 a Pb * _ + _ ≤ N * Pb; linarith only [hrow2', hpi2', hfr_collapse], ?_⟩
  have hCc0 : 0 ≤ C_compF := by dsimp only [C_compF, C_lF, K_g_F]; positivity
  change outerScaleF a Pb * _ + _ ≤ N
  calc outerScaleF a Pb * ‖β₀ • deriv (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) β₀‖ +
        ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)) β₀‖
      ≤ 2 * (outerScaleF a Pb * (C_compF * (a + 1) ^ D_compF * Pb + N_th * (N_th * Pb))) +
        N_th * Pb * (N_th * outerScaleF a Pb) := by linarith only [hrowF', hpiF']
    _ = (2 * (C_compF * (a + 1) ^ D_compF) + 3 * N_th ^ 2) * (outerScaleF a Pb * Pb) := by ring
    _ ≤ (2 * (C_compF * (a + 1) ^ D_compF) + 3 * N_th ^ 2) * (a + 1) := by gcongr
    _ ≤ N := hNF_le

end OuterDiagFullRowsActual

end ThermoBlowup.Actual
