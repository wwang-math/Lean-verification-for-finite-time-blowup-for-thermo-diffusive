/-
Copyright (c) 2026. All rights reserved.

# Proposition `filteredprepv6:compatibility` for the constructed family

* `pinCLM_eq_of_ae`, `pin_local_family`: the pin as an integral of any representative, and its local row
  size `|ℓV| ≤ C sup_{|η| ≤ 1}|V_v|/P`;
* `filteredprepv6_compatibility_of`, **`filteredprepv6_compatibility_family`**: exact Gram compatibility
  and the scalar filter.
-/
import ThermoBlowup.CentralPairs
import ThermoBlowup.CentralNorms

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### The pin on arbitrary representatives -/

/-- The bounded pin functional is the pin integral of any representative of the temperature. -/
lemma pinCLM_eq_of_ae {a : ℝ} {ω w' : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {U : H2Space a} {v : ℝ → ℂ}
    (hv : (U.2 : ℝ → ℂ) =ᵐ[ouMeasure a] v) :
    R10.pinCLM a ω P w' hP hω hωs U = R10.pinRawC ω P v / (R10.pinNormDenom ω P w' : ℂ) := by
  have h0 : R10.pinRawCLM a ω P hP hω hωs U = R10.pinRawC ω P v := by
    unfold R10.pinRawC R10.pinRawCLM
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
    have hsnd : ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a) U = U.2 := rfl
    rw [hsnd]
    congr 1
    rw [L2.inner_def]
    have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a hP hω hωs).toLp
        (R10.pinWeight a ω P) : HSpace a) x) ((U.2 : HSpace a) x)) =ᵐ[ouMeasure a]
        fun x => (starRingEnd ℂ) (R10.pinWeight a ω P x) * v x := by
      filter_upwards [(R10.memLp_pinWeight a hP hω hωs).coeFn_toLp, hv] with x h1 h2
      rw [h1, h2, RCLike.inner_apply']
    rw [integral_congr_ae h1, integral_ouMeasure a]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
    have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
    push_cast
    field_simp
  unfold R10.pinCLM
  rw [smul_apply, h0, smul_eq_mul, Complex.ofReal_inv, div_eq_inv_mul]

/-- **The local row size of the pin**: `|ℓV| ≤ C sup_{|η| ≤ 1}|V_v|/P`. -/
theorem pin_local_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ hP : 0 < Dyn.refP ν β,
      (∀ x, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 → 0 < x) ∧
      ∀ (U : H2Space (refA ν β)) (v : ℝ → ℂ) (S : ℝ), (U.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] v →
        (∀ x, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 → ‖v x‖ ≤ S) →
        ‖R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω.1.continuous hω.2.1 U‖ ≤
          C * S / Dyn.refP ν β := by
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω.1.continuous hω.2.1 hω.2.2
    (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨2 * A + 1, by linarith, βh, fun β hβ ν hν hP => ?_⟩
  obtain ⟨-, -, hpos, -, hden, -⟩ := hh β hβ ν hν
  have hpos' : ∀ x, |innerC0 + Dyn.refP ν β * (x - 1)| ≤ 1 → 0 < x := fun x hx => (hpos x hx).1
  refine ⟨hpos', fun U v S hv hS => ?_⟩
  have e : R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) =
      pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hw' : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW'; simp only [hx0, ↓reduceIte]
    show ω (innerC0 + Dyn.refP ν β * (x - 1)) * (-(x * profW' ν β x) - 2) = _
    rw [hw']
    rfl
  have hden' : 1 / 2 ≤ |R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β)| := by
    rw [e]
    have h1 := (abs_le.mp hden).1
    exact (by linarith : (1 : ℝ) / 2 ≤ _).trans (le_abs_self _)
  have hS0 : 0 ≤ S := by
    have h1 : |innerC0 + Dyn.refP ν β * ((1 - innerC0 / Dyn.refP ν β) - 1)| ≤ 1 := by
      have : innerC0 + Dyn.refP ν β * ((1 - innerC0 / Dyn.refP ν β) - 1) = 0 := by
        field_simp; ring
      rw [this, abs_zero]; exact zero_le_one
    exact (norm_nonneg _).trans (hS _ h1)
  have hraw := R10.pinRawC_bound (V := v) (S := S) hP hω.1.continuous hω.2.1 hpos' hS
  rw [pinCLM_eq_of_ae hP hω.1.continuous hω.2.1 hv, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖R10.pinRawC ω (Dyn.refP ν β) v‖ ≤ A * S / Dyn.refP ν β := by
    refine hraw.trans (le_of_eq ?_)
    rw [hA]; ring
  rw [div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ (2 * A + 1) * S / Dyn.refP ν β := by positivity
  have h4 := mul_le_mul_of_nonneg_left hden' h3
  have h5 : A * S / Dyn.refP ν β ≤ (2 * A + 1) * S / Dyn.refP ν β * (1 / 2) := by
    have h6 : 0 ≤ S / Dyn.refP ν β := by positivity
    have h7 : (2 * A + 1) * S / Dyn.refP ν β * (1 / 2) =
        A * S / Dyn.refP ν β + S / Dyn.refP ν β * (1 / 2) := by ring
    rw [h7]; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition `filteredprepv6:compatibility` (Exact Gram compatibility and the scalar filter)**
for given central eigenvalues of the constructed family; see `filteredprepv6_compatibility_family`. -/
theorem filteredprepv6_compatibility_of {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) {ω : ℝ → ℝ} (hω : IsPinWeight ω)
    (hcol : ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
        (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
          l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
        ‖R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β))‖ ≤
          C * refA ν β ^ n / Dyn.refP ν β) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      (∃ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA) ∧
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA →
        ∀ (hP : 0 < Dyn.refP ν β) (P μ N : ℝ) (Fa : H2Space (refA ν β))
          (ell σ : H2Space (refA ν β) →L[ℂ] ℂ) (cS cA dS dA δG : ℂ),
          P = Dyn.refP ν β → μ = refMu ν β → N = C * refA ν β ^ n →
          Fa = refColAt ν β (refA ν β) →
          ell = R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω.1.continuous hω.2.1 →
          cS = ell (φS : H2Space (refA ν β)) → cA = ell (φA : H2Space (refA ν β)) →
          dS = ψS Fa → dA = ψA Fa → σ = cS • ψS + cA • ψA → δG = 1 - σ Fa →
          -- `σ = ℓΠ` and the Gram denominator
          (∀ Y, σ Y = ell (ψS Y • (φS : H2Space (refA ν β)) + ψA Y • (φA : H2Space (refA ν β)))) ∧
          δG = 1 - (cS * dS + cA * dA) ∧
          (‖cS‖ ≤ N / P ∧ ‖cA‖ ≤ N / P ∧ ‖dS‖ ≤ N * (μ * P) ∧ ‖dA‖ ≤ N * (μ * P) ∧ ‖σ‖ ≤ N / P) ∧
          ‖δG - 1‖ ≤ N * μ ∧ ‖δG‖⁻¹ ≤ 2 ∧
          -- the unique solution of the exact constraint
          (∀ (V : H2Space (refA ν β)) (b k : ℂ),
            b = k + σ (V + b • Fa) ↔ b = (k + σ V) / δG) ∧
          ∀ (V U R W : H2Space (refA ν β)) (b k qS qA : ℂ),
            U = V + b • Fa → qS = ψS U → qA = ψA U →
            R = U - (qS • (φS : H2Space (refA ν β)) + qA • (φA : H2Space (refA ν β))) →
            W = R - k • Fa →
            (qS = ψS V + b * dS ∧ qA = ψA V + b * dA) ∧
            (b = k + σ U →
              -- phase bounds for `b` and `k` are equivalent
              (∀ M Δ : ℝ, 0 ≤ M → 0 ≤ Δ → ‖V‖ ≤ M * P * Δ →
                (‖k‖ ≤ M * Δ → ‖b‖ ≤ N * M * Δ) ∧ (‖b‖ ≤ M * Δ → ‖k‖ ≤ N * M * Δ)) ∧
              -- the scalar filter
              ((P : ℂ) * (ell R - k) = (P : ℂ) * ell W ∧ (P : ℂ) * ell W = (P : ℂ) * ell V) ∧
              (∀ (M Δ : ℝ) (v : ℝ → ℂ), 0 ≤ M → 0 ≤ Δ →
                (V.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] v →
                (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → ‖v x‖ ≤ M * Δ) →
                ‖(P : ℂ) * (ell R - k)‖ ≤ N * M * Δ ∧
                ∀ (kf : ℝ → ℂ) (s : ℝ), HasDerivAt kf ((P : ℂ) * (ell R - k)) s →
                  HasDerivAt kf ((P : ℂ) * ell V) s ∧ ‖deriv kf s‖ ≤ N * M * Δ) ∧
              (k = ell R ↔ ell V = 0)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C₁, n₁, hC₁, β₁, h1⟩ := hcol
  obtain ⟨C₂, n₂, hC₂, β₂, h2⟩ := central_rows_family hν1 hν2 h
  obtain ⟨C₀, hC₀, β₃, h3⟩ := pin_local_family hω
  obtain ⟨β₄, h4⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₅, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨C, hCe⟩ : ∃ C, C = 8 * (C₁ * C₂) * C₀ := ⟨_, rfl⟩
  have hC12 : 1 ≤ C₁ * C₂ := one_le_mul_of_one_le_of_one_le hC₁ hC₂
  have hC8 : 8 * (C₁ * C₂) ≤ C := by rw [hCe]; exact le_mul_of_one_le_right (by linarith) hC₀
  have hC1 : 1 ≤ C := by linarith
  obtain ⟨β₆, h6⟩ := FimiTwo.mu_sqrt_small hνI (C := C) (ε := 1 / 2) (by linarith) (by norm_num)
    (n₁ + n₂)
  refine ⟨C, n₁ + n₂, hC1, max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)), fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hβ
  obtain ⟨-, hex, hrows⟩ := h2 β b2 D
  refine ⟨hex, ?_⟩
  intro φS φA ψS ψA H hP P μ N Fa ell σ cS cA dS dA δG eP eμ eN eF eell ecS ecA edS edA eσ eδ
  have F0 := hC β b5 ν hνI
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hμ0 : 0 < μ := by rw [eμ]; exact F0.hmu
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP1 : 1 ≤ P := by rw [eP]; linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨-, -, nS, nA, pS, pA⟩ := hrows φS φA ψS ψA H
  obtain ⟨hdom, -, hpin⟩ := h4 β b4 ν hνI D.ha
  obtain ⟨-, hloc⟩ := h3 β b3 ν hνI hP
  -- the sizes
  obtain ⟨A, hA⟩ : ∃ A, A = refA ν β ^ (n₁ + n₂) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ ha1
  have a1 : refA ν β ^ n₁ ≤ A := by
    rw [hA]; exact pow_le_pow_right₀ ha1 (Nat.le_add_right _ _)
  have a2 : refA ν β ^ n₂ ≤ A := by
    rw [hA]; exact pow_le_pow_right₀ ha1 (Nat.le_add_left _ _)
  have a3 : refA ν β ^ n₁ * refA ν β ^ n₂ = A := by rw [hA, pow_add]
  have p1 : 0 < refA ν β ^ n₁ := by positivity
  have p2 : 0 < refA ν β ^ n₂ := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = C₁ * C₂ * A := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_mul_of_one_le_of_one_le hC12 hA1
  have hNT : 8 * T ≤ N := by
    rw [eN, hT, ← hA]
    have := mul_le_mul_of_nonneg_right hC8 (by linarith : 0 ≤ A)
    linarith
  have hNC : 8 * C₀ ≤ N := by
    rw [eN, hCe, ← hA]
    have h7 : 1 ≤ C₁ * C₂ * A := one_le_mul_of_one_le_of_one_le hC12 hA1
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 8 * C₀)
    linarith
  have hN1 : 1 ≤ N := by linarith
  -- the pin values
  have hell : ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
      ell (φ : H2Space (refA ν β)) =
        R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) := by
    intro φ
    rw [eell]
    exact (R10.pinX_eq_pinCLM hP hω.1.continuous hω.2.1 (R10.pairFormDomain.of_ouDomain φ.2).2).symm
  have bcS : ‖cS‖ ≤ C₁ * refA ν β ^ n₁ / P := by
    rw [ecS, hell, eP]; exact h1 β b1 D _ φS H.eigS (Or.inl ⟨rfl, H.normS⟩)
  have bcA : ‖cA‖ ≤ C₁ * refA ν β ^ n₁ / P := by
    rw [ecA, hell, eP]; exact h1 β b1 D _ φA H.eigA (Or.inr ⟨rfl, H.normA⟩)
  have bdS : ‖dS‖ ≤ C₂ * refA ν β ^ n₂ * (μ * P) := by rw [edS, eF, eμ, eP]; exact pS
  have bdA : ‖dA‖ ≤ C₂ * refA ν β ^ n₂ * (μ * P) := by rw [edA, eF, eμ, eP]; exact pA
  have hFa1 : ell Fa = 1 := by rw [eell, eF]; exact hpin hP
  have hprod : ∀ {c d : ℂ} {B : ℝ}, 0 ≤ B → ‖c‖ ≤ C₁ * refA ν β ^ n₁ / P →
      ‖d‖ ≤ C₂ * refA ν β ^ n₂ * B → ‖c * d‖ ≤ T * (B / P) := by
    intro c d B hB h7 h8
    rw [norm_mul]
    refine (mul_le_mul h7 h8 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hT, ← a3]; ring
  have hσa : ∀ Y, σ Y = cS * ψS Y + cA * ψA Y := by
    intro Y; rw [eσ]; simp only [add_apply, smul_apply, smul_eq_mul]
  have bσ : ‖σ‖ ≤ 2 * T / P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
    rw [hσa]
    have h7 := hprod (c := cS) (d := ψS Y) (norm_nonneg Y) bcS
      ((ψS.le_opNorm Y).trans (mul_le_mul_of_nonneg_right nS (norm_nonneg _)))
    have h8 := hprod (c := cA) (d := ψA Y) (norm_nonneg Y) bcA
      ((ψA.le_opNorm Y).trans (mul_le_mul_of_nonneg_right nA (norm_nonneg _)))
    refine (norm_add_le _ _).trans ((add_le_add h7 h8).trans (le_of_eq (by ring)))
  have hσF : ‖σ Fa‖ ≤ 2 * T * μ := by
    rw [hσa, ← edS, ← edA]
    have h7 := hprod (c := cS) (d := dS) (by positivity : 0 ≤ μ * P) bcS bdS
    have h8 := hprod (c := cA) (d := dA) (by positivity : 0 ≤ μ * P) bcA bdA
    refine (norm_add_le _ _).trans ((add_le_add h7 h8).trans (le_of_eq ?_))
    field_simp; ring
  have hNμ : N * μ ≤ 1 / 2 := by
    have h7 := h6 β b6
    rw [← eμ, ← eP, ← eN] at h7
    have h8 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
    have h9 : N * μ * 1 ≤ N * μ * √P := mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith
  have hδ1 : ‖δG - 1‖ ≤ N * μ := by
    rw [eδ, sub_sub_cancel_left, norm_neg]
    exact hσF.trans (mul_le_mul_of_nonneg_right (by linarith) hμ0.le)
  have hδ2 : 1 / 2 ≤ ‖δG‖ := by
    have h7 : ‖(1 : ℂ)‖ ≤ ‖δG‖ + ‖δG - 1‖ := by
      have := norm_sub_le δG (δG - 1)
      rwa [sub_sub_cancel] at this
    rw [norm_one] at h7
    linarith
  have hδ0 : δG ≠ 0 := norm_pos_iff.mp (by linarith)
  have hδi : ‖δG‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hgram : ∀ (V : H2Space (refA ν β)) (b k : ℂ),
      b = k + σ (V + b • Fa) ↔ b = (k + σ V) / δG := by
    intro V b k
    rw [map_add, map_smul, smul_eq_mul, eq_div_iff hδ0, eδ]
    constructor
    · intro h7; linear_combination h7
    · intro h7; linear_combination h7
  refine ⟨fun Y => ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hδ1, hδi, hgram, ?_⟩
  · rw [hσa, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← ecS, ← ecA]; ring
  · rw [eδ, hσa, ← edS, ← edA]
  · refine bcS.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    have h7 : C₁ * refA ν β ^ n₁ ≤ T := by
      rw [hT, ← a3]
      have : 1 ≤ C₂ * refA ν β ^ n₂ := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ ha1)
      have h8 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₁ * refA ν β ^ n₁)
      linarith
    linarith
  · refine bcA.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    have h7 : C₁ * refA ν β ^ n₁ ≤ T := by
      rw [hT, ← a3]
      have : 1 ≤ C₂ * refA ν β ^ n₂ := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ ha1)
      have h8 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₁ * refA ν β ^ n₁)
      linarith
    linarith
  · refine bdS.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h7 : C₂ * refA ν β ^ n₂ ≤ T := by
      rw [hT, ← a3]
      have : 1 ≤ C₁ * refA ν β ^ n₁ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)
      have h8 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₂ * refA ν β ^ n₂)
      linarith
    linarith
  · refine bdA.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h7 : C₂ * refA ν β ^ n₂ ≤ T := by
      rw [hT, ← a3]
      have : 1 ≤ C₁ * refA ν β ^ n₁ := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)
      have h8 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₂ * refA ν β ^ n₂)
      linarith
    linarith
  · exact bσ.trans (div_le_div_of_nonneg_right (by linarith) hP0.le)
  intro V U R W b k qS qA eU eqS eqA eR eW
  refine ⟨⟨by rw [eqS, eU, map_add, map_smul, smul_eq_mul, edS],
    by rw [eqA, eU, map_add, map_smul, smul_eq_mul, edA]⟩, fun hb => ?_⟩
  have hℓR : ell R = ell V + b - σ U := by
    rw [eR, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← ecS, ← ecA, hσa,
      ← eqS, ← eqA, eU, map_add, map_smul, hFa1, smul_eq_mul]
    ring
  have hℓRk : ell R - k = ell V := by rw [hℓR]; linear_combination hb
  have hℓW : ell W = ell V := by
    rw [eW, map_sub, map_smul, hFa1, smul_eq_mul, mul_one, hℓRk]
  refine ⟨fun M Δ hM hΔ hV => ?_, ⟨by rw [hℓRk, hℓW], by rw [hℓW]⟩, fun M Δ v hM hΔ hv hS => ?_, ?_⟩
  · have hMΔ : 0 ≤ M * Δ := mul_nonneg hM hΔ
    have hσV : ‖σ V‖ ≤ 2 * T * (M * Δ) := by
      refine (σ.le_opNorm V).trans ((mul_le_mul bσ hV (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_))
      field_simp
    have hTM : M * Δ ≤ T * (M * Δ) := le_mul_of_one_le_left hMΔ hT1
    have hNM : 8 * (T * (M * Δ)) ≤ N * M * Δ := by
      have := mul_le_mul_of_nonneg_right hNT hMΔ
      linarith
    constructor
    · intro hk
      rw [(hgram V b k).mp (by rw [← eU]; exact hb), norm_div, div_eq_mul_inv]
      have h7 : ‖k + σ V‖ ≤ 3 * (T * (M * Δ)) := (norm_add_le _ _).trans (by linarith)
      have h8 := mul_le_mul h7 hδi (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      have h9 : 0 ≤ T * (M * Δ) := by positivity
      linarith
    · intro hb'
      have e1 : k = b - (σ V + b * σ Fa) := by
        have : σ U = σ V + b * σ Fa := by rw [eU, map_add, map_smul, smul_eq_mul]
        rw [← this]; linear_combination -hb
      rw [e1]
      have h7 : ‖b * σ Fa‖ ≤ M * Δ * 1 := by
        rw [norm_mul]
        refine mul_le_mul hb' (hσF.trans ?_) (norm_nonneg _) hMΔ
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * T ≤ N) hμ0.le
        linarith
      have h8 := (norm_sub_le b (σ V + b * σ Fa)).trans
        (add_le_add hb' ((norm_add_le _ _).trans (add_le_add hσV h7)))
      have h9 : 0 ≤ T * (M * Δ) := by positivity
      linarith
  · have h7 : ‖(P : ℂ) * ell V‖ ≤ N * M * Δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
      have h8 := hloc V v (M * Δ) hv (by rw [← eP]; exact hS)
      rw [← eell, ← eP] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 hP0.le
      have h10 : P * (C₀ * (M * Δ) / P) = C₀ * (M * Δ) := by field_simp
      rw [h10] at h9
      have h11 : C₀ * (M * Δ) ≤ N * (M * Δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM hΔ)
      linarith
    refine ⟨by rw [hℓRk]; exact h7, fun kf s hk => ?_⟩
    rw [hℓRk] at hk
    exact ⟨hk, by rw [hk.deriv]; exact h7⟩
  · constructor
    · intro h7
      rw [← hℓRk, ← h7, sub_self]
    · intro h7
      rw [h7] at hℓRk
      exact (sub_eq_zero.mp hℓRk).symm

/-- **Proposition `filteredprepv6:compatibility` (Exact Gram compatibility and the scalar filter)** for
the constructed family. For every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` let `λ_s, λ_amp` be the central
eigenvalues. For every pin weight `ω` there are `C, n` such that for all large `β` and every realization
of `𝓛_β`: the normalized central modes `φ_s, φ_amp` and their dual rows `ψ_s, ψ_amp` exist, and for every
such choice, with `N = Ca^n`, `c_i = ℓφ_i`, `d_i = ψ_iF_a`, `σ = Σc_iψ_i`, `δ_G = 1 − σF_a`:

* `σ = ℓΠ` (`Π Y = Σψ_i(Y)φ_i`), `δ_G = 1 − Σc_id_i`, `|c_i| ≤ N/P`, `|d_i| ≤ NμP`, `‖σ‖ ≤ N/P`,
  `|δ_G − 1| ≤ Nμ`, `|δ_G|⁻¹ ≤ 2`;
* `b = k + σ(V + bF_a)` if and only if `b = (k + σV)/δ_G`, and `q_i = ψ_i(V + bF_a) = ψ_iV + bd_i`;
* under the exact constraint and `‖V‖_{X²} ≤ MPΔ`: `|k| ≤ MΔ` implies `|b| ≤ NMΔ`, and `|b| ≤ MΔ` implies
  `|k| ≤ NMΔ`;
* with `R = QU`, `W = R − kF_a`: `P(ℓR − k) = PℓW = PℓV`, this is at most `NMΔ` in absolute value if the
  temperature of `V` is at most `MΔ` on the support `|η| ≤ 1` of the pin, so every solution of
  `k_s = P(ℓR − k)` satisfies `k_s = PℓV`, `|k_s| ≤ NMΔ`;
* `k = ℓR` if and only if `ℓV = 0` (the matched initial condition).

Here `ℓ` is the bounded pin functional, equal to `R10.pinX` on the form domain. -/
theorem filteredprepv6_compatibility_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lamS lamA : ℝ → ℝ, CentralEigenvalues ν lamS lamA ∧
        ∀ {ω : ℝ → ℝ} (hω : IsPinWeight ω),
        ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
          (∃ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
            CentralPair D (lamS β) (lamA β) φS φA ψS ψA) ∧
          ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
            CentralPair D (lamS β) (lamA β) φS φA ψS ψA →
            ∀ (hP : 0 < Dyn.refP ν β) (P μ N : ℝ) (Fa : H2Space (refA ν β))
              (ell σ : H2Space (refA ν β) →L[ℂ] ℂ) (cS cA dS dA δG : ℂ),
              P = Dyn.refP ν β → μ = refMu ν β → N = C * refA ν β ^ n →
              Fa = refColAt ν β (refA ν β) →
              ell = R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω.1.continuous hω.2.1 →
              cS = ell (φS : H2Space (refA ν β)) → cA = ell (φA : H2Space (refA ν β)) →
              dS = ψS Fa → dA = ψA Fa → σ = cS • ψS + cA • ψA → δG = 1 - σ Fa →
              -- `σ = ℓΠ` and the Gram denominator
              (∀ Y, σ Y = ell (ψS Y • (φS : H2Space (refA ν β)) + ψA Y • (φA : H2Space (refA ν β)))) ∧
              δG = 1 - (cS * dS + cA * dA) ∧
              (‖cS‖ ≤ N / P ∧ ‖cA‖ ≤ N / P ∧ ‖dS‖ ≤ N * (μ * P) ∧ ‖dA‖ ≤ N * (μ * P) ∧ ‖σ‖ ≤ N / P) ∧
              ‖δG - 1‖ ≤ N * μ ∧ ‖δG‖⁻¹ ≤ 2 ∧
              -- the unique solution of the exact constraint
              (∀ (V : H2Space (refA ν β)) (b k : ℂ),
                b = k + σ (V + b • Fa) ↔ b = (k + σ V) / δG) ∧
              ∀ (V U R W : H2Space (refA ν β)) (b k qS qA : ℂ),
                U = V + b • Fa → qS = ψS U → qA = ψA U →
                R = U - (qS • (φS : H2Space (refA ν β)) + qA • (φA : H2Space (refA ν β))) →
                W = R - k • Fa →
                (qS = ψS V + b * dS ∧ qA = ψA V + b * dA) ∧
                (b = k + σ U →
                  -- phase bounds for `b` and `k` are equivalent
                  (∀ M Δ : ℝ, 0 ≤ M → 0 ≤ Δ → ‖V‖ ≤ M * P * Δ →
                    (‖k‖ ≤ M * Δ → ‖b‖ ≤ N * M * Δ) ∧ (‖b‖ ≤ M * Δ → ‖k‖ ≤ N * M * Δ)) ∧
                  -- the scalar filter
                  ((P : ℂ) * (ell R - k) = (P : ℂ) * ell W ∧ (P : ℂ) * ell W = (P : ℂ) * ell V) ∧
                  (∀ (M Δ : ℝ) (v : ℝ → ℂ), 0 ≤ M → 0 ≤ Δ →
                    (V.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] v →
                    (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → ‖v x‖ ≤ M * Δ) →
                    ‖(P : ℂ) * (ell R - k)‖ ≤ N * M * Δ ∧
                    ∀ (kf : ℝ → ℂ) (s : ℝ), HasDerivAt kf ((P : ℂ) * (ell R - k)) s →
                      HasDerivAt kf ((P : ℂ) * ell V) s ∧ ‖deriv kf s‖ ≤ N * M * Δ) ∧
                  (k = ell R ↔ ell V = 0)) := by
  obtain ⟨ε_star, hε, hF⟩ := central_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lamS, lamA, hlam⟩ := hF hL1 hL2
  refine ⟨lamS, lamA, hlam, fun {ω} hω => ?_⟩
  refine filteredprepv6_compatibility_of hν.1 hν.2 hlam hω ?_
  obtain ⟨C, n, hC, β₀, h⟩ := filteredprepv6_columns_of hν.1 hν.2 hlam hω 0
  exact ⟨C, n, hC, β₀, fun β hβ D l φ hφ hor =>
    ((h β hβ D _ _ rfl rfl).2 l φ hφ hor _ _ rfl rfl).1⟩

end ThermoBlowup.CentralCol
