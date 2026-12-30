/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem`, part 3: operator-norm reduction and inverse on `transv4:region`

* `mem_nonEig_commonLin_trans`: rotated common-weight coercivity implies `z ∈ nonEig (commonLin …)`
  on `greenV4:region` without `CommonHyp`.
* `trans_opnorm` (**Q3.2**, `transv4:reduction` for the actual profile):
  combines `trans_block_core` with the `L¹` tail bounds (`schur_left_tail_core`,
  `schur_right_tail_core`) using the global bounds `K_s = 3`, `K_n = 2/a`, `K_f = 4/a`, `C_f = 9`,
  `C_c = 1536` from `TransRed1`.
* `thresholdOp_selfAdjoint`, `thresholdOp_rank_one_unit`: self-adjointness of `S₀` and the
  operator-form rank-one inversion `‖(I - S₀ - c u⟨v, ·⟩)⁻¹‖ ≤ K_rk(1 + |c|⁻¹)`.
* `trans_inverse_at`, `trans_inverse_schur_at` (**Q3.3**, `transv4:inverse`):
  from the reduction estimate, `rank_one_unit`, `cOut_lower_outv4`, and `perturbed_inverse_bound`,
  `I - Š_z` (and hence `I - S_z`) is invertible throughout `transv4:region` with
  `‖(I - Š_z)⁻¹‖ ≤ (218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) · a²`
  and uniformly in `ν ∈ [1/2, 1)` also `‖(I - Š_z)⁻¹‖ ≤ 2 K_rk (1 + 108(1 + C₀)²) a²`.
-/
import ThermoBlowup.TransRed2
import ThermoBlowup.RedOpNormP
import ThermoBlowup.RankOneParticular

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.TransRed

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Q3.2: Operator-norm reduction on `transv4:region` -/

section OpNorm

variable {a ν P c₀ Z δ C₀ Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Fuel non-eigenvalue on `greenV4:region` directly from rotated coercivity**
(no `CommonHyp` needed): if `V ≤ μ ≤ a`, `Re z ≥ -ca`, `|z| ≥ (4c + 3)a`, then
`z ∈ nonEig (commonLin …)`. -/
theorem mem_nonEig_commonLin_trans (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult)
    {μ c : ℝ} (hVμ : ∀ x, Vm.f x ≤ μ) (hμa : μ ≤ a) (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) :
    z ∈ nonEig (commonLin ha hν1 hν2 Vm) := by
  intro u hu
  have h0 : z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = 0 := by
    have h1 : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : 𝓗) := hu
    rw [h1, sub_self]
  have hbd := commonOp_green_bound (ha := ha) (hν1 := hν1) (hν2 := hν2)
    (hV := Vm.meas) (hK0 := Vm.K0) (hK := Vm.bound) hVμ hμa hc hzre hzR u
  rw [h0, norm_zero, mul_zero, mul_zero] at hbd
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by nlinarith) hzR
  have hQ0 : 0 ≤ (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 := by
    have := formD2_nonneg u
    have : 0 ≤ 1 - ν := by linarith
    have : 0 ≤ ν := by linarith
    positivity
  have hnsq : ‖(u : 𝓗)‖ ^ 2 ≤ 0 := by nlinarith
  have hn0 : ‖(u : 𝓗)‖ = 0 := by
    nlinarith [sq_nonneg ‖(u : 𝓗)‖, norm_nonneg (u : 𝓗)]
  exact norm_eq_zero.mp hn0

/-- Tail error constant on `transv4:region`, with the global constants
`K_s = 3`, `K_n = 2/a`, `K_f = 4/a`, `C_f = 9`, `C_c = 1536`. -/
noncomputable def transTailErr (a ρi KE T Z₁ : ℝ) : ℝ :=
  tailErrG a 3 (2 / a) ρi KE (4 / a) 9 T Z₁ 1536

set_option maxHeartbeats 4000000 in
/-- **The operator-norm transition reduction (`transv4:reduction`, Q3.2)** for an actual
`CoupledProfile` on `transv4:region`:
`‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ transBlockErr + 2 * transTailErr`.
All resolvent point bounds, norm bounds, non-eigenvalue memberships, and outer bounds are deduced
automatically from `TransBlockHyp` via `TransRed1` and `TransRed2`. -/
theorem trans_opnorm (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (B : TransBlockHyp a ν Pr.μ P c₀ Z δ C₀ Qinf ch εE z Pr.E Pr.F)
    {Z₁ ρi T : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      transBlockErr a P c₀ Z δ C₀ Qinf ch εE +
        2 * transTailErr a ρi (ν * P ^ 2 * Qinf) T Z₁ := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have ha9 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith [B.hzre]
  obtain ⟨-, hzlo, -, -, -, hz0, -, h4c, h4a, -⟩ :=
    trans_region_facts (by linarith) hν1 hν2 (by norm_num) (by norm_num) B.hC₀ hre' B.hM B.hC
  have hw8 : -(a / 8) ≤ z.re := by linarith [B.hzre]
  have hw8' : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have haz : a ≤ ‖z‖ := by linarith
  have haz' : a ≤ ‖conj z‖ := by rw [Complex.norm_conj]; exact haz
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha hw8 hz0
  have hzΓ' : conj z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha hw8' hw0
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [B.hE0 x]
  have hμa : Pr.μ ≤ a := by linarith [B.hμ1]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin_trans ha hν1 hν2.le Pr.Vm hVμ hμa (by norm_num) hre' h4c
  obtain ⟨hΦn, hΦmem, -, hΦpt⟩ := trans_fuel_global (ha := ha) (hν1 := hν1) (hν2 := hν2.le)
    (V := Pr.Vm.f) (hV := Pr.Vm.meas) (K := Pr.Vm.K) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound)
    (μ := Pr.μ) hVμ hμa (c := 1 / 16) (by norm_num) hre' h4c (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ)
  have hΦ4a : ‖Φ z‖ ≤ 4 / a :=
    hΦn.trans (div_le_div_of_nonneg_left (by norm_num) ha haz)
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 9 * ‖g‖ := by
    intro g
    refine ⟨hΦmem g, fun y hy => (hΦpt hz1 g y hy).trans ?_⟩
    have h9 : 9 / √‖z‖ ≤ 9 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr hz1)
    exact mul_le_mul_of_nonneg_right h9 (norm_nonneg g)
  have hsup : ∀ (Y : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ z Y) x‖ ≤ 3 * ‖Y‖ := by
    intro Y x hx
    set φ : ouDomain ha := ⟨Γ z Y, HΓ.mem z hzΓ Y⟩
    have hφF : z • (φ : 𝓗) - ouGenLin ha φ = Y := HΓ.right z hzΓ Y
    rw [norm_conjRep_eq]
    exact (therm_sup_rep_gen ha ha1 φ hφF hw8 (ρ := 1) one_pos le_rfl (by simpa using haz) hx).trans_eq
      (by rw [div_one])
  have hsupc : ∀ (A : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ (conj z) A) x‖ ≤ 3 * ‖A‖ := by
    intro A x hx
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    rw [norm_conjRep_eq]
    exact (therm_sup_rep_gen ha ha1 ψ hψF hw8' (ρ := 1) one_pos le_rfl (by simpa using haz') hx).trans_eq
      (by rw [div_one])
  have hnc : ∀ A : 𝓗, ‖Γ (conj z) A‖ ≤ 2 / a * ‖A‖ := by
    intro A
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    have h1 := therm_norm_gen ha ψ hψF hw8' hw0
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    calc ‖(ψ : 𝓗)‖ * a = a * ‖(ψ : 𝓗)‖ := by ring
      _ ≤ ‖conj z‖ * ‖(ψ : 𝓗)‖ := mul_le_mul_of_nonneg_right haz' (norm_nonneg _)
      _ ≤ 2 * ‖A‖ := h1
  obtain ⟨-, -, -, -, hc1⟩ :=
    trans_outer_package ha9 hν1 hν2 B.hμ0 B.hμ1 B.hC₀ B.hzre B.hM B.hC
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ transBlockErr a P c₀ Z δ C₀ Qinf ch εE := transBlockErr_nonneg B
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨KE, hKEd⟩ : ∃ KE : ℝ, KE = ν * P ^ 2 * Qinf := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEd]; have := B.hQinf; positivity
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = 3 * (1 + KE * (4 / a)) + 9 * KE * (2 / a) := ⟨_, rfl⟩
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ KE := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x), hKEd]; exact B.hEb x
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have htail : transTailErr a ρi KE T Z₁ =
      Kt * ρi * Real.sqrt T + (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * τ := by
    rw [hτ, hKt]; rfl
  have hsT := Real.sqrt_nonneg T
  have hT0 : 0 ≤ transTailErr a ρi KE T Z₁ := by
    rw [htail]; have := Crho_nonneg; positivity
  rw [← hKEd]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSrρ : ∀ x, 0 < x → |(Pr.Sr hν).f x| ≤ ρi := fun x hx => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ ρi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hρ x hx
  have hSr0 : ∀ x, 0 ≤ (Pr.Sr hν).f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, (Pr.Sr hν).f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => (Pr.Sr hν).f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, (Pr.Sr hν).f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  refine opNorm_le_of_Cc (R₀ := Z) (by positivity) fun R hR f h hf hfs hh hhs => ?_
  have hR0 : 0 ≤ R := le_trans hZ0 hR
  have hRR : -R ≤ R := by linarith
  have hZ₁R : Z₁ ≤ R := by linarith
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt
    push Not at hlt
    apply ht
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  set f₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * f t with hf₁d
  set f₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * f t with hf₂d
  set h₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * h t with hh₁d
  set h₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * h t with hh₂d
  have hf₁c : Continuous f₁ := (Complex.continuous_ofReal.comp hχc).mul hf
  have hf₂c : Continuous f₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hf
  have hh₁c : Continuous h₁ := (Complex.continuous_ofReal.comp hχc).mul hh
  have hh₂c : Continuous h₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hh
  have hf₁s : ∀ t, t ∉ Icc (-R) R → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [hfs t ht, mul_zero]
  have hf₂s : ∀ t, t ∉ Icc (-R) R → f₂ t = 0 := fun t ht => by
    simp only [hf₂d]; rw [hfs t ht, mul_zero]
  have hh₁s : ∀ t, t ∉ Icc (-R) R → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [hhs t ht, mul_zero]
  have hh₂s : ∀ t, t ∉ Icc (-R) R → h₂ t = 0 := fun t ht => by
    simp only [hh₂d]; rw [hhs t ht, mul_zero]
  have hf₁Z : ∀ t, t ∉ Icc (-Z) Z → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hh₁Z : ∀ t, t ∉ Icc (-Z) Z → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hf₂0 : ∀ t ∈ Icc (-Z₁) Z₁, f₂ t = 0 := fun t ht => by
    simp only [hf₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hh₂0 : ∀ t ∈ Icc (-Z₁) Z₁, h₂ t = 0 := fun t ht => by
    simp only [hh₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hF : toL2 hf hfs = toL2 hf₁c hf₁s + toL2 hf₂c hf₂s :=
    toL2_split hf hfs hf₁c hf₁s hf₂c hf₂s fun t => by
      simp only [hf₁d, hf₂d]; push_cast; ring
  have hH : toL2 hh hhs = toL2 hh₁c hh₁s + toL2 hh₂c hh₂s :=
    toL2_split hh hhs hh₁c hh₁s hh₂c hh₂s fun t => by
      simp only [hh₁d, hh₂d]; push_cast; ring
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  -- the block
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      transBlockErr a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    exact trans_block_core Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hf₁c hf₁Z hh₁c hh₁Z
  -- the left tail
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (1 + KE * (4 / a)) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_left_tail_core ha (by norm_num) hsup
        (fun Y => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ Y⟩) hΦ4a hKE0 hEK hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' hf₂c hf₂s hf₂0 _).trans ?_
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      have hc : 0 ≤ 3 * (1 + KE * (4 / a)) := by positivity
      have := mul_le_mul_of_nonneg_left h2 hc
      have hn := norm_nonneg (toL2 hf₂c hf₂s)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsT) hn
    have hS : ‖⟪toL2 hf₂c hf₂s, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) := by
      refine (S0_pair_le hR0 hf₂c hf₂s hh hhs).trans ?_
      have h1 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hf₂c hf₂0
      have h2 := integral_gW_norm_le' hR0 hh
      rw [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at h1
      rw [← norm_toL2 hRR hh hhs] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf₂c hf₂s, uL⟫_ℂ)‖ ≤
        1536 * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh hhs]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh).trans ?_
        have := integral_vVec_norm_le hR0 hh
        rwa [← norm_toL2 hRR hh hhs] at this
      · rw [inner_toL2_uL hRR hf₂c hf₂s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_uVec (fun t => Real.sqrt_nonneg _) uVec_le_gW
          hf₂c hf₂0
        rwa [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at this
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₂c hf₂s)
    have hn2 := norm_nonneg (toL2 hh hhs)
    have hx : 0 ≤ τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    have hx2 : 0 ≤ 9 * KE * (2 / a) * ρi * Real.sqrt T *
        (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    nlinarith
  -- the right tail
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        (3 + 9 * KE * (2 / a)) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T *
          ‖toL2 hh₂c hh₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_right_tail_core ha HΓ hzΓ hzΓ' (by norm_num) (by positivity) hsupc hnc hKE0 hEK
        (by norm_num) hΦadj hP0 (Pr.Sr hν) hSr0 hxZ12 hTi' hT' _ hh₂c hh₂s hh₂0).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have hc : 0 ≤ 3 + 9 * KE * (2 / a) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hc
      have hn := norm_nonneg (toL2 hh₂c hh₂s)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsT) hn
    have hS : ‖⟪toL2 hf₁c hf₁s, thresholdOp (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) := by
      refine (S0_pair_le hR0 hf₁c hf₁s hh₂c hh₂s).trans ?_
      have h1 := integral_gW_norm_le' hR0 hf₁c
      have h2 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hh₂c hh₂0
      rw [← norm_toL2 hRR hf₁c hf₁s] at h1
      rw [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh₂c hh₂s⟫_ℂ * ⟪toL2 hf₁c hf₁s, uL⟫_ℂ)‖ ≤
        1536 * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh₂c hh₂s]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_vVec vVec_nonneg vVec_le_gW hh₂c hh₂0
        rwa [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at this
      · rw [inner_toL2_uL hRR hf₁c hf₁s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₁c).trans ?_
        have := integral_uVec_norm_le hR0 hf₁c
        rw [← norm_toL2 hRR hf₁c hf₁s] at this
        linarith
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₁c hf₁s)
    have hn2 := norm_nonneg (toL2 hh₂c hh₂s)
    have hx : 0 ≤ τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    have hcv : 0 ≤ 1536 * Real.sqrt Cvv * τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by
      positivity
    have hx2 : 0 ≤ 3 * (KE * (4 / a)) * ρi * Real.sqrt T *
        (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    nlinarith
  -- assembly
  rw [hF, inner_add_left]
  have hsplit2 : ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ =
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ +
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ := by
    rw [hH, map_add, inner_add_right]
  rw [hsplit2]
  have hF0 := norm_nonneg (toL2 hf hfs)
  have hH0 := norm_nonneg (toL2 hh hhs)
  have e1 : transBlockErr a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      transBlockErr a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have e2 : transTailErr a ρi KE T Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have e3 : transTailErr a ρi KE T Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  refine (norm_add_add_le_of (hB1.trans e1) (hB3.trans e2) (hB2.trans e3)).trans (le_of_eq ?_)
  rw [← hF]
  ring

end OpNorm

/-! ### Q3.3: Rank-one inversion and `(transv4:inverse)` -/

section Inverse

set_option maxHeartbeats 600000 in
/-- **Self-adjointness of the threshold operator `S₀`** on `L²(ℝ)`: the real kernel `S₀(x, y)` is
symmetric and Hilbert–Schmidt. -/
theorem thresholdOp_selfAdjoint (x y : L2R) :
    ⟪thresholdOp x, y⟫_ℂ = ⟪x, thresholdOp y⟫_ℂ := by
  have hFint : Integrable (fun p : ℝ × ℝ => conj (x p.1) * (S0C p * y p.2))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (x p.1) * (S0C p * y p.2))
        (volume.prod volume) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable x).comp_fst).mul
        (S0C_continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y).comp_snd)
    refine ⟨hm, ?_⟩
    show ∫⁻ p, ‖conj (x p.1) * (S0C p * y p.2)‖ₑ ∂(volume.prod volume) < ∞
    have e1 : ∀ p : ℝ × ℝ, ‖conj (x p.1) * (S0C p * y p.2)‖ₑ =
        ((fun p : ℝ × ℝ => ‖S0C p‖ₑ) * fun p : ℝ × ℝ => ‖x p.1‖ₑ * ‖y p.2‖ₑ) p := fun p => by
      simp only [Pi.mul_apply]
      rw [eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_conj, ofReal_norm]; ring
    rw [lintegral_congr e1]
    have hm1 : AEMeasurable (fun p : ℝ × ℝ => ‖S0C p‖ₑ) (volume.prod volume) :=
      S0C_continuous.measurable.eNorm.aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖x p.1‖ₑ * ‖y p.2‖ₑ) (volume.prod volume) :=
      (Lp.aestronglyMeasurable x).aemeasurable.eNorm.comp_fst.mul
        (Lp.aestronglyMeasurable y).aemeasurable.eNorm.comp_snd
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume)
      Real.HolderConjugate.two_two hm1 hm2
    refine lt_of_le_of_lt hH (ENNReal.mul_lt_top ?_ ?_)
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top_of_memLp S0C_memLp).ne
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hsq : ∫⁻ p : ℝ × ℝ, (‖x p.1‖ₑ * ‖y p.2‖ₑ) ^ (2 : ℝ) ∂(volume.prod volume) =
          (∫⁻ t, ‖x t‖ₑ ^ (2 : ℝ)) * (∫⁻ s, ‖y s‖ₑ ^ (2 : ℝ)) := by
        have e2 : ∀ p : ℝ × ℝ, (‖x p.1‖ₑ * ‖y p.2‖ₑ) ^ (2 : ℝ) =
            ‖x p.1‖ₑ ^ (2 : ℝ) * ‖y p.2‖ₑ ^ (2 : ℝ) := fun p =>
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        rw [lintegral_congr e2]
        exact lintegral_prod_mul
          ((Lp.aestronglyMeasurable x).aemeasurable.eNorm.pow_const _)
          ((Lp.aestronglyMeasurable y).aemeasurable.eNorm.pow_const _)
      rw [hsq]
      exact (ENNReal.mul_lt_top (lintegral_sq_lt_top_of_memLp (Lp.memLp x))
        (lintegral_sq_lt_top_of_memLp (Lp.memLp y))).ne
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hR : ∫ t, ⟪x t, thresholdOp y t⟫_ℂ =
      ∫ t, ∫ s, conj (x t) * (S0C (t, s) * y s) := by
    refine integral_congr_ae ?_
    filter_upwards [thresholdOp_apply_ae y] with t ht
    rw [ht, RCLike.inner_apply, mul_comm, ← integral_const_mul]
  have hL : ∫ s, ⟪thresholdOp x s, y s⟫_ℂ =
      ∫ s, ∫ t, conj (x t) * (S0C (t, s) * y s) := by
    refine integral_congr_ae ?_
    filter_upwards [thresholdOp_apply_ae x] with s hs
    rw [hs, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
    congr 1
    funext t
    rw [map_mul]
    simp only [S0C, Complex.conj_ofReal, S0_symm s t]
    ring
  have hswap := integral_integral_swap (f := fun t s => conj (x t) * (S0C (t, s) * y s)) hFint
  rw [hL, hR, hswap]

/-- **Rank-one inversion for `thresholdOp`** (existence form): there is a universal constant `K ≥ 1`
such that for every `c ≠ 0`, `I - S₀ - c u⟨v, ·⟩` is a unit of `L2R →L[ℂ] L2R` with inverse norm
at most `K(1 + |c|⁻¹)`. -/
theorem thresholdOp_rank_one_unit_exists :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ c : ℂ, c ≠ 0 → ∃ U : (L2R →L[ℂ] L2R)ˣ,
      (U : L2R →L[ℂ] L2R) = 1 - thresholdOp - c • (innerSL ℂ vL).smulRight uL ∧
      ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ K * (1 + ‖c‖⁻¹) := by
  set P := projE eL with hPdef
  set Q : L2R →L[ℂ] L2R := 1 - P with hQdef
  set B₀ : L2R →L[ℂ] L2R := Q * (1 - thresholdOp) * Q + P with hBdef
  obtain ⟨U₀, hU₀⟩ := threshold_B0_isUnit
  set T : L2R →L[ℂ] L2R := Q * (↑U₀⁻¹ : L2R →L[ℂ] L2R) with hTdef
  have hPP : P * P = P := projE_idem eL_inner_self
  have hPQ : P * Q = 0 := by rw [hQdef, mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by rw [hQdef, sub_mul, one_mul, hPP, sub_self]
  have hQQ : Q * Q = Q := by rw [hQdef, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hBQ : B₀ * Q = Q * B₀ := by
    rw [hBdef, add_mul, mul_add, mul_assoc, hQQ, hPQ, add_zero, ← mul_assoc, ← mul_assoc, hQQ,
      hQP, add_zero]
  have hU₀B : (U₀ : L2R →L[ℂ] L2R) = B₀ := hU₀
  have hinvQ : (↑U₀⁻¹ : L2R →L[ℂ] L2R) * Q = Q * (↑U₀⁻¹ : L2R →L[ℂ] L2R) := by
    have h1 : (↑U₀⁻¹ : L2R →L[ℂ] L2R) * (U₀ : L2R →L[ℂ] L2R) = 1 := Units.inv_mul U₀
    have h2 : (U₀ : L2R →L[ℂ] L2R) * (↑U₀⁻¹ : L2R →L[ℂ] L2R) = 1 := Units.mul_inv U₀
    calc (↑U₀⁻¹ : L2R →L[ℂ] L2R) * Q
        = (↑U₀⁻¹ : L2R →L[ℂ] L2R) * Q * ((U₀ : L2R →L[ℂ] L2R) * (↑U₀⁻¹ : L2R →L[ℂ] L2R)) := by
          rw [h2, mul_one]
      _ = (↑U₀⁻¹ : L2R →L[ℂ] L2R) * (Q * B₀) * (↑U₀⁻¹ : L2R →L[ℂ] L2R) := by
          rw [hU₀B]; simp only [mul_assoc]
      _ = (↑U₀⁻¹ : L2R →L[ℂ] L2R) * (B₀ * Q) * (↑U₀⁻¹ : L2R →L[ℂ] L2R) := by rw [← hBQ]
      _ = ((↑U₀⁻¹ : L2R →L[ℂ] L2R) * (U₀ : L2R →L[ℂ] L2R)) * Q * (↑U₀⁻¹ : L2R →L[ℂ] L2R) := by
          rw [← hU₀B]; simp only [mul_assoc]
      _ = Q * (↑U₀⁻¹ : L2R →L[ℂ] L2R) := by rw [h1, one_mul]
  have hinner_Q : ∀ w, ⟪eL, Q w⟫_ℂ = 0 := fun w => by
    rw [hQdef, sub_apply, one_apply_eq_self, hPdef, projE_apply,
      inner_sub_right, inner_smul_right, eL_inner_self, mul_one, sub_self]
  have hQ_of_orth : ∀ w, ⟪eL, w⟫_ℂ = 0 → P w = 0 ∧ Q w = w := fun w hw => by
    have hPw : P w = 0 := by rw [hPdef, projE_apply, hw, zero_smul]
    exact ⟨hPw, by rw [hQdef, sub_apply, one_apply_eq_self, hPw, sub_zero]⟩
  have hB_of_orth : ∀ w, ⟪eL, w⟫_ℂ = 0 → B₀ w = w - thresholdOp w := fun w hw => by
    obtain ⟨hPw, hQw⟩ := hQ_of_orth w hw
    have hSw : ⟪eL, w - thresholdOp w⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_eL_thresholdOp, hw, sub_self]
    have hQSw := (hQ_of_orth _ hSw).2
    rw [hBdef, add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hQw, hPw, add_zero, sub_apply,
      one_apply_eq_self]
    exact hQSw
  have hT1 : ∀ y, ⟪eL, y⟫_ℂ = 0 → T (y - thresholdOp y) = y := fun y hy => by
    rw [← hB_of_orth y hy, ← hU₀B, hTdef, ← mul_apply_eq_comp, mul_assoc, Units.inv_mul, mul_one]
    exact (hQ_of_orth y hy).2
  have hT2 : ∀ w, ⟪eL, w⟫_ℂ = 0 → T w - thresholdOp (T w) = w ∧ ⟪eL, T w⟫_ℂ = 0 := fun w hw => by
    have h1 : ⟪eL, T w⟫_ℂ = 0 := by rw [hTdef, mul_apply_eq_comp]; exact hinner_Q _
    refine ⟨?_, h1⟩
    rw [← hB_of_orth (T w) h1, ← hU₀B, hTdef, ← hinvQ, mul_apply_eq_comp,
      (hQ_of_orth w hw).2, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have he : ‖eL‖ = 1 := by
    have h1 : ‖eL‖ ^ 2 = 1 := by
      have h0 : ((‖eL‖ : ℂ) ^ 2).re = 1 := by
        have := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) eL)
        rw [eL_inner_self, Complex.one_re] at this
        exact this.symm
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h0
    nlinarith [norm_nonneg eL]
  have hue : ⟪eL, uL⟫_ℂ ≠ 0 := by
    intro h0; have := eL_uL_vL; rw [h0, zero_mul] at this; norm_num at this
  have hve : ⟪vL, eL⟫_ℂ ≠ 0 := by
    intro h0; have := eL_uL_vL; rw [h0, mul_zero] at this; norm_num at this
  obtain ⟨K, -, hunit⟩ := rank_one_unit thresholdOp T he thresholdOp_eL thresholdOp_selfAdjoint
    hT1 hT2 hue hve
  refine ⟨max K 1, le_max_right _ _, fun c hc => ?_⟩
  obtain ⟨U, hU, hUn⟩ := hunit c hc
  refine ⟨U, hU, hUn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- Universal rank-one inversion constant `K_rk ≥ 1` for `thresholdOp`. -/
noncomputable def rankOneConst : ℝ := Classical.choose thresholdOp_rank_one_unit_exists

lemma rankOneConst_ge_one : 1 ≤ rankOneConst :=
  (Classical.choose_spec thresholdOp_rank_one_unit_exists).1

lemma rankOneConst_pos : 0 < rankOneConst := lt_of_lt_of_le one_pos rankOneConst_ge_one

theorem thresholdOp_rank_one_unit {c : ℂ} (hc : c ≠ 0) :
    ∃ U : (L2R →L[ℂ] L2R)ˣ,
      (U : L2R →L[ℂ] L2R) = 1 - thresholdOp - c • (innerSL ℂ vL).smulRight uL ∧
      ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ rankOneConst * (1 + ‖c‖⁻¹) :=
  (Classical.choose_spec thresholdOp_rank_one_unit_exists).2 c hc

/-- On `transv4:region`, `(a² + |z - a|)² / |z - a|² ≤ a²`. -/
lemma trans_ratio_le_sq {a ν : ℝ} {z : ℂ} (ha : 2 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖) :
    (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2 ≤ a ^ 2 := by
  set l := ‖z - (a : ℂ)‖
  have hl : 248832 * a ≤ l := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hlpos : 0 < l := by linarith
  rw [div_le_iff₀ (sq_pos_of_pos hlpos)]
  have h1 : a ^ 2 + l ≤ a * l := by nlinarith
  have h2 : (a ^ 2 + l) ^ 2 ≤ (a * l) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-- **The transition inverse estimate (`transv4:inverse`, Q3.3)** at a point `z` in `transv4:region`:
if `‖Š - S₀ - c_out(z)(v ⊗ u)‖ ≤ 1 / (4(K_rk(1 + 108(1 + C₀)²) + 1)a²)`, then `I - Š` is
invertible with BOTH the paper's sharp bound
`‖(I - Š)⁻¹‖ ≤ (218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) · a²`
and the `ν`-uniform bound `‖(I - Š)⁻¹‖ ≤ 2 K_rk (1 + 108(1 + C₀)²) a²`. -/
theorem trans_inverse_at {a ν μ C₀ : ℝ} {z : ℂ} (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hzre : -(a / 16) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2)
    (Š : L2R →L[ℂ] L2R)
    (hE : ‖Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2)) :
    IsUnit (1 - Š) ∧
    ‖Ring.inverse (1 - Š)‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ≤
      (218 * rankOneConst / (1 - ν)) * a ^ 2 ∧
    ‖Ring.inverse (1 - Š)‖ ≤ 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hK : 1 ≤ rankOneConst := rankOneConst_ge_one
  have hK0 : 0 ≤ rankOneConst := by linarith
  have hre' : -((1 / 16 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨hc0, hcinv⟩ := cOut_inv_le_outv4 (cs := 1 / 16) ha hν1 hν2 hμ0 hμ1 (by norm_num) hC₀
    hre' hM hC
  set l := ‖z - (a : ℂ)‖ with hld
  have hlam : 248832 * a ≤ l := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hlpos : 0 < l := by linarith
  have hsec96 : -(1 / 96 * l) ≤ (z - (a : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have hclo := cOut_lower_outv4 (μ := μ) ha hν1 hν2 hμ0 hμ1 hsec96 hM
  rw [← hld] at hclo
  have hcpos : 0 < ‖cOut a ν μ z‖ := norm_pos_iff.mpr hc0
  have hcinv_sharp : ‖cOut a ν μ z‖⁻¹ ≤ 108 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
    have hpos : 0 < (1 - ν) * l ^ 2 / (108 * (a ^ 2 + l) ^ 2) := by positivity
    have h1 := inv_anti₀ hpos hclo
    refine h1.trans (le_of_eq ?_)
    field_simp
  obtain ⟨U, hU, hUn⟩ := thresholdOp_rank_one_unit hc0
  set K' : ℝ := rankOneConst * (1 + 108 * (1 + C₀) ^ 2) with hK'd
  have hK'0 : 0 ≤ K' := by positivity
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hUn_a2 : ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ K' * a ^ 2 := by
    refine hUn.trans ?_
    have h1 : 1 + ‖cOut a ν μ z‖⁻¹ ≤ (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by nlinarith
    calc rankOneConst * (1 + ‖cOut a ν μ z‖⁻¹)
        ≤ rankOneConst * ((1 + 108 * (1 + C₀) ^ 2) * a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hK0
      _ = K' * a ^ 2 := by rw [hK'd]; ring
  have hUn_sharp : ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤
      (109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
    refine hUn.trans ?_
    have h1 : 1 ≤ (a ^ 2 + l) ^ 2 / l ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hlpos)]
      exact pow_le_pow_left₀ hlpos.le (by nlinarith) 2
    have h2 : 1 ≤ 1 / (1 - ν) := by rw [one_le_div h1ν]; linarith
    have h3 : 1 ≤ 1 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by nlinarith
    have h4 : 1 + ‖cOut a ν μ z‖⁻¹ ≤ 109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
      have e : 109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) =
          1 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) + 108 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
        ring
      linarith
    calc rankOneConst * (1 + ‖cOut a ν μ z‖⁻¹)
        ≤ rankOneConst * (109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 hK0
      _ = (109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by ring
  set E : L2R →L[ℂ] L2R := Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL
  have hsmall : ‖(E - 0) * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    have ha2pos : 0 < a ^ 2 := by positivity
    calc ‖E * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * (K' + 1) * a ^ 2)) * (K' * a ^ 2) :=
          mul_le_mul hE hUn_a2 (norm_nonneg _) (by positivity)
      _ = K' / (4 * (K' + 1)) := by field_simp
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  obtain ⟨hunit', hinvn⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U hsmall
  have hrw : (U : L2R →L[ℂ] L2R) - (E - 0) = 1 - Š := by
    rw [hU, sub_zero]; simp only [E]; abel
  rw [hrw] at hunit' hinvn
  have h2 : ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := by
    refine hinvn.trans ?_
    have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (↑U⁻¹ : L2R →L[ℂ] L2R)]
  refine ⟨hunit', ?_, ?_, ?_⟩
  · calc ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := h2
      _ ≤ 2 * ((109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2)) := by gcongr
      _ = (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by ring
  · exact mul_le_mul_of_nonneg_left (trans_ratio_le_sq (by linarith) hν1 hν2 hM) (by positivity)
  · calc ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := h2
      _ ≤ 2 * (K' * a ^ 2) := by gcongr
      _ = 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by rw [hK'd]; ring

/-- Unitary transfer of `trans_inverse_at`: invertibility and identical norm bounds for
`I - S_z` on `𝓗 = L²(m)` whenever `Š_z = U S_z U⁻¹` satisfies `trans_inverse_at`. -/
theorem trans_inverse_schur_at {a ν μ P c₀ C₀ : ℝ} {z : ℂ} (hP0 : 0 < P)
    (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hzre : -(a / 16) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2)
    (S : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hE : ‖conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm S - thresholdOp -
        cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2)) :
    IsUnit (1 - S) ∧
    ‖Ring.inverse (1 - S)‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    ‖Ring.inverse (1 - S)‖ ≤ 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  set U := gaugeU (a := a) (c₀ := c₀) hP0
  obtain ⟨hu, h1, -, h2⟩ := trans_inverse_at ha hν1 hν2 hμ0 hμ1 hC₀ hzre hM hC (conjU U.symm S) hE
  obtain ⟨hu', hinv⟩ := conjU_isUnit U hu
  have hS : conjU U (1 - conjU U.symm S) = 1 - S := by
    rw [conjU_sub, conjU_one, conjU_symm_conjU]
  rw [hS] at hu' hinv
  refine ⟨hu', ?_, ?_⟩
  · rw [hinv]; exact (norm_conjU_le U _).trans h1
  · rw [hinv]; exact (norm_conjU_le U _).trans h2

end Inverse

end ThermoBlowup.TransRed
