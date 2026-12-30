/-
# The central count without `det₂`: Hilbert–Schmidt resolvents and the trace identity

* The fuel resolvent is Hilbert–Schmidt in the Hermite basis: from `T = Λ̂𝒜₁ + M_V`,
  `𝒜₁Φ_z = Λ̂⁻¹(zΦ_z - I - M_VΦ_z)` is bounded and `Φ_z = Γ₁(Φ_z - 𝒜₁Φ_z)`.
* **The trace identity** of the proof of Lemma `centralv4:pole-count`: on the circle,
  `btr₂(R_𝓛 - diag(Φ, Γ)) = -btr((I - S)⁻¹S')`. It uses cyclicity for Hilbert–Schmidt
  factors, `B = -ν√r√r`, `C = ν⁻¹E`, `S = √rA₁` and `(I - S)⁻¹ = I + S(I - S)⁻¹`.
-/
import ThermoBlowup.BasisTrace
import ThermoBlowup.CentralTraceFamily

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

open BasisTrace

namespace BasisTrace

section Generic

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ι ℂ H)

lemma TCContinuousOn.congr_ct {T T' : ℂ → H →L[ℂ] H} {s : Set ℂ} (hT : TCContinuousOn b T s)
    (h : ∀ z ∈ s, T' z = T z) : TCContinuousOn b T' s := by
  obtain ⟨n, A, B, hA, hB, hTe⟩ := hT
  exact ⟨n, A, B, hA, hB, fun z hz => (h z hz).trans (hTe z hz)⟩

lemma HSContinuousOn.congr_ct {A A' : ℂ → H →L[ℂ] H} {s : Set ℂ} (hA : HSContinuousOn b A s)
    (h : ∀ z ∈ s, A' z = A z) : HSContinuousOn b A' s := by
  obtain ⟨h1, h2⟩ := hA
  refine ⟨fun z hz => (h z hz) ▸ h1 z hz, fun z hz => ?_⟩
  refine (h2 z hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [h w hw, h z hz]

lemma btr_neg_ct (T : H →L[ℂ] H) : btr b (-T) = -btr b T := by
  have := btr_smul b (-1 : ℂ) T
  rw [neg_one_smul, neg_one_mul] at this
  exact this

end Generic

end BasisTrace

/-- **The algebra of the first diagonal block**: with `β X γ = -(s s X m)`, `S = sA` and
`J = 1 + SJ`, `(βGγF + βAJsGγF)F = -(sJsGmFF)`. -/
lemma block_one_ring {R : Type*} [Ring R] (β γ G F A J s m S : R)
    (hβγ : ∀ X : R, β * X * γ = -(s * s * X * m)) (hS : S = s * A) (hJ : J = 1 + S * J) :
    (β * G * γ * F + β * A * J * s * G * γ * F) * F = -(s * J * s * G * m * F * F) := by
  have e1 : (β * G * γ * F + β * A * J * s * G * γ * F) * F =
      β * G * γ * (F * F) + β * (A * J * s * G) * γ * (F * F) := by noncomm_ring
  have e2 : -(s * s * G * m) * (F * F) + -(s * s * (A * J * s * G) * m) * (F * F) =
      -(s * (1 + s * A * J) * s * G * m * F * F) := by noncomm_ring
  rw [e1, hβγ, hβγ, e2, ← hS, ← hJ]

lemma schurDeriv_J_ring {R : Type*} [Ring R] (J s G m F : R) :
    J * (-(s * (G * G) * (1 - m * F) * s) + s * G * m * (F * F) * s) =
      -(J * (s * G * G * (1 - m * F) * s)) + J * (s * G * m * F * F * s) := by
  noncomm_ring

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-! ### The fuel resolvent is Hilbert–Schmidt -/

/-- **The fuel resolvent is Hilbert–Schmidt** in the Hermite basis: `Φ_z = Γ₁(Φ_z - 𝒜₁Φ_z)` with
`𝒜₁Φ_z = Λ̂⁻¹(zΦ_z - I - M_VΦ_z)` bounded. -/
theorem isHS_fuel_resolvent (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult)
    {U : Set ℂ} {Φ : ℂ → 𝓗 →L[ℂ] 𝓗} (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) U Φ)
    {z : ℂ} (hz : z ∈ U) : IsHS (hermiteBasis ha) (Φ z) := by
  have h1 : -(a / 8) ≤ (1 : ℂ).re := by simp; linarith
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  set L : ℓ² →L[ℂ] ℓ² := ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hL
  set Li : ℓ² →L[ℂ] ℓ² := (((lamUnit hν1 hν2)⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hLi
  have hLiL : Li * L = 1 := Units.inv_mul _
  set M : 𝓗 →L[ℂ] 𝓗 := mulOp Vm.f Vm.meas Vm.K0 Vm.bound with hM
  set Y : 𝓗 →L[ℂ] 𝓗 := Φ z - hermOp ha Li * (z • Φ z - 1 - M * Φ z) with hY
  have hrep : Φ z = freeResolvent ha h1 h10 * Y := by
    ext1 g
    have hm := HΦ.mem z hz g
    have hr := HΦ.right z hz g
    have hT : commonLin ha hν1 hν2 Vm ⟨Φ z g, hm⟩ =
        hermOp ha L (ouGen ha ⟨Φ z g, hm⟩) + M (Φ z g) := rfl
    rw [hT] at hr
    have e1 : hermOp ha L (ouGen ha ⟨Φ z g, hm⟩) = z • Φ z g - g - M (Φ z g) := by
      linear_combination (norm := module) -hr
    have hgen : ouGen ha ⟨Φ z g, hm⟩ = hermOp ha Li (z • Φ z g - g - M (Φ z g)) := by
      rw [← e1, hermOp_hermOp, hLiL, hermOp_one]
    have hl := resolvent_left_inverse ha h1 h10 ⟨Φ z g, hm⟩
    rw [one_smul, hgen] at hl
    rw [ContinuousLinearMap.mul_apply, hY]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    exact hl.symm
  rw [hrep]
  exact (IsHS.mul_right _ (isHS_freeResolvent ha h1 h10) Y).1

/-! ### The trace identity on the circle -/

/-- **The trace identity, abstract form**: with `A = G(1 - mF)s`, `S = sA`, `J = (I - S)⁻¹` on the
right, `βXγ = -(ssXm)` and `G`, `F` Hilbert–Schmidt, the traces of the two diagonal blocks add up
to `-btr(JS')`. -/
theorem trace_blocks_abstract {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (F G s m β γ J : H →L[ℂ] H)
    (hG : IsHS b G) (hF : IsHS b F)
    (hβγ : ∀ X : H →L[ℂ] H, β * X * γ = -(s * s * X * m))
    (hJ : (1 - s * (G * ((1 - m * F) * s))) * J = 1) :
    btr b (F * β * G * γ * F + F * β * (G * ((1 - m * F) * s)) * J * s * G * γ * F) +
        btr b (G * ((1 - m * F) * s) * J * s * G) =
      -btr b (J * (-(s * (G * G) * (1 - m * F) * s) + s * G * m * (F * F) * s)) := by
  set A := G * ((1 - m * F) * s) with hA
  set S := s * A with hSA
  have hJ1 : J = 1 + S * J := by
    calc J = (1 - S) * J + S * J := by rw [sub_mul, one_mul, sub_add_cancel]
      _ = 1 + S * J := by rw [hJ]
  have hAHS : IsHS b A := (IsHS.mul_right b hG _).1
  have hJsG : IsHS b (J * s * G) := (IsHS.mul_left b (J * s) hG).1
  have hY1 : IsHS b (β * G * γ * F + β * A * J * s * G * γ * F) := by
    have t1 : IsHS b (β * G * γ * F) := by
      have := (IsHS.mul_right b (IsHS.mul_left b β hG).1 (γ * F)).1
      simpa only [mul_assoc] using this
    have t2 : IsHS b (β * A * J * s * G * γ * F) := by
      have := (IsHS.mul_right b (IsHS.mul_left b (β * A * J * s) hG).1 (γ * F)).1
      simpa only [mul_assoc] using this
    exact (IsHS.add b t1 t2).1
  have hblk2 : btr b (A * J * s * G) = btr b (J * (s * G * G * (1 - m * F) * s)) := by
    rw [show A * J * s * G = A * (J * s * G) by noncomm_ring, btr_mul_comm b hAHS hJsG, hA]
    congr 1
  have hT : IsTC b (J * s * G * m * F * F) := by
    have := isTC_mul b hJsG ((IsHS.mul_right b (IsHS.mul_left b m hF).1 F).1)
    simpa only [mul_assoc] using this
  have hblk1 : btr b (F * β * G * γ * F + F * β * A * J * s * G * γ * F) =
      -btr b (J * (s * G * m * F * F * s)) := by
    rw [show F * β * G * γ * F + F * β * A * J * s * G * γ * F =
        F * (β * G * γ * F + β * A * J * s * G * γ * F) by noncomm_ring,
      btr_mul_comm b hF hY1, block_one_ring β γ G F A J s m S hβγ hSA hJ1, btr_neg_ct]
    rw [show s * J * s * G * m * F * F = s * (J * s * G * m * F * F) by noncomm_ring,
      btr_mul_comm_of_isTC b hT s]
    congr 2
  have hT1 : IsTC b (J * (s * G * G * (1 - m * F) * s)) := by
    have := isTC_mul b hJsG ((IsHS.mul_right b hG ((1 - m * F) * s)).1)
    simpa only [mul_assoc] using this
  have hT2 : IsTC b (J * (s * G * m * F * F * s)) := by
    have hJsGmF : IsHS b (J * s * G * m * F) := by
      have := (IsHS.mul_right b hJsG (m * F)).1
      simpa only [mul_assoc] using this
    have := isTC_mul b hJsGmF ((IsHS.mul_right b hF s).1)
    simpa only [mul_assoc] using this
  have hT1' : IsTC b (-(J * (s * G * G * (1 - m * F) * s))) := by
    have := IsTC.smul b (-1) hT1
    rwa [neg_one_smul] at this
  rw [hblk1, hblk2, schurDeriv_J_ring J s G m F, btr_add b hT1' hT2, btr_neg_ct]
  ring

lemma aOneF_eq (sr ME : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) :
    aOneF sr ME Γ Φ z =
      Γ z * ((1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * (sr.op : 𝓗 →L[ℂ] 𝓗)) := by
  ext x; rfl

lemma schurOp_eq_assoc (sr ME : Mult) (G F : 𝓗 →L[ℂ] 𝓗) :
    schurOp sr ME G F =
      (sr.op : 𝓗 →L[ℂ] 𝓗) * (G * ((1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * F) * (sr.op : 𝓗 →L[ℂ] 𝓗))) := by
  ext x; rfl

lemma Bm_mul_Cm (P : CoupledProfile) (hν : 0 < ν) (X : 𝓗 →L[ℂ] 𝓗) :
    (P.Bm.op : 𝓗 →L[ℂ] 𝓗) * X * ((P.Cm hν).op : 𝓗 →L[ℂ] 𝓗) =
      -(((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) * (P.Sr hν).op * X * (P.ME.op : 𝓗 →L[ℂ] 𝓗)) := by
  ext1 u
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply]
  rw [P.hβ hν, P.hγ hν, map_smul, map_smul, map_smul, smul_smul]
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  rw [show -(ν : ℂ) * (ν : ℂ)⁻¹ = -1 by field_simp, neg_one_smul]

/-- **The trace identity** of Lemma `centralv4:pole-count`: where `Γ_z`, `Φ_z` are
Hilbert–Schmidt and `I - S_z` is invertible,
`btr₂(R_𝓛 - diag(Φ, Γ)) = -btr((I - S)⁻¹S')`. -/
theorem btr₂_coupled_eq (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
    (hΓHS : IsHS (hermiteBasis ha) (Γ z)) :
    btr₂ (hermiteBasis ha) (R z - (Φ z).prodMap (Γ z)) =
      -btr (hermiteBasis ha) (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
        schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) := by
  have hΦHS := isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ hzΦ
  obtain ⟨hb1, hb2⟩ := coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu
  have hJ := Ring.mul_inverse_cancel _ hu
  have key := trace_blocks_abstract (hermiteBasis ha) (Φ z) (Γ z) (P.Sr hν).op P.ME.op P.Bm.op
    (P.Cm hν).op (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) hΓHS hΦHS
    (Bm_mul_Cm P hν) (by rw [schurOp_eq_assoc] at hJ ⊢; exact hJ)
  unfold btr₂
  rw [hb1, hb2, aOneF_eq, schurDeriv]
  exact key

end ThermoBlowup
