/-
# The central count without `det₂`: derivatives and diagonal blocks

* `R' = -R²` for every resolvent family that is continuous at the point.
* The Schur family `S_z = √rΓ_z(I - EΦ_z)√r` has derivative
  `S' = -√rΓ²(I - EΦ)√r + √rΓEΦ²√r` (`schurDeriv`).
* The coupled resolvent is `R_𝓛 = 𝓐 + 𝔅(I - S)⁻¹ℭ` wherever `I - S_z` is invertible, and the
  diagonal blocks of `R_𝓛 - diag(Φ, Γ)` are
  `ΦBΓCΦ + ΦBA₁JS√rΓCΦ` and `A₁J√rΓ` (`J = (I - S)⁻¹`, `A₁ = Γ(I - EΦ)√r`), the integrands of
  the trace formula in the proof of Lemma `centralv4:pole-count`.
-/
import ThermoBlowup.CentralTraceFuel

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

/-! ### `R' = -R²` -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The derivative of a resolvent family** is `-R(z)²` at every interior point where it is
continuous. -/
theorem IsResolventOn.hasDerivAt (H : IsResolventOn T U R) (hU : IsOpen U) {z : ℂ}
    (hz : z ∈ U) (hRc : ContinuousAt R z) : HasDerivAt R (-(R z * R z)) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∧ w ≠ z := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz
    exact ⟨hw, hwz⟩
  have hc : Tendsto (fun w => -(R z * R w)) (𝓝[≠] z) (𝓝 (-(R z * R z))) :=
    ((continuous_const.mul continuous_id).neg.tendsto _).comp
      (hRc.tendsto.mono_left nhdsWithin_le_nhds)
  refine hc.congr' ?_
  filter_upwards [hev] with w hw
  have hid := H.identity hz hw.1
  have e : R w - R z = (z - w) • (R z * R w) := by
    rw [show R w - R z = -(R z - R w) by abel, hid, ← neg_smul, neg_sub]
  rw [slope_def_module, e, smul_smul]
  have hne : w - z ≠ 0 := sub_ne_zero.mpr hw.2
  rw [show (w - z)⁻¹ * (z - w) = -1 by field_simp; ring]
  exact (neg_one_smul ℂ _).symm

theorem IsResolventOn.hasDerivAt_of_differentiableOn (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) {z : ℂ} (hz : z ∈ U) : HasDerivAt R (-(R z * R z)) z :=
  H.hasDerivAt hU hz ((hRd.differentiableAt (hU.mem_nhds hz)).continuousAt)

end Deriv

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The derivative of the Schur family -/

/-- `S' = -√rΓ²(I - EΦ)√r + √rΓEΦ²√r`. -/
noncomputable def schurDeriv (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  -((sr.op : 𝓗 →L[ℂ] 𝓗) * (Γ * Γ) * (1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * Φ) * sr.op) +
    (sr.op : 𝓗 →L[ℂ] 𝓗) * Γ * (ME.op : 𝓗 →L[ℂ] 𝓗) * (Φ * Φ) * sr.op

lemma schurDeriv_ring_aux {A : Type*} [Ring A] (s g m f : A) :
    (s * -(g * g) * (1 - m * f) + s * g * -(m * -(f * f))) * s =
      -(s * (g * g) * (1 - m * f) * s) + s * g * m * (f * f) * s := by
  noncomm_ring

lemma schurOp_eq_mul (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) :
    schurOp sr ME Γ Φ = (sr.op : 𝓗 →L[ℂ] 𝓗) * Γ * (1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * Φ) * sr.op := by
  ext x; rfl

/-- **The derivative of the Schur family** from `Γ' = -Γ²`, `Φ' = -Φ²`. -/
theorem schurOp_hasDerivAt (sr ME : Mult) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {z : ℂ}
    (hΓ : HasDerivAt Γ (-(Γ z * Γ z)) z) (hΦ : HasDerivAt Φ (-(Φ z * Φ z)) z) :
    HasDerivAt (fun w => schurOp sr ME (Γ w) (Φ w)) (schurDeriv sr ME (Γ z) (Φ z)) z := by
  have h1 : HasDerivAt (fun w => (sr.op : 𝓗 →L[ℂ] 𝓗) * Γ w)
      ((sr.op : 𝓗 →L[ℂ] 𝓗) * -(Γ z * Γ z)) z :=
    (hasDerivAt_const z (sr.op : 𝓗 →L[ℂ] 𝓗)).mul hΓ |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w => 1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * Φ w)
      (-((ME.op : 𝓗 →L[ℂ] 𝓗) * -(Φ z * Φ z))) z :=
    ((hasDerivAt_const z (1 : 𝓗 →L[ℂ] 𝓗)).sub
      ((hasDerivAt_const z (ME.op : 𝓗 →L[ℂ] 𝓗)).mul hΦ)).congr_deriv (by simp)
  have h3 := (h1.mul h2).mul (hasDerivAt_const z (sr.op : 𝓗 →L[ℂ] 𝓗))
  have e : (fun w => schurOp sr ME (Γ w) (Φ w)) = fun w =>
      (sr.op : 𝓗 →L[ℂ] 𝓗) * Γ w * (1 - (ME.op : 𝓗 →L[ℂ] 𝓗) * Φ w) * sr.op := by
    funext w; exact schurOp_eq_mul sr ME (Γ w) (Φ w)
  rw [e]
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply, mul_zero, add_zero]
  rw [schurDeriv]
  exact schurDeriv_ring_aux (sr.op : 𝓗 →L[ℂ] 𝓗) (Γ z) (ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z)

/-! ### The coupled resolvent through the Schur inverse, and its diagonal blocks -/

/-- **The coupled resolvent** `R_𝓛(z) = 𝓐(z) + 𝔅(z)(I - S_z)⁻¹ℭ(z)` wherever the scalar
resolvents are defined and `I - S_z` is invertible. -/
theorem coupled_resolvent_rep (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    R z = blockA P.Bm (P.Cm hν) Γ Φ z +
      (blockB (P.Sr hν) P.ME P.Bm Γ Φ z).comp ((Ring.inverse
        (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))).comp (blockC (P.Sr hν) (P.Cm hν) Γ Φ z)) := by
  have hK := kOp_inverse_of_schur (P.Sr hν) P.ME (Γ z) (Φ z) (Ring.mul_inverse_cancel _ hu)
    (Ring.inverse_mul_cancel _ hu)
  have key : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (g : 𝓗 × 𝓗),
      z • (u : 𝓗 × 𝓗) - coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) u = g →
      R z g = u := fun u g h => h ▸ HR.left z hzR u
  refine ContinuousLinearMap.ext fun g => ?_
  obtain ⟨gu, gv⟩ := g
  obtain ⟨hm, heq⟩ := coupled_block_inverse ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (P.Sr hν)
    P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z hzΓ) (HΓ.right z hzΓ)
    (HΦ.mem z hzΦ) (HΦ.right z hzΦ) hK.1 gu gv
  rw [key _ _ heq]
  exact block_inverse_eq (P.Sr hν) P.ME P.Bm (P.Cm hν) z
    (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) gu gv

open BasisTrace in
lemma blk₁₁_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H × H →L[ℂ] H × H) : blk₁₁ (A - B) = blk₁₁ A - blk₁₁ B := by
  ext x; simp [blk₁₁]

open BasisTrace in
lemma blk₂₂_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H × H →L[ℂ] H × H) : blk₂₂ (A - B) = blk₂₂ A - blk₂₂ B := by
  ext x; simp [blk₂₂]

open BasisTrace in
lemma blk₁₁_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H × H →L[ℂ] H × H) : blk₁₁ (A + B) = blk₁₁ A + blk₁₁ B := by
  ext x; simp [blk₁₁]

open BasisTrace in
lemma blk₂₂_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H × H →L[ℂ] H × H) : blk₂₂ (A + B) = blk₂₂ A + blk₂₂ B := by
  ext x; simp [blk₂₂]

open BasisTrace in
lemma blk₁₁_prodMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : blk₁₁ (A.prodMap B) = A := by
  ext x; simp [blk₁₁]

open BasisTrace in
lemma blk₂₂_prodMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : blk₂₂ (A.prodMap B) = B := by
  ext x; simp [blk₂₂]

open BasisTrace in
lemma blk₁₁_blockA (β γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) :
    blk₁₁ (blockA β γ Γ Φ z) =
      Φ z + Φ z * β.op * Γ z * γ.op * Φ z := by
  ext x; simp [blk₁₁, blockA, wZero]

open BasisTrace in
lemma blk₂₂_blockA (β γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) :
    blk₂₂ (blockA β γ Γ Φ z) = Γ z := by
  ext x; simp [blk₂₂, blockA, wZero]

open BasisTrace in
lemma blk₁₁_blockBJC (sr ME β γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) (J : 𝓗 →L[ℂ] 𝓗) :
    blk₁₁ ((blockB sr ME β Γ Φ z).comp (J.comp (blockC sr γ Γ Φ z))) =
      Φ z * β.op * aOneF sr ME Γ Φ z * J * sr.op * Γ z * γ.op * Φ z := by
  ext x; simp [blk₁₁, blockB, blockC, wZero]

open BasisTrace in
lemma blk₂₂_blockBJC (sr ME β γ : Mult) (Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗) (z : ℂ) (J : 𝓗 →L[ℂ] 𝓗) :
    blk₂₂ ((blockB sr ME β Γ Φ z).comp (J.comp (blockC sr γ Γ Φ z))) =
      aOneF sr ME Γ Φ z * J * sr.op * Γ z := by
  ext x; simp [blk₂₂, blockB, blockC, wZero]

open BasisTrace in
/-- **The diagonal blocks of `R_𝓛 - diag(Φ, Γ)`** on the set where `I - S_z` is invertible. -/
theorem coupled_resolvent_blocks (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    blk₁₁ (R z - (Φ z).prodMap (Γ z)) =
        Φ z * P.Bm.op * Γ z * (P.Cm hν).op * Φ z +
          Φ z * P.Bm.op * aOneF (P.Sr hν) P.ME Γ Φ z *
            Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) * (P.Sr hν).op * Γ z *
              (P.Cm hν).op * Φ z ∧
      blk₂₂ (R z - (Φ z).prodMap (Γ z)) =
        aOneF (P.Sr hν) P.ME Γ Φ z * Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
          (P.Sr hν).op * Γ z := by
  rw [coupled_resolvent_rep P ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu]
  refine ⟨?_, ?_⟩
  · rw [blk₁₁_sub, blk₁₁_add, blk₁₁_blockA, blk₁₁_blockBJC, blk₁₁_prodMap]
    abel
  · rw [blk₂₂_sub, blk₂₂_add, blk₂₂_blockA, blk₂₂_blockBJC, blk₂₂_prodMap]
    abel

end ThermoBlowup
