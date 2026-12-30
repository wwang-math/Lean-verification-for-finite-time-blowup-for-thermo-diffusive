import ThermoBlowup.ConvFrozen
import ThermoBlowup.SupplBoost
import ThermoBlowup.ActualK10
import Batteries.Tactic.OpenPrivate

/-!
# The moments of the actual frozen kernels

`frozen_kernels`: the reduced and the full artificial filtered kernels at every admissible rate `ϖ ≍ P`, `ϖ ≥ 2a`, their
field components, and their conditional boosted observations have the moments `FrozenMoments` on prepared sources with
every cut, on burning sources and on ordinary sources.
-/

open Real Complex MeasureTheory Set Filter Topology

namespace ThermoBlowup.Conv

open ThermoBlowup.Dyn ThermoBlowup.Actual

open private kernel_fuel_compat prof_SE_eq_mulOp family_Uobs_spec_strip from ThermoBlowup.ActualK9
open private gprep_split_to_100 family_E_lower_for_split from ThermoBlowup.ActualK8

/-! ### Weighted moments -/

/-- Moments of a dominated function with a smaller exponential rate. -/
lemma mom_dom {F G : ℝ → ℝ} {a c c' B : ℝ} {q : ℕ} (ha : 0 ≤ a) (hc : c' ≤ c) (hFm : AEStronglyMeasurable F volume)
    (h0 : ∀ τ, 0 ≤ F τ) (hFG : ∀ τ, F τ ≤ G τ)
    (h : Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * G τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * G τ ≤ B) :
    Integrable (fun τ => |τ| ^ q * Real.exp (c' * a * |τ|) * F τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c' * a * |τ|) * F τ ≤ B := by
  have hle : ∀ τ, |τ| ^ q * Real.exp (c' * a * |τ|) * F τ ≤ |τ| ^ q * Real.exp (c * a * |τ|) * G τ := fun τ => by
    have h1 : Real.exp (c' * a * |τ|) ≤ Real.exp (c * a * |τ|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) (abs_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hFG τ) (h0 τ) (by positivity)
  have hw : AEStronglyMeasurable (fun τ : ℝ => |τ| ^ q * Real.exp (c' * a * |τ|)) volume :=
    (by fun_prop : Continuous fun τ : ℝ => |τ| ^ q * Real.exp (c' * a * |τ|)).aestronglyMeasurable
  have hi : Integrable (fun τ => |τ| ^ q * Real.exp (c' * a * |τ|) * F τ) := by
    refine Integrable.mono' h.1 (hw.mul hFm) (ae_of_all _ fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 τ))]
    exact hle τ
  exact ⟨hi, (integral_mono hi h.1 hle).trans h.2⟩

lemma mom_congr {F G : ℝ → ℝ} {a c B B' : ℝ} {q : ℕ} (hFG : ∀ τ, F τ = G τ) (hB : B ≤ B')
    (h : Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * G τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * G τ ≤ B) :
    Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * F τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * F τ ≤ B' := by
  have e : F = G := funext hFG
  subst e
  exact ⟨h.1, h.2.trans hB⟩

/-- Moments of a linear combination. -/
lemma mom_comb {F₁ F₂ : ℝ → ℝ} {a c B₁ B₂ r₁ r₂ : ℝ} {q : ℕ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * F₁ τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * F₁ τ ≤ B₁)
    (h₂ : Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * F₂ τ) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * F₂ τ ≤ B₂) :
    Integrable (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * (r₁ * F₁ τ + r₂ * F₂ τ)) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * a * |τ|) * (r₁ * F₁ τ + r₂ * F₂ τ) ≤ r₁ * B₁ + r₂ * B₂ := by
  have e : (fun τ => |τ| ^ q * Real.exp (c * a * |τ|) * (r₁ * F₁ τ + r₂ * F₂ τ)) =
      fun τ => r₁ * (|τ| ^ q * Real.exp (c * a * |τ|) * F₁ τ) + r₂ * (|τ| ^ q * Real.exp (c * a * |τ|) * F₂ τ) := by
    funext τ; ring
  rw [e]
  refine ⟨(h₁.1.const_mul r₁).add (h₂.1.const_mul r₂), ?_⟩
  rw [integral_add (h₁.1.const_mul r₁) (h₂.1.const_mul r₂), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁.2 hr₁) (mul_le_mul_of_nonneg_left h₂.2 hr₂)

/-! ### Restrictions -/

/-- The restriction of a kernel is the kernel of the restricted multiplier. -/
lemma invF_comp_right {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {M K : ℝ → U →L[ℂ] W} (h : IsInvFourierCont M K)
    (T : V →L[ℂ] U) (τ : ℝ) : invFourierCont (fun η => (M η).comp T) τ = (K τ).comp T :=
  congrFun (invFourierCont_eq_of_spec (isInvFourierCont_comp_clm ((ContinuousLinearMap.compL ℂ V U W).flip T) h)) τ

/-! ### Changing the source cut -/

lemma FrozenMoments.change_cut {A H J K₁ K₂ c b₁ b₂ : ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {Cb : XSpace A →L[ℂ] X2Space A} {Np Nb No : ℕ → ℝ} {Ks : ℝ → X2Space A →L[ℂ] 𝒴} (hA : 0 ≤ A)
    (h : FrozenMoments H J K₁ c Cb Np Nb No Ks) (T₁ : GSpace A (Pstar A) H J K₂ →L[ℂ] GSpace A (Pstar A) H J K₁)
    (T₂ : GSpace A (Pstar A) H J K₂ →L[ℂ] XSpace A) (hb₁ : ‖T₁‖ ≤ b₁) (hb₂ : ‖T₂‖ ≤ b₂)
    (hs : ∀ v, BurnRows.embX A (Pstar A) H J K₂ v = BurnRows.embX A (Pstar A) H J K₁ (T₁ v) + Cb (T₂ v)) :
    FrozenMoments H J K₂ c Cb (fun q => b₁ * Np q + b₂ * Nb q) Nb No Ks := by
  have h1 : 0 ≤ b₁ := (norm_nonneg _).trans hb₁
  have h2 : 0 ≤ b₂ := (norm_nonneg _).trans hb₂
  refine ⟨h.meas, fun q => ?_, h.burn, h.ord⟩
  have hm : AEStronglyMeasurable (fun τ => ‖(Ks τ).comp (BurnRows.embX A (Pstar A) H J K₂)‖) volume :=
    ((((ContinuousLinearMap.compL ℂ (GSpace A (Pstar A) H J K₂) (X2Space A) 𝒴).flip
      (BurnRows.embX A (Pstar A) H J K₂)).continuous.comp_aestronglyMeasurable h.meas)).norm
  refine mom_dom hA le_rfl hm (fun τ => norm_nonneg _) (fun τ => ?_) (mom_comb h1 h2 (h.prep q) (h.burn q))
  have e : (Ks τ).comp (BurnRows.embX A (Pstar A) H J K₂) =
      ((Ks τ).comp (BurnRows.embX A (Pstar A) H J K₁)).comp T₁ + ((Ks τ).comp Cb).comp T₂ := by
    refine ContinuousLinearMap.ext fun v => ?_
    show Ks τ (BurnRows.embX A (Pstar A) H J K₂ v) = Ks τ (BurnRows.embX A (Pstar A) H J K₁ (T₁ v)) + Ks τ (Cb (T₂ v))
    rw [hs, map_add]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _)

lemma FrozenMoments.mono {A H J K₁ c c' : ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    {Cb : XSpace A →L[ℂ] X2Space A} {Np Nb No Np' Nb' No' : ℕ → ℝ} {Ks : ℝ → X2Space A →L[ℂ] 𝒴} (hA : 0 ≤ A)
    (h : FrozenMoments H J K₁ c Cb Np Nb No Ks) (hc : c' ≤ c) (h1 : ∀ q, Np q ≤ Np' q) (h2 : ∀ q, Nb q ≤ Nb' q)
    (h3 : ∀ q, No q ≤ No' q) : FrozenMoments H J K₁ c' Cb Np' Nb' No' Ks := by
  refine ⟨h.meas, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have hm : AEStronglyMeasurable (fun τ => ‖(Ks τ).comp (BurnRows.embX A (Pstar A) H J K₁)‖) volume :=
      ((((ContinuousLinearMap.compL ℂ (GSpace A (Pstar A) H J K₁) (X2Space A) 𝒴).flip
        (BurnRows.embX A (Pstar A) H J K₁)).continuous.comp_aestronglyMeasurable h.meas)).norm
    have := mom_dom hA hc hm (fun τ => norm_nonneg _) (fun τ => le_rfl) (h.prep q)
    exact ⟨this.1, this.2.trans (h1 q)⟩
  · have hm : AEStronglyMeasurable (fun τ => ‖(Ks τ).comp Cb‖) volume :=
      ((((ContinuousLinearMap.compL ℂ (XSpace A) (X2Space A) 𝒴).flip Cb).continuous.comp_aestronglyMeasurable h.meas)).norm
    have := mom_dom hA hc hm (fun τ => norm_nonneg _) (fun τ => le_rfl) (h.burn q)
    exact ⟨this.1, this.2.trans (h2 q)⟩
  · have := mom_dom hA hc h.meas.norm (fun τ => norm_nonneg _) (fun τ => le_rfl) (h.ord q)
    exact ⟨this.1, this.2.trans (h3 q)⟩

/-! ### The boosted observation -/

/-- **The boosted observation** of a filtered kernel: in the output `(W|_{I_M}, a^{-1/4}√E W_u, k, v)` of the kernel `KY` the
fuel component is replaced by `w W_u`, where `W` is the field of the kernel `KX` (Corollary `depthobsv4:filtered`). -/
noncomputable def boostK {a P M : ℝ} (ωOp : XSpace a →L[ℂ] XSpace a) (KY : X2Space a →L[ℂ] YSpace a P M)
    (KX : X2Space a →L[ℂ] X2Space a) : X2Space a →L[ℂ] YSpace a P M :=
  ((((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY).prod
    ((ωOp.comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp KX)).prod
    ((ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp KY)

lemma boostK_comp_le {a P M : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (ωOp : XSpace a →L[ℂ] XSpace a)
    (KY : X2Space a →L[ℂ] YSpace a P M) (KX : X2Space a →L[ℂ] X2Space a) (T : V →L[ℂ] X2Space a) :
    ‖(boostK ωOp KY KX).comp T‖ ≤ obsBoostKernelNorm ωOp (KY.comp T) (KX.comp T) := by
  unfold obsBoostKernelNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : ‖(KY (T v)).1.1‖ ≤ ‖((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (KY.comp T)‖ * ‖v‖ :=
    (((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp (KY.comp T)).le_opNorm v
  have h2 : ‖ωOp (KX (T v)).1‖ ≤ ‖(ωOp.comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp (KX.comp T)‖ * ‖v‖ :=
    ((ωOp.comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp (KX.comp T)).le_opNorm v
  have h3 : ‖(KY (T v)).2‖ ≤ ‖(ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp (KY.comp T)‖ * ‖v‖ :=
    ((ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp (KY.comp T)).le_opNorm v
  have n1 := norm_nonneg (KY (T v)).1.1
  have n2 := norm_nonneg (ωOp (KX (T v)).1)
  have n3 := norm_nonneg (KY (T v)).2
  have h4 : ‖((boostK ωOp KY KX).comp T) v‖ = max (max ‖(KY (T v)).1.1‖ ‖ωOp (KX (T v)).1‖) ‖(KY (T v)).2‖ := rfl
  rw [h4, add_mul, add_mul]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

/-- The norm of a kernel into `Y₀ × ℂ²` is at most the norm with the fuel observation `√E W_u`. -/
lemma norm_le_obsBoost {a P M : ℝ} (ha : 1 ≤ a) (Pr : CoupledProfile) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (KY : V →L[ℂ] YSpace a P M) (KX : V →L[ℂ] X2Space a)
    (hcomp : ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp KX)) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY) :
    ‖KY‖ ≤ obsBoostKernelNorm (Pr.SE.op : XSpace a →L[ℂ] XSpace a) KY KX := by
  unfold obsBoostKernelNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : ‖(KY v).1.1‖ ≤ ‖((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY‖ * ‖v‖ :=
    (((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
      (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY).le_opNorm v
  have h2 : ‖(KY v).1.2‖ ≤
      ‖((Pr.SE.op : XSpace a →L[ℂ] XSpace a).comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp KX‖ * ‖v‖ := by
    have e : (KY v).1.2 = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • ((Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1) :=
      (congrArg (fun T : V →L[ℂ] XSpace a => T v) hcomp).symm
    have h5 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have h6 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg h6]
    refine (mul_le_of_le_one_left (norm_nonneg _) h5).trans ?_
    exact (((Pr.SE.op : XSpace a →L[ℂ] XSpace a).comp (ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a))).comp KX).le_opNorm v
  have h3 : ‖(KY v).2‖ ≤ ‖(ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp KY‖ * ‖v‖ :=
    ((ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)).comp KY).le_opNorm v
  have n1 := norm_nonneg (KY v).1.1
  have n2 := norm_nonneg (KY v).1.2
  have n3 := norm_nonneg (KY v).2
  have h4 : ‖KY v‖ = max (max ‖(KY v).1.1‖ ‖(KY v).1.2‖) ‖(KY v).2‖ := rfl
  rw [h4, add_mul, add_mul]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

/-- The boosted norm on ordinary inputs: `‖w W_u‖ ≤ N₃‖√E W_u‖ + P^{-3}‖W_u‖`. -/
lemma boostK_norm_le {a P M N₃ Kw : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hN₃ : 0 ≤ N₃) (Pr : CoupledProfile) {w : ℝ → ℝ}
    (hwm : Measurable w) (hKw : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw) (hup : ∀ x, |w x| ≤ N₃ * √(Pr.E x) + P ^ (-(3 : ℝ)))
    (KY : X2Space a →L[ℂ] YSpace a P M) (KX : X2Space a →L[ℂ] X2Space a)
    (hcomp : ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)).comp KX)) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace P M) (XSpace a)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space a P M) (ℂ × ℂ))).comp KY) :
    ‖boostK (mulOp w hwm hKw hwb) KY KX‖ ≤ (1 + N₃ * a) * ‖KY‖ + P ^ (-(3 : ℝ)) * ‖KX‖ := by
  have hP3 : 0 ≤ P ^ (-(3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hY : ‖KY v‖ ≤ ‖KY‖ * ‖v‖ := KY.le_opNorm v
  have h0 : ‖KY v‖ = max (max ‖(KY v).1.1‖ ‖(KY v).1.2‖) ‖(KY v).2‖ := rfl
  have h1 : ‖(KY v).1.1‖ ≤ ‖KY‖ * ‖v‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans (h0.symm.le.trans hY)
  have h2 : ‖(KY v).1.2‖ ≤ ‖KY‖ * ‖v‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans (h0.symm.le.trans hY)
  have h3 : ‖(KY v).2‖ ≤ ‖KY‖ * ‖v‖ := (le_max_right _ _).trans (h0.symm.le.trans hY)
  have hX : ‖(KX v).1‖ ≤ ‖KX‖ * ‖v‖ := (norm_fst_le (KX v)).trans (KX.le_opNorm v)
  have hs0 : ∀ x, 0 ≤ √(Pr.E x) := fun x => Real.sqrt_nonneg _
  have hsb : ∀ x, |√(Pr.E x)| ≤ √Pr.KE := fun x => by rw [abs_of_nonneg (hs0 x)]; exact Real.sqrt_le_sqrt (Pr.hEb x)
  have h4 := Wave2.depthobsv4_mulOp_norm_le (μ := ouMeasure a) hwm Pr.hE.sqrt hKw (Real.sqrt_nonneg Pr.KE) hwb hsb hN₃ hP3 hs0
    hup (KX v).1
  have h5 : ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1‖ ≤ a * (‖KY‖ * ‖v‖) := by
    have e : (KY v).1.2 = ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • ((Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1) :=
      (congrArg (fun T : X2Space a →L[ℂ] XSpace a => T v) hcomp).symm
    have h6 : 0 < a ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have h7 : 1 ≤ a * a ^ (-(1 / 4 : ℝ)) := by
      have : a * a ^ (-(1 / 4 : ℝ)) = a ^ (3 / 4 : ℝ) := by
        rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
      rw [this]; exact Real.one_le_rpow ha (by norm_num)
    have h8 : ‖(KY v).1.2‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1‖ := by
      rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg h6.le]
    rw [h8] at h2
    have n := norm_nonneg ((Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1)
    calc ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1‖
        ≤ (a * a ^ (-(1 / 4 : ℝ))) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1‖ := le_mul_of_one_le_left n h7
      _ = a * (a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (KX v).1‖) := by ring
      _ ≤ a * (‖KY‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (by linarith)
  rw [prof_SE_eq_mulOp] at h5
  have h9 : ‖mulOp w hwm hKw hwb (KX v).1‖ ≤ (N₃ * a) * (‖KY‖ * ‖v‖) + P ^ (-(3 : ℝ)) * (‖KX‖ * ‖v‖) := by
    refine h4.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hX hP3))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 hN₃
  have h10 : ‖boostK (mulOp w hwm hKw hwb) KY KX v‖ =
      max (max ‖(KY v).1.1‖ ‖mulOp w hwm hKw hwb (KX v).1‖) ‖(KY v).2‖ := rfl
  have e1 : ((1 + N₃ * a) * ‖KY‖ + P ^ (-(3 : ℝ)) * ‖KX‖) * ‖v‖ =
      ‖KY‖ * ‖v‖ + ((N₃ * a) * (‖KY‖ * ‖v‖) + P ^ (-(3 : ℝ)) * (‖KX‖ * ‖v‖)) := by ring
  have n1 : 0 ≤ ‖KY‖ * ‖v‖ := by positivity
  have n2 : 0 ≤ (N₃ * a) * (‖KY‖ * ‖v‖) + P ^ (-(3 : ℝ)) * (‖KX‖ * ‖v‖) := by positivity
  rw [h10, e1]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

/-! ### The fuel observation of the ordinary kernels -/

/-- **The ordinary field and its observation are the same physical field**: for the reduced and the full artificial filtered
multipliers the fuel component of the output in `Y₀` is `a^{-1/4}√E W_u`. -/
theorem mord_fuel {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {M : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ → 1 / 2 ≤ ν → ν < 1 → ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (ϖ η : ℝ) (g : X2Space (Actual.famA K K' ν β)),
        ((Mord K K' ν β M ω ϖ ((η : ℂ) * I) g).1).2 = ((Actual.famA K K' ν β ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          (Actual.prof K K' ν β).SE.op (WMX K K' ν β M ω ϖ ((η : ℂ) * I) g).1 ∧
        ((MordArt K K' ν β M ω ϖ ((η : ℂ) * I) g).1).2 = ((Actual.famA K K' ν β ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          (Actual.prof K K' ν β).SE.op (WMXArt K K' ν β M ω ϖ ((η : ℂ) * I) g).1 := by
  obtain ⟨ε_u, hεu, hu_all⟩ := family_Uobs_spec_strip hF hM0
  refine ⟨ε_u, hεu, fun {ν} hν_lo hν_hi hν1 hν2 => ?_⟩
  obtain ⟨β_u, hu_fam⟩ := hu_all hν_lo hν_hi
  obtain ⟨KN_cm, DN_cm, β_cm, hKNcm1, hcm_fam⟩ := family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  refine ⟨max β_u β_cm, fun β hβ ϖ η g => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, -, hc_prof, hpin_in, hFa_dom, hφ_dom, hPi_sum, -⟩ := hcm_fam β ((le_max_right _ _).trans hβ)
  have hUobs_spec := hu_fam β ((le_max_left _ _).trans hβ) ha hP0
  let a := Actual.famA K K' ν β
  have ha0 : 0 < a := ha
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
    hφ_dom hPi_sum
  have hFaY0_2 : (FaY0 K K' ν β M).2 =
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (Fa K K' ν β).1 := by
    rw [FaY0_eq ha hP0 hFa_dom]; rfl
  have hPiCenY0_2 : ∀ g : X2Space a, (PiCenY0 K K' ν β M g).2 =
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (PiCen K K' ν β g).1 := fun g => by
    have hPi_g := congrArg (fun T => (T g).2) hPiY0
    rw [hPi_g, hPi_sum g]
    simp only [Fin.sum_univ_two, add_apply, ContinuousLinearMap.smulRight_apply,
      Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_add, toY0]
    change _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ + _ • ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • _ = _
    rw [smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ), smul_comm _ ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
  have hzU : |(((η : ℂ) * I)).re| < a / 64 := by simp; positivity
  obtain ⟨hdom, hUeq⟩ := hUobs_spec ((η : ℂ) * I) hzU g
  constructor
  · show (WM K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (WMX K K' ν β M ω ϖ ((η : ℂ) * I) g).1
    simp only [WM, WMX, sub_apply, ContinuousLinearMap.smulRight_apply, Prod.snd_sub,
      Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, map_sub, map_smul, smul_sub]
    change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 -
        kM K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (Fa K K' ν β).1) = _
    rw [smul_comm (kM K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]
  · show (WMArt K K' ν β M ω ϖ ((η : ℂ) * I) g).2 =
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (WMXArt K K' ν β M ω ϖ ((η : ℂ) * I) g).1
    simp only [WMArt, WMXArt, UobsArt, Rart, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst, hUeq, hFaY0_2, hPiCenY0_2, map_sub, map_add, map_smul,
      smul_sub, smul_add]
    change ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (RQ K K' ν β ((η : ℂ) * I) g).1 +
        ((η : ℂ) * I + (a : ℂ))⁻¹ • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (PiCen K K' ν β g).1) -
        kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g • (((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • (Actual.prof K K' ν β).SE.op (Fa K K' ν β).1) = _
    rw [smul_comm (((η : ℂ) * I + (a : ℂ))⁻¹) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ),
      smul_comm (kMArt K K' ν β M ω ϖ ((η : ℂ) * I) g) ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)]

/-! ### The moments of the frozen kernels -/

/-- The moments of a filtered kernel into `𝒴`, at a profile with parameter `A`, `P = P_*(A)`: gain `N/(PA^q)` on prepared
sources, `N/A^q` on burning sources, `NP/A^q` on ordinary sources. -/
def YMoments {A : ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴] (H J Kg c : ℝ) (Cb : XSpace A →L[ℂ] X2Space A)
    (N : ℕ → ℝ) (Ks : ℝ → X2Space A →L[ℂ] 𝒴) : Prop :=
  FrozenMoments H J Kg c Cb (fun q => N q / (Pstar A * A ^ q)) (fun q => N q / A ^ q) (fun q => N q * Pstar A / A ^ q) Ks

/-- The moments of a field kernel into `𝒳`: `N/A^q` on prepared and burning sources, `NP/A^q` on ordinary sources. -/
def XMoments {A : ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴] (H J Kg c : ℝ) (Cb : XSpace A →L[ℂ] X2Space A)
    (N : ℕ → ℝ) (Ks : ℝ → X2Space A →L[ℂ] 𝒴) : Prop :=
  FrozenMoments H J Kg c Cb (fun q => N q / A ^ q) (fun q => N q / A ^ q) (fun q => N q * Pstar A / A ^ q) Ks

section Split

variable {K K' : ℝ → ℝ → ℝ} {ν β H J Kg c : ℝ} {N : ℕ → ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
  {Ks : ℝ → X2Space (Actual.famA K K' ν β) →L[ℂ] 𝒴}

/-- From the cut `100` to an arbitrary source cut. -/
lemma YMoments.cut (ha : 1 ≤ Actual.famA K K' ν β) (hN : ∀ q, 0 ≤ N q)
    (h : YMoments H J 100 c (burnOp K K' ν β) N Ks) (hν1 : 1 / 2 ≤ ν) (hKg : 0 ≤ Kg)
    (hE : 100 ≤ Actual.famP K K' ν β ∧
      xof (Actual.famP K K' ν β) innerC0 (Kg * Real.log (Actual.famP K K' ν β)) + 1 / Actual.famP K K' ν β ≤ 2 ∧
      Continuous (Actual.prof K K' ν β).E ∧
      ∀ x ∈ Icc (xof (Actual.famP K K' ν β) innerC0 (100 * Real.log (Actual.famP K K' ν β)) - 1 / Actual.famP K K' ν β)
          (xof (Actual.famP K K' ν β) innerC0 (Kg * Real.log (Actual.famP K K' ν β)) + 1 / Actual.famP K K' ν β),
        (Actual.famP K K' ν β) ^ 2 / 3200 ≤ (Actual.prof K K' ν β).E x) :
    YMoments H J Kg c (burnOp K K' ν β) (fun q => 64 * N q) Ks := by
  obtain ⟨T₁, T₂, h1, h2, h3⟩ := gprep_split_to_100 (H := H) (J := J) hν1 hE.1 hKg hE.2.1 hE.2.2.2 hE.2.2.1
  have hP : (100 : ℝ) ≤ Pstar (Actual.famA K K' ν β) := hE.1
  have hP0 : 0 < Pstar (Actual.famA K K' ν β) := by linarith
  have ha0 : 0 < Actual.famA K K' ν β := by linarith
  have h4 := FrozenMoments.change_cut ha0.le h T₁ T₂ h1 h2 h3
  refine h4.mono ha0.le le_rfl (fun q => le_of_eq ?_) (fun q => ?_) fun q => ?_
  · show 4 * (N q / (Pstar (Actual.famA K K' ν β) * Actual.famA K K' ν β ^ q)) +
      60 / Pstar (Actual.famA K K' ν β) * (N q / Actual.famA K K' ν β ^ q) = _
    field_simp; ring
  · exact div_le_div_of_nonneg_right (by linarith [hN q]) (by positivity)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hN q]) hP0.le) (by positivity)

lemma XMoments.cut (ha : 1 ≤ Actual.famA K K' ν β) (hN : ∀ q, 0 ≤ N q)
    (h : XMoments H J 100 c (burnOp K K' ν β) N Ks) (hν1 : 1 / 2 ≤ ν) (hKg : 0 ≤ Kg)
    (hE : 100 ≤ Actual.famP K K' ν β ∧
      xof (Actual.famP K K' ν β) innerC0 (Kg * Real.log (Actual.famP K K' ν β)) + 1 / Actual.famP K K' ν β ≤ 2 ∧
      Continuous (Actual.prof K K' ν β).E ∧
      ∀ x ∈ Icc (xof (Actual.famP K K' ν β) innerC0 (100 * Real.log (Actual.famP K K' ν β)) - 1 / Actual.famP K K' ν β)
          (xof (Actual.famP K K' ν β) innerC0 (Kg * Real.log (Actual.famP K K' ν β)) + 1 / Actual.famP K K' ν β),
        (Actual.famP K K' ν β) ^ 2 / 3200 ≤ (Actual.prof K K' ν β).E x) :
    XMoments H J Kg c (burnOp K K' ν β) (fun q => 64 * N q) Ks := by
  obtain ⟨T₁, T₂, h1, h2, h3⟩ := gprep_split_to_100 (H := H) (J := J) hν1 hE.1 hKg hE.2.1 hE.2.2.2 hE.2.2.1
  have hP : (100 : ℝ) ≤ Pstar (Actual.famA K K' ν β) := hE.1
  have hP0 : 0 < Pstar (Actual.famA K K' ν β) := by linarith
  have ha0 : 0 < Actual.famA K K' ν β := by linarith
  have h2' : ‖T₂‖ ≤ 60 := h2.trans (by
    show 60 / Pstar (Actual.famA K K' ν β) ≤ 60
    rw [div_le_iff₀ hP0]; linarith)
  have h4 := FrozenMoments.change_cut ha0.le h T₁ T₂ h1 h2' h3
  refine h4.mono ha0.le le_rfl (fun q => le_of_eq (by ring)) (fun q => ?_) fun q => ?_
  · exact div_le_div_of_nonneg_right (by linarith [hN q]) (by positivity)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hN q]) hP0.le) (by positivity)

end Split

/-- Measurability of the norms of a restricted kernel. -/
lemma comp_meas {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {K : ℝ → U →L[ℂ] W} (hm : AEStronglyMeasurable K volume) (T : V →L[ℂ] U) :
    AEStronglyMeasurable (fun τ => ‖(K τ).comp T‖) volume :=
  (((ContinuousLinearMap.compL ℂ V U W).flip T).continuous.comp_aestronglyMeasurable hm).norm

/-- The moments of a kernel into `𝒴` from the moments of its boosted norms with the weight `√E`. -/
lemma YMoments.of_boost {A M H J c c' : ℝ} {N : ℕ → ℝ} {KY : ℝ → X2Space A →L[ℂ] YSpace A (Pstar A) M}
    {KX : ℝ → X2Space A →L[ℂ] X2Space A} {Cb : XSpace A →L[ℂ] X2Space A} (Pr : CoupledProfile)
    (ha : 1 ≤ A) (hc : c ≤ c') (hm : AEStronglyMeasurable KY volume)
    (hcomp : ∀ τ, ((A ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace A) (XSpace A)).comp (KX τ))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace (Pstar A) M) (XSpace A)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space A (Pstar A) M) (ℂ × ℂ))).comp (KY τ))
    (hp : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm Pr.SE.op ((KY τ).comp (BurnRows.embX A (Pstar A) H J 100))
          ((KX τ).comp (BurnRows.embX A (Pstar A) H J 100))) ∧
      ∫ τ, |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm Pr.SE.op ((KY τ).comp (BurnRows.embX A (Pstar A) H J 100))
          ((KX τ).comp (BurnRows.embX A (Pstar A) H J 100)) ≤ N q / (Pstar A * A ^ q))
    (hb : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm Pr.SE.op ((KY τ).comp Cb) ((KX τ).comp Cb)) ∧
      ∫ τ, |τ| ^ q * Real.exp (c' * A * |τ|) * obsBoostKernelNorm Pr.SE.op ((KY τ).comp Cb) ((KX τ).comp Cb) ≤ N q / A ^ q)
    (ho : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖KY τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖KY τ‖ ≤ N q * Pstar A / A ^ q) :
    YMoments H J 100 c Cb N KY := by
  have h1 : ∀ τ, ‖(KY τ).comp (BurnRows.embX A (Pstar A) H J 100)‖ ≤
      obsBoostKernelNorm Pr.SE.op ((KY τ).comp (BurnRows.embX A (Pstar A) H J 100))
          ((KX τ).comp (BurnRows.embX A (Pstar A) H J 100)) := fun τ => by
    refine norm_le_obsBoost ha Pr _ _ ?_
    have h1 := congrArg (fun L => L.comp (BurnRows.embX A (Pstar A) H J 100)) (hcomp τ)
    simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using h1
  have h2 : ∀ τ, ‖(KY τ).comp Cb‖ ≤ obsBoostKernelNorm Pr.SE.op ((KY τ).comp Cb) ((KX τ).comp Cb) := fun τ => by
    refine norm_le_obsBoost ha Pr _ _ ?_
    have h1 := congrArg (fun L => L.comp Cb) (hcomp τ)
    simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using h1
  have hA0 : 0 ≤ A := by linarith
  exact ⟨hm, fun q => mom_dom hA0 hc (comp_meas hm _) (fun τ => norm_nonneg _) h1 (hp q),
    fun q => mom_dom hA0 hc (comp_meas hm _) (fun τ => norm_nonneg _) h2 (hb q), ho⟩

/-- The moments of the boosted kernel. -/
lemma YMoments.boost {A M H J c c' N₃ Kw : ℝ} {N N' : ℕ → ℝ} {KY : ℝ → X2Space A →L[ℂ] YSpace A (Pstar A) M}
    {KX : ℝ → X2Space A →L[ℂ] X2Space A} {Cb : XSpace A →L[ℂ] X2Space A} (Pr : CoupledProfile)
    (ha : 1 ≤ A) (hP : 1 ≤ Pstar A) (hc : c ≤ c') (hm : AEStronglyMeasurable KY volume) (hmX : AEStronglyMeasurable KX volume)
    (hcomp : ∀ τ, ((A ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        (Pr.SE.op.comp ((ContinuousLinearMap.fst ℂ (XSpace A) (XSpace A)).comp (KX τ))) =
      ((ContinuousLinearMap.snd ℂ (BurnRows.ObsSpace (Pstar A) M) (XSpace A)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space A (Pstar A) M) (ℂ × ℂ))).comp (KY τ))
    (hN₃ : 0 ≤ N₃) {w : ℝ → ℝ} (hwm : Measurable w) (hKw : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw)
    (hup : ∀ x, |w x| ≤ N₃ * √(Pr.E x) + Pstar A ^ (-(3 : ℝ)))
    (hN : ∀ q, 0 ≤ N q) (hNN : ∀ q, N q ≤ N' q) (hNN' : ∀ q, (2 + N₃ * A) * N q ≤ N' q)
    (hp : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm (mulOp w hwm hKw hwb) ((KY τ).comp (BurnRows.embX A (Pstar A) H J 100))
          ((KX τ).comp (BurnRows.embX A (Pstar A) H J 100))) ∧
      ∫ τ, |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm (mulOp w hwm hKw hwb) ((KY τ).comp (BurnRows.embX A (Pstar A) H J 100))
          ((KX τ).comp (BurnRows.embX A (Pstar A) H J 100)) ≤ N q / (Pstar A * A ^ q))
    (hb : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm (mulOp w hwm hKw hwb) ((KY τ).comp Cb) ((KX τ).comp Cb)) ∧
      ∫ τ, |τ| ^ q * Real.exp (c' * A * |τ|) *
        obsBoostKernelNorm (mulOp w hwm hKw hwb) ((KY τ).comp Cb) ((KX τ).comp Cb) ≤ N q / A ^ q)
    (ho : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖KY τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖KY τ‖ ≤ N q * Pstar A / A ^ q)
    (hoX : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖KX τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖KX τ‖ ≤ N q * Pstar A / A ^ q) :
    YMoments H J 100 c Cb N' (fun τ => boostK (mulOp w hwm hKw hwb) (KY τ) (KX τ)) := by
  have hA0 : 0 ≤ A := by linarith
  have hP0 : 0 < Pstar A := by linarith
  have hmB : AEStronglyMeasurable (fun τ => boostK (mulOp w hwm hKw hwb) (KY τ) (KX τ)) volume := by
    have e1 := ((ContinuousLinearMap.compL ℂ (X2Space A) (YSpace A (Pstar A) M) (BurnRows.ObsSpace (Pstar A) M))
      ((ContinuousLinearMap.fst ℂ (BurnRows.ObsSpace (Pstar A) M) (XSpace A)).comp
        (ContinuousLinearMap.fst ℂ (Y0Space A (Pstar A) M) (ℂ × ℂ)))).continuous.comp_aestronglyMeasurable hm
    have e2 := ((ContinuousLinearMap.compL ℂ (X2Space A) (X2Space A) (XSpace A))
      ((mulOp w hwm hKw hwb : XSpace A →L[ℂ] XSpace A).comp
        (ContinuousLinearMap.fst ℂ (XSpace A) (XSpace A)))).continuous.comp_aestronglyMeasurable hmX
    have e3 := ((ContinuousLinearMap.compL ℂ (X2Space A) (YSpace A (Pstar A) M) (ℂ × ℂ))
      (ContinuousLinearMap.snd ℂ (Y0Space A (Pstar A) M) (ℂ × ℂ))).continuous.comp_aestronglyMeasurable hm
    exact ((ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp_aestronglyMeasurable
      (((ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp_aestronglyMeasurable (e1.prodMk e2)).prodMk e3))
  refine ⟨hmB, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have h1 := mom_dom hA0 hc (comp_meas hmB _) (fun τ => norm_nonneg _) (fun τ => boostK_comp_le _ _ _ _) (hp q)
    exact ⟨h1.1, h1.2.trans (div_le_div_of_nonneg_right (hNN q) (by positivity))⟩
  · have h1 := mom_dom hA0 hc (comp_meas hmB _) (fun τ => norm_nonneg _) (fun τ => boostK_comp_le _ _ _ _) (hb q)
    exact ⟨h1.1, h1.2.trans (div_le_div_of_nonneg_right (hNN q) (by positivity))⟩
  · have hP3 : 0 ≤ Pstar A ^ (-(3 : ℝ)) := Real.rpow_nonneg hP0.le _
    have hP3' : Pstar A ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
    have h1 := mom_dom hA0 le_rfl hmB.norm (fun τ => norm_nonneg _)
      (fun τ => boostK_norm_le ha hP hN₃ Pr hwm hKw hwb hup (KY τ) (KX τ) (hcomp τ))
      (mom_comb (by positivity : 0 ≤ 1 + N₃ * A) hP3 (ho q) (hoX q))
    refine ⟨h1.1, h1.2.trans ?_⟩
    have e1 : 0 ≤ N q * Pstar A / A ^ q := div_nonneg (mul_nonneg (hN q) hP0.le) (by positivity)
    calc (1 + N₃ * A) * (N q * Pstar A / A ^ q) + Pstar A ^ (-(3 : ℝ)) * (N q * Pstar A / A ^ q)
        ≤ (1 + N₃ * A) * (N q * Pstar A / A ^ q) + 1 * (N q * Pstar A / A ^ q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hP3' e1)
      _ = (2 + N₃ * A) * N q * Pstar A / A ^ q := by ring
      _ ≤ N' q * Pstar A / A ^ q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hNN' q) hP0.le) (by positivity)

/-- The compatibility identity for a restricted pair of kernels. -/
lemma le_poly {C₁ C₂ KN x : ℝ} {D₁ D₂ : ℕ} (hx : 1 ≤ x) (h0 : 0 ≤ C₁ * KN) (h : C₁ * KN ≤ C₂) (hD : D₁ ≤ D₂) :
    C₁ * (KN * x ^ D₁) ≤ C₂ * x ^ D₂ := by
  rw [← mul_assoc]
  exact mul_le_mul h (pow_le_pow_right₀ hx hD) (by positivity) (h0.trans h)

set_option maxHeartbeats 3000000 in
/-- **The moments of the actual frozen kernels.** For fixed `H ≥ 6`, `J ≥ 0`, rate constants `c₁ ≤ c₂` and every `ν < 1` with
`ν⁻¹` close to `1`: for every source cut `K_g` and all large profiles, at every rate `ϖ ≥ 2a`, `c₁P ≤ ϖ ≤ c₂P`,
* the reduced and the full artificial filtered kernels `K_s` into `𝒴 = Y₀ × ℂ²` have the moments `YMoments`;
* their field components `K_s^W` have the moments `XMoments`;
* for every multiplier `w` with `|w| ≤ K(1 + a)^m√E + P^{-3}` the boosted observations, in which `a^{-1/4}√E W_u` is replaced by
  `w W_u`, have the moments `YMoments`. -/
theorem frozen_kernels {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {M H J c₁ c₂ : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M) (hH6 : 6 ≤ H)
    (hJ0 : 0 ≤ J) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ → ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
      ∀ {Kg K_up m_up : ℝ}, 0 ≤ Kg → 0 ≤ K_up → ∃ (c : ℝ) (Cq : ℕ → ℝ) (Dk : ℕ) (β₀ : ℝ), 0 < c ∧ (∀ q, 0 < Cq q) ∧
        ∀ β ≥ β₀, 1 ≤ Actual.famA K K' ν β ∧ 2 * Actual.famA K K' ν β ≤ Pstar (Actual.famA K K' ν β) ∧
          ∀ ϖ : ℝ, 2 * Actual.famA K K' ν β ≤ ϖ → c₁ * Pstar (Actual.famA K K' ν β) ≤ ϖ →
            ϖ ≤ c₂ * Pstar (Actual.famA K K' ν β) →
            YMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk) (Kord K K' ν β M ω ϖ) ∧
            YMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk) (KordFull K K' ν β M ω ϖ) ∧
            XMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk) (KW K K' ν β M ω ϖ) ∧
            XMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk) (KWFull K K' ν β M ω ϖ) ∧
            ∀ {w : ℝ → ℝ} {Kw : ℝ} (hwm : Measurable w) (hKw : 0 ≤ Kw) (hwb : ∀ x, |w x| ≤ Kw),
              (∀ x, |w x| ≤ K_up * (1 + Actual.famA K K' ν β) ^ m_up * √((Actual.prof K K' ν β).E x) +
                Pstar (Actual.famA K K' ν β) ^ (-(3 : ℝ))) →
              YMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk)
                (fun τ => boostK (mulOp w hwm hKw hwb) (Kord K K' ν β M ω ϖ τ) (KW K K' ν β M ω ϖ τ)) ∧
              YMoments H J Kg c (burnOp K K' ν β) (fun q => Cq q * (1 + Actual.famA K K' ν β) ^ Dk)
                (fun τ => boostK (mulOp w hwm hKw hwb) (KordFull K K' ν β M ω ϖ τ) (KWFull K K' ν β M ω ϖ τ)) := by
  obtain ⟨ε₁, hε₁, hfil⟩ := filtered_of_pointwise hF (Kg := 100) hM0 hH6 hJ0 (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε₂, hε₂, hamb⟩ := ambientkernelv4_theorem_actual hF (Kg := 100) hM0 hH6 hJ0 (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε₃, hε₃, hfld⟩ := ordinarykernelv4_field_actual hF (H := H) (J := J) (Kg := 100) hM0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε₄, hε₄, hord⟩ := ordinarykernelv4_theorem_actual hF hM0 hc₁ hc₁₂ hω hωs hd₀
  obtain ⟨ε₅, hε₅, hfuel⟩ := mord_fuel hF hM0 hω hωs hd₀
  refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (min ε₅ 1)), by simp only [lt_min_iff]; exact ⟨⟨hε₁, hε₂⟩, ⟨hε₃, hε₄⟩, hε₅, one_pos⟩,
    fun {ν} hL1 hL2 => ?_⟩
  have hL : ν⁻¹ < 1 + ε₁ ∧ ν⁻¹ < 1 + ε₂ ∧ ν⁻¹ < 1 + ε₃ ∧ ν⁻¹ < 1 + ε₄ ∧ ν⁻¹ < 1 + ε₅ ∧ ν⁻¹ < 2 := by
    have h1 : ν⁻¹ - 1 < min (min ε₁ ε₂) (min (min ε₃ ε₄) (min ε₅ 1)) := by linarith
    simp only [lt_min_iff] at h1
    obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := h1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
  have hν0 : 0 < ν := inv_pos.mp (by linarith)
  have hν2 : ν < 1 := by
    rw [lt_inv_comm₀ one_pos hν0, inv_one] at hL1; exact hL1
  have hν1 : 1 / 2 ≤ ν := by
    rw [inv_lt_comm₀ hν0 two_pos] at l6; linarith
  refine ⟨hν1, hν2, fun {Kg K_up m_up} hKg hKup => ?_⟩
  obtain ⟨d₁, KN₁, DN₁, C₁, β₁, hd₁, hKN₁, hC₁, hfam₁⟩ := hfil hL1 l1 (K_up := 1) (m_up := 0) zero_le_one
  obtain ⟨d₂, KN₂, DN₂, C₂, β₂, hd₂, hKN₂, hC₂, hfam₂⟩ := hfil hL1 l1 (K_up := K_up) (m_up := m_up) hKup
  obtain ⟨d₃, KN₃, DN₃, C₃, β₃, hd₃, hKN₃, hC₃, hfam₃⟩ := hamb hL1 l2
  obtain ⟨b₄, hb₄, -, hfld'⟩ := hfld hL1 l3
  obtain ⟨KN₄, DN₄, C₄, β₄, hKN₄, hC₄, hfam₄⟩ := hfld' (c := b₄ / 2) (by linarith) (by linarith)
  obtain ⟨b₅, hb₅, -, hord'⟩ := hord hL1 l4
  obtain ⟨KN₅, DN₅, Cpt₅, C₅, β₅, hKN₅, -, hC₅, hfam₅⟩ := hord' (c := b₅ / 2) (by linarith) (by linarith)
  obtain ⟨β₆, hfam₆⟩ := hfuel hL1 l5 hν1 hν2
  obtain ⟨β₇, hfam₇⟩ := family_E_lower_for_split hF hν1 hν2 hH6 hKg
  -- constants
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min d₁ d₂) (min d₃ (min (b₄ / 2) (b₅ / 2))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]; simp only [lt_min_iff]; exact ⟨⟨hd₁, hd₂⟩, hd₃, by linarith, by linarith⟩
  have hcle : c ≤ d₁ ∧ c ≤ d₂ ∧ c ≤ d₃ ∧ c ≤ b₄ / 2 ∧ c ≤ b₅ / 2 := by
    have h1 : c ≤ min (min d₁ d₂) (min d₃ (min (b₄ / 2) (b₅ / 2))) := hc.le
    simp only [le_min_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hcle
  obtain ⟨Du, hDu⟩ : ∃ Du : ℕ, Du = ⌈max m_up 0⌉₊ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℕ → ℝ, C₀ = fun q => C₁ q * KN₁ + C₂ q * KN₂ + C₃ q * KN₃ + C₄ q * KN₄ + C₅ q * KN₅ := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℕ, D₀ = DN₁ + DN₂ + DN₃ + DN₄ + DN₅ := ⟨_, rfl⟩
  have p1 : ∀ q, 0 < C₁ q * KN₁ := fun q => mul_pos (hC₁ q) (by linarith)
  have p2 : ∀ q, 0 < C₂ q * KN₂ := fun q => mul_pos (hC₂ q) (by linarith)
  have p3 : ∀ q, 0 < C₃ q * KN₃ := fun q => mul_pos (hC₃ q) (by linarith)
  have p4 : ∀ q, 0 < C₄ q * KN₄ := fun q => mul_pos (hC₄ q) (by linarith)
  have p5 : ∀ q, 0 < C₅ q * KN₅ := fun q => mul_pos (hC₅ q) (by linarith)
  have hC₀0 : ∀ q, 0 < C₀ q := fun q => by
    rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]
  refine ⟨c, fun q => 64 * ((3 + K_up) * C₀ q), D₀ + Du + 1, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) β₇), hc0,
    fun q => by have := hC₀0 q; positivity, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7⟩ := hβ
  obtain ⟨u1, u2, u3, u4, ha1, hP1, h2aP, hf1⟩ := hfam₁ β g1
  obtain ⟨v1, v2, v3, v4, -, -, -, hf2⟩ := hfam₂ β g2
  obtain ⟨-, -, -, -, -, hf3⟩ := hfam₃ β g3
  obtain ⟨ha0, -, -, -, -, hf4⟩ := hfam₄ β g4
  obtain ⟨-, -, -, -, -, hf5⟩ := hfam₅ β g5
  have hf6 := hfam₆ β g6
  have hf7 := hfam₇ β g7
  refine ⟨ha1, h2aP, fun ϖ hϖ1 hϖ2 hϖ3 => ?_⟩
  -- the bound of all constants
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + Actual.famA K K' ν β := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hxx : Actual.famA K K' ν β + 1 = x := by rw [hx]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, N = fun q => C₀ q * x ^ D₀ := ⟨_, rfl⟩
  have hN0 : ∀ q, 0 ≤ N q := fun q => by rw [hN]; dsimp only; have := hC₀0 q; positivity
  have b1 : ∀ q, C₁ q * (KN₁ * (Actual.famA K K' ν β + 1) ^ DN₁) ≤ N q := fun q => by
    rw [hxx, hN]
    exact le_poly hx1 (p1 q).le (by rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]) (by rw [hD₀]; omega)
  have b2 : ∀ q, C₂ q * (KN₂ * (Actual.famA K K' ν β + 1) ^ DN₂) ≤ N q := fun q => by
    rw [hxx, hN]
    exact le_poly hx1 (p2 q).le (by rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]) (by rw [hD₀]; omega)
  have b3 : ∀ q, C₃ q * (KN₃ * (Actual.famA K K' ν β + 1) ^ DN₃) ≤ N q := fun q => by
    rw [hxx, hN]
    exact le_poly hx1 (p3 q).le (by rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]) (by rw [hD₀]; omega)
  have b4 : ∀ q, C₄ q * (KN₄ * (Actual.famA K K' ν β + 1) ^ DN₄) ≤ N q := fun q => by
    rw [hxx, hN]
    exact le_poly hx1 (p4 q).le (by rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]) (by rw [hD₀]; omega)
  have b5 : ∀ q, C₅ q * (KN₅ * (Actual.famA K K' ν β + 1) ^ DN₅) ≤ N q := fun q => by
    rw [hxx, hN]
    exact le_poly hx1 (p5 q).le (by rw [hC₀]; dsimp only; linarith [p1 q, p2 q, p3 q, p4 q, p5 q]) (by rw [hD₀]; omega)
  have hP0 : 0 < Actual.famP K K' ν β := lt_of_lt_of_le one_pos hP1
  -- the kernels
  obtain ⟨-, -, -, -, -, -, wi1, wi2, wi3, wi4, -, hm3⟩ := hf3 ϖ hϖ1 hϖ2 hϖ3
  obtain ⟨-, -, ki1, ki2, -, hm4⟩ := hf4 ϖ hϖ1 hϖ2 hϖ3
  obtain ⟨oi1, -, oi2, -, -, hm5⟩ := hf5 ϖ hϖ1 hϖ2 hϖ3
  have hcompR := kernel_fuel_compat ha0 (Actual.prof K K' ν β) oi1 ki1 fun η g => (hf6 ϖ η g).1
  have hcompF := kernel_fuel_compat ha0 (Actual.prof K K' ν β) oi2 ki2 fun η g => (hf6 ϖ η g).2
  have r1 : ∀ τ, KprepRate K K' ν β M H J 100 ω ϖ τ = (Kord K K' ν β M ω ϖ τ).comp (embG K K' ν β H J 100) :=
    fun τ => invF_comp_right oi1 _ τ
  have r2 : ∀ τ, KprepFull K K' ν β M H J 100 ω ϖ τ = (KordFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J 100) :=
    fun τ => invF_comp_right oi2 _ τ
  have r3 : ∀ τ, KburnRate K K' ν β M ω ϖ τ = (Kord K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) :=
    fun τ => invF_comp_right oi1 _ τ
  have r4 : ∀ τ, KburnFull K K' ν β M ω ϖ τ = (KordFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) :=
    fun τ => invF_comp_right oi2 _ τ
  have r5 : ∀ τ, Wprep K K' ν β M H J 100 ω ϖ τ = (KW K K' ν β M ω ϖ τ).comp (embG K K' ν β H J 100) :=
    fun τ => invF_comp_right ki1 _ τ
  have r6 : ∀ τ, WprepFull K K' ν β M H J 100 ω ϖ τ = (KWFull K K' ν β M ω ϖ τ).comp (embG K K' ν β H J 100) :=
    fun τ => invF_comp_right ki2 _ τ
  have r7 : ∀ τ, Wburn K K' ν β M ω ϖ τ = (KW K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) :=
    fun τ => invF_comp_right ki1 _ τ
  have r8 : ∀ τ, WburnFull K K' ν β M ω ϖ τ = (KWFull K K' ν β M ω ϖ τ).comp (burnOp K K' ν β) :=
    fun τ => invF_comp_right ki2 _ τ
  obtain ⟨Pr, hPr⟩ : ∃ Pr : CoupledProfile, Pr = Actual.prof K K' ν β := ⟨_, rfl⟩
  have ha0' : 0 ≤ Actual.famA K K' ν β := by linarith
  -- the ordinary moments
  have hoR : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖Kord K K' ν β M ω ϖ τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖Kord K K' ν β M ω ϖ τ‖ ≤
        N q * Actual.famP K K' ν β / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨u1, -, -, -, u5, -, -, -⟩ := (hm5 q)
    refine mom_dom ha0' k5 oi1.1.aestronglyMeasurable.norm (fun τ => norm_nonneg _) (fun τ => le_rfl) ⟨u1, u5.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (b5 q) hP0.le) (by positivity)
  have hoF : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KordFull K K' ν β M ω ϖ τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KordFull K K' ν β M ω ϖ τ‖ ≤
        N q * Actual.famP K K' ν β / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨-, -, u3, -, -, -, u7, -⟩ := (hm5 q)
    refine mom_dom ha0' k5 oi2.1.aestronglyMeasurable.norm (fun τ => norm_nonneg _) (fun τ => le_rfl) ⟨u3, u7.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (b5 q) hP0.le) (by positivity)
  have hoWR : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KW K K' ν β M ω ϖ τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KW K K' ν β M ω ϖ τ‖ ≤
        N q * Actual.famP K K' ν β / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨u1, -, -, -, -, -, u7, -⟩ := (hm4 q)
    refine mom_dom ha0' k4 ki1.1.aestronglyMeasurable.norm (fun τ => norm_nonneg _) (fun τ => le_rfl) ⟨u1, u7.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (b4 q) hP0.le) (by positivity)
  have hoWF : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KWFull K K' ν β M ω ϖ τ‖) ∧
      ∫ τ, |τ| ^ q * Real.exp (c * Actual.famA K K' ν β * |τ|) * ‖KWFull K K' ν β M ω ϖ τ‖ ≤
        N q * Actual.famP K K' ν β / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨-, u2, -, -, -, -, -, u8, -⟩ := (hm4 q)
    refine mom_dom ha0' k4 ki2.1.aestronglyMeasurable.norm (fun τ => norm_nonneg _) (fun τ => le_rfl) ⟨u2, u8.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (b4 q) hP0.le) (by positivity)
  -- the field kernels
  have hsumR : ∀ q, (∫ τ, |τ| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |τ|) * ‖Wprep K K' ν β M H J 100 ω ϖ τ‖) ≤
        N q / Actual.famA K K' ν β ^ q ∧
      (∫ τ, |τ| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |τ|) * ‖Wburn K K' ν β M ω ϖ τ‖) ≤
        N q / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨-, -, -, -, -, -, i1, i2, -, -, -, -, -, -, -, j1, -⟩ := hm3 q
    have e : (fun t => |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) *
          (‖Wprep K K' ν β M H J 100 ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖)) =
        fun t => |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖Wprep K K' ν β M H J 100 ω ϖ t‖ +
          |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [e, integral_add i1 i2] at j1
    have n1 : 0 ≤ ∫ t, |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖Wprep K K' ν β M H J 100 ω ϖ t‖ :=
      integral_nonneg fun t => by positivity
    have n2 : 0 ≤ ∫ t, |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ :=
      integral_nonneg fun t => by positivity
    have n3 := div_le_div_of_nonneg_right (b3 q) (by positivity : 0 ≤ Actual.famA K K' ν β ^ q)
    constructor <;> linarith
  have hsumF : ∀ q, (∫ τ, |τ| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |τ|) * ‖WprepFull K K' ν β M H J 100 ω ϖ τ‖) ≤
        N q / Actual.famA K K' ν β ^ q ∧
      (∫ τ, |τ| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |τ|) * ‖WburnFull K K' ν β M ω ϖ τ‖) ≤
        N q / Actual.famA K K' ν β ^ q := fun q => by
    obtain ⟨-, -, -, -, -, -, -, -, i1, i2, -, -, -, -, -, -, j1⟩ := hm3 q
    have e : (fun t => |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) *
          (‖WprepFull K K' ν β M H J 100 ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖)) =
        fun t => |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖WprepFull K K' ν β M H J 100 ω ϖ t‖ +
          |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [e, integral_add i1 i2] at j1
    have n1 : 0 ≤ ∫ t, |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖WprepFull K K' ν β M H J 100 ω ϖ t‖ :=
      integral_nonneg fun t => by positivity
    have n2 : 0 ≤ ∫ t, |t| ^ q * Real.exp (d₃ * Actual.famA K K' ν β * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ :=
      integral_nonneg fun t => by positivity
    have n3 := div_le_div_of_nonneg_right (b3 q) (by positivity : 0 ≤ Actual.famA K K' ν β ^ q)
    constructor <;> linarith
  have hXR : XMoments H J 100 c (burnOp K K' ν β) N (KW K K' ν β M ω ϖ) := by
    refine ⟨ki1.1.aestronglyMeasurable, fun q => ?_, fun q => ?_, hoWR⟩
    · obtain ⟨-, -, -, -, -, -, i1, -⟩ := hm3 q
      exact mom_dom ha0' k3 (comp_meas ki1.1.aestronglyMeasurable (embG K K' ν β H J 100)) (fun τ => norm_nonneg _)
        (fun τ => le_of_eq (congrArg norm (r5 τ).symm)) ⟨i1, (hsumR q).1⟩
    · obtain ⟨-, -, -, -, -, -, -, i2, -⟩ := hm3 q
      exact mom_dom ha0' k3 (comp_meas ki1.1.aestronglyMeasurable (burnOp K K' ν β)) (fun τ => norm_nonneg _)
        (fun τ => le_of_eq (congrArg norm (r7 τ).symm)) ⟨i2, (hsumR q).2⟩
  have hXF : XMoments H J 100 c (burnOp K K' ν β) N (KWFull K K' ν β M ω ϖ) := by
    refine ⟨ki2.1.aestronglyMeasurable, fun q => ?_, fun q => ?_, hoWF⟩
    · obtain ⟨-, -, -, -, -, -, -, -, i1, -⟩ := hm3 q
      exact mom_dom ha0' k3 (comp_meas ki2.1.aestronglyMeasurable (embG K K' ν β H J 100)) (fun τ => norm_nonneg _)
        (fun τ => le_of_eq (congrArg norm (r6 τ).symm)) ⟨i1, (hsumF q).1⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, i2, -⟩ := hm3 q
      exact mom_dom ha0' k3 (comp_meas ki2.1.aestronglyMeasurable (burnOp K K' ν β)) (fun τ => norm_nonneg _)
        (fun τ => le_of_eq (congrArg norm (r8 τ).symm)) ⟨i2, (hsumF q).2⟩
  -- the kernels into `𝒴`
  have hsEm : Measurable fun x => √((Actual.prof K K' ν β).E x) := (Actual.prof K K' ν β).hE.sqrt
  have hsEb : ∀ x, |√((Actual.prof K K' ν β).E x)| ≤ √(Actual.prof K K' ν β).KE := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt ((Actual.prof K K' ν β).hEb x)
  have hsup : ∀ x, |√((Actual.prof K K' ν β).E x)| ≤ 1 * (1 + Actual.famA K K' ν β) ^ (0 : ℝ) *
      √((Actual.prof K K' ν β).E x) + Actual.famP K K' ν β ^ (-(3 : ℝ)) := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_zero, one_mul, one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hP0.le _)
  have hq1 := ((hf1 hsEm (Real.sqrt_nonneg _) hsEb hsup).2.1 ϖ hϖ1 hϖ2 hϖ3).2
  have hopE := prof_SE_eq_mulOp (a := Actual.famA K K' ν β) (Actual.prof K K' ν β)
  rw [← hopE] at hq1
  have hd1 : ∀ q : ℕ, 0 ≤ Actual.famP K K' ν β * Actual.famA K K' ν β ^ q := fun q => by positivity
  have hd2 : ∀ q : ℕ, 0 ≤ Actual.famA K K' ν β ^ q := fun q => by positivity
  have hYR : YMoments H J 100 c (burnOp K K' ν β) N (Kord K K' ν β M ω ϖ) := by
    refine YMoments.of_boost (Actual.prof K K' ν β) ha1 k1 oi1.1.aestronglyMeasurable hcompR (fun q => ?_) (fun q => ?_) hoR
    · obtain ⟨i1, j1, -⟩ := hq1 q
      exact mom_congr (fun τ => by rw [r1, r5]; rfl) (div_le_div_of_nonneg_right (b1 q) (hd1 q)) ⟨i1, j1⟩
    · obtain ⟨-, -, -, -, i1, j1, -⟩ := hq1 q
      exact mom_congr (fun τ => by rw [r3, r7]; rfl) (div_le_div_of_nonneg_right (b1 q) (hd2 q)) ⟨i1, j1⟩
  have hYF : YMoments H J 100 c (burnOp K K' ν β) N (KordFull K K' ν β M ω ϖ) := by
    refine YMoments.of_boost (Actual.prof K K' ν β) ha1 k1 oi2.1.aestronglyMeasurable hcompF (fun q => ?_) (fun q => ?_) hoF
    · obtain ⟨-, -, i1, j1, -⟩ := hq1 q
      exact mom_congr (fun τ => by rw [r2, r6]; rfl) (div_le_div_of_nonneg_right (b1 q) (hd1 q)) ⟨i1, j1⟩
    · obtain ⟨-, -, -, -, -, -, i1, j1⟩ := hq1 q
      exact mom_congr (fun τ => by rw [r4, r8]; rfl) (div_le_div_of_nonneg_right (b1 q) (hd2 q)) ⟨i1, j1⟩
  -- all cuts, and the boosted kernels
  have hcutY : ∀ {Ks : ℝ → X2Space (Actual.famA K K' ν β) →L[ℂ] YSpace (Actual.famA K K' ν β) (Actual.famP K K' ν β) M}
      {N' : ℕ → ℝ}, (∀ q, 0 ≤ N' q) → (∀ q, N' q ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1)) →
      YMoments H J 100 c (burnOp K K' ν β) N' Ks →
      YMoments H J Kg c (burnOp K K' ν β) (fun q => 64 * ((3 + K_up) * C₀ q) * (1 + Actual.famA K K' ν β) ^ (D₀ + Du + 1)) Ks :=
    fun {Ks N'} h1 h2 h3 => by
      have h4 := YMoments.cut ha1 h1 h3 hν1 hKg hf7
      rw [← hx]
      refine h4.mono ha0' le_rfl (fun q => div_le_div_of_nonneg_right (by linarith [h2 q]) (hd1 q))
        (fun q => div_le_div_of_nonneg_right (by linarith [h2 q]) (hd2 q))
        fun q => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [h2 q]) hP0.le) (hd2 q)
  have hcutX : ∀ {Ks : ℝ → X2Space (Actual.famA K K' ν β) →L[ℂ] X2Space (Actual.famA K K' ν β)}
      {N' : ℕ → ℝ}, (∀ q, 0 ≤ N' q) → (∀ q, N' q ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1)) →
      XMoments H J 100 c (burnOp K K' ν β) N' Ks →
      XMoments H J Kg c (burnOp K K' ν β) (fun q => 64 * ((3 + K_up) * C₀ q) * (1 + Actual.famA K K' ν β) ^ (D₀ + Du + 1)) Ks :=
    fun {Ks N'} h1 h2 h3 => by
      have h4 := XMoments.cut ha1 h1 h3 hν1 hKg hf7
      rw [← hx]
      refine h4.mono ha0' le_rfl (fun q => div_le_div_of_nonneg_right (by linarith [h2 q]) (hd2 q))
        (fun q => div_le_div_of_nonneg_right (by linarith [h2 q]) (hd2 q))
        fun q => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [h2 q]) hP0.le) (hd2 q)
  have hNle : ∀ q, N q ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1) := fun q => by
    have h1 := hC₀0 q
    have h2 : x ^ D₀ ≤ x ^ (D₀ + Du + 1) := pow_le_pow_right₀ hx1 (by omega)
    rw [hN]; dsimp only
    calc C₀ q * x ^ D₀ ≤ C₀ q * x ^ (D₀ + Du + 1) := mul_le_mul_of_nonneg_left h2 h1.le
      _ ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
  refine ⟨hcutY hN0 hNle hYR, hcutY hN0 hNle hYF, hcutX hN0 hNle hXR, hcutX hN0 hNle hXF,
    fun {w Kw} hwm hKw hwb hup => ?_⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = K_up * (1 + Actual.famA K K' ν β) ^ m_up := ⟨_, rfl⟩
  have hN₃0 : 0 ≤ N₃ := by rw [hN₃]; positivity
  have hN₃1 : N₃ ≤ K_up * x ^ Du := by
    rw [hN₃, ← hx]
    refine mul_le_mul_of_nonneg_left ?_ hKup
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [hDu]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hNN' : ∀ q, (2 + N₃ * Actual.famA K K' ν β) * N q ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1) := fun q => by
    have h1 := hC₀0 q
    have h2 : N₃ * Actual.famA K K' ν β ≤ K_up * x ^ (Du + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul hN₃1 (by linarith) ha0' (by positivity)
    have h3 : 1 ≤ x ^ (Du + 1) := one_le_pow₀ hx1
    have h4 : 2 + N₃ * Actual.famA K K' ν β ≤ (3 + K_up) * x ^ (Du + 1) := by nlinarith
    rw [hN]; dsimp only
    calc (2 + N₃ * Actual.famA K K' ν β) * (C₀ q * x ^ D₀)
        ≤ ((3 + K_up) * x ^ (Du + 1)) * (C₀ q * x ^ D₀) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [add_assoc, pow_add]; ring
  have hN'0 : ∀ q, 0 ≤ (3 + K_up) * C₀ q * x ^ (D₀ + Du + 1) := fun q => (hN0 q).trans (hNle q)
  have hup' : ∀ y, |w y| ≤ N₃ * √((Actual.prof K K' ν β).E y) + Pstar (Actual.famA K K' ν β) ^ (-(3 : ℝ)) := fun y => by
    rw [hN₃]; exact hup y
  have hq2 := ((hf2 hwm hKw hwb hup).2.1 ϖ hϖ1 hϖ2 hϖ3).2
  constructor
  · refine hcutY hN'0 (fun q => le_rfl) ?_
    refine YMoments.boost (Actual.prof K K' ν β) ha1 hP1 k2 oi1.1.aestronglyMeasurable ki1.1.aestronglyMeasurable hcompR hN₃0
      hwm hKw hwb hup' hN0 hNle hNN' (fun q => ?_) (fun q => ?_) hoR hoWR
    · obtain ⟨i1, j1, -⟩ := hq2 q
      exact mom_congr (fun τ => by rw [r1, r5]; rfl) (div_le_div_of_nonneg_right (b2 q) (hd1 q)) ⟨i1, j1⟩
    · obtain ⟨-, -, -, -, i1, j1, -⟩ := hq2 q
      exact mom_congr (fun τ => by rw [r3, r7]; rfl) (div_le_div_of_nonneg_right (b2 q) (hd2 q)) ⟨i1, j1⟩
  · refine hcutY hN'0 (fun q => le_rfl) ?_
    refine YMoments.boost (Actual.prof K K' ν β) ha1 hP1 k2 oi2.1.aestronglyMeasurable ki2.1.aestronglyMeasurable hcompF hN₃0
      hwm hKw hwb hup' hN0 hNle hNN' (fun q => ?_) (fun q => ?_) hoF hoWF
    · obtain ⟨-, -, i1, j1, -⟩ := hq2 q
      exact mom_congr (fun τ => by rw [r2, r6]; rfl) (div_le_div_of_nonneg_right (b2 q) (hd1 q)) ⟨i1, j1⟩
    · obtain ⟨-, -, -, -, -, -, i1, j1⟩ := hq2 q
      exact mom_congr (fun τ => by rw [r4, r8]; rfl) (div_le_div_of_nonneg_right (b2 q) (hd2 q)) ⟨i1, j1⟩

end ThermoBlowup.Conv
