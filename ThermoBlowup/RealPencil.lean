/-
Copyright (c) 2026. All rights reserved.

# Complex conjugation and the real pencil (reality in Theorem `lowv4:theorem`)

Complex conjugation `J` of functions is an additive involution of `L²(m)` with `J(cf) = c̄Jf`. The
Hermite functions are real, so `J` conjugates Hermite coefficients; hence `J` preserves the Hermite
domain and commutes with the thermal generator `A`, with the fuel operator `T = Λ𝒜₁ + V` (the
drift matrix `Λ` and `V` are real) and with the real multipliers. Consequently a resolvent family
satisfies `R(z̄) = J R(z) J`, the non-eigenvalues are conjugation invariant, and the Schur family
satisfies `S_{z̄} = J S_z J`: `I - S_{z̄}` is invertible exactly when `I - S_z` is ("complex
conjugation preserves the pencil").
-/
import ThermoBlowup.CoupledBlock
import ThermoBlowup.RieszProj

open MeasureTheory Set Filter Topology Complex
open scoped InnerProductSpace ComplexConjugate

namespace ThermoBlowup

section LpConj

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma memLp_conj {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ := by
  have : (fun x => conj (f x)) = (starRingEnd ℂ) ∘ f := rfl
  rw [this]
  exact (memLp_congr_norm (hf.aestronglyMeasurable.star) hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by simp)).mpr hf

/-- Complex conjugation on `L²`. -/
noncomputable def lpConj (f : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp_conj (Lp.memLp f)).toLp _

lemma lpConj_ae (f : Lp ℂ 2 μ) : lpConj f =ᵐ[μ] fun x => conj (f x) := MemLp.coeFn_toLp _

lemma lpConj_lpConj (f : Lp ℂ 2 μ) : lpConj (lpConj f) = f := by
  apply Lp.ext
  filter_upwards [lpConj_ae (lpConj f), lpConj_ae f] with x h1 h2
  rw [h1, h2, conj_conj]

lemma lpConj_add (f g : Lp ℂ 2 μ) : lpConj (f + g) = lpConj f + lpConj g := by
  apply Lp.ext
  filter_upwards [lpConj_ae (f + g), Lp.coeFn_add (lpConj f) (lpConj g), lpConj_ae f, lpConj_ae g,
    Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]

lemma lpConj_smul (c : ℂ) (f : Lp ℂ 2 μ) : lpConj (c • f) = conj c • lpConj f := by
  apply Lp.ext
  filter_upwards [lpConj_ae (c • f), Lp.coeFn_smul (conj c) (lpConj f), lpConj_ae f,
    Lp.coeFn_smul c f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

lemma lpConj_zero : lpConj (0 : Lp ℂ 2 μ) = 0 := by
  have h := lpConj_add (0 : Lp ℂ 2 μ) 0
  rw [add_zero] at h
  have : lpConj (0 : Lp ℂ 2 μ) + lpConj 0 - lpConj 0 = lpConj 0 - lpConj 0 := by rw [← h]
  simpa using this

lemma lpConj_sub (f g : Lp ℂ 2 μ) : lpConj (f - g) = lpConj f - lpConj g := by
  have h := lpConj_add (f - g) g
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma lpConj_bijective : Function.Bijective (lpConj (μ := μ)) :=
  Function.Involutive.bijective lpConj_lpConj

/-- `J` as an additive map. -/
noncomputable def lpConjAdd : Lp ℂ 2 μ →+ Lp ℂ 2 μ where
  toFun := lpConj
  map_zero' := lpConj_zero
  map_add' := lpConj_add

end LpConj

/-! ### Conjugation of resolvents -/

section ResolventConj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **`R(z̄) = J R(z) J`** for a conjugation `J` commuting with `T`. -/
theorem resolvent_conj (H : IsResolventOn T U R) (J : E → E) (hJadd : ∀ x y, J (x + y) = J x + J y)
    (hJsmul : ∀ (c : ℂ) x, J (c • x) = conj c • J x) (hJJ : ∀ x, J (J x) = x)
    (hJD : ∀ u : D, J u ∈ D) (hJT : ∀ u : D, T ⟨J u, hJD u⟩ = J (T u))
    {z : ℂ} (hz : z ∈ U) (hz' : conj z ∈ U) (g : E) : R (conj z) g = J (R z (J g)) := by
  have hJsub : ∀ x y, J (x - y) = J x - J y := by
    intro x y
    have h := hJadd (x - y) y
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  set w : D := ⟨R z (J g), H.mem z hz (J g)⟩ with hw
  have h1 : z • (w : E) - T w = J g := H.right z hz (J g)
  have h2 : conj z • (J w : E) - T ⟨J w, hJD w⟩ = g := by
    rw [hJT, ← hJsmul, ← hJsub, h1, hJJ]
  have h3 := H.left (conj z) hz' ⟨J w, hJD w⟩
  rw [h2] at h3
  exact h3

/-- **The non-eigenvalues are conjugation invariant.** -/
theorem nonEig_conj (J : E → E) (hJsmul : ∀ (c : ℂ) x, J (c • x) = conj c • J x)
    (hJJ : ∀ x, J (J x) = x) (hJ0 : J 0 = 0) (hJD : ∀ u : D, J u ∈ D)
    (hJT : ∀ u : D, T ⟨J u, hJD u⟩ = J (T u)) {z : ℂ} (hz : z ∈ nonEig T) :
    conj z ∈ nonEig T := by
  intro u hu
  have h := hz ⟨J u, hJD u⟩ (by rw [hJT, hu, hJsmul, conj_conj])
  have : (u : E) = J (J u) := (hJJ u).symm
  rw [this]
  simp only at h
  rw [h, hJ0]

/-- **Conjugating by an involution preserves invertibility**: if `B = JAJ` pointwise for an
involution `J`, then `B` is invertible iff `A` is. -/
theorem isUnit_iff_of_conj (J : E → E) (hJJ : ∀ x, J (J x) = x) {A B : E →L[ℂ] E}
    (hAB : ∀ x, B x = J (A (J x))) : IsUnit B ↔ IsUnit A := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  have hJb : Function.Bijective J := Function.bijective_iff_has_inverse.mpr ⟨J, hJJ, hJJ⟩
  have hB : (B : E → E) = J ∘ A ∘ J := funext hAB
  have hA : (A : E → E) = J ∘ B ∘ J := funext fun x => by
    simp only [Function.comp_apply, hAB, hJJ]
  constructor
  · intro hb; rw [hA]; exact hJb.comp (hb.comp hJb)
  · intro ha; rw [hB]; exact hJb.comp (ha.comp hJb)

end ResolventConj


/-! ### The Hermite realization is real -/

section Hermite

variable {a : ℝ} (ha : 0 < a)

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-- **`J` conjugates the Hermite coefficients** (the Hermite functions are real). -/
lemma repr_lpConj (f : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (lpConj f) : ℕ → ℂ) n = conj (((hermiteBasis ha).repr f : ℕ → ℂ) n) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hermiteBasis_apply ha n, lpConj_ae f] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
  simp only [RCLike.star_def, Complex.conj_ofReal, map_mul, conj_conj]

/-- Coefficientwise conjugation on `ℓ²`. -/
noncomputable def l2Conj (y : ℓ²) : ℓ² :=
  ⟨fun n => conj ((y : ℕ → ℂ) n), by
    have h := (memℓp_norm_iff (E := fun _ : ℕ => ℂ)).mpr y.2
    refine memℓp_norm_iff.mp ?_
    convert h using 2 with n
    simp⟩

lemma l2Conj_apply (y : ℓ²) (n : ℕ) : (l2Conj y : ℕ → ℂ) n = conj ((y : ℕ → ℂ) n) := rfl

lemma repr_lpConj' (f : 𝓗) : (hermiteBasis ha).repr (lpConj f) = l2Conj ((hermiteBasis ha).repr f) := by
  apply lp.ext; funext n; rw [repr_lpConj, l2Conj_apply]

lemma lpConj_repr_symm (y : ℓ²) :
    lpConj ((hermiteBasis ha).repr.symm y) = (hermiteBasis ha).repr.symm (l2Conj y) := by
  apply (hermiteBasis ha).repr.injective
  rw [repr_lpConj', LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- `J` preserves the Hermite domain. -/
lemma lpConj_mem_ouDomain (u : ouDomain ha) : lpConj (u : 𝓗) ∈ ouDomain ha := by
  show Memℓp (fun n : ℕ => (2 * a * n : ℂ) * ((hermiteBasis ha).repr (lpConj u) : ℕ → ℂ) n) 2
  have hu : Memℓp (fun n : ℕ => (2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n) 2 := u.2
  refine memℓp_norm_iff.mp ?_
  have h := memℓp_norm_iff.mpr hu
  convert h using 2 with n
  rw [repr_lpConj]
  simp only [norm_mul, Complex.norm_conj]

/-- **`J` commutes with the thermal generator.** -/
lemma ouGen_lpConj (u : ouDomain ha) :
    ouGen ha ⟨lpConj u, lpConj_mem_ouDomain ha u⟩ = lpConj (ouGen ha u) := by
  apply (hermiteBasis ha).repr.injective
  apply lp.ext; funext n
  rw [repr_ouGen]
  simp only [repr_lpConj, repr_ouGen, map_neg, map_mul, map_natCast, map_ofNat,
    Complex.conj_ofReal]

/-- Real multipliers commute with `J`. -/
lemma Mult.op_lpConj (M : Mult) (u : 𝓗) : M.op (lpConj u) = lpConj (M.op u) := by
  apply Lp.ext
  filter_upwards [Mult.op_ae M (lpConj u), lpConj_ae u, lpConj_ae (M.op u), Mult.op_ae M u]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, Complex.conj_ofReal]

/-- The drift matrix `Λ` is real. -/
lemma lamUnit_l2Conj {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (y : ℓ²) :
    ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (l2Conj y) =
      l2Conj (((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) y) := by
  apply lp.ext; funext n
  simp only [lamUnit_apply, l2Conj_apply, map_add, map_mul, Complex.conj_ofReal, thetaC]

/-- **`J` commutes with the fuel operator `T = Λ𝒜₁ + V`.** -/
lemma commonOp_lpConj {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm : Mult) (u : ouDomain ha) :
    commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨lpConj u, lpConj_mem_ouDomain ha u⟩ =
      lpConj (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u) := by
  have hdef : ∀ v : ouDomain ha, commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound v =
      hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) (ouGen ha v) +
        Vm.op (v : 𝓗) := fun v => rfl
  rw [hdef, hdef, lpConj_add, ← Mult.op_lpConj]
  congr 1
  rw [ouGen_lpConj, hermOp_apply, hermOp_apply, repr_lpConj', lamUnit_l2Conj,
    ← lpConj_repr_symm]

end Hermite

end ThermoBlowup
