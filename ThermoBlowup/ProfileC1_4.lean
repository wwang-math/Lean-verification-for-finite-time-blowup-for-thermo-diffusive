/-
# Lemma `hotregv4:Frechet`, Part I: explicit hot data, `𝒮`-map, and fuel fixed point

Sets up the Banach spaces `HotW` (`ω ∈ 𝒲`, norm `sup (1 + y)² |ω'(y)|`) and `HotS`
(`σ ∈ 𝒮`, norm `sup (1 + y) |σ(y)|`) from `paper.txt` lines 1515–1565, proves `C^∞` smoothness
of `P_*` and the explicit hot-edge data `(R, A, q₊, w₊)` in `q = (a, μ, λ, s)`, builds the
weighted continuous linear equivalences `hotSEquiv`, `hotWEquiv` to the snapshot's
`Ici R →ᵇ ℝ` norms, proves `IsC1LipAt` of the Riccati map `hotSMap` and large root `hotRhoRMap`,
and applies the `C^{1,1}` Banach fixed-point theorem (`ProfileC1_2.lean`) to deduce `IsC1LipAt`
of the fuel fixed point `(q, ω) ↦ σ(q, ω)` and logarithmic slope `ρ = ρ_r + σ`.
-/
import ThermoBlowup.ProfileC1_3
import ThermoBlowup.HotPhi
import ThermoBlowup.HotC1Regime

open Real Set Filter Topology Metric MeasureTheory intervalIntegral BoundedContinuousFunction
open scoped ContDiff Classical

namespace ThermoBlowup.ProfileC1

/-! ### Shift identity for integrals on `Ioi` -/

lemma integral_Ioi_comp_add_left (f : ℝ → ℝ) (c y : ℝ) :
    ∫ t in Ioi (c + y), f t = ∫ s in Ioi y, f (c + s) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self (fun s => (Ioi (c + y)).indicator f s) c]
  congr 1; ext s
  by_cases hs : s ∈ Ioi y
  · have hs' : c + s ∈ Ioi (c + y) := by simp only [mem_Ioi] at hs ⊢; linarith
    simp [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : c + s ∉ Ioi (c + y) := by simp only [mem_Ioi] at hs ⊢; linarith
    simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

/-! ### Smoothness of `P_*` and explicit hot-edge data -/

/-- `P_*` is `C^∞` on `(0, ∞)` (by induction using `P_*' = P_* (1/2 + 1/(2a)) + 1`). -/
theorem contDiffOn_Pstar : ContDiffOn ℝ (⊤ : ℕ∞) Pstar (Ioi (0 : ℝ)) := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n Pstar (Ioi (0 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun a ha => (hasDerivAt_Pstar ha).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun a ha => (hasDerivAt_Pstar ha).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hcongr : EqOn (deriv Pstar) (fun a => Pstar a * (1 / 2 + 1 / (2 * a)) + 1) (Ioi 0) :=
        fun a ha => (hasDerivAt_Pstar ha).deriv
      refine ContDiffOn.congr ?_ hcongr
      have hinv : ContDiffOn ℝ n (fun a : ℝ => 1 / (2 * a)) (Ioi 0) :=
        contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
          (fun a ha => mul_ne_zero two_ne_zero (mem_Ioi.mp ha).ne')
      exact (ih.mul (contDiffOn_const.add hinv)).add contDiffOn_const
  exact contDiffOn_infty.mpr key

lemma contDiffAt_Pstar {a : ℝ} (ha : 0 < a) : ContDiffAt ℝ (⊤ : ℕ∞) Pstar a :=
  contDiffOn_Pstar.contDiffAt (Ioi_mem_nhds ha)

/-- Finite-dimensional hot parameter vector `q = (a, μ, λ, s)`. -/
abbrev HotParam := ℝ × ℝ × ℝ × ℝ

lemma contDiffAt_hotR_param (c₀ β : ℝ) {q₀ : HotParam} (ha : 0 < q₀.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => hotR c₀ β q.1) q₀ := by
  unfold hotR
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => Pstar q.1) q₀ :=
    (contDiffAt_Pstar ha).comp q₀ contDiffAt_fst
  exact contDiffAt_const.add (contDiffAt_const.div hP (Pstar_pos ha).ne')

lemma contDiffAt_hotA_param (β : ℝ) (q₀ : HotParam) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => hotA β q.2.2.1 q.2.2.2) q₀ := by
  unfold hotA
  have hlam : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => q.2.2.1) q₀ :=
    contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => q.2.2.2) q₀ :=
    contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => q.2.2.1 * (cutZ β - q.2.2.2)) q₀ :=
    hlam.mul (contDiffAt_const.sub hs)
  exact (contDiff_innerTheta.contDiffAt).comp q₀ harg

lemma contDiffAt_hotq_param (β : ℝ) (q₀ : HotParam) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => hotq β q.2.2.1 q.2.2.2) q₀ := by
  unfold hotq
  have hlam : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => q.2.2.1) q₀ :=
    contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)
  have hA := contDiffAt_hotA_param β q₀
  exact ((hlam.pow 2).mul hA.neg.exp).div_const 2

lemma hotq_pos_of_ne {β lam s : ℝ} (hlam : lam ≠ 0) : 0 < hotq β lam s := by
  unfold hotq
  have hsq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  positivity

lemma contDiffAt_hotwp_param {ν : ℝ} (hν : 0 < ν) (β : ℝ) {q₀ : HotParam}
    (ha : 0 < q₀.1) (hlam : q₀.2.2.1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => hotwp ν q.1 β q.2.2.1 q.2.2.2) q₀ := by
  unfold hotwp
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HotParam => Pstar q.1) q₀ :=
    (contDiffAt_Pstar ha).comp q₀ contDiffAt_fst
  have hq := contDiffAt_hotq_param β q₀
  have hprod : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : HotParam => ν * Pstar q.1 ^ 2 * hotq β q.2.2.1 q.2.2.2) q₀ :=
    (contDiffAt_const.mul (hP.pow 2)).mul hq
  have hpos : 0 < ν * Pstar q₀.1 ^ 2 * hotq β q₀.2.2.1 q₀.2.2.2 :=
    mul_pos (mul_pos hν (pow_pos (Pstar_pos ha) 2)) (hotq_pos_of_ne hlam)
  exact hprod.log hpos.ne'

/-! ### Banach spaces `HotW` (`𝒲`) and `HotS` (`𝒮`), and weighted equivalences -/

/-- Weighted temperature correction space `𝒲`, identified with `ψ(y) = (1 + y)² ω'(y) ∈ BCF([0, ∞))`. -/
abbrev HotW := Ici (0 : ℝ) →ᵇ ℝ

/-- Weighted Riccati correction space `𝒮`, identified with `η(y) = (1 + y) σ(y) ∈ BCF([0, ∞))`. -/
abbrev HotS := Ici (0 : ℝ) →ᵇ ℝ

/-- Derivative `ω'(y) = ψ(max(0, y)) / (1 + max(0, y))²` of `ψ ∈ HotW`. -/
noncomputable def hotOmegaD (ψ : HotW) (y : ℝ) : ℝ :=
  ψ ⟨max 0 y, le_max_left 0 y⟩ / (1 + max 0 y) ^ 2

/-- Primitive `ω(y) = ∫_0^y ω'(t) dt` with `ω(0) = 0`. -/
noncomputable def hotOmega (ψ : HotW) (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, hotOmegaD ψ t

/-- Unweighted Riccati correction `σ(y) = η(max(0, y)) / (1 + max(0, y))` of `η ∈ HotS`. -/
noncomputable def hotSig (η : HotS) (y : ℝ) : ℝ :=
  η ⟨max 0 y, le_max_left 0 y⟩ / (1 + max 0 y)

lemma hotOmegaD_of_nonneg (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) :
    hotOmegaD ψ y = ψ ⟨y, hy⟩ / (1 + y) ^ 2 := by
  unfold hotOmegaD
  have h : (⟨max 0 y, le_max_left 0 y⟩ : Ici (0 : ℝ)) = ⟨y, hy⟩ := Subtype.ext (max_eq_right hy)
  rw [h, max_eq_right hy]

lemma hotSig_of_nonneg (η : HotS) {y : ℝ} (hy : 0 ≤ y) :
    hotSig η y = η ⟨y, hy⟩ / (1 + y) := by
  unfold hotSig
  have h : (⟨max 0 y, le_max_left 0 y⟩ : Ici (0 : ℝ)) = ⟨y, hy⟩ := Subtype.ext (max_eq_right hy)
  rw [h, max_eq_right hy]

lemma continuous_hotOmegaD (ψ : HotW) : Continuous (hotOmegaD ψ) := by
  unfold hotOmegaD
  have h1 : Continuous fun y : ℝ => (⟨max 0 y, le_max_left 0 y⟩ : Ici (0 : ℝ)) :=
    (continuous_const.max continuous_id).subtype_mk _
  exact (ψ.continuous.comp h1).div (by fun_prop : Continuous fun y : ℝ => (1 + max 0 y) ^ 2)
    fun y => (pow_pos (by linarith [le_max_left (0 : ℝ) y] : (0 : ℝ) < 1 + max 0 y) 2).ne'

lemma continuous_hotSig (η : HotS) : Continuous (hotSig η) := by
  unfold hotSig
  have h1 : Continuous fun y : ℝ => (⟨max 0 y, le_max_left 0 y⟩ : Ici (0 : ℝ)) :=
    (continuous_const.max continuous_id).subtype_mk _
  exact (η.continuous.comp h1).div (by fun_prop : Continuous fun y : ℝ => 1 + max 0 y)
    fun y => (by linarith [le_max_left (0 : ℝ) y] : (0 : ℝ) < 1 + max 0 y).ne'

lemma hasDerivAt_hotOmega (ψ : HotW) (y : ℝ) : HasDerivAt (hotOmega ψ) (hotOmegaD ψ y) y :=
  ((continuous_hotOmegaD ψ).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma continuous_hotOmega (ψ : HotW) : Continuous (hotOmega ψ) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_hotOmega ψ y).continuousAt

lemma hotOmega_zero (ψ : HotW) : hotOmega ψ 0 = 0 := by simp [hotOmega]

lemma abs_hotOmegaD_le (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) :
    |hotOmegaD ψ y| ≤ ‖ψ‖ / (1 + y) ^ 2 := by
  rw [hotOmegaD_of_nonneg ψ hy, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + y) ^ 2)]
  exact div_le_div_of_nonneg_right (ψ.norm_coe_le_norm _) (by positivity)

lemma abs_hotOmega_le (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) : |hotOmega ψ y| ≤ ‖ψ‖ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hy
    (f := hotOmegaD ψ) (g := fun t => ‖ψ‖ / (1 + t) ^ 2)
    (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact abs_hotOmegaD_le ψ ht.1.le)
    ((ContinuousOn.div continuousOn_const
      (by fun_prop : Continuous fun t : ℝ => (1 + t) ^ 2).continuousOn
      (fun t ht => by
        rw [uIcc_of_le hy] at ht
        exact pow_ne_zero 2 (by linarith [ht.1]))).intervalIntegrable)
  rw [Real.norm_eq_abs] at h1
  have hval : ∫ t in (0 : ℝ)..y, ‖ψ‖ / (1 + t) ^ 2 = ‖ψ‖ * (1 - 1 / (1 + y)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(‖ψ‖ / (1 + t)))]
    · simp only [add_zero, div_one]; ring
    · intro t ht
      rw [uIcc_of_le hy] at ht
      have ht0 : 0 < 1 + t := by linarith [ht.1]
      have h := (((hasDerivAt_id' t).const_add 1).inv ht0.ne').const_mul ‖ψ‖
      refine (h.fun_neg.congr_deriv (by field_simp [ht0.ne'])).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
    · exact (ContinuousOn.div continuousOn_const
        (by fun_prop : Continuous fun t : ℝ => (1 + t) ^ 2).continuousOn
        (fun t ht => by
          rw [uIcc_of_le hy] at ht
          exact pow_ne_zero 2 (by linarith [ht.1]))).intervalIntegrable
  rw [hval] at h1
  have h2 : 0 ≤ ‖ψ‖ * (1 / (1 + y)) := by positivity
  unfold hotOmega; nlinarith

lemma abs_hotSig_le (η : HotS) {y : ℝ} (hy : 0 ≤ y) :
    |hotSig η y| ≤ ‖η‖ / (1 + y) := by
  rw [hotSig_of_nonneg η hy, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + y)]
  exact div_le_div_of_nonneg_right (η.norm_coe_le_norm _) (by linarith)

lemma hotOmegaD_isLinear (y : ℝ) : IsLinearMap ℝ (fun ψ : HotW => hotOmegaD ψ y) :=
  ⟨fun ψ₁ ψ₂ => by unfold hotOmegaD; simp [add_div],
   fun c ψ => by unfold hotOmegaD; simp [mul_div_assoc]⟩

lemma hotOmega_isLinear (y : ℝ) : IsLinearMap ℝ (fun ψ : HotW => hotOmega ψ y) :=
  ⟨fun ψ₁ ψ₂ => by
      unfold hotOmega
      rw [← intervalIntegral.integral_add ((continuous_hotOmegaD ψ₁).intervalIntegrable _ _)
        ((continuous_hotOmegaD ψ₂).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => (hotOmegaD_isLinear t).map_add ψ₁ ψ₂,
   fun c ψ => by
      unfold hotOmega
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by
        simpa using (hotOmegaD_isLinear t).map_smul c ψ⟩

lemma hotSig_isLinear (y : ℝ) : IsLinearMap ℝ (fun η : HotS => hotSig η y) :=
  ⟨fun η₁ η₂ => by unfold hotSig; simp [add_div],
   fun c η => by unfold hotSig; simp [mul_div_assoc]⟩

/-! ### Continuous linear equivalences `hotSEquiv` and `hotWEquiv` -/

/-- Weighted shift equivalence `J_S(R) : HotS ≃L[ℝ] (Ici R →ᵇ ℝ)`,
`(J_S(R) η) x = (x / (1 + x - R)) η(x - R)`, satisfying `sigOf (J_S(R) η) (R + y) = hotSig η y`. -/
noncomputable def hotSEquiv (R : ℝ) (hR : 1 ≤ R) : HotS ≃L[ℝ] (Ici R →ᵇ ℝ) :=
  have hR0 : 0 < R := by linarith
  have hwt_pos : ∀ x : Ici R, 0 < 1 + ((x : ℝ) - R) := fun x => by linarith [mem_Ici.mp x.2]
  have hwt_le : ∀ x : Ici R, (x : ℝ) / (1 + ((x : ℝ) - R)) ≤ R := fun x => by
    rw [div_le_iff₀ (hwt_pos x)]
    nlinarith [mem_Ici.mp x.2]
  have hinv_le : ∀ y : Ici (0 : ℝ), (1 + (y : ℝ)) / (R + (y : ℝ)) ≤ 1 := fun y => by
    rw [div_le_one (by linarith [mem_Ici.mp y.2])]
    linarith
  let fwd : HotS →L[ℝ] (Ici R →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun η =>
          BoundedContinuousFunction.ofNormedAddCommGroup
            (fun x : Ici R => (x : ℝ) / (1 + ((x : ℝ) - R)) * η ⟨(x : ℝ) - R, sub_nonneg.mpr (mem_Ici.mp x.2)⟩)
            ((continuous_subtype_val.div
              (continuous_const.add (continuous_subtype_val.sub continuous_const))
              (fun x => (hwt_pos x).ne')).mul
              (η.continuous.comp ((continuous_subtype_val.sub continuous_const).subtype_mk _)))
            (R * ‖η‖)
            (fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (hR0.trans_le (mem_Ici.mp x.2)) (hwt_pos x))]
              exact mul_le_mul (hwt_le x) (η.norm_coe_le_norm _) (abs_nonneg _) hR0.le)
        map_add' := fun η₁ η₂ => by
          ext x
          change (x : ℝ) / (1 + ((x : ℝ) - R)) * (η₁ ⟨(x : ℝ) - R, _⟩ + η₂ ⟨(x : ℝ) - R, _⟩) =
            (x : ℝ) / (1 + ((x : ℝ) - R)) * η₁ ⟨(x : ℝ) - R, _⟩ +
            (x : ℝ) / (1 + ((x : ℝ) - R)) * η₂ ⟨(x : ℝ) - R, _⟩
          ring
        map_smul' := fun c η => by
          ext x
          change (x : ℝ) / (1 + ((x : ℝ) - R)) * (c * η ⟨(x : ℝ) - R, _⟩) =
            c * ((x : ℝ) / (1 + ((x : ℝ) - R)) * η ⟨(x : ℝ) - R, _⟩)
          ring }
      R
      (fun η => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
        change |(x : ℝ) / (1 + ((x : ℝ) - R)) * η ⟨(x : ℝ) - R, _⟩| ≤ R * ‖η‖
        rw [abs_mul, abs_of_pos (div_pos (hR0.trans_le (mem_Ici.mp x.2)) (hwt_pos x))]
        exact mul_le_mul (hwt_le x) (η.norm_coe_le_norm _) (abs_nonneg _) hR0.le)
  let bwd : (Ici R →ᵇ ℝ) →L[ℝ] HotS :=
    LinearMap.mkContinuous
      { toFun := fun τ =>
          BoundedContinuousFunction.ofNormedAddCommGroup
            (fun y : Ici (0 : ℝ) => (1 + (y : ℝ)) / (R + (y : ℝ)) * τ ⟨R + (y : ℝ), Set.mem_Ici.mpr (by linarith [mem_Ici.mp y.2])⟩)
            (((continuous_const.add continuous_subtype_val).div
              (continuous_const.add continuous_subtype_val)
              (fun y => (by linarith [mem_Ici.mp y.2] : (0 : ℝ) < R + (y : ℝ)).ne')).mul
              (τ.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)))
            ‖τ‖
            (fun y => by
              have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by linarith) (by linarith))]
              calc (1 + (y : ℝ)) / (R + (y : ℝ)) * |τ ⟨R + (y : ℝ), _⟩|
                  ≤ 1 * ‖τ‖ := mul_le_mul (hinv_le y) (τ.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                _ = ‖τ‖ := one_mul _)
        map_add' := fun τ₁ τ₂ => by
          ext y
          change (1 + (y : ℝ)) / (R + (y : ℝ)) * (τ₁ ⟨R + (y : ℝ), _⟩ + τ₂ ⟨R + (y : ℝ), _⟩) =
            (1 + (y : ℝ)) / (R + (y : ℝ)) * τ₁ ⟨R + (y : ℝ), _⟩ +
            (1 + (y : ℝ)) / (R + (y : ℝ)) * τ₂ ⟨R + (y : ℝ), _⟩
          ring
        map_smul' := fun c τ => by
          ext y
          change (1 + (y : ℝ)) / (R + (y : ℝ)) * (c * τ ⟨R + (y : ℝ), _⟩) =
            c * ((1 + (y : ℝ)) / (R + (y : ℝ)) * τ ⟨R + (y : ℝ), _⟩)
          ring }
      1
      (fun τ => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => by
        have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
        change |(1 + (y : ℝ)) / (R + (y : ℝ)) * τ ⟨R + (y : ℝ), _⟩| ≤ 1 * ‖τ‖
        rw [abs_mul, abs_of_pos (div_pos (by linarith) (by linarith))]
        exact mul_le_mul (hinv_le y) (τ.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun η => by
      ext y
      have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
      change (1 + (y : ℝ)) / (R + (y : ℝ)) *
        ((R + (y : ℝ)) / (1 + ((R + (y : ℝ)) - R)) * η ⟨(R + (y : ℝ)) - R, _⟩) = η y
      have hsub : (⟨(R + (y : ℝ)) - R, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = y :=
        Subtype.ext (by ring)
      rw [hsub]
      have h1 : (1 + (y : ℝ)) ≠ 0 := by linarith
      have h2 : (R + (y : ℝ)) ≠ 0 := by linarith
      rw [show 1 + ((R + (y : ℝ)) - R) = 1 + (y : ℝ) by ring]
      field_simp [h1, h2])
    (fun τ => by
      ext x
      have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
      change (x : ℝ) / (1 + ((x : ℝ) - R)) *
        ((1 + ((x : ℝ) - R)) / (R + ((x : ℝ) - R)) * τ ⟨R + ((x : ℝ) - R), _⟩) = τ x
      have hsub : (⟨R + ((x : ℝ) - R), Set.mem_Ici.mpr (by linarith)⟩ : Ici R) = x :=
        Subtype.ext (by ring)
      rw [hsub]
      have h1 : (1 + ((x : ℝ) - R)) ≠ 0 := (hwt_pos x).ne'
      have h2 : (x : ℝ) ≠ 0 := (hR0.trans_le hx).ne'
      rw [show R + ((x : ℝ) - R) = (x : ℝ) by ring]
      field_simp [h1, h2])

lemma hotSEquiv_apply (R : ℝ) (hR : 1 ≤ R) (η : HotS) (x : Ici R) :
    hotSEquiv R hR η x = (x : ℝ) / (1 + ((x : ℝ) - R)) * η ⟨(x : ℝ) - R, sub_nonneg.mpr (mem_Ici.mp x.2)⟩ := rfl

lemma hotSEquiv_symm_apply (R : ℝ) (hR : 1 ≤ R) (τ : Ici R →ᵇ ℝ) (y : Ici (0 : ℝ)) :
    (hotSEquiv R hR).symm τ y = (1 + (y : ℝ)) / (R + (y : ℝ)) * τ ⟨R + (y : ℝ), Set.mem_Ici.mpr (by linarith [mem_Ici.mp y.2])⟩ := rfl

lemma sigOf_hotSEquiv (R : ℝ) (hR : 1 ≤ R) (η : HotS) {y : ℝ} (hy : 0 ≤ y) :
    sigOf (hotSEquiv R hR η) (R + y) = hotSig η y := by
  rw [sigOf_of_le _ (by linarith : R ≤ R + y), hotSEquiv_apply, hotSig_of_nonneg η hy]
  have hsub : (⟨R + y - R, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = ⟨y, hy⟩ :=
    Subtype.ext (by ring)
  rw [hsub, show 1 + (R + y - R) = 1 + y by ring]
  have h1 : (R + y) ≠ 0 := by linarith
  have h2 : (1 + y) ≠ 0 := by linarith
  field_simp [h1, h2]

lemma norm_hotSEquiv_le (R : ℝ) (hR : 1 ≤ R) (η : HotS) :
    ‖hotSEquiv R hR η‖ ≤ R * ‖η‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
  rw [hotSEquiv_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (by linarith) (by linarith))]
  have hwt : (x : ℝ) / (1 + ((x : ℝ) - R)) ≤ R := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  exact mul_le_mul hwt (η.norm_coe_le_norm _) (abs_nonneg _) (by linarith)

lemma norm_le_norm_hotSEquiv (R : ℝ) (hR : 1 ≤ R) (η : HotS) :
    ‖η‖ ≤ ‖hotSEquiv R hR η‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
  have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
  have h := congrArg (fun f : HotS => f y) ((hotSEquiv R hR).symm_apply_apply η)
  rw [← h, hotSEquiv_symm_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (by linarith) (by linarith))]
  have hinv : (1 + (y : ℝ)) / (R + (y : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  calc (1 + (y : ℝ)) / (R + (y : ℝ)) * |(hotSEquiv R hR η) ⟨R + (y : ℝ), _⟩|
      ≤ 1 * ‖hotSEquiv R hR η‖ :=
        mul_le_mul hinv ((hotSEquiv R hR η).norm_coe_le_norm _) (abs_nonneg _) zero_le_one
    _ = ‖hotSEquiv R hR η‖ := one_mul _

/-- Weighted shift equivalence `J_W(R) : HotW ≃L[ℝ] (Ici R →ᵇ ℝ)`,
`(J_W(R) ψ) x = (x / (1 + x - R))² ψ(x - R)`, satisfying `sig2 (J_W(R) ψ) (R + y) = hotOmegaD ψ y`
and `omOf (J_W(R) ψ) (R + y) = hotOmega ψ y`. -/
noncomputable def hotWEquiv (R : ℝ) (hR : 1 ≤ R) : HotW ≃L[ℝ] (Ici R →ᵇ ℝ) :=
  have hR0 : 0 < R := by linarith
  have hwt_pos : ∀ x : Ici R, 0 < 1 + ((x : ℝ) - R) := fun x => by linarith [mem_Ici.mp x.2]
  have hwt_le : ∀ x : Ici R, ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 ≤ R ^ 2 := fun x =>
    pow_le_pow_left₀ (div_nonneg (hR0.trans_le (mem_Ici.mp x.2)).le (hwt_pos x).le)
      (by rw [div_le_iff₀ (hwt_pos x)]; nlinarith [mem_Ici.mp x.2]) 2
  have hinv_le : ∀ y : Ici (0 : ℝ), ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 ≤ 1 := fun y => by
    have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
    have h1 : (1 + (y : ℝ)) / (R + (y : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 0 ≤ (1 + (y : ℝ)) / (R + (y : ℝ)) := by positivity
    nlinarith
  let fwd : HotW →L[ℝ] (Ici R →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun ψ =>
          BoundedContinuousFunction.ofNormedAddCommGroup
            (fun x : Ici R => ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ ⟨(x : ℝ) - R, sub_nonneg.mpr (mem_Ici.mp x.2)⟩)
            (((continuous_subtype_val.div
              (continuous_const.add (continuous_subtype_val.sub continuous_const))
              (fun x => (hwt_pos x).ne')).pow 2).mul
              (ψ.continuous.comp ((continuous_subtype_val.sub continuous_const).subtype_mk _)))
            (R ^ 2 * ‖ψ‖)
            (fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul (hwt_le x) (ψ.norm_coe_le_norm _) (abs_nonneg _) (sq_nonneg R))
        map_add' := fun ψ₁ ψ₂ => by
          ext x
          change ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * (ψ₁ ⟨(x : ℝ) - R, _⟩ + ψ₂ ⟨(x : ℝ) - R, _⟩) =
            ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ₁ ⟨(x : ℝ) - R, _⟩ +
            ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ₂ ⟨(x : ℝ) - R, _⟩
          ring
        map_smul' := fun c ψ => by
          ext x
          change ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * (c * ψ ⟨(x : ℝ) - R, _⟩) =
            c * (((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ ⟨(x : ℝ) - R, _⟩)
          ring }
      (R ^ 2)
      (fun ψ => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
        change |((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ ⟨(x : ℝ) - R, _⟩| ≤ R ^ 2 * ‖ψ‖
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (hwt_le x) (ψ.norm_coe_le_norm _) (abs_nonneg _) (sq_nonneg R))
  let bwd : (Ici R →ᵇ ℝ) →L[ℝ] HotW :=
    LinearMap.mkContinuous
      { toFun := fun τ =>
          BoundedContinuousFunction.ofNormedAddCommGroup
            (fun y : Ici (0 : ℝ) => ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ ⟨R + (y : ℝ), Set.mem_Ici.mpr (by linarith [mem_Ici.mp y.2])⟩)
            ((((continuous_const.add continuous_subtype_val).div
              (continuous_const.add continuous_subtype_val)
              (fun y => (by linarith [mem_Ici.mp y.2] : (0 : ℝ) < R + (y : ℝ)).ne')).pow 2).mul
              (τ.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)))
            ‖τ‖
            (fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
              calc ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * |τ ⟨R + (y : ℝ), _⟩|
                  ≤ 1 * ‖τ‖ := mul_le_mul (hinv_le y) (τ.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                _ = ‖τ‖ := one_mul _)
        map_add' := fun τ₁ τ₂ => by
          ext y
          change ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * (τ₁ ⟨R + (y : ℝ), _⟩ + τ₂ ⟨R + (y : ℝ), _⟩) =
            ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ₁ ⟨R + (y : ℝ), _⟩ +
            ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ₂ ⟨R + (y : ℝ), _⟩
          ring
        map_smul' := fun c τ => by
          ext y
          change ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * (c * τ ⟨R + (y : ℝ), _⟩) =
            c * (((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ ⟨R + (y : ℝ), _⟩)
          ring }
      1
      (fun τ => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => by
        change |((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ ⟨R + (y : ℝ), _⟩| ≤ 1 * ‖τ‖
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (hinv_le y) (τ.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun ψ => by
      ext y
      have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
      change ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 *
        (((R + (y : ℝ)) / (1 + ((R + (y : ℝ)) - R))) ^ 2 * ψ ⟨(R + (y : ℝ)) - R, _⟩) = ψ y
      have hsub : (⟨(R + (y : ℝ)) - R, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = y :=
        Subtype.ext (by ring)
      rw [hsub, show 1 + ((R + (y : ℝ)) - R) = 1 + (y : ℝ) by ring]
      have h1 : (1 + (y : ℝ)) ≠ 0 := by linarith
      have h2 : (R + (y : ℝ)) ≠ 0 := by linarith
      field_simp [h1, h2])
    (fun τ => by
      ext x
      have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
      change ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 *
        (((1 + ((x : ℝ) - R)) / (R + ((x : ℝ) - R))) ^ 2 * τ ⟨R + ((x : ℝ) - R), _⟩) = τ x
      have hsub : (⟨R + ((x : ℝ) - R), Set.mem_Ici.mpr (by linarith)⟩ : Ici R) = x :=
        Subtype.ext (by ring)
      rw [hsub, show R + ((x : ℝ) - R) = (x : ℝ) by ring]
      have h1 : (1 + ((x : ℝ) - R)) ≠ 0 := (hwt_pos x).ne'
      have h2 : (x : ℝ) ≠ 0 := (hR0.trans_le hx).ne'
      field_simp [h1, h2])

lemma hotWEquiv_apply (R : ℝ) (hR : 1 ≤ R) (ψ : HotW) (x : Ici R) :
    hotWEquiv R hR ψ x = ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 * ψ ⟨(x : ℝ) - R, sub_nonneg.mpr (mem_Ici.mp x.2)⟩ := rfl

lemma hotWEquiv_symm_apply (R : ℝ) (hR : 1 ≤ R) (τ : Ici R →ᵇ ℝ) (y : Ici (0 : ℝ)) :
    (hotWEquiv R hR).symm τ y = ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * τ ⟨R + (y : ℝ), Set.mem_Ici.mpr (by linarith [mem_Ici.mp y.2])⟩ := rfl

lemma sig2_hotWEquiv (R : ℝ) (hR : 1 ≤ R) (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) :
    sig2 (hotWEquiv R hR ψ) (R + y) = hotOmegaD ψ y := by
  rw [sig2_of_le _ (by linarith : R ≤ R + y), hotWEquiv_apply, hotOmegaD_of_nonneg ψ hy]
  have hsub : (⟨R + y - R, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = ⟨y, hy⟩ :=
    Subtype.ext (by ring)
  rw [hsub, show 1 + (R + y - R) = 1 + y by ring]
  have h1 : (R + y) ≠ 0 := by linarith
  have h2 : (1 + y) ≠ 0 := by linarith
  field_simp [h1, h2]

lemma omOf_hotWEquiv (R : ℝ) (hR : 1 ≤ R) (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) :
    omOf (hotWEquiv R hR ψ) (R + y) = hotOmega ψ y := by
  unfold omOf hotOmega
  have hshift := intervalIntegral.integral_comp_add_left (sig2 (hotWEquiv R hR ψ)) R (a := 0) (b := y)
  simp only [add_zero] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hy] at hu
  exact sig2_hotWEquiv R hR ψ hu.1

lemma norm_hotWEquiv_le (R : ℝ) (hR : 1 ≤ R) (ψ : HotW) :
    ‖hotWEquiv R hR ψ‖ ≤ R ^ 2 * ‖ψ‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
  rw [hotWEquiv_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hwt : ((x : ℝ) / (1 + ((x : ℝ) - R))) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
      (by rw [div_le_iff₀ (by linarith)]; nlinarith) 2
  exact mul_le_mul hwt (ψ.norm_coe_le_norm _) (abs_nonneg _) (sq_nonneg R)

lemma norm_le_norm_hotWEquiv (R : ℝ) (hR : 1 ≤ R) (ψ : HotW) :
    ‖ψ‖ ≤ ‖hotWEquiv R hR ψ‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
  have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
  have h := congrArg (fun f : HotW => f y) ((hotWEquiv R hR).symm_apply_apply ψ)
  rw [← h, hotWEquiv_symm_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 : (1 + (y : ℝ)) / (R + (y : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 0 ≤ (1 + (y : ℝ)) / (R + (y : ℝ)) := by positivity
  have hinv : ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 ≤ 1 := by nlinarith
  calc ((1 + (y : ℝ)) / (R + (y : ℝ))) ^ 2 * |(hotWEquiv R hR ψ) ⟨R + (y : ℝ), _⟩|
      ≤ 1 * ‖hotWEquiv R hR ψ‖ :=
        mul_le_mul hinv ((hotWEquiv R hR ψ).norm_coe_le_norm _) (abs_nonneg _) zero_le_one
    _ = ‖hotWEquiv R hR ψ‖ := one_mul _

/-! ### Local open admissible set and hot coefficient definitions -/

/-- Open set of locally admissible finite parameters `q = (a, μ, λ, s)` (matching `paper.txt`
lines 1530–1538): `a > 0`, `λ ≠ 0`, `1 < R(a) < 2`, `0 < μ`, `8 ν μ < a² R(a)²`, `4 μ < a`. -/
def HotAdmParam (ν c₀ β : ℝ) : Set HotParam :=
  { q | 0 < q.1 ∧ q.2.2.1 ≠ 0 ∧ 1 < hotR c₀ β q.1 ∧ hotR c₀ β q.1 < 2 ∧
        0 < q.2.1 ∧ 8 * ν * q.2.1 < q.1 ^ 2 * (hotR c₀ β q.1) ^ 2 ∧ 4 * q.2.1 < q.1 }

lemma isOpen_hotAdmParam (ν c₀ β : ℝ) : IsOpen (HotAdmParam ν c₀ β) := by
  rw [isOpen_iff_mem_nhds]
  intro q₀ hq₀
  obtain ⟨ha, hlam, hR1, hR2, hμ, h8, h4⟩ := hq₀
  have hc_a : ContinuousAt (fun q : HotParam => q.1) q₀ := continuousAt_fst
  have hc_μ : ContinuousAt (fun q : HotParam => q.2.1) q₀ :=
    continuousAt_fst.comp continuousAt_snd
  have hc_lam : ContinuousAt (fun q : HotParam => q.2.2.1) q₀ :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
  have hc_R : ContinuousAt (fun q : HotParam => hotR c₀ β q.1) q₀ :=
    (contDiffAt_hotR_param c₀ β ha).continuousAt
  have h1 : ∀ᶠ q in 𝓝 q₀, 0 < q.1 := hc_a.eventually (Ioi_mem_nhds ha)
  have h2 : ∀ᶠ q in 𝓝 q₀, q.2.2.1 ≠ 0 := hc_lam.eventually (isOpen_ne.mem_nhds hlam)
  have h3 : ∀ᶠ q in 𝓝 q₀, 1 < hotR c₀ β q.1 := hc_R.eventually (Ioi_mem_nhds hR1)
  have h4' : ∀ᶠ q in 𝓝 q₀, hotR c₀ β q.1 < 2 := hc_R.eventually (Iio_mem_nhds hR2)
  have h5 : ∀ᶠ q in 𝓝 q₀, 0 < q.2.1 := hc_μ.eventually (Ioi_mem_nhds hμ)
  have h6 : ∀ᶠ q in 𝓝 q₀, 8 * ν * q.2.1 < q.1 ^ 2 * (hotR c₀ β q.1) ^ 2 := by
    have hsub := ((continuousAt_const.mul hc_μ).sub ((hc_a.pow 2).mul (hc_R.pow 2))).eventually
      (Iio_mem_nhds (show 8 * ν * q₀.2.1 - q₀.1 ^ 2 * (hotR c₀ β q₀.1) ^ 2 < 0 by linarith))
    filter_upwards [hsub] with q hq
    change 8 * ν * q.2.1 - q.1 ^ 2 * (hotR c₀ β q.1) ^ 2 < 0 at hq
    linarith
  have h7 : ∀ᶠ q in 𝓝 q₀, 4 * q.2.1 < q.1 := by
    have hsub := ((continuousAt_const.mul hc_μ).sub hc_a).eventually
      (Iio_mem_nhds (show 4 * q₀.2.1 - q₀.1 < 0 by linarith))
    filter_upwards [hsub] with q hq
    change 4 * q.2.1 - q.1 < 0 at hq
    linarith
  filter_upwards [h1, h2, h3, h4', h5, h6, h7] with q p1 p2 p3 p4 p5 p6 p7
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

/-- Every `HotReg` parameter point belongs to `HotAdmParam ν c₀ β`. -/
lemma hotReg_mem_hotAdmParam {C₀ c₀ β ν a μ lam s : ℝ} (hR : HotReg C₀ c₀ β ν a μ lam s) :
    (a, μ, lam, s) ∈ HotAdmParam ν c₀ β := by
  obtain ⟨hlogβ, hν, ha, ha3, hP, hμ0, hμC, hlam, hs⟩ := hR
  have hc := abs_nonneg c₀
  have hC := abs_nonneg C₀
  obtain ⟨ha5, hP1, hP2, hR1, hR2⟩ := hot_numeric (by linarith : |c₀| + 50000 ≤ log β) ha
  have hD := hotData_regime hν hlogβ ha ha3 hP hμ0 hμC hlam hs
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hR_gt : 1 < hotR c₀ β a := by
    unfold hotR
    have hZ : cutZ β = 6 * log β := rfl
    have hnum : 0 < cutZ β - c₀ := by rw [hZ]; linarith [le_abs_self c₀]
    linarith [div_pos hnum hP0]
  have hlam_ne : lam ≠ 0 := by have := (abs_le.mp hlam).1; linarith
  have hβ0 : 0 < β := by
    by_contra h; push Not at h
    have : 32 * β * a ≤ 0 := by nlinarith
    linarith
  have hβexp : exp (log β) = β := exp_log hβ0
  have hβbig : 8 * |C₀| + 1 < β := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ log β)
    rw [hβexp] at hq
    nlinarith
  have h4 : 4 * μ < a := by
    have h1 : 4 * μ ≤ 4 * (C₀ * a / β) := by linarith
    have h2 : 4 * (C₀ * a / β) < a := by
      rw [show 4 * (C₀ * a / β) = (4 * C₀ / β) * a by ring]
      have h3 : 4 * C₀ / β < 1 := by
        rw [div_lt_one hβ0]; linarith [le_abs_self C₀]
      nlinarith
    linarith
  have h8 : 8 * ν * μ < a ^ 2 * hotR c₀ β a ^ 2 := by
    have h1 : 8 * ν * μ ≤ 8 * μ := by nlinarith [hν.2]
    have h2 : 1 ≤ hotR c₀ β a ^ 2 := by nlinarith
    nlinarith
  exact ⟨ha0, hlam_ne, hR_gt, by linarith, hμ0, h8, h4⟩

/-- Fixed-coordinate potential `E(q, ψ, y) = exp(W(R + y) + ω(y))`. -/
noncomputable def hotE_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  exp (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2) (hotR c₀ β q.1 + y) + hotOmega ψ y)

/-- Fixed-coordinate temperature slope `w'(q, ψ, y) = v_a(R + y) + ω'(y)`. -/
noncomputable def hotwd_y (c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  vA q.1 (hotR c₀ β q.1 + y) + hotOmegaD ψ y

/-- Fixed-coordinate `E'(q, ψ, y) = E(q, ψ, y) w'(q, ψ, y)`. -/
noncomputable def hotEd_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  hotE_y ν c₀ β q ψ y * hotwd_y c₀ β q ψ y

/-- Fixed-coordinate `Q(q, ψ, y) = a² (R + y)² / (4 ν²) + (E - μ) / ν`. -/
noncomputable def hotQ_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  q.1 ^ 2 * (hotR c₀ β q.1 + y) ^ 2 / (4 * ν ^ 2) + (hotE_y ν c₀ β q ψ y - q.2.1) / ν

/-- Fixed-coordinate `k_r(q, ψ, y) = 2 √Q`. -/
noncomputable def hotkR_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  2 * √(hotQ_y ν c₀ β q ψ y)

lemma continuousOn_hotkR_y {ν c₀ β : ℝ} {q : HotParam} (ha : 0 < q.1) (ψ : HotW) :
    ContinuousOn (fun t => hotkR_y ν c₀ β q ψ t) (Ici 0) := by
  have hcW : ContinuousOn (fun t => Wfree q.1 (hotR c₀ β q.1)
      (hotwp ν q.1 β q.2.2.1 q.2.2.2) (hotR c₀ β q.1 + t)) (Ici 0) :=
    (continuous_hotWY ha (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2)).continuousOn
  have hcE : ContinuousOn (fun t => hotE_y ν c₀ β q ψ t) (Ici 0) :=
    continuous_exp.comp_continuousOn (hcW.add (continuous_hotOmega ψ).continuousOn)
  have hcQ : ContinuousOn (fun t => hotQ_y ν c₀ β q ψ t) (Ici 0) :=
    ((by fun_prop : Continuous fun t =>
      q.1 ^ 2 * (hotR c₀ β q.1 + t) ^ 2 / (4 * ν ^ 2)).continuousOn).add
      ((hcE.sub continuousOn_const).div_const ν)
  exact continuousOn_const.mul (continuous_sqrt.comp_continuousOn hcQ)

/-- Fixed-coordinate large Riccati root `ρ_r(q, ψ, y) = -a (R + y) / (2 ν) + √Q`. -/
noncomputable def hotrhoR_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  -(q.1 * (hotR c₀ β q.1 + y)) / (2 * ν) + √(hotQ_y ν c₀ β q ψ y)

/-- Fixed-coordinate `ρ_r'(q, ψ, y)`. -/
noncomputable def hotrhoRd_y (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (y : ℝ) : ℝ :=
  -(q.1 / (2 * ν)) + (q.1 ^ 2 * (hotR c₀ β q.1 + y) / (2 * ν ^ 2) + hotEd_y ν c₀ β q ψ y / ν) /
    (2 * √(hotQ_y ν c₀ β q ψ y))

/-- Agreement of the fixed-coordinate coefficients with the snapshot's `Etr`, `Etr'`, `Qf`,
`kR`, `rhoR`, `rhoRd` along `τ = hotWEquiv R hR ψ`. -/
lemma hotE_y_eq_Etr {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotE_y ν c₀ β q ψ y =
      Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
        (hotWEquiv (hotR c₀ β q.1) hR ψ) (hotR c₀ β q.1 + y) := by
  unfold hotE_y Etr
  rw [omOf_hotWEquiv (hotR c₀ β q.1) hR ψ hy]

lemma hotEd_y_eq_Etr' {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotEd_y ν c₀ β q ψ y =
      Etr' (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2)) (vA q.1)
        (hotWEquiv (hotR c₀ β q.1) hR ψ) (hotR c₀ β q.1 + y) := by
  unfold hotEd_y hotwd_y Etr'
  rw [hotE_y_eq_Etr hR ψ hy, sig2_hotWEquiv (hotR c₀ β q.1) hR ψ hy]

lemma hotQ_y_eq_Qf {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotQ_y ν c₀ β q ψ y =
      Qf ν q.1 q.2.1
        (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR ψ)) (hotR c₀ β q.1 + y) := by
  unfold hotQ_y Qf
  rw [hotE_y_eq_Etr hR ψ hy]

lemma hotkR_y_eq_kR {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotkR_y ν c₀ β q ψ y =
      kR ν q.1 q.2.1
        (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR ψ)) (hotR c₀ β q.1 + y) := by
  unfold hotkR_y kR
  rw [hotQ_y_eq_Qf hR ψ hy]

lemma hotrhoR_y_eq_rhoR {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotrhoR_y ν c₀ β q ψ y =
      rhoR ν q.1 q.2.1
        (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR ψ)) (hotR c₀ β q.1 + y) := by
  unfold hotrhoR_y rhoR
  rw [hotQ_y_eq_Qf hR ψ hy]

lemma hotrhoRd_y_eq_rhoRd {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW)
    {y : ℝ} (hy : 0 ≤ y) :
    hotrhoRd_y ν c₀ β q ψ y =
      rhoRd ν q.1 q.2.1
        (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR ψ))
        (Etr' (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2)) (vA q.1)
          (hotWEquiv (hotR c₀ β q.1) hR ψ)) (hotR c₀ β q.1 + y) := by
  unfold hotrhoRd_y rhoRd
  rw [hotEd_y_eq_Etr' hR ψ hy, hotQ_y_eq_Qf hR ψ hy]

/-- Rationalized identity `ρ_r = ((E - μ) / ν) / (√Q + a (R + y) / (2 ν))`. -/
lemma hotrhoR_y_rationalized {ν c₀ β : ℝ} (hν : 0 < ν) {q : HotParam} {ψ : HotW} {y : ℝ}
    (ha : 0 < q.1) (hR : 1 ≤ hotR c₀ β q.1) (hy : 0 ≤ y)
    (hQ : 0 < hotQ_y ν c₀ β q ψ y) :
    hotrhoR_y ν c₀ β q ψ y =
      ((hotE_y ν c₀ β q ψ y - q.2.1) / ν) /
        (√(hotQ_y ν c₀ β q ψ y) + q.1 * (hotR c₀ β q.1 + y) / (2 * ν)) := by
  have hs : 0 < √(hotQ_y ν c₀ β q ψ y) := Real.sqrt_pos.mpr hQ
  have hden : 0 < √(hotQ_y ν c₀ β q ψ y) + q.1 * (hotR c₀ β q.1 + y) / (2 * ν) := by
    have : 0 < hotR c₀ β q.1 + y := by linarith
    positivity
  rw [eq_div_iff hden.ne']
  have hsq : √(hotQ_y ν c₀ β q ψ y) ^ 2 = hotQ_y ν c₀ β q ψ y := Real.sq_sqrt hQ.le
  unfold hotrhoR_y
  unfold hotQ_y at hsq ⊢
  linear_combination hsq

/-- Algebraic identity `ρ_r' = (-a ρ_r + E') / (2 ν √Q)` (`paper.txt` line 1594). -/
lemma hotrhoRd_y_algebraic {ν c₀ β : ℝ} (hν : 0 < ν) {q : HotParam} {ψ : HotW} {y : ℝ}
    (hQ : 0 < hotQ_y ν c₀ β q ψ y) :
    hotrhoRd_y ν c₀ β q ψ y =
      (-q.1 * hotrhoR_y ν c₀ β q ψ y + hotEd_y ν c₀ β q ψ y) /
        (2 * ν * √(hotQ_y ν c₀ β q ψ y)) := by
  have hs : 0 < √(hotQ_y ν c₀ β q ψ y) := Real.sqrt_pos.mpr hQ
  unfold hotrhoRd_y hotrhoR_y
  field_simp [hν.ne', hs.ne']
  ring

/-! ### `WDeriv` of the hot coefficients on a local ball around `(q₀, ψ₀)` -/

/-- Pullback of `WDeriv` along a continuous linear map `L : Y →L[ℝ] X`. -/
lemma WDeriv.comp_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y₀ : Y} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (L : Y →L[ℝ] X) (h : WDeriv (L y₀) r φ Dφ W) :
    ∃ r' > 0, WDeriv y₀ r' (fun y t => φ (L y) t) (fun y v t => Dφ (L y) (L v) t) W := by
  set r' := r / (‖L‖ + 1)
  have hr' : 0 < r' := div_pos h.hr (by positivity)
  have hmap : ∀ y ∈ ball y₀ r', L y ∈ ball (L y₀) r := by
    intro y hy
    rw [mem_ball, dist_eq_norm, ← map_sub]
    calc ‖L (y - y₀)‖ ≤ ‖L‖ * ‖y - y₀‖ := L.le_opNorm _
      _ ≤ ‖L‖ * r' := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
          (norm_nonneg _)
      _ < (‖L‖ + 1) * r' := by nlinarith
      _ = r := by dsimp only [r']; field_simp [show ‖L‖ + 1 ≠ 0 by positivity]
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h.hbd
  refine ⟨r', hr', hr', h.hW, fun y hy t ht =>
    ⟨fun v₁ v₂ => by rw [map_add, (h.hlin (L y) (hmap y hy) t ht).map_add],
     fun c v => by rw [map_smul, (h.hlin (L y) (hmap y hy) t ht).map_smul]⟩,
    fun y hy v hs t ht s hsm => by
      have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, L y + τ • L v ∈ ball (L y₀) r := fun τ hτ => by
        rw [← map_smul, ← map_add]; exact hmap _ (hs τ hτ)
      have hfun : (fun τ : ℝ => φ (L (y + τ • v)) t) = fun τ => φ (L y + τ • L v) t := by
        ext τ; rw [map_add, map_smul]
      rw [hfun, map_add, map_smul]
      exact h.hseg (L y) (hmap y hy) (L v) hseg t ht s hsm,
    ⟨M₀, M₁ * ‖L‖, M₂ * ‖L‖ ^ 2, hM₀, by positivity, by positivity,
      fun y hy t ht => b0 (L y) (hmap y hy) t ht,
      fun y hy v t ht => by
        calc |Dφ (L y) (L v) t| ≤ M₁ * W t * ‖L v‖ := b1 (L y) (hmap y hy) (L v) t ht
          _ ≤ M₁ * W t * (‖L‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (L.le_opNorm v) (mul_nonneg hM₁ (h.hW t ht))
          _ = M₁ * ‖L‖ * W t * ‖v‖ := by ring,
      fun y₁ hy₁ y₂ hy₂ v t ht => by
        calc |Dφ (L y₁) (L v) t - Dφ (L y₂) (L v) t|
            ≤ M₂ * W t * ‖L y₁ - L y₂‖ * ‖L v‖ :=
              b2 (L y₁) (hmap y₁ hy₁) (L y₂) (hmap y₂ hy₂) (L v) t ht
          _ = M₂ * W t * ‖L (y₁ - y₂)‖ * ‖L v‖ := by rw [map_sub]
          _ ≤ M₂ * W t * (‖L‖ * ‖y₁ - y₂‖) * (‖L‖ * ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (L.le_opNorm _) (mul_nonneg hM₂ (h.hW t ht)))
                (L.le_opNorm v) (norm_nonneg _) (mul_nonneg (mul_nonneg hM₂ (h.hW t ht)) (mul_nonneg (norm_nonneg L) (norm_nonneg _)))
          _ = M₂ * ‖L‖ ^ 2 * W t * ‖y₁ - y₂‖ * ‖v‖ := by ring⟩⟩

/-- Congruence of `WDeriv` for functions agreeing on `ball p₀ r × Ici 0`. -/
lemma WDeriv.congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ₁ Dφ W) (heq : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), φ₂ p t = φ₁ p t) :
    WDeriv p₀ r φ₂ Dφ W := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h.hbd
  refine ⟨h.hr, h.hW, h.hlin, fun p hp v hs t ht s hsm => ?_,
    ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, fun p hp t ht => by rw [heq p hp t ht]; exact b0 p hp t ht, b1, b2⟩⟩
  have hopen : IsOpen {τ : ℝ | p + τ • v ∈ ball p₀ r} :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  refine (h.hseg p hp v hs t ht s hsm).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds (hs s hsm)] with τ hτ
  exact heq _ hτ t ht

/-- Existentially bundled weighted `C^{1,1}` family with continuous values and continuous
directional derivatives on `Ici 0`. Hiding `Dφ` inside a `Prop` keeps intermediate expressions
tiny and makes chained algebraic regularity instantaneous. -/
def CWDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p₀ : X) (r : ℝ) (φ : X → ℝ → ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ Dφ : X → X → ℝ → ℝ,
    WDeriv p₀ r φ Dφ W ∧
    (∀ p ∈ ball p₀ r, ContinuousOn (φ p) (Ici 0)) ∧
    (∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dφ p v) (Ici 0))

section CWDerivRules

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma CWDeriv.shrink {p₀ : X} {r r' : ℝ} {φ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ W) (hr' : 0 < r') (hle : r' ≤ r) : CWDeriv p₀ r' φ W := by
  obtain ⟨Dφ, hW, hc, hDc⟩ := h
  exact ⟨Dφ, hW.shrink hr' hle, fun p hp => hc p (ball_subset_ball hle hp),
    fun p hp v => hDc p (ball_subset_ball hle hp) v⟩

lemma CWDeriv.mono_weight {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {W W' : ℝ → ℝ}
    (h : CWDeriv p₀ r φ W) (hW' : ∀ t ≥ (0 : ℝ), 0 ≤ W' t) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t ≥ (0 : ℝ), W t ≤ C * W' t) : CWDeriv p₀ r φ W' := by
  obtain ⟨Dφ, hW, hc, hDc⟩ := h
  exact ⟨Dφ, hW.mono_weight hW' hC hle, hc, hDc⟩

lemma CWDeriv.congr {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ₁ W) (heq : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), φ₂ p t = φ₁ p t) :
    CWDeriv p₀ r φ₂ W := by
  obtain ⟨Dφ, hW, hc, hDc⟩ := h
  exact ⟨Dφ, hW.congr heq, fun p hp => (hc p hp).congr (fun t ht => heq p hp t (mem_Ici.mp ht)), hDc⟩

lemma CWDeriv.const_t (p₀ : X) {r : ℝ} (hr : 0 < r) (f W : ℝ → ℝ)
    (hW : ∀ t ≥ (0 : ℝ), 0 ≤ W t) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ≥ (0 : ℝ), |f t| ≤ C * W t)
    (hfc : ContinuousOn f (Ici 0)) : CWDeriv p₀ r (fun _ t => f t) W :=
  ⟨fun _ _ _ => 0, WDeriv.const_t p₀ hr f W hW hC hb, fun _ _ => hfc,
    fun _ _ _ => continuousOn_const⟩

lemma CWDeriv.of_isC1LipAt {g : X → ℝ} {p₀ : X} (hg : IsC1LipAt g p₀) :
    ∃ r > 0, CWDeriv p₀ r (fun p _ => g p) (fun _ => 1) := by
  obtain ⟨r, hr, hW⟩ := WDeriv.of_isC1LipAt hg
  exact ⟨r, hr, _, hW, fun _ _ => continuousOn_const, fun _ _ _ => continuousOn_const⟩

lemma CWDeriv.of_linear (p₀ : X) {r : ℝ} (hr : 0 < r) (L : X → ℝ → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0 : ℝ), 0 ≤ W t) (hlin : ∀ t ≥ (0 : ℝ), IsLinearMap ℝ (fun p => L p t))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v : X, ∀ t ≥ (0 : ℝ), |L v t| ≤ C * W t * ‖v‖)
    (hLc : ∀ v : X, ContinuousOn (L v) (Ici 0)) : CWDeriv p₀ r L W :=
  ⟨fun _ v t => L v t, WDeriv.of_linear p₀ hr L W hW hlin hC hb,
    fun p _ => hLc p, fun _ _ v => hLc v⟩

lemma CWDeriv.add {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h₁ : CWDeriv p₀ r φ₁ W) (h₂ : CWDeriv p₀ r φ₂ W) :
    CWDeriv p₀ r (fun p t => φ₁ p t + φ₂ p t) W := by
  obtain ⟨D₁, hW₁, hc₁, hDc₁⟩ := h₁
  obtain ⟨D₂, hW₂, hc₂, hDc₂⟩ := h₂
  exact ⟨_, hW₁.add hW₂, fun p hp => (hc₁ p hp).add (hc₂ p hp),
    fun p hp v => (hDc₁ p hp v).add (hDc₂ p hp v)⟩

lemma CWDeriv.sub {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h₁ : CWDeriv p₀ r φ₁ W) (h₂ : CWDeriv p₀ r φ₂ W) :
    CWDeriv p₀ r (fun p t => φ₁ p t - φ₂ p t) W := by
  obtain ⟨D₁, hW₁, hc₁, hDc₁⟩ := h₁
  obtain ⟨D₂, hW₂, hc₂, hDc₂⟩ := h₂
  exact ⟨_, hW₁.sub hW₂, fun p hp => (hc₁ p hp).sub (hc₂ p hp),
    fun p hp v => (hDc₁ p hp v).sub (hDc₂ p hp v)⟩

lemma CWDeriv.const_mul {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ W) (c : ℝ) : CWDeriv p₀ r (fun p t => c * φ p t) W := by
  obtain ⟨Dφ, hW, hc, hDc⟩ := h
  exact ⟨_, hW.const_mul c, fun p hp => continuousOn_const.mul (hc p hp),
    fun p hp v => continuousOn_const.mul (hDc p hp v)⟩

lemma CWDeriv.mul {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {W₁ W₂ : ℝ → ℝ}
    (h₁ : CWDeriv p₀ r φ₁ W₁) (h₂ : CWDeriv p₀ r φ₂ W₂) :
    CWDeriv p₀ r (fun p t => φ₁ p t * φ₂ p t) (fun t => W₁ t * W₂ t) := by
  obtain ⟨D₁, hW₁, hc₁, hDc₁⟩ := h₁
  obtain ⟨D₂, hW₂, hc₂, hDc₂⟩ := h₂
  exact ⟨_, hW₁.mul hW₂, fun p hp => (hc₁ p hp).mul (hc₂ p hp),
    fun p hp v => ((hDc₁ p hp v).mul (hc₂ p hp)).add ((hc₁ p hp).mul (hDc₂ p hp v))⟩

lemma CWDeriv.inv_of_lower {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ W) (hWpos : ∀ t ≥ (0 : ℝ), 0 < W t)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), c * W t ≤ φ p t) :
    CWDeriv p₀ r (fun p t => (φ p t)⁻¹) (fun t => (W t)⁻¹) := by
  obtain ⟨Dφ, hW, hφc, hDc⟩ := h
  have hne : ∀ p ∈ ball p₀ r, ∀ t ∈ Ici (0 : ℝ), φ p t ≠ 0 := fun p hp t ht =>
    (lt_of_lt_of_le (mul_pos hc (hWpos t (mem_Ici.mp ht))) (hlow p hp t (mem_Ici.mp ht))).ne'
  exact ⟨_, hW.inv_of_lower hWpos hc hlow,
    fun p hp => (hφc p hp).inv₀ (hne p hp),
    fun p hp v => (hDc p hp v).neg.div ((hφc p hp).pow 2)
      (fun t ht => pow_ne_zero 2 (hne p hp t ht))⟩

lemma CWDeriv.sqrt_of_lower {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ (fun t => W t ^ 2)) (hWpos : ∀ t ≥ (0 : ℝ), 0 < W t)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), c * W t ^ 2 ≤ φ p t) :
    CWDeriv p₀ r (fun p t => √(φ p t)) W := by
  obtain ⟨Dφ, hW, hφc, hDc⟩ := h
  have hpos : ∀ p ∈ ball p₀ r, ∀ t ∈ Ici (0 : ℝ), 0 < φ p t := fun p hp t ht =>
    lt_of_lt_of_le (mul_pos hc (pow_pos (hWpos t (mem_Ici.mp ht)) 2)) (hlow p hp t (mem_Ici.mp ht))
  exact ⟨_, hW.sqrt_of_lower hWpos hc hlow,
    fun p hp => continuous_sqrt.comp_continuousOn (hφc p hp),
    fun p hp v => (hDc p hp v).div (continuousOn_const.mul (continuous_sqrt.comp_continuousOn (hφc p hp)))
      (fun t ht => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p hp t ht)).ne')⟩

lemma CWDeriv.comp_scalar {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : CWDeriv p₀ r φ W) (hW1 : ∀ t ≥ (0 : ℝ), W t ≤ 1)
    {g g' : ℝ → ℝ} {S : Set ℝ} {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hmem : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), φ p t ∈ S)
    (hgd : ∀ u ∈ S, HasDerivAt g (g' u) u)
    (hg0 : ∀ u ∈ S, |g u| ≤ B₀)
    (hg1 : ∀ u ∈ S, |g' u| ≤ B₁)
    (hg2 : ∀ u ∈ S, ∀ v ∈ S, |g' u - g' v| ≤ B₂ * |u - v|)
    (hg'c : ContinuousOn g' S) :
    CWDeriv p₀ r (fun p t => g (φ p t)) (fun _ => 1) := by
  obtain ⟨Dφ, hW, hφc, hDc⟩ := h
  have hgc : ContinuousOn g S := fun u hu => (hgd u hu).continuousAt.continuousWithinAt
  exact ⟨_, hW.comp_scalar hW1 hB₀ hB₁ hB₂ hmem hgd hg0 hg1 hg2,
    fun p hp => hgc.comp (hφc p hp) (fun t ht => hmem p hp t (mem_Ici.mp ht)),
    fun p hp v => (hg'c.comp (hφc p hp) (fun t ht => hmem p hp t (mem_Ici.mp ht))).mul (hDc p hp v)⟩

lemma CWDeriv.exp_of_weight_one {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ}
    (h : CWDeriv p₀ r φ (fun _ => 1)) :
    CWDeriv p₀ r (fun p t => exp (φ p t)) (fun _ => 1) := by
  obtain ⟨Dφ, hW, hφc, hDc⟩ := h
  exact ⟨_, hW.exp_of_weight_one,
    fun p hp => continuous_exp.comp_continuousOn (hφc p hp),
    fun p hp v => (continuous_exp.comp_continuousOn (hφc p hp)).mul (hDc p hp v)⟩

end CWDerivRules

/-- Bundle of weighted `C^{1,1}` representations of all hot coefficients on a ball around
`p₀ = (q₀, ψ₀) ∈ HotParam × HotW`. -/
structure HotCoeffWDeriv (ν c₀ β : ℝ) (p₀ : HotParam × HotW) (r aMin : ℝ)
    (DE Dwd DEd DkR DrhoR DrhoRd : (HotParam × HotW) → (HotParam × HotW) → ℝ → ℝ) : Prop where
  hr : 0 < r
  hadm : ∀ p ∈ ball p₀ r, p.1 ∈ HotAdmParam ν c₀ β
  haMin : 0 < aMin
  haLow : ∀ p ∈ ball p₀ r, aMin ≤ p.1.1
  hE : WDeriv p₀ r (fun p t => hotE_y ν c₀ β p.1 p.2 t) DE (fun t => 1 / (1 + t) ^ 2)
  hEc : ∀ p ∈ ball p₀ r, ContinuousOn (fun t => hotE_y ν c₀ β p.1 p.2 t) (Ici 0)
  hDEc : ∀ p ∈ ball p₀ r, ∀ v, ContinuousOn (DE p v) (Ici 0)
  hkR : WDeriv p₀ r (fun p t => hotkR_y ν c₀ β p.1 p.2 t) DkR (fun t => 1 + t)
  hkR_low : ∀ p ∈ ball p₀ r, ∀ t ≥ 0, (aMin / (√2 * ν)) * (1 + t) ≤ hotkR_y ν c₀ β p.1 p.2 t
  hkRc : ∀ p ∈ ball p₀ r, ContinuousOn (fun t => hotkR_y ν c₀ β p.1 p.2 t) (Ici 0)
  hDkRc : ∀ p ∈ ball p₀ r, ∀ v, ContinuousOn (DkR p v) (Ici 0)
  hrhoR : WDeriv p₀ r (fun p t => hotrhoR_y ν c₀ β p.1 p.2 t) DrhoR (fun t => 1 / (1 + t))
  hrhoRc : ∀ p ∈ ball p₀ r, ContinuousOn (fun t => hotrhoR_y ν c₀ β p.1 p.2 t) (Ici 0)
  hDrhoRc : ∀ p ∈ ball p₀ r, ∀ v, ContinuousOn (DrhoR p v) (Ici 0)
  hrhoRd : WDeriv p₀ r (fun p t => hotrhoRd_y ν c₀ β p.1 p.2 t) DrhoRd (fun t => 1 / (1 + t) ^ 2)
  hrhoRdc : ∀ p ∈ ball p₀ r, ContinuousOn (fun t => hotrhoRd_y ν c₀ β p.1 p.2 t) (Ici 0)
  hDrhoRdc : ∀ p ∈ ball p₀ r, ∀ v, ContinuousOn (DrhoRd p v) (Ici 0)

/-- **Main coefficient regularity construction** (Step 1 of Lemma `hotregv4:Frechet`):
around any `(q₀, ψ₀)` with `q₀ ∈ HotAdmParam ν c₀ β` and `ν > 0`, all hot coefficients
`E, w', E', k_r, ρ_r, ρ_r'` enjoy weighted `C^{1,1}` (`WDeriv`) regularity with continuous
directional derivatives on `Ici 0`. -/
theorem hotCoeffWDeriv_of_adm {ν c₀ β : ℝ} (hν : 0 < ν)
    {p₀ : HotParam × HotW} (hq₀ : p₀.1 ∈ HotAdmParam ν c₀ β) :
    ∃ r aMin DE Dwd DEd DkR DrhoR DrhoRd,
      HotCoeffWDeriv ν c₀ β p₀ r aMin DE Dwd DEd DkR DrhoR DrhoRd := by
  classical
  have ha0 : 0 < p₀.1.1 := hq₀.1
  have hlam0 : p₀.1.2.2.1 ≠ 0 := hq₀.2.1
  have hopen_adm : IsOpen {p : HotParam × HotW | p.1 ∈ HotAdmParam ν c₀ β ∧ p₀.1.1 / 2 < p.1.1} :=
    ((isOpen_hotAdmParam ν c₀ β).preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst))
  obtain ⟨r_adm, hr_adm, hball_adm⟩ := Metric.mem_nhds_iff.mp
    (hopen_adm.mem_nhds ⟨hq₀, by linarith⟩)
  -- `CWDeriv` of scalar functions on `HotParam × HotW`
  have hca : IsC1LipAt (fun p : HotParam × HotW => p.1.1) p₀ :=
    IsC1LipAt.of_contDiffAt_two (contDiffAt_fst.comp p₀ contDiffAt_fst)
  have hcμ : IsC1LipAt (fun p : HotParam × HotW => p.1.2.1) p₀ :=
    IsC1LipAt.of_contDiffAt_two ((contDiffAt_fst.comp p₀.1 contDiffAt_snd).comp p₀ contDiffAt_fst)
  have hcR : IsC1LipAt (fun p : HotParam × HotW => hotR c₀ β p.1.1) p₀ :=
    IsC1LipAt.of_contDiffAt_two (((contDiffAt_hotR_param c₀ β ha0).comp p₀ contDiffAt_fst).of_le (by simp))
  have hcwp : IsC1LipAt (fun p : HotParam × HotW => hotwp ν p.1.1 β p.1.2.2.1 p.1.2.2.2) p₀ :=
    IsC1LipAt.of_contDiffAt_two (((contDiffAt_hotwp_param hν β ha0 hlam0).comp p₀ contDiffAt_fst).of_le (by simp))
  obtain ⟨r_a, hr_a, hWa⟩ := CWDeriv.of_isC1LipAt hca
  obtain ⟨r_μ, hr_μ, hWμ⟩ := CWDeriv.of_isC1LipAt hcμ
  obtain ⟨r_R, hr_R, hWR⟩ := CWDeriv.of_isC1LipAt hcR
  obtain ⟨r_wp, hr_wp, hWwp⟩ := CWDeriv.of_isC1LipAt hcwp
  let r : ℝ := min (min r_adm r_a) (min r_μ (min r_R r_wp))
  have hr : 0 < r := lt_min (lt_min hr_adm hr_a) (lt_min hr_μ (lt_min hr_R hr_wp))
  have hr_le_adm : r ≤ r_adm := (min_le_left _ _).trans (min_le_left _ _)
  have hadm : ∀ p ∈ ball p₀ r, p.1 ∈ HotAdmParam ν c₀ β :=
    fun p hp => (hball_adm (ball_subset_ball hr_le_adm hp)).1
  have haLow : ∀ p ∈ ball p₀ r, p₀.1.1 / 2 ≤ p.1.1 :=
    fun p hp => (hball_adm (ball_subset_ball hr_le_adm hp)).2.le
  set aMin : ℝ := p₀.1.1 / 2 with haMin_def
  have haMin : 0 < aMin := by positivity
  have hWa' := hWa.shrink hr ((min_le_left _ _).trans (min_le_right _ _))
  have hWμ' := hWμ.shrink hr ((min_le_right _ _).trans (min_le_left _ _))
  have hWR' := hWR.shrink hr ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hWwp' := hWwp.shrink hr ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Basic building blocks
  have hW_1 : CWDeriv p₀ r (fun (_ : HotParam × HotW) (_ : ℝ) => (1 : ℝ)) (fun _ => 1) :=
    CWDeriv.const_t p₀ hr (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one)
      (C := 1) zero_le_one (fun _ _ => by norm_num) continuousOn_const
  have hW_R_sub1 := hWR'.sub hW_1
  have hW_t : CWDeriv p₀ r (fun (_ : HotParam × HotW) (t : ℝ) => t) (fun t => 1 + t) :=
    CWDeriv.const_t p₀ hr (fun t => t) (fun t => 1 + t) (fun t ht => by linarith)
      (C := 1) zero_le_one (fun t ht => by rw [abs_of_nonneg ht, one_mul]; linarith) continuousOn_id
  have hW_x : CWDeriv p₀ r (fun p t => hotR c₀ β p.1.1 + t) (fun t => 1 + t) :=
    (hWR'.mono_weight (fun t ht => by linarith) (C := 1) zero_le_one (fun t ht => by linarith)).add hW_t
  have hW_x_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), 1 * (1 + t) ≤ hotR c₀ β p.1.1 + t := by
    intro p hp t ht; linarith [(hadm p hp).2.2.1]
  have hW_x_inv := hW_x.inv_of_lower (fun t ht => by linarith) one_pos hW_x_low
  have hW_x2 := hW_x.mul hW_x
  have hW_ax2 : CWDeriv p₀ r (fun p t => p.1.1 * (hotR c₀ β p.1.1 + t) ^ 2) (fun t => (1 + t) ^ 2) :=
    ((hWa'.mul hW_x2).mono_weight (W' := fun t => (1 + t) ^ 2) (fun t ht => by positivity)
      (C := 1) zero_le_one (fun t ht => by rw [one_mul, one_mul, sq])).congr
      (fun p _ t _ => by ring)
  have hW_ax2_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      aMin * (1 + t) ^ 2 ≤ p.1.1 * (hotR c₀ β p.1.1 + t) ^ 2 := by
    intro p hp t ht
    have h1 : (1 + t) ^ 2 ≤ (hotR c₀ β p.1.1 + t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [(hadm p hp).2.2.1]) 2
    exact mul_le_mul (haLow p hp) h1 (by positivity) (haMin.le.trans (haLow p hp))
  have hW_eps_inv := hW_ax2.inv_of_lower (fun t ht => by positivity) haMin hW_ax2_low
  have hEps_mem : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      (p.1.1 * (hotR c₀ β p.1.1 + t) ^ 2)⁻¹ ∈ Ioc (0 : ℝ) (1 / aMin) := by
    intro p hp t ht
    have hlow := hW_ax2_low p hp t ht
    refine ⟨inv_pos.mpr (lt_of_lt_of_le (by positivity) hlow), ?_⟩
    rw [one_div]
    exact inv_anti₀ haMin (le_trans (le_mul_of_one_le_right haMin.le (by nlinarith : 1 ≤ (1 + t) ^ 2)) hlow)
  -- `hotPhi ∘ ε` and `hotXi ∘ ε`
  have hW_phi := hW_eps_inv.comp_scalar (fun t ht => by rw [inv_le_one₀ (by positivity)]; nlinarith)
    (g := hotPhi) (g' := hotPhiD) (S := Ioc 0 (1 / aMin)) (B₀ := 1) (B₁ := 1) (B₂ := 6)
    zero_le_one zero_le_one (by norm_num) hEps_mem
    (fun u hu => hasDerivAt_hotPhi hu.1)
    (fun u hu => by rw [abs_of_nonneg (show 0 ≤ hotPhi u from phiM_nonneg 0 u)]; exact hotPhi_le_one hu.1.le)
    (fun u hu => abs_hotPhiD_le hu.1.le)
    (fun u hu v hv => hotPhiD_lip hu.1 hv.1)
    (fun u hu => (hasDerivAt_hotPhiD hu.1).continuousAt.continuousWithinAt)
  have hW_xi := hW_eps_inv.comp_scalar (fun t ht => by rw [inv_le_one₀ (by positivity)]; nlinarith)
    (g := hotXi) (g' := hotPsi) (S := Ioc 0 (1 / aMin)) (B₀ := 1 / aMin) (B₁ := 1) (B₂ := 3)
    (by positivity) zero_le_one (by norm_num) hEps_mem
    (fun u hu => hasDerivAt_hotXi hu.1)
    (fun u hu => by
      unfold hotXi
      have h1 : |∫ s in (0 : ℝ)..u, hotPsi s| ≤ 1 * |u - 0| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          (C := 1) (f := hotPsi) (fun s hs => by
            rw [uIoc_of_le hu.1.le] at hs; rw [Real.norm_eq_abs]; exact abs_hotPsi_le hs.1)
        simpa [Real.norm_eq_abs] using h
      rw [sub_zero, one_mul, abs_of_pos hu.1] at h1
      exact h1.trans hu.2)
    (fun u hu => abs_hotPsi_le hu.1)
    (fun u hu v hv => hotPsi_lip hu.1 hv.1)
    (continuousOn_hotPsi.mono (fun _ hu => hu.1))
  -- `hotXi (1 / (a R²))` and `log R`
  have hW_aR2 : CWDeriv p₀ r (fun p _ => p.1.1 * hotR c₀ β p.1.1 ^ 2) (fun _ => 1) :=
    ((hWa'.mul (hWR'.mul hWR')).mono_weight (W' := fun _ => 1) (fun _ _ => zero_le_one)
      (C := 1) zero_le_one (fun _ _ => by norm_num)).congr (fun p _ _ _ => by ring)
  have hW_epsR := hW_aR2.inv_of_lower (fun _ _ => zero_lt_one) haMin
    (fun p hp _ _ => by
      have h1 : 1 ≤ hotR c₀ β p.1.1 ^ 2 := by nlinarith [(hadm p hp).2.2.1]
      nlinarith [haLow p hp])
  have hW_xiR := hW_epsR.comp_scalar (fun _ _ => by norm_num)
    (g := hotXi) (g' := hotPsi) (S := Ioc 0 (1 / aMin)) (B₀ := 1 / aMin) (B₁ := 1) (B₂ := 3)
    (by positivity) zero_le_one (by norm_num)
    (fun p hp _ _ => by
      have h1 : aMin ≤ p.1.1 * hotR c₀ β p.1.1 ^ 2 := by
        have hR1 : 1 ≤ hotR c₀ β p.1.1 ^ 2 := by nlinarith [(hadm p hp).2.2.1]
        nlinarith [haLow p hp]
      exact ⟨inv_pos.mpr (lt_of_lt_of_le haMin h1), by rw [one_div]; exact inv_anti₀ haMin h1⟩)
    (fun u hu => hasDerivAt_hotXi hu.1)
    (fun u hu => by
      unfold hotXi
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (C := 1) (f := hotPsi) (fun s hs => by
          rw [uIoc_of_le hu.1.le] at hs; rw [Real.norm_eq_abs]; exact abs_hotPsi_le hs.1)
      rw [Real.norm_eq_abs, sub_zero, one_mul, abs_of_pos hu.1] at h
      exact h.trans hu.2)
    (fun u hu => abs_hotPsi_le hu.1)
    (fun u hu v hv => hotPsi_lip hu.1 hv.1)
    (continuousOn_hotPsi.mono (fun _ hu => hu.1))
  have hlog_inv_c : ContinuousOn (fun u : ℝ => u⁻¹) (Icc (1 : ℝ) 2) :=
    continuousOn_inv₀.mono (fun u hu => (by linarith [hu.1] : (0 : ℝ) < u).ne')
  have hW_logR := hWR'.comp_scalar (fun _ _ => le_rfl)
    (g := Real.log) (g' := fun u => u⁻¹) (S := Icc (1 : ℝ) 2) (B₀ := 2) (B₁ := 1) (B₂ := 1)
    (by norm_num) zero_le_one zero_le_one
    (fun p hp _ _ => ⟨(hadm p hp).2.2.1.le, (hadm p hp).2.2.2.1.le⟩)
    (fun u hu => Real.hasDerivAt_log (by linarith [hu.1]))
    (fun u hu => by
      rw [abs_of_nonneg (Real.log_nonneg hu.1)]
      exact (Real.log_le_sub_one_of_pos (by linarith [hu.1])).trans (by linarith [hu.2]))
    (fun u hu => by rw [abs_of_pos (inv_pos.mpr (by linarith [hu.1]))]; exact inv_le_one_of_one_le₀ hu.1)
    (fun u hu v hv => by
      have hu0 : 0 < u := by linarith [hu.1]
      have hv0 : 0 < v := by linarith [hv.1]
      rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp [hu0.ne', hv0.ne'], abs_div,
        abs_sub_comm, abs_of_pos (mul_pos hu0 hv0), one_mul]
      exact div_le_self (abs_nonneg _) (by nlinarith [hu.1, hv.1]))
    hlog_inv_c
  have hW_inv1 : CWDeriv p₀ r (fun (_ : HotParam × HotW) (t : ℝ) => (1 + t)⁻¹) (fun _ => 1) :=
    CWDeriv.const_t p₀ hr (fun t => (1 + t)⁻¹) (fun _ => 1) (fun _ _ => zero_le_one)
      (C := 1) zero_le_one (fun t ht => by
        rw [abs_of_pos (inv_pos.mpr (by linarith)), one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
      ((continuousOn_const.add continuousOn_id).inv₀ (fun t ht => (by linarith [mem_Ici.mp ht] : (0 : ℝ) < 1 + t).ne'))
  have hW_ratio : CWDeriv p₀ r (fun p t => (hotR c₀ β p.1.1 + t) / (1 + t)) (fun _ => 1) :=
    (hW_1.add ((hW_R_sub1.mul hW_inv1).mono_weight (W' := fun _ => 1) (fun _ _ => zero_le_one)
      (C := 1) zero_le_one (fun _ _ => by norm_num))).congr
      (fun p _ t ht => by field_simp [show (1 + t) ≠ 0 by linarith]; ring)
  have hW_log_ratio := hW_ratio.comp_scalar (fun _ _ => le_rfl)
    (g := Real.log) (g' := fun u => u⁻¹) (S := Icc (1 : ℝ) 2) (B₀ := 2) (B₁ := 1) (B₂ := 1)
    (by norm_num) zero_le_one zero_le_one
    (fun p hp t ht => by
      have hR1 := (hadm p hp).2.2.1
      have hR2 := (hadm p hp).2.2.2.1
      exact ⟨by rw [one_le_div (by linarith)]; linarith,
             by rw [div_le_iff₀ (by linarith)]; linarith⟩)
    (fun u hu => Real.hasDerivAt_log (by linarith [hu.1]))
    (fun u hu => by
      rw [abs_of_nonneg (Real.log_nonneg hu.1)]
      exact (Real.log_le_sub_one_of_pos (by linarith [hu.1])).trans (by linarith [hu.2]))
    (fun u hu => by rw [abs_of_pos (inv_pos.mpr (by linarith [hu.1]))]; exact inv_le_one_of_one_le₀ hu.1)
    (fun u hu v hv => by
      have hu0 : 0 < u := by linarith [hu.1]
      have hv0 : 0 < v := by linarith [hv.1]
      rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp [hu0.ne', hv0.ne'], abs_div,
        abs_sub_comm, abs_of_pos (mul_pos hu0 hv0), one_mul]
      exact div_le_self (abs_nonneg _) (by nlinarith [hu.1, hv.1]))
    hlog_inv_c
  -- `hotOmega` and `hotOmegaD`
  have hW_om : CWDeriv p₀ r (fun p t => hotOmega p.2 t) (fun _ => 1) :=
    CWDeriv.of_linear p₀ hr (fun p t => hotOmega p.2 t) (fun _ => 1) (fun _ _ => zero_le_one)
      (fun t _ => ⟨fun x y => (hotOmega_isLinear t).map_add x.2 y.2,
                   fun c x => (hotOmega_isLinear t).map_smul c x.2⟩)
      (C := 1) zero_le_one (fun v t ht => by
        rw [one_mul, one_mul]; exact (abs_hotOmega_le v.2 ht).trans (norm_snd_le v))
      (fun v => (continuous_hotOmega v.2).continuousOn)
  have hW_omD : CWDeriv p₀ r (fun p t => hotOmegaD p.2 t) (fun t => (1 + t)⁻¹) :=
    CWDeriv.of_linear p₀ hr (fun p t => hotOmegaD p.2 t) (fun t => (1 + t)⁻¹)
      (fun t ht => by positivity)
      (fun t _ => ⟨fun x y => (hotOmegaD_isLinear t).map_add x.2 y.2,
                   fun c x => (hotOmegaD_isLinear t).map_smul c x.2⟩)
      (C := 1) zero_le_one (fun v t ht => by
        rw [one_mul]
        calc |hotOmegaD v.2 t| ≤ ‖v.2‖ / (1 + t) ^ 2 := abs_hotOmegaD_le v.2 ht
          _ ≤ ‖v.2‖ / (1 + t) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by nlinarith)
          _ = (1 + t)⁻¹ * ‖v.2‖ := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ (1 + t)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity))
      (fun v => (continuous_hotOmegaD v.2).continuousOn)
  -- `E` of weight `1 / (1 + t)²`
  have hW_wplus :=
    ((((hWwp'.add (hW_logR.const_mul 2)).sub (hW_log_ratio.const_mul 2)).add hW_xi).sub hW_xiR).add hW_om
  have hW_inv1sq : CWDeriv p₀ r (fun (_ : HotParam × HotW) (t : ℝ) => 1 / (1 + t) ^ 2)
      (fun t => 1 / (1 + t) ^ 2) :=
    CWDeriv.const_t p₀ hr (fun t => 1 / (1 + t) ^ 2) (fun t => 1 / (1 + t) ^ 2)
      (fun t ht => by positivity) (C := 1) zero_le_one
      (fun t ht => by rw [abs_of_pos (by positivity), one_mul])
      (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        (fun t ht => pow_ne_zero 2 (by linarith [mem_Ici.mp ht] : (0 : ℝ) < 1 + t).ne'))
  have hW_E : CWDeriv p₀ r (fun p t => hotE_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t) ^ 2) :=
    (((hW_wplus.exp_of_weight_one).mul hW_inv1sq).mono_weight (W' := fun t => 1 / (1 + t) ^ 2)
      (fun t ht => by positivity) (C := 1) zero_le_one (fun t ht => by rw [one_mul])).congr
      (fun p hp t ht => by
        have ha := (hadm p hp).1
        have hR0 : 0 < hotR c₀ β p.1.1 := by linarith [(hadm p hp).2.2.1]
        have hx0 : 0 < hotR c₀ β p.1.1 + t := by linarith
        have h1t : 0 < 1 + t := by linarith
        have hwplus : Wfree p.1.1 (hotR c₀ β p.1.1) (hotwp ν p.1.1 β p.1.2.2.1 p.1.2.2.2)
            (hotR c₀ β p.1.1 + t) + hotOmega p.2 t + 2 * log (1 + t) =
            hotwp ν p.1.1 β p.1.2.2.1 p.1.2.2.2 + 2 * log (hotR c₀ β p.1.1) -
            2 * log ((hotR c₀ β p.1.1 + t) / (1 + t)) +
            hotXi ((p.1.1 * (hotR c₀ β p.1.1 + t) ^ 2)⁻¹) -
            hotXi ((p.1.1 * hotR c₀ β p.1.1 ^ 2)⁻¹) + hotOmega p.2 t := by
          rw [Wfree_eq_hotG ha hR0 hx0]; unfold hotG
          rw [Real.log_div hx0.ne' h1t.ne', one_div, one_div]; ring
        unfold hotE_y
        rw [← hwplus, show 2 * log (1 + t) = ((2 : ℕ) : ℝ) * log (1 + t) by norm_num,
          Real.exp_add (Wfree p.1.1 (hotR c₀ β p.1.1) (hotwp ν p.1.1 β p.1.2.2.1 p.1.2.2.2)
            (hotR c₀ β p.1.1 + t) + hotOmega p.2 t),
          exp_nat_mul, exp_log h1t]
        field_simp [h1t.ne'])
  -- `w'` of weight `(1 + t)⁻¹` and `E'` of weight `1 / (1 + t)`
  have hW_wd : CWDeriv p₀ r (fun p t => hotwd_y c₀ β p.1 p.2 t) (fun t => (1 + t)⁻¹) :=
    ((((hW_x_inv.const_mul (-2)).mul hW_phi).mono_weight (W' := fun t => (1 + t)⁻¹)
      (fun t ht => by positivity) (C := 1) zero_le_one (fun t ht => by rw [one_mul, mul_one])).add
      hW_omD).congr (fun p hp t ht => by
        unfold hotwd_y
        rw [vA_eq_phi (hadm p hp).1 (by linarith [(hadm p hp).2.2.1]), one_div, div_eq_mul_inv]; ring)
  have hW_Ed : CWDeriv p₀ r (fun p t => hotEd_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t)) :=
    (hW_E.mul hW_wd).mono_weight (W' := fun t => 1 / (1 + t)) (fun t ht => by positivity)
      (C := 1) zero_le_one (fun t ht => by
        rw [one_mul]
        have h1 : 1 ≤ (1 + t) ^ 2 := by nlinarith
        calc 1 / (1 + t) ^ 2 * (1 + t)⁻¹ = 1 / ((1 + t) ^ 2 * (1 + t)) := by
              rw [one_div, one_div, ← mul_inv]
          _ ≤ 1 / (1 * (1 + t)) :=
              one_div_le_one_div_of_le (by linarith) (mul_le_mul_of_nonneg_right h1 (by linarith))
          _ = 1 / (1 + t) := by rw [one_mul])
  -- `Q`, `√Q`, `k_r`
  have hW_Q : CWDeriv p₀ r (fun p t => hotQ_y ν c₀ β p.1 p.2 t) (fun t => (1 + t) ^ 2) :=
    (((((hWa'.mul hWa').mul hW_x2).const_mul (1 / (4 * ν ^ 2))).mono_weight
        (W' := fun t => (1 + t) ^ 2) (fun t ht => by positivity) (C := 1) zero_le_one
        (fun t ht => by simp only [one_mul, sq, le_refl])).add
      ((((hW_E.mono_weight (W' := fun _ => 1) (fun _ _ => zero_le_one) (C := 1) zero_le_one
          (fun t ht => by rw [one_mul, div_le_one (by positivity)]; nlinarith)).sub hWμ').const_mul
        (1 / ν)).mono_weight (W' := fun t => (1 + t) ^ 2) (fun t ht => by positivity)
        (C := 1) zero_le_one (fun t ht => by rw [one_mul]; nlinarith))).congr
      (fun p _ t _ => by unfold hotQ_y; ring)
  have hQ_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      (aMin ^ 2 / (8 * ν ^ 2)) * (1 + t) ^ 2 ≤ hotQ_y ν c₀ β p.1 p.2 t := by
    intro p hp t ht
    obtain ⟨ha, -, hR1, -, hμ, h8, -⟩ := hadm p hp
    have hE0 : 0 < hotE_y ν c₀ β p.1 p.2 t := exp_pos _
    have h8t : 8 * ν * p.1.2.1 ≤ p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 := by
      have : p.1.1 ^ 2 * hotR c₀ β p.1.1 ^ 2 ≤ p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
      linarith
    have hμ_le : p.1.2.1 / ν ≤ p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 / (8 * ν ^ 2) := by
      rw [div_le_div_iff₀ hν (by positivity)]
      calc p.1.2.1 * (8 * ν ^ 2) = ν * (8 * ν * p.1.2.1) := by ring
        _ ≤ ν * (p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2) := mul_le_mul_of_nonneg_left h8t hν.le
        _ = p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 * ν := by ring
    have ha_le : aMin ^ 2 * (1 + t) ^ 2 ≤ p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ haMin.le (haLow p hp) 2)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (sq_nonneg _)
    have hQge : p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 / (8 * ν ^ 2) ≤ hotQ_y ν c₀ β p.1 p.2 t := by
      unfold hotQ_y
      have hEn : 0 ≤ hotE_y ν c₀ β p.1 p.2 t / ν := div_nonneg hE0.le hν.le
      have e : p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 / (4 * ν ^ 2) + (hotE_y ν c₀ β p.1 p.2 t - p.1.2.1) / ν =
          2 * (p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 / (8 * ν ^ 2)) + hotE_y ν c₀ β p.1 p.2 t / ν -
          p.1.2.1 / ν := by ring
      linarith
    calc (aMin ^ 2 / (8 * ν ^ 2)) * (1 + t) ^ 2
        = aMin ^ 2 * (1 + t) ^ 2 / (8 * ν ^ 2) := by ring
      _ ≤ p.1.1 ^ 2 * (hotR c₀ β p.1.1 + t) ^ 2 / (8 * ν ^ 2) :=
          div_le_div_of_nonneg_right ha_le (by positivity)
      _ ≤ hotQ_y ν c₀ β p.1 p.2 t := hQge
  have hW_sqrtQ := hW_Q.sqrt_of_lower (fun t ht => by linarith) (by positivity) hQ_low
  have hW_kR : CWDeriv p₀ r (fun p t => hotkR_y ν c₀ β p.1 p.2 t) (fun t => 1 + t) :=
    hW_sqrtQ.const_mul 2
  have hsqrtQ_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      (aMin / (2 * √2 * ν)) * (1 + t) ≤ √(hotQ_y ν c₀ β p.1 p.2 t) := by
    intro p hp t ht
    have h1 := Real.sqrt_le_sqrt (hQ_low p hp t ht)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)] at h1
    have h2 : √(aMin ^ 2 / (8 * ν ^ 2)) = aMin / (2 * √2 * ν) := by
      have h8 : (8 : ℝ) = (2 * √2) ^ 2 := by
        have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
      rw [h8, show aMin ^ 2 / ((2 * √2) ^ 2 * ν ^ 2) = (aMin / (2 * √2 * ν)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rwa [h2] at h1
  have hkR_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      (aMin / (√2 * ν)) * (1 + t) ≤ hotkR_y ν c₀ β p.1 p.2 t := by
    intro p hp t ht
    unfold hotkR_y
    have := hsqrtQ_low p hp t ht
    have e : aMin / (√2 * ν) * (1 + t) = 2 * (aMin / (2 * √2 * ν) * (1 + t)) := by ring
    linarith
  -- `ρ_r` of weight `1 / (1 + t)`
  have hW_ax_lin := ((hWa'.mul hW_x).const_mul (1 / (2 * ν))).mono_weight (W' := fun t => 1 + t)
    (fun t ht => by linarith) (C := 1) zero_le_one (fun t ht => by simp only [one_mul, le_refl])
  have hW_den1 := hW_sqrtQ.add hW_ax_lin
  have hden1_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      (aMin / (2 * √2 * ν)) * (1 + t) ≤
        √(hotQ_y ν c₀ β p.1 p.2 t) + 1 / (2 * ν) * (p.1.1 * (hotR c₀ β p.1.1 + t)) := by
    intro p hp t ht
    have h1 := hsqrtQ_low p hp t ht
    have h2 : 0 ≤ 1 / (2 * ν) * (p.1.1 * (hotR c₀ β p.1.1 + t)) := by
      have := (hadm p hp).1; have := (hadm p hp).2.2.1; positivity
    linarith
  have hW_V := ((hW_E.mono_weight (W' := fun _ => 1) (fun _ _ => zero_le_one) (C := 1) zero_le_one
    (fun t ht => by rw [one_mul, div_le_one (by positivity)]; nlinarith)).sub hWμ').const_mul (1 / ν)
  have hW_rhoR : CWDeriv p₀ r (fun p t => hotrhoR_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t)) :=
    ((hW_V.mul (hW_den1.inv_of_lower (fun t ht => by linarith) (by positivity) hden1_low)).mono_weight
      (W' := fun t => 1 / (1 + t)) (fun t ht => by positivity) (C := 1) zero_le_one
      (fun t ht => by rw [one_mul, one_mul, one_div])).congr
      (fun p hp t ht => by
        have hQpos : 0 < hotQ_y ν c₀ β p.1 p.2 t := lt_of_lt_of_le (by positivity) (hQ_low p hp t ht)
        rw [hotrhoR_y_rationalized hν (hadm p hp).1 (hadm p hp).2.2.1.le ht hQpos]; ring)
  -- `ρ_r'` of weight `1 / (1 + t)²`
  have hW_num2 := (((hWa'.mul hW_rhoR).const_mul (-1)).mono_weight (W' := fun t => 1 / (1 + t))
    (fun t ht => by positivity) (C := 1) zero_le_one (fun t ht => by rw [one_mul])).add hW_Ed
  have hW_den2_inv := (hW_sqrtQ.const_mul (2 * ν)).inv_of_lower (fun t ht => by linarith)
    (by positivity : 0 < aMin / √2) (fun p hp t ht => by
      have h1 := hsqrtQ_low p hp t ht
      have e : aMin / √2 * (1 + t) = 2 * ν * (aMin / (2 * √2 * ν) * (1 + t)) := by
        field_simp [hν.ne']
      rw [e]; exact mul_le_mul_of_nonneg_left h1 (by positivity))
  have hW_rhoRd : CWDeriv p₀ r (fun p t => hotrhoRd_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t) ^ 2) :=
    ((hW_num2.mul hW_den2_inv).mono_weight (W' := fun t => 1 / (1 + t) ^ 2)
      (fun t ht => by positivity) (C := 1) zero_le_one
      (fun t ht => by rw [one_mul, one_div, one_div, sq, mul_inv])).congr
      (fun p hp t ht => by
        have hQpos : 0 < hotQ_y ν c₀ β p.1 p.2 t := lt_of_lt_of_le (by positivity) (hQ_low p hp t ht)
        rw [hotrhoRd_y_algebraic hν hQpos, div_eq_mul_inv]; ring)
  -- Unpack `CWDeriv` witnesses into `HotCoeffWDeriv`
  obtain ⟨DE, hE_W, hE_c, hDE_c⟩ := hW_E
  obtain ⟨Dwd, -, -, -⟩ := hW_wd
  obtain ⟨DEd, -, -, -⟩ := hW_Ed
  obtain ⟨DkR, hkR_W, hkR_c, hDkR_c⟩ := hW_kR
  obtain ⟨DrhoR, hrhoR_W, hrhoR_c, hDrhoR_c⟩ := hW_rhoR
  obtain ⟨DrhoRd, hrhoRd_W, hrhoRd_c, hDrhoRd_c⟩ := hW_rhoRd
  exact ⟨r, aMin, DE, Dwd, DEd, DkR, DrhoR, DrhoRd,
    { hr := hr, hadm := hadm, haMin := haMin, haLow := haLow,
      hE := hE_W, hEc := hE_c, hDEc := hDE_c,
      hkR := hkR_W, hkR_low := hkR_low, hkRc := hkR_c, hDkRc := hDkR_c,
      hrhoR := hrhoR_W, hrhoRc := hrhoR_c, hDrhoRc := hDrhoR_c,
      hrhoRd := hrhoRd_W, hrhoRdc := hrhoRd_c, hDrhoRdc := hDrhoRd_c }⟩

/-! ### The maps `hotRhoRMap` and `hotSMap`, and their `C^{1,1}` Fréchet regularity -/

lemma hotrhoR_y_bdd_cont {ν c₀ β : ℝ} (hν : 0 < ν) {p : HotParam × HotW}
    (hp : p.1 ∈ HotAdmParam ν c₀ β) :
    ContinuousOn (fun t => hotrhoR_y ν c₀ β p.1 p.2 t) (Ici 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Ici (0 : ℝ), |(1 + (y : ℝ)) * hotrhoR_y ν c₀ β p.1 p.2 y| ≤ B := by
  obtain ⟨r, aMin, DE, Dwd, DEd, DkR, DrhoR, DrhoRd, C⟩ := hotCoeffWDeriv_of_adm hν hp
  obtain ⟨M₀, -, -, hM₀, -, -, b0, -, -⟩ := C.hrhoR.hbd
  refine ⟨C.hrhoRc p (mem_ball_self C.hr), M₀, hM₀, fun y => ?_⟩
  have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
  rw [abs_mul, abs_of_pos (by linarith)]
  have hbd := b0 p (mem_ball_self C.hr) y hy
  calc (1 + (y : ℝ)) * |hotrhoR_y ν c₀ β p.1 p.2 y|
      ≤ (1 + (y : ℝ)) * (M₀ * (1 / (1 + y))) := mul_le_mul_of_nonneg_left hbd (by linarith)
    _ = M₀ := by field_simp [show (1 + (y : ℝ)) ≠ 0 by linarith]

/-- Weighted large Riccati root `hotRhoRMap(q, ψ)(y) = (1 + y) ρ_r(q, ψ, y) ∈ HotS`
(defined to be `0` outside `HotAdmParam`). -/
noncomputable def hotRhoRMap (ν c₀ β : ℝ) (p : HotParam × HotW) : HotS :=
  if h : 0 < ν ∧ p.1 ∈ HotAdmParam ν c₀ β then
    let hbc := hotrhoR_y_bdd_cont h.1 h.2
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => (1 + (y : ℝ)) * hotrhoR_y ν c₀ β p.1 p.2 y)
      ((continuous_const.add continuous_subtype_val).mul
        (hbc.1.comp_continuous continuous_subtype_val (fun y => y.2)))
      hbc.2.choose
      (fun y => by rw [Real.norm_eq_abs]; exact hbc.2.choose_spec.2 y)
  else 0

lemma hotRhoRMap_apply {ν c₀ β : ℝ} (hν : 0 < ν) {p : HotParam × HotW}
    (hp : p.1 ∈ HotAdmParam ν c₀ β) (y : Ici (0 : ℝ)) :
    hotRhoRMap ν c₀ β p y = (1 + (y : ℝ)) * hotrhoR_y ν c₀ β p.1 p.2 y := by
  unfold hotRhoRMap
  have h : 0 < ν ∧ p.1 ∈ HotAdmParam ν c₀ β := ⟨hν, hp⟩
  simp only [h]
  rfl

/-- `hotRhoRMap` is `IsC1LipAt` into `HotS` at every `(q₀, ψ₀)` with `q₀ ∈ HotAdmParam ν c₀ β`. -/
theorem isC1LipAt_hotRhoRMap {ν c₀ β : ℝ} (hν : 0 < ν)
    {p₀ : HotParam × HotW} (hq₀ : p₀.1 ∈ HotAdmParam ν c₀ β) :
    IsC1LipAt (hotRhoRMap ν c₀ β) p₀ := by
  obtain ⟨r, aMin, DE, Dwd, DEd, DkR, DrhoR, DrhoRd, C⟩ := hotCoeffWDeriv_of_adm hν hq₀
  have hW1 : WDeriv p₀ r (fun (_ : HotParam × HotW) (t : ℝ) => 1 + t)
      (fun _ _ _ => 0) (fun t => 1 + t) :=
    WDeriv.const_t p₀ C.hr (fun t => 1 + t) (fun t => 1 + t)
      (fun t ht => by linarith) (C := 1) zero_le_one
      (fun t ht => by rw [abs_of_pos (by linarith), one_mul])
  have hmul : WDeriv p₀ r (fun p t => (1 + t) * hotrhoR_y ν c₀ β p.1 p.2 t)
      (fun p v t => 0 * hotrhoR_y ν c₀ β p.1 p.2 t + (1 + t) * DrhoR p v t) (fun _ => 1) :=
    (hW1.mul C.hrhoR).mono_weight (fun _ _ => zero_le_one) (C := 1) zero_le_one (fun t ht => by
      have : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [show (1 + t) ≠ 0 by linarith]
      linarith)
  refine hmul.to_bcf_isC1LipAt (fun p hp y => hotRhoRMap_apply hν (C.hadm p hp) y) ?_
  intro p hp v
  exact (continuousOn_const.mul (C.hrhoRc p hp)).add
    ((continuousOn_const.add continuousOn_id).mul (C.hDrhoRc p hp v))

/-- Raw value of the Riccati map `(1 + y) ∫_{t > y} exp(-∫_y^t k_r) (ρ_r' - σ²) dt`. -/
noncomputable def hotSVal (ν c₀ β : ℝ) (q : HotParam) (ψ : HotW) (η : HotS) (y : ℝ) : ℝ :=
  (1 + y) * ∫ t in Ioi y,
    exp (-∫ u in y..t, hotkR_y ν c₀ β q ψ u) * (hotrhoRd_y ν c₀ β q ψ t - hotSig η t ^ 2)

/-- Agreement of `hotSVal` with the snapshot's `back K (ρ_r' - σ²)` from `HotFuel.lean`. -/
lemma hotSVal_eq_back {ν c₀ β : ℝ} {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1)
    (ψ : HotW) (η : HotS) {y : ℝ} (hy : 0 ≤ y)
    (hk_cont : ContinuousOn (fun t => hotkR_y ν c₀ β q ψ t) (Ici 0)) :
    hotSVal ν c₀ β q ψ η y =
      (1 + y) * back (fun x => ∫ s in hotR c₀ β q.1..x,
        kR ν q.1 q.2.1 (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR ψ)) s)
        (fun x => rhoRd ν q.1 q.2.1
          (Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
            (hotWEquiv (hotR c₀ β q.1) hR ψ))
          (Etr' (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2)) (vA q.1)
            (hotWEquiv (hotR c₀ β q.1) hR ψ)) x -
          sigOf (hotSEquiv (hotR c₀ β q.1) hR η) x ^ 2)
        (hotR c₀ β q.1 + y) := by
  set R := hotR c₀ β q.1
  set W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
  set τw := hotWEquiv R hR ψ
  set τs := hotSEquiv R hR η
  set K := fun x => ∫ s in R..x, kR ν q.1 q.2.1 (Etr W τw) s
  unfold hotSVal back
  congr 1
  rw [← MeasureTheory.integral_const_mul, integral_Ioi_comp_add_left]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hyt : y ≤ t := (mem_Ioi.mp ht).le
  have ht0 : 0 ≤ t := le_trans hy hyt
  dsimp only
  rw [← hotrhoRd_y_eq_rhoRd hR ψ ht0, sigOf_hotSEquiv R hR η ht0, ← mul_assoc, ← exp_add]
  congr 2
  have hKdiff : K (R + y) - K (R + t) = -∫ u in y..t, hotkR_y ν c₀ β q ψ u := by
    have h1 : K (R + y) = ∫ u in (0 : ℝ)..y, hotkR_y ν c₀ β q ψ u := by
      dsimp only [K]
      have hsh := intervalIntegral.integral_comp_add_left (kR ν q.1 q.2.1 (Etr W τw)) R (a := 0) (b := y)
      simp only [add_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hy] at hu
      exact (hotkR_y_eq_kR hR ψ hu.1).symm
    have h2 : K (R + t) = ∫ u in (0 : ℝ)..t, hotkR_y ν c₀ β q ψ u := by
      dsimp only [K]
      have hsh := intervalIntegral.integral_comp_add_left (kR ν q.1 q.2.1 (Etr W τw)) R (a := 0) (b := t)
      simp only [add_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht0] at hu
      exact (hotkR_y_eq_kR hR ψ hu.1).symm
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      ((hk_cont.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable (μ := volume))
      ((hk_cont.mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable (μ := volume))
    linarith
  linarith

set_option maxHeartbeats 600000 in
/-- Continuity and uniform bound of `hotSVal` for any admissible `(q, ψ, η)`, allowing us to define
`hotSMap : (HotParam × HotW) × HotS → HotS` cleanly as a total function. -/
lemma hotSVal_bdd_cont {ν c₀ β : ℝ} (hν : 0 < ν) {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β)
    (ψ : HotW) (η : HotS) :
    ContinuousOn (hotSVal ν c₀ β q ψ η) (Ici 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Ici (0 : ℝ), |hotSVal ν c₀ β q ψ η y| ≤ B := by
  obtain ⟨r, aMin, DE, Dwd, DEd, DkR, DrhoR, DrhoRd, C⟩ :=
    hotCoeffWDeriv_of_adm hν (p₀ := (q, ψ)) hq
  have hmem : (q, ψ) ∈ ball (q, ψ) r := mem_ball_self C.hr
  obtain ⟨M₀, -, -, hM₀, -, -, b0, -, -⟩ := C.hrhoRd.hbd
  set g : ℝ → ℝ := fun t => hotrhoRd_y ν c₀ β q ψ t - hotSig η t ^ 2
  set k : ℝ → ℝ := fun t => hotkR_y ν c₀ β q ψ t
  have hgc : ContinuousOn g (Ici 0) :=
    (C.hrhoRdc (q, ψ) hmem).sub ((continuous_hotSig η).pow 2).continuousOn
  have hkc : ContinuousOn k (Ici 0) := C.hkRc (q, ψ) hmem
  set Mg : ℝ := M₀ + ‖η‖ ^ 2
  have hMg : 0 ≤ Mg := by positivity
  have hgb : ∀ t ≥ (0 : ℝ), |g t| ≤ Mg * (1 / (1 + t) ^ 2) := by
    intro t ht
    have h1 := b0 _ hmem t ht
    have h2 : |hotSig η t ^ 2| ≤ ‖η‖ ^ 2 * (1 / (1 + t) ^ 2) := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_hotSig_le η ht) 2
      rw [sq_abs, div_pow] at h
      linarith [show ‖η‖ ^ 2 / (1 + t) ^ 2 = ‖η‖ ^ 2 * (1 / (1 + t) ^ 2) by ring]
    have htri := abs_sub (hotrhoRd_y ν c₀ β q ψ t) (hotSig η t ^ 2)
    dsimp only [g, Mg]; linarith [show (M₀ + ‖η‖ ^ 2) * (1 / (1 + t) ^ 2) =
      M₀ * (1 / (1 + t) ^ 2) + ‖η‖ ^ 2 * (1 / (1 + t) ^ 2) by ring]
  have hint_invsq : ∀ y : ℝ, 0 ≤ y → IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi y) := by
    intro y hy
    refine (integrableOn_inv_one_add_sq hy).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < 1 + t := by have : y < t := ht; linarith
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
  let B : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, k u
  have hBc : ContinuousOn B (Ici 0) := continuousOn_primitive_Ici hkc
  have hBnn : ∀ t ≥ (0 : ℝ), 0 ≤ B t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun u hu =>
      le_trans (by have := C.haMin; have := hu.1; positivity) (C.hkR_low (q, ψ) hmem u hu.1)
  have hint0 : IntegrableOn (fun t => exp (-B t) * g t) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' ((hint_invsq 0 le_rfl).const_mul Mg) ?_ ?_
    · exact ((continuous_exp.comp_continuousOn (hBc.mono Ioi_subset_Ici_self).neg).mul
        (hgc.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have he1 : exp (-B t) ≤ 1 := exp_le_one_iff.mpr (by linarith [hBnn t ht0])
      calc exp (-B t) * |g t| ≤ 1 * (Mg * (1 / (1 + t) ^ 2)) :=
            mul_le_mul he1 (hgb t ht0) (abs_nonneg _) zero_le_one
        _ = Mg * (1 / (1 + t) ^ 2) := one_mul _
  have heq_split : ∀ y ∈ Ici (0 : ℝ),
      hotSVal ν c₀ β q ψ η y = (1 + y) * exp (B y) * ∫ t in Ioi y, exp (-B t) * g t := by
    intro y hy
    unfold hotSVal
    have hcongr : ∀ t ∈ Ioi y,
        exp (-∫ u in y..t, k u) * g t = exp (B y) * (exp (-B t) * g t) := by
      intro t ht
      have hyt : y ≤ t := (mem_Ioi.mp ht).le
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hkc.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable (μ := volume))
        ((hkc.mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable (μ := volume))
      rw [← mul_assoc, ← exp_add]; congr 2; dsimp only [B]; linarith
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]
    ring
  refine ⟨ContinuousOn.congr ?_ heq_split, Mg, hMg, fun y => ?_⟩
  · exact ((continuousOn_const.add continuousOn_id).mul (continuous_exp.comp_continuousOn hBc)).mul
      (continuousOn_integral_Ioi_of_integrableOn hint0)
  · have hy : 0 ≤ (y : ℝ) := y.2
    unfold hotSVal
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + y)]
    have hinty : IntegrableOn (fun t => exp (-∫ u in (y : ℝ)..t, k u) * g t) (Ioi (y : ℝ)) := by
      have hcongr : ∀ t ∈ Ioi (y : ℝ),
          exp (-∫ u in (y : ℝ)..t, k u) * g t = exp (B y) * (exp (-B t) * g t) := by
        intro t ht
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hkc.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable (μ := volume))
          ((hkc.mono (by rw [uIcc_of_le (mem_Ioi.mp ht).le]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable (μ := volume))
        rw [← mul_assoc, ← exp_add]; congr 2; dsimp only [B]; linarith
      exact ((hint0.mono_set (Ioi_subset_Ioi hy)).const_mul (exp (B y))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hcongr t ht).symm)
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (f := fun t => exp (-∫ u in (y : ℝ)..t, k u) * g t) (μ := volume.restrict (Ioi (y : ℝ)))
    rw [Real.norm_eq_abs] at h1
    have hmono : |∫ t in Ioi (y : ℝ), exp (-∫ u in (y : ℝ)..t, k u) * g t| ≤
        Mg * (1 / (1 + y)) := by
      refine h1.trans ((setIntegral_mono_on hinty.norm ((hint_invsq y hy).const_mul Mg)
        measurableSet_Ioi fun t ht => ?_).trans ?_)
      · have hyt : (y : ℝ) ≤ t := (mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        have hKnn : 0 ≤ ∫ u in (y : ℝ)..t, k u := intervalIntegral.integral_nonneg hyt fun u hu =>
          le_trans (by have := C.haMin; have : 0 ≤ u := le_trans hy hu.1; positivity)
            (C.hkR_low (q, ψ) hmem u (le_trans hy hu.1))
        calc exp (-∫ u in (y : ℝ)..t, k u) * |g t| ≤ 1 * (Mg * (1 / (1 + t) ^ 2)) :=
              mul_le_mul (exp_le_one_iff.mpr (by linarith)) (hgb t (le_trans hy hyt))
                (abs_nonneg _) zero_le_one
          _ = Mg * (1 / (1 + t) ^ 2) := one_mul _
      · rw [MeasureTheory.integral_const_mul, integral_inv_one_add_sq hy]
    calc (1 + (y : ℝ)) * |∫ t in Ioi (y : ℝ), exp (-∫ u in (y : ℝ)..t, k u) * g t|
        ≤ (1 + (y : ℝ)) * (Mg * (1 / (1 + y))) := mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = Mg := by field_simp [show (1 + (y : ℝ)) ≠ 0 by linarith]

/-- The Riccati integral operator `𝒮_q(ω, σ)` as a map `(HotParam × HotW) × HotS → HotS`
(defined to be `0` outside `HotAdmParam`). -/
noncomputable def hotSMap (ν c₀ β : ℝ) (p : (HotParam × HotW) × HotS) : HotS :=
  if h : 0 < ν ∧ p.1.1 ∈ HotAdmParam ν c₀ β then
    let hbc := hotSVal_bdd_cont h.1 h.2 p.1.2 p.2
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => hotSVal ν c₀ β p.1.1 p.1.2 p.2 y)
      (hbc.1.comp_continuous continuous_subtype_val (fun y => y.2))
      hbc.2.choose
      (fun y => by rw [Real.norm_eq_abs]; exact hbc.2.choose_spec.2 y)
  else 0

lemma hotSMap_apply {ν c₀ β : ℝ} (hν : 0 < ν) {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β)
    (ψ : HotW) (η : HotS) (y : Ici (0 : ℝ)) :
    hotSMap ν c₀ β ((q, ψ), η) y = hotSVal ν c₀ β q ψ η y := by
  unfold hotSMap
  have h : 0 < ν ∧ q ∈ HotAdmParam ν c₀ β := ⟨hν, hq⟩
  simp only [h]
  rfl

/-- **Part 1 of Lemma `hotregv4:Frechet`**: the Riccati map `hotSMap : (HotParam × HotW) × HotS → HotS`
is `IsC1LipAt` (continuously Fréchet differentiable with locally Lipschitz Fréchet derivative)
at every `((q₀, ψ₀), η₀)` with `q₀ ∈ HotAdmParam ν c₀ β`. -/
theorem isC1LipAt_hotSMap {ν c₀ β : ℝ} (hν : 0 < ν)
    {q₀ : HotParam} (hq₀ : q₀ ∈ HotAdmParam ν c₀ β) (ψ₀ : HotW) (η₀ : HotS) :
    IsC1LipAt (hotSMap ν c₀ β) ((q₀, ψ₀), η₀) := by
  obtain ⟨r, aMin, DE, Dwd, DEd, DkR, DrhoR, DrhoRd, C⟩ :=
    hotCoeffWDeriv_of_adm hν (p₀ := (q₀, ψ₀)) hq₀
  -- Pull back `hkR` and `hrhoRd` from `HotParam × HotW` to `(HotParam × HotW) × HotS` via `fst`
  let L₁ : ((HotParam × HotW) × HotS) →L[ℝ] (HotParam × HotW) :=
    ContinuousLinearMap.fst ℝ (HotParam × HotW) HotS
  obtain ⟨r₁, hr₁, hkR'⟩ := WDeriv.comp_clm (y₀ := ((q₀, ψ₀), η₀)) L₁ C.hkR
  obtain ⟨r₂, hr₂, hrhoRd'⟩ := WDeriv.comp_clm (y₀ := ((q₀, ψ₀), η₀)) L₁ C.hrhoRd
  set r₀ := min r (min r₁ r₂)
  have hr₀ : 0 < r₀ := lt_min C.hr (lt_min hr₁ hr₂)
  have hfst_mem : ∀ z ∈ ball ((q₀, ψ₀), η₀) r₀, z.1 ∈ ball (q₀, ψ₀) r := fun z hz => by
    have h1 : dist z.1 (q₀, ψ₀) ≤ dist z ((q₀, ψ₀), η₀) := le_max_left _ _
    exact mem_ball.mpr (lt_of_le_of_lt h1 (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)))
  have hkR_s := hkR'.shrink hr₀ ((min_le_right _ _).trans (min_le_left _ _))
  have hrhoRd_s := hrhoRd'.shrink hr₀ ((min_le_right _ _).trans (min_le_right _ _))
  -- `WDeriv` of `hotSig z.2` (weight `1 / (1 + t)`) and `hotSig z.2 ^ 2` (weight `1 / (1 + t)²`)
  have hsig : WDeriv ((q₀, ψ₀), η₀) r₀ (fun z t => hotSig z.2 t) (fun _ v t => hotSig v.2 t)
      (fun t => 1 / (1 + t)) :=
    WDeriv.of_linear ((q₀, ψ₀), η₀) hr₀ (fun z t => hotSig z.2 t) (fun t => 1 / (1 + t))
      (fun t ht => by positivity)
      (fun t _ => ⟨fun x y => (hotSig_isLinear t).map_add x.2 y.2,
                   fun c x => (hotSig_isLinear t).map_smul c x.2⟩)
      (C := 1) zero_le_one (fun v t ht => by
        rw [one_mul]
        calc |hotSig v.2 t| ≤ ‖v.2‖ / (1 + t) := abs_hotSig_le v.2 ht
          _ = 1 / (1 + t) * ‖v.2‖ := by ring
          _ ≤ 1 / (1 + t) * ‖v‖ := mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity))
  have hsig2 := ((hsig.mul hsig).mono_weight (W' := fun t => 1 / (1 + t) ^ 2)
    (fun t ht => by positivity) (C := 1) zero_le_one
    (fun t ht => by rw [one_mul, one_div_mul_one_div, sq])).congr
    (φ₂ := fun z t => hotSig z.2 t ^ 2) (fun _ _ _ _ => by ring)
  have hg := hrhoRd_s.sub hsig2
  -- Apply `isC1LipAt_back_integral` from `ProfileC1_3.lean`!
  refine isC1LipAt_back_integral (c_k := aMin / (√2 * ν)) (by have := C.haMin; positivity)
    hkR_s (fun z hz t ht => C.hkR_low z.1 (hfst_mem z hz) t ht)
    (fun z hz => C.hkRc z.1 (hfst_mem z hz))
    (fun z hz v => C.hDkRc z.1 (hfst_mem z hz) v.1)
    hg
    (fun z hz => (C.hrhoRdc z.1 (hfst_mem z hz)).sub ((continuous_hotSig z.2).pow 2).continuousOn)
    (fun z hz v => (C.hDrhoRdc z.1 (hfst_mem z hz) v.1).sub
      (((continuous_hotSig v.2).mul (continuous_hotSig z.2)).add
        ((continuous_hotSig z.2).mul (continuous_hotSig v.2))).continuousOn)
    (fun z hz y => hotSMap_apply hν (C.hadm z.1 (hfst_mem z hz)) z.1.2 z.2 y)

/-! ### Riccati contraction and `C^{1,1}` fuel fixed point `hotSigmaFix` / `hotRhoFix` -/

set_option maxHeartbeats 600000 in
/-- Contraction of `hotSMap` in `η` at a fixed `(q₀, ψ₀)` with `HotTempData`, in the equivalent
norm `hotSEquiv R₀ hR₀`. -/
lemma hotSMap_equiv_contraction {ν c₀ β Cw M : ℝ} (hν : 0 < ν)
    {q₀ : HotParam} (hq₀ : q₀ ∈ HotAdmParam ν c₀ β) {ψ₀ : HotW}
    (hT : HotTempData ν q₀.1 q₀.2.1 (hotR c₀ β q₀.1) Cw
      (Etr (Wfree q₀.1 (hotR c₀ β q₀.1) (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2))
        (hotWEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le ψ₀))
      (Etr' (Wfree q₀.1 (hotR c₀ β q₀.1) (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2)) (vA q₀.1)
        (hotWEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le ψ₀)))
    (hM : 2 * (2 + Cw / 4) ≤ M) (haM : 8 * ν * M ≤ q₀.1 * (hotR c₀ β q₀.1) ^ 2)
    {η₁ η₂ : HotS}
    (h₁ : ‖hotSEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le η₁‖ ≤ M)
    (h₂ : ‖hotSEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le η₂‖ ≤ M) :
    ‖hotSEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le
      (hotSMap ν c₀ β ((q₀, ψ₀), η₁) - hotSMap ν c₀ β ((q₀, ψ₀), η₂))‖ ≤
      (1 / 2 : ℝ) * ‖hotSEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le (η₁ - η₂)‖ := by
  set R := hotR c₀ β q₀.1
  have hR : 1 ≤ R := hq₀.2.2.1.le
  have hR0 : 0 < R := by linarith
  set W := Wfree q₀.1 R (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2)
  set τw := hotWEquiv R hR ψ₀
  set τ₁ := hotSEquiv R hR η₁
  set τ₂ := hotSEquiv R hR η₂
  set K := fun x => ∫ s in R..x, kR ν q₀.1 q₀.2.1 (Etr W τw) s
  have hB : BackKernel R K (kR ν q₀.1 q₀.2.1 (Etr W τw)) := hT.backKernel
  set gg : (Ici R →ᵇ ℝ) → ℝ → ℝ := fun τ t =>
    rhoRd ν q₀.1 q₀.2.1 (Etr W τw) (Etr' W (vA q₀.1) τw) t - sigOf τ t ^ 2
  have hkc : ContinuousOn (fun t => hotkR_y ν c₀ β q₀ ψ₀ t) (Ici 0) :=
    continuousOn_hotkR_y hq₀.1 ψ₀
  have hval : ∀ (η : HotS) (x : Ici R),
      hotSEquiv R hR (hotSMap ν c₀ β ((q₀, ψ₀), η)) x =
      (x : ℝ) * back K (gg (hotSEquiv R hR η)) x := by
    intro η x
    have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
    have hy : 0 ≤ (x : ℝ) - R := sub_nonneg.mpr hx
    rw [hotSEquiv_apply, hotSMap_apply hν hq₀ ψ₀ η, hotSVal_eq_back hR ψ₀ η hy hkc]
    rw [show R + ((x : ℝ) - R) = (x : ℝ) by ring]
    have h1 : 1 + ((x : ℝ) - R) ≠ 0 := by linarith
    field_simp [h1]
    rfl
  have hint : ∀ (τ : Ici R →ᵇ ℝ) (x : ℝ), R ≤ x →
      IntegrableOn (fun t => exp (-K t) * gg τ t) (Ioi x) := by
    intro τ x hx
    refine hB.integrableOn_back
      (hT.continuous_rhoRd.sub ((continuous_sigOf hR0 τ).pow 2)).continuousOn
      (G := (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) / R) (fun t ht => ?_) hx
    have ht0 : 0 < t := hR0.trans_le ht
    have h1' := hT.abs_rhoRd_le ht
    have h2' : sigOf τ t ^ 2 ≤ ‖τ‖ ^ 2 / t ^ 2 := by
      have := abs_sigOf_le hR0 τ ht; rw [← div_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h3' := hT.div_sq_le_kR ht (sq_nonneg ‖τ‖)
    have h4' : |gg τ t| ≤ (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) *
        kR ν q₀.1 q₀.2.1 (Etr W τw) t / t := by
      calc |gg τ t| ≤ |rhoRd ν q₀.1 q₀.2.1 (Etr W τw) (Etr' W (vA q₀.1) τw) t| + sigOf τ t ^ 2 := by
            refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg (sigOf τ t))]
        _ ≤ _ := by
            have h3'' : ‖τ‖ ^ 2 / t ^ 2 ≤
                2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t := h3'
            linarith [show (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) *
              kR ν q₀.1 q₀.2.1 (Etr W τw) t / t =
              (2 + Cw / 4) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t +
              2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t by ring]
    have hk0 : 0 ≤ kR ν q₀.1 q₀.2.1 (Etr W τw) t := hB.nonneg t ht
    have hG : 0 ≤ (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) *
        kR ν q₀.1 q₀.2.1 (Etr W τw) t := by have := hT.hCw; have := hT.ha; positivity
    calc |gg τ t| ≤ _ := h4'
      _ ≤ (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) *
          kR ν q₀.1 q₀.2.1 (Etr W τw) t / R := div_le_div_of_nonneg_left hG hR0 ht
      _ = (2 + Cw / 4 + 2 * ν * ‖τ‖ ^ 2 / (q₀.1 * R ^ 2)) / R *
          kR ν q₀.1 q₀.2.1 (Etr W τw) t := by ring
  rw [map_sub, map_sub]
  set d := ‖τ₁ - τ₂‖ with hd_def
  have hd0 : 0 ≤ d := norm_nonneg _
  have hM0 : 0 ≤ M := by have := hT.hCw; linarith
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
  rw [FunLike.coe_sub, Pi.sub_apply, hval η₁ x, hval η₂ x, Real.norm_eq_abs,
    ← mul_sub, BackKernel.back_sub (hint τ₁ x x.2) (hint τ₂ x x.2), abs_mul, abs_of_pos hx0]
  have hb : ∀ t ≥ (x : ℝ), |gg τ₁ t - gg τ₂ t| ≤
      4 * ν * M * d / (q₀.1 * R ^ 2) / x * kR ν q₀.1 q₀.2.1 (Etr W τw) t := by
    intro t ht
    have htR : R ≤ t := x.2.trans ht
    have ht0 : 0 < t := hR0.trans_le htR
    have e : gg τ₁ t - gg τ₂ t = (sigOf τ₂ t - sigOf τ₁ t) * (sigOf τ₂ t + sigOf τ₁ t) := by
      dsimp only [gg]; ring
    have hs1 : |sigOf τ₂ t - sigOf τ₁ t| ≤ d / t := by
      rw [abs_sub_comm, hd_def, ← dist_eq_norm]; exact abs_sigOf_sub_le hR0 τ₁ τ₂ htR
    have hs2 : |sigOf τ₂ t + sigOf τ₁ t| ≤ 2 * M / t := by
      refine (abs_add_le _ _).trans ?_
      have a1 := (abs_sigOf_le hR0 τ₂ htR).trans (div_le_div_of_nonneg_right h₂ ht0.le)
      have a2 := (abs_sigOf_le hR0 τ₁ htR).trans (div_le_div_of_nonneg_right h₁ ht0.le)
      linarith [show 2 * M / t = M / t + M / t by ring]
    have h3 : |gg τ₁ t - gg τ₂ t| ≤ 2 * M * d / t ^ 2 := by
      rw [e, abs_mul]
      calc |sigOf τ₂ t - sigOf τ₁ t| * |sigOf τ₂ t + sigOf τ₁ t| ≤ d / t * (2 * M / t) :=
            mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)
        _ = 2 * M * d / t ^ 2 := by ring
    have h4 := hT.div_sq_le_kR htR (by positivity : 0 ≤ 2 * M * d)
    have hk : 0 ≤ kR ν q₀.1 q₀.2.1 (Etr W τw) t := hB.nonneg t htR
    have h5 : 2 * ν * (2 * M * d) / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t ≤
        2 * ν * (2 * M * d) / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / x :=
      div_le_div_of_nonneg_left (by have := hT.ha; positivity) hx0 ht
    linarith [show 2 * ν * (2 * M * d) / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / x =
      4 * ν * M * d / (q₀.1 * R ^ 2) / x * kR ν q₀.1 q₀.2.1 (Etr W τw) t by ring]
  have hres := hB.abs_back_le x.2 hb
  rw [le_div_iff₀ hx0] at hres
  have h6 : 4 * ν * M * d / (q₀.1 * R ^ 2) ≤ (1 / 2 : ℝ) * d := by
    rw [div_le_iff₀ (by have := hT.ha; positivity)]
    have := mul_le_mul_of_nonneg_right haM hd0
    nlinarith
  calc (x : ℝ) * |back K (fun t => gg τ₁ t - gg τ₂ t) x|
      = |back K (fun t => gg τ₁ t - gg τ₂ t) x| * x := by ring
    _ ≤ 4 * ν * M * d / (q₀.1 * R ^ 2) := hres
    _ ≤ (1 / 2 : ℝ) * d := h6

set_option maxHeartbeats 600000 in
/-- **Part 2 of Lemma `hotregv4:Frechet`**: around any `(q₀, ψ₀)` with `q₀ ∈ HotAdmParam ν c₀ β`
and a Riccati contraction (`HotTempData` with `M ≥ 2(2 + C_w/4)` and `8 ν M ≤ a R²`), there is a
local fixed-point map `σ_fix : HotParam × HotW → HotS` of `hotSMap` which is `IsC1LipAt` at
`(q₀, ψ₀)`, agrees with the unique Riccati solution of `fuel_riccati` at `(q₀, ψ₀)` with
`‖hotSEquiv R₀ _ (σ_fix (q₀, ψ₀))‖ ≤ 3 M / 4 < M`, and makes `ρ_fix = hotRhoRMap + σ_fix`
`IsC1LipAt` into `HotS`! -/
theorem exists_hotSigmaFix_isC1LipAt {ν c₀ β Cw M : ℝ} (hν : 0 < ν)
    {q₀ : HotParam} (hq₀ : q₀ ∈ HotAdmParam ν c₀ β) {ψ₀ : HotW}
    (hT : HotTempData ν q₀.1 q₀.2.1 (hotR c₀ β q₀.1) Cw
      (Etr (Wfree q₀.1 (hotR c₀ β q₀.1) (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2))
        (hotWEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le ψ₀))
      (Etr' (Wfree q₀.1 (hotR c₀ β q₀.1) (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2)) (vA q₀.1)
        (hotWEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le ψ₀)))
    (hM : 2 * (2 + Cw / 4) ≤ M) (haM : 8 * ν * M ≤ q₀.1 * (hotR c₀ β q₀.1) ^ 2) :
    ∃ (σ_fix : HotParam × HotW → HotS) (δ₁ ε₁ : ℝ), 0 < δ₁ ∧ 0 < ε₁ ∧
      ‖hotSEquiv (hotR c₀ β q₀.1) hq₀.2.2.1.le (σ_fix (q₀, ψ₀))‖ ≤ 3 * M / 4 ∧
      (∀ p ∈ ball (q₀, ψ₀) δ₁, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p) ∧
      (∀ p ∈ ball (q₀, ψ₀) δ₁, ∀ η ∈ ball (σ_fix (q₀, ψ₀)) ε₁,
        hotSMap ν c₀ β (p, η) = η → η = σ_fix p) ∧
      IsC1LipAt σ_fix (q₀, ψ₀) ∧
      IsC1LipAt (fun p => hotRhoRMap ν c₀ β p + σ_fix p) (q₀, ψ₀) := by
  set R := hotR c₀ β q₀.1
  have hR : 1 ≤ R := hq₀.2.2.1.le
  have hR0 : 0 < R := by linarith
  have hM0 : 0 < M := by have := hT.hCw; linarith
  -- Obtain the Riccati solution `σ₀` at `(q₀, ψ₀)` via `HotTempData.fuel_riccati`
  obtain ⟨σ₀, hσ₀c, hσ₀b, hσ₀d, _⟩ := hT.fuel_riccati hM haM
  -- Package `x ↦ x σ₀(x)` into `Ici R →ᵇ ℝ` and pull back to `η₀ ∈ HotS`
  let τ₀ : Ici R →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici R => (x : ℝ) * σ₀ x)
    (continuous_subtype_val.mul (hσ₀c.comp continuous_subtype_val))
    M
    (fun x => by
      have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx0]
      have := hσ₀b x x.2; rw [le_div_iff₀ hx0] at this; linarith)
  have hτ₀_norm : ‖τ₀‖ ≤ M := (BoundedContinuousFunction.norm_le hM0.le).mpr fun x => by
    have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
    change |(x : ℝ) * σ₀ x| ≤ M
    rw [abs_mul, abs_of_pos hx0]
    have := hσ₀b x x.2; rw [le_div_iff₀ hx0] at this; linarith
  let η₀ : HotS := (hotSEquiv R hR).symm τ₀
  have hJη₀ : hotSEquiv R hR η₀ = τ₀ := (hotSEquiv R hR).apply_symm_apply τ₀
  -- Verify `η₀` is a fixed point of `hotSMap (q₀, ψ₀, ·)` AND satisfies `‖τ₀‖ ≤ 3 M / 4`!
  set W := Wfree q₀.1 R (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2)
  set τw := hotWEquiv R hR ψ₀
  set K := fun x => ∫ s in R..x, kR ν q₀.1 q₀.2.1 (Etr W τw) s
  have hB : BackKernel R K (kR ν q₀.1 q₀.2.1 (Etr W τw)) := hT.backKernel
  set gg₀ : ℝ → ℝ := fun t =>
    rhoRd ν q₀.1 q₀.2.1 (Etr W τw) (Etr' W (vA q₀.1) τw) t - sigOf τ₀ t ^ 2
  have hsig₀ : ∀ x ≥ R, sigOf τ₀ x = σ₀ x := by
    intro x hx
    rw [sigOf_of_le _ hx]
    change (x * σ₀ x) / x = σ₀ x
    field_simp [(hR0.trans_le hx).ne']
  have hgg₀_b : ∀ x ≥ R, ∀ t ≥ x,
      |gg₀ t| ≤ (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) / x *
        kR ν q₀.1 q₀.2.1 (Etr W τw) t := by
    intro x hx t ht
    have htR : R ≤ t := hx.trans ht
    have hx0 : 0 < x := hR0.trans_le hx
    have h1' := hT.abs_rhoRd_le htR
    have h2' : sigOf τ₀ t ^ 2 ≤ M ^ 2 / t ^ 2 := by
      rw [hsig₀ t htR, ← div_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hσ₀b t htR) 2
    have h3' := hT.div_sq_le_kR htR (sq_nonneg M)
    have h4' : |gg₀ t| ≤ (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) *
        kR ν q₀.1 q₀.2.1 (Etr W τw) t / t := by
      calc |gg₀ t| ≤ |rhoRd ν q₀.1 q₀.2.1 (Etr W τw) (Etr' W (vA q₀.1) τw) t| + sigOf τ₀ t ^ 2 := by
            refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg (sigOf τ₀ t))]
        _ ≤ _ := by
            have h3'' : M ^ 2 / t ^ 2 ≤
                2 * ν * M ^ 2 / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t := h3'
            linarith [show (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) *
              kR ν q₀.1 q₀.2.1 (Etr W τw) t / t =
              (2 + Cw / 4) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t +
              2 * ν * M ^ 2 / (q₀.1 * R ^ 2) * kR ν q₀.1 q₀.2.1 (Etr W τw) t / t by ring]
    have hk0 : 0 ≤ kR ν q₀.1 q₀.2.1 (Etr W τw) t := hB.nonneg t htR
    have hG : 0 ≤ (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) *
        kR ν q₀.1 q₀.2.1 (Etr W τw) t := by have := hT.hCw; have := hT.ha; positivity
    calc |gg₀ t| ≤ _ := h4'
      _ ≤ (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) *
          kR ν q₀.1 q₀.2.1 (Etr W τw) t / x := div_le_div_of_nonneg_left hG hx0 ht
      _ = (2 + Cw / 4 + 2 * ν * M ^ 2 / (q₀.1 * R ^ 2)) / x *
          kR ν q₀.1 q₀.2.1 (Etr W τw) t := by ring
  have hint₀ : ∀ x ≥ R, IntegrableOn (fun t => exp (-K t) * gg₀ t) (Ioi x) :=
    fun x hx => hB.integrableOn_back
      (hT.continuous_rhoRd.sub ((continuous_sigOf hR0 τ₀).pow 2)).continuousOn
      (fun t ht => hgg₀_b R le_rfl t ht) hx
  have hσ₀_eq_back : ∀ x ≥ R, σ₀ x = back K gg₀ x := by
    intro x hx
    refine hB.back_unique (hint₀ x hx) (fun t ht => ?_) (B := M / R) (fun t ht => ?_)
    · have htR : R ≤ t := hx.trans ht
      refine (hσ₀d t htR).congr_deriv ?_
      dsimp only [gg₀]; rw [hsig₀ t htR]; ring
    · exact (hσ₀b t (hx.trans ht)).trans (div_le_div_of_nonneg_left hM0.le hR0 (hx.trans ht))
  have hkc : ContinuousOn (fun t => hotkR_y ν c₀ β q₀ ψ₀ t) (Ici 0) :=
    continuousOn_hotkR_y hq₀.1 ψ₀
  have hfix₀ : hotSMap ν c₀ β ((q₀, ψ₀), η₀) = η₀ := by
    ext y
    have hy : 0 ≤ (y : ℝ) := mem_Ici.mp y.2
    rw [hotSMap_apply hν hq₀ ψ₀ η₀ y, hotSVal_eq_back hR ψ₀ η₀ hy hkc, hJη₀,
      ← hσ₀_eq_back (R + y) (by linarith)]
    change (1 + (y : ℝ)) * σ₀ (R + y) =
      (1 + (y : ℝ)) / (R + (y : ℝ)) * ((R + (y : ℝ)) * σ₀ (R + y))
    field_simp [(by linarith : (R + (y : ℝ)) ≠ 0)]
  have hτ₀_strict : ‖τ₀‖ ≤ 3 * M / 4 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
    change |(x : ℝ) * σ₀ x| ≤ 3 * M / 4
    rw [hσ₀_eq_back x x.2, abs_mul, abs_of_pos hx0]
    have hb := hB.abs_back_le x.2 (hgg₀_b x x.2)
    rw [le_div_iff₀ hx0] at hb
    have hsmall : 2 * ν * M ^ 2 / (q₀.1 * R ^ 2) ≤ M / 4 := by
      rw [div_le_iff₀ (by have := hT.ha; positivity)]; nlinarith
    linarith
  -- Apply `isInvertible_id_sub_of_equiv_contraction` + `IsC1LipAt.fixedPoint`!
  have hS_c1 : IsC1LipAt (hotSMap ν c₀ β) ((q₀, ψ₀), η₀) := isC1LipAt_hotSMap hν hq₀ ψ₀ η₀
  have hinv : ContinuousLinearMap.IsInvertible
      (ContinuousLinearMap.id ℝ HotS -
        (fderiv ℝ (hotSMap ν c₀ β) ((q₀, ψ₀), η₀)).comp
          (ContinuousLinearMap.inr ℝ (HotParam × HotW) HotS)) := by
    have hF : HasFDerivAt (fun η : HotS => hotSMap ν c₀ β ((q₀, ψ₀), η))
        ((fderiv ℝ (hotSMap ν c₀ β) ((q₀, ψ₀), η₀)).comp
          (ContinuousLinearMap.inr ℝ (HotParam × HotW) HotS)) η₀ := by
      obtain ⟨rS, hrS, _, hdS, _⟩ := hS_c1
      have h1 := (hdS _ (mem_ball_self hrS)).hasFDerivAt
      have h2 : HasFDerivAt (fun η : HotS => ((q₀, ψ₀), η))
          (ContinuousLinearMap.inr ℝ (HotParam × HotW) HotS) η₀ :=
        (hasFDerivAt_const (q₀, ψ₀) η₀).prodMk (hasFDerivAt_id η₀)
      exact h1.comp η₀ h2
    rw [← hF.fderiv]
    refine isInvertible_id_sub_of_equiv_contraction (hotSEquiv R hR) (r := M / 4) (K := 1 / 2)
      (by positivity) (by norm_num) (by norm_num) hF.differentiableAt ?_
    intro τ hτ
    have hτ_le : ‖τ‖ ≤ M := by
      have h1 : ‖τ - τ₀‖ < M / 4 := by
        rw [← dist_eq_norm, ← hJη₀]; exact mem_ball.mp hτ
      have h2 : ‖τ‖ ≤ ‖τ - τ₀‖ + ‖τ₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (τ - τ₀) τ₀
      linarith
    have hJsymm : ‖hotSEquiv R hR ((hotSEquiv R hR).symm τ)‖ ≤ M := by
      rw [(hotSEquiv R hR).apply_symm_apply]; exact hτ_le
    have hJ0 : ‖hotSEquiv R hR η₀‖ ≤ M := by rw [hJη₀]; exact hτ₀_norm
    have hc : ‖hotSEquiv R hR (hotSMap ν c₀ β ((q₀, ψ₀), (hotSEquiv R hR).symm τ)) -
        hotSEquiv R hR (hotSMap ν c₀ β ((q₀, ψ₀), η₀))‖ ≤
        (1 / 2 : ℝ) * ‖hotSEquiv R hR ((hotSEquiv R hR).symm τ) - hotSEquiv R hR η₀‖ := by
      simpa only [map_sub] using hotSMap_equiv_contraction hν hq₀ hT hM haM hJsymm hJ0
    simpa only [(hotSEquiv R hR).apply_symm_apply] using hc
  obtain ⟨σ_fix, hσ₀_eq, hσ_c1, hev⟩ := hS_c1.fixedPoint hfix₀ hinv
  obtain ⟨r_fp, hr_fp, hfp_iff⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r_c, hr_c, hc_ball⟩ := Metric.continuousAt_iff.mp hσ_c1.continuousAt r_fp hr_fp
  set δ₁ := min r_fp r_c
  have hδ₁ : 0 < δ₁ := lt_min hr_fp hr_c
  refine ⟨σ_fix, δ₁, r_fp, hδ₁, hr_fp, ?_, ?_, ?_, hσ_c1, ?_⟩
  · rw [hσ₀_eq, hJη₀]; exact hτ₀_strict
  · intro p hp
    have hp1 : dist p (q₀, ψ₀) < r_fp := lt_of_lt_of_le (mem_ball.mp hp) (min_le_left _ _)
    have hp2 : dist p (q₀, ψ₀) < r_c := lt_of_lt_of_le (mem_ball.mp hp) (min_le_right _ _)
    have hσ_dist : dist (σ_fix p) η₀ < r_fp := by
      simpa [hσ₀_eq] using hc_ball hp2
    have hpair : dist (p, σ_fix p) ((q₀, ψ₀), η₀) < r_fp := by
      rw [Prod.dist_eq]; exact max_lt hp1 hσ_dist
    exact (hfp_iff hpair).mpr rfl
  · intro p hp η hη hfixη
    have hp1 : dist p (q₀, ψ₀) < r_fp := lt_of_lt_of_le (mem_ball.mp hp) (min_le_left _ _)
    have hη1 : dist η η₀ < r_fp := by
      rw [← hσ₀_eq]; exact mem_ball.mp hη
    have hpair : dist (p, η) ((q₀, ψ₀), η₀) < r_fp := by
      rw [Prod.dist_eq]; exact max_lt hp1 hη1
    exact ((hfp_iff hpair).mp hfixη).symm
  · exact (isC1LipAt_hotRhoRMap hν hq₀).add hσ_c1

end ThermoBlowup.ProfileC1
