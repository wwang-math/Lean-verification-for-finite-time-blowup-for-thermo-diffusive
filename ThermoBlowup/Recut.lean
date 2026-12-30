/-
# Lemma `cutv3:overlap`: recutting the assembled profile at a larger admissible cut

Let `y` be the matching zero at the standard cut `Z = 6 log β` and `Ẑ = 6 log βh` a larger
admissible cut (`Z ≤ Ẑ ≤ Z + 1/2`). The assembled profile, recut at `Ẑ` with the edge parameters

  `θ̂ = w(ℓ̂)`, `λ̂ = exp((f(R̂) + w(R̂) - w_*)/2)`, `ŝ = Ẑ - ϑ⁻¹(f(R̂))/λ̂`,

`ℓ̂ = 1 - (Ẑ + c₀)/P`, `R̂ = 1 + (Ẑ - c₀)/P`, and the same `(η_z, a)`, solves the matching
equations at the cut `Ẑ` (the inputs `matchDataF K K' β βh ν`) and lies in their box.

The recut is outward (`ℓ̂ ≤ ℓ`, `R̂ ≥ R`), so the regional uniqueness classes of the cut `Ẑ` are
inherited by restriction: on `[0, ℓ̂]` the cold correction `φ̂ = φ - φ(ℓ̂)` (with `φ` decreasing);
on `[R̂, ∞)` the Riccati class and the finer temperature bound `0 ≤ w' - v_a ≤ 11P²Ax^{α-3}/a`
(which is below the smaller radius `δ(βh) = βh^{-1.7}`). In between, the middle solution of the
cut `Ẑ` is the zone form of the profile by uniqueness of the initial value problem from `Ẑ`.

This file: the shift invariance of the Kummer data, the recut parameters, the zone form of a
physical solution (`phys_to_zone`).
-/
import ThermoBlowup.InputMatchF
import ThermoBlowup.RelCold

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Shift invariance of the Kummer data -/

lemma xiM_shift (c₀ a z d : ℝ) : xiM (c₀ + d) a (z + d) = xiM c₀ a z := by
  simp only [xiM, add_sub_add_right_eq_sub]

lemma bM_shift (ν c₀ a z d : ℝ) : bM ν (c₀ + d) a (z + d) = bM ν c₀ a z := by
  simp only [bM, xiM_shift]

lemma muK_shift (K : ℝ → ℝ → ℝ) (ν c₀ a z d : ℝ) : muK K ν (c₀ + d) a (z + d) = muK K ν c₀ a z := by
  simp only [muK, bM_shift]

lemma UKc_shift (K : ℝ → ℝ → ℝ) (ν c₀ a z d ξ : ℝ) :
    UKc K ν (c₀ + d) a (z + d) ξ = UKc K ν c₀ a z ξ := by
  simp only [UKc, bM_shift]

lemma UKc'_shift (K K' : ℝ → ℝ → ℝ) (ν c₀ a z d ξ : ℝ) :
    UKc' K K' ν (c₀ + d) a (z + d) ξ = UKc' K K' ν c₀ a z ξ := by
  simp only [UKc', bM_shift]

lemma ellZ_shift (c₀ Z a d : ℝ) : ellZ (c₀ + d) Z a = ellZ c₀ (Z + d) a := by
  unfold ellZ; ring_nf

/-! ### The recut parameters -/

section Recut

variable (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) (y : V5)

/-- The recut cold edge `ℓ̂ = 1 - (Ẑ + c₀)/P`. -/
noncomputable def rcEll : ℝ := ellZ innerC0 (cutZ βh) y.2.2.2.1

/-- The recut hot edge `R̂ = 1 + (Ẑ - c₀)/P`. -/
noncomputable def rcR : ℝ := hotR innerC0 βh y.2.2.2.1

/-- `λ̂ = exp((f(R̂) + w(R̂) - w_*)/2)`. -/
noncomputable def rcLam : ℝ :=
  exp ((asmF K K' β ν y (rcR βh y) + asmW K K' β ν y (rcR βh y) -
    log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) / 2)

/-- `ŝ = Ẑ - ϑ⁻¹(f(R̂))/λ̂`. -/
noncomputable def rcS : ℝ :=
  cutZ βh - thetaInv (asmF K K' β ν y (rcR βh y)) / rcLam K K' β βh ν y

/-- The recut parameters `ŷ = (λ̂, ŝ, η_z, a, θ̂/Ẑ)`, `θ̂ = w(ℓ̂)`. -/
noncomputable def rcY : V5 :=
  (rcLam K K' β βh ν y, rcS K K' β βh ν y, y.2.2.1, y.2.2.2.1,
    asmW K K' β ν y (rcEll βh y) / cutZ βh)

end Recut

/-! ### The zone form of a physical solution -/

lemma hasDerivAt_zXi (P c η : ℝ) : HasDerivAt (zXi P c) (1 / P) η := by
  have h := (((hasDerivAt_id η).sub_const c).div_const P).const_add 1
  simp only [id_eq] at h
  exact h

/-- **The zone form of a physical solution** (the converse of `middle_phys`): if `(f, f', w, w')`
solves the physical system at `ξ = zXi P c η`, then `F = f(ξ)`, `F' = f'(ξ)/P`,
`D = w(ξ) - w_* + f(ξ)`, `D' = (w'(ξ) + f'(ξ))/P` solve the zone system at `η`. -/
lemma phys_to_zone {ν a P μ c η : ℝ} {f f' w w' : ℝ → ℝ} (hP : 0 < P) (hν : 0 < ν)
    (h : PhysODE a μ ν f f' w w' (zXi P c η)) :
    HasDerivAt (fun η => f (zXi P c η)) (f' (zXi P c η) / P) η ∧
    HasDerivAt (fun η => f' (zXi P c η) / P)
      (zRhsF ν a P μ c η (f (zXi P c η)) (f' (zXi P c η) / P)
        (w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η))) η ∧
    HasDerivAt (fun η => w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η))
      ((w' (zXi P c η) + f' (zXi P c η)) / P) η ∧
    HasDerivAt (fun η => (w' (zXi P c η) + f' (zXi P c η)) / P)
      (zRhsD ν a P μ c η (f (zXi P c η)) (f' (zXi P c η) / P)
        ((w' (zXi P c η) + f' (zXi P c η)) / P)) η := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hx := hasDerivAt_zXi P c η
  have k1 := h1.comp η hx
  have k2 := h2.comp η hx
  have k3 := h3.comp η hx
  have k4 := h4.comp η hx
  have hA : 0 < ν * P ^ 2 / 2 := by positivity
  have hexp : exp (w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η) - f (zXi P c η)) =
      exp (w (zXi P c η)) / (ν * P ^ 2 / 2) := by
    rw [show w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η) - f (zXi P c η) =
      w (zXi P c η) - log (ν * P ^ 2 / 2) by ring, exp_sub, exp_log hA]
  refine ⟨k1.congr_deriv (by field_simp), ?_, ?_, ?_⟩
  · refine (k2.div_const P).congr_deriv ?_
    unfold zRhsF zEpsN zDel
    rw [hexp]
    generalize f (zXi P c η) = x₁
    generalize f' (zXi P c η) = x₂
    generalize w (zXi P c η) = x₃
    generalize zXi P c η = x₄
    field_simp
    ring
  · refine (((k3.sub_const (log (ν * P ^ 2 / 2))).add k1)).congr_deriv ?_
    field_simp
    try ring
  · refine ((k4.add k2).div_const P).congr_deriv ?_
    unfold zRhsD zEps1 zEpsN zDel zGam
    generalize f (zXi P c η) = x₁
    generalize f' (zXi P c η) = x₂
    generalize w (zXi P c η) = x₃
    generalize w' (zXi P c η) = x₅
    generalize zXi P c η = x₄
    field_simp
    ring



/-! ### Uniqueness of one-sided derivatives -/

lemma deriv_eq_of_eqOn_Icc {g h : ℝ → ℝ} {g' h' a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (heq : EqOn g h (Icc a b)) : g' = h' := by
  have h1 : HasDerivWithinAt g g' (Icc a b) x := hg.hasDerivWithinAt
  have h2 : HasDerivWithinAt g h' (Icc a b) x := hh.hasDerivWithinAt.congr heq (heq hx)
  exact (uniqueDiffOn_Icc hab x hx).eq_deriv _ h1 h2

lemma deriv_eq_of_eqOn_Ici {g h : ℝ → ℝ} {g' h' a x : ℝ} (hx : x ∈ Ici a)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (heq : EqOn g h (Ici a)) : g' = h' := by
  have h1 : HasDerivWithinAt g g' (Ici a) x := hg.hasDerivWithinAt
  have h2 : HasDerivWithinAt g h' (Ici a) x := hh.hasDerivWithinAt.congr heq (heq hx)
  exact (uniqueDiffOn_Ici a x hx).eq_deriv _ h1 h2

/-! ### The recut cold region -/

set_option maxHeartbeats 4000000 in
/-- **The recut cold region.** Let `(U, U', w, w')` be a cold solution of the cut `Ẑ` (shifted
constant `c₀ + d`, `d = Ẑ - Z`, shifted Kummer zero `z + d`) at the edge temperature
`θ̂ = w(ℓ̂)` of the assembled profile, `0 < ℓ̂ < ℓ`. Then on `[0, ℓ̂]` it is the assembled profile:
`U = f/(βν)`, `w = w`, together with the derivatives. The class bound holds because the cold
correction of the standard cut is decreasing: `φ̂ = φ - φ(ℓ̂) ∈ [0, φ] ⊆ [0, 800βq]`. -/
lemma recut_cold {β βh ν : ℝ} {y : V5} {U U' w w' : ℝ → ℝ}
    (hC : ColdRegionSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
      (cPiece K K' β ν y).1 (cPiece K K' β ν y).2.1 (cPiece K K' β ν y).2.2.1
      (cPiece K K' β ν y).2.2.2)
    (hN : ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
      (y.2.2.1 + (cutZ βh - cutZ β)) (asmW K K' β ν y (rcEll βh y)) U U' w w')
    (hode : ∀ ξ ≥ 0, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmF K K' β ν y)
      (asmF' K K' β ν y) (asmW K K' β ν y) (asmW' K K' β ν y) ξ)
    (hβ : 0 < β) (hν : 0 < ν) (ha : 0 < y.2.2.2.1)
    (hq : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 1)
    (hℓ0 : 0 < rcEll βh y) (hℓℓ : rcEll βh y < aEll β y) :
    ∀ ξ ∈ Icc 0 (rcEll βh y), U ξ = asmF K K' β ν y ξ / (β * ν) ∧
      U' ξ = asmF' K K' β ν y ξ / (β * ν) ∧ w ξ = asmW K K' β ν y ξ ∧
      w' ξ = asmW' K K' β ν y ξ := by
  have hbν : 0 < β * ν := mul_pos hβ hν
  have hell : ellC (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1 = rcEll βh y := by
    unfold ellC rcEll ellZ; ring_nf
  have hellS : ellC innerC0 β y.2.2.2.1 = aEll β y := rfl
  -- the standard cold piece
  obtain ⟨hCode, hU0, hU'0, hw'0, hwℓ, hφ, -, hI, -⟩ := hC
  rw [hellS] at hCode hwℓ hφ hI
  -- the assembled profile on `[0, ℓ]`
  have hasm : ∀ ξ ≤ aEll β y, asmF K K' β ν y ξ = β * ν * (cPiece K K' β ν y).1 ξ ∧
      asmF' K K' β ν y ξ = β * ν * (cPiece K K' β ν y).2.1 ξ ∧
      asmW K K' β ν y ξ = (cPiece K K' β ν y).2.2.1 ξ ∧
      asmW' K K' β ν y ξ = (cPiece K K' β ν y).2.2.2 ξ := by
    intro ξ hξ
    unfold asmF asmF' asmW asmW'
    simp only [glue3_left hξ]
    all_goals trivial
  -- the uniqueness clause of the new solution
  obtain ⟨hNode, -, -, -, -, -, -, -, huniq⟩ := hN
  rw [hell] at hNode huniq
  have hμ : muK K ν (innerC0 + (cutZ βh - cutZ β)) y.2.2.2.1 (y.2.2.1 + (cutZ βh - cutZ β)) =
      mMu K ν y.2.2.2.1 y.2.2.1 := by rw [muK_shift]; rfl
  rw [hμ] at huniq
  -- the class bound
  have hq' : 800 * β * (exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) ≤ 1 := hq
  have hφd : ∀ t ∈ Icc 0 (aEll β y), HasDerivAt (fun t => (cPiece K K' β ν y).2.2.1 t -
      (cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) t))
      ((cPiece K K' β ν y).2.2.2 t - Wd y.2.2.2.1 t) t := by
    intro t ht
    have h1 := (hCode t ht).2.2.1
    have h2 := hasDerivAt_depth y.2.2.2.1 (aEll β y) t
    have h3 := h1.sub ((hasDerivAt_const t (cutZ β * y.2.2.2.2)).sub h2)
    refine h3.congr_deriv ?_
    ring
  have hφneg : ∀ t ∈ Icc 0 (aEll β y), (cPiece K K' β ν y).2.2.2 t - Wd y.2.2.2.1 t ≤ 0 := by
    intro t ht
    obtain ⟨e1, e2, -⟩ := hI t ht
    linarith
  have hcls : ∀ ξ ∈ Icc 0 (rcEll βh y), 0 ≤ asmW K K' β ν y ξ -
      (asmW K K' β ν y (rcEll βh y) - depth y.2.2.2.1 (rcEll βh y) ξ) ∧
      asmW K K' β ν y ξ - (asmW K K' β ν y (rcEll βh y) - depth y.2.2.2.1 (rcEll βh y) ξ) ≤ 1 := by
    intro ξ hξ
    have hξℓ : ξ ≤ aEll β y := hξ.2.trans hℓℓ.le
    rw [(hasm ξ hξℓ).2.2.1, (hasm (rcEll βh y) hℓℓ.le).2.2.1]
    have e : (cPiece K K' β ν y).2.2.1 ξ - ((cPiece K K' β ν y).2.2.1 (rcEll βh y) -
        depth y.2.2.2.1 (rcEll βh y) ξ) =
        ((cPiece K K' β ν y).2.2.1 ξ - (cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ)) -
        ((cPiece K K' β ν y).2.2.1 (rcEll βh y) -
          (cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) (rcEll βh y))) := by
      unfold depth; ring
    rw [e]
    have hmono := le_of_hasDerivAt_nonpos (x := 0) (X := aEll β y) hφd hφneg hξ.1 hξ.2 hℓℓ.le
    have h1 := (hφ (rcEll βh y) ⟨hℓ0.le, hℓℓ.le⟩).1
    have h2 := (hφ ξ ⟨hξ.1, hξℓ⟩).2
    constructor <;> linarith
  -- the assembled profile solves the new cold problem
  have hode' : ∀ ξ ∈ Icc 0 (rcEll βh y),
      HasDerivAt (fun ξ => asmF K K' β ν y ξ / (β * ν)) (asmF' K K' β ν y ξ / (β * ν)) ξ ∧
      HasDerivAt (fun ξ => asmF' K K' β ν y ξ / (β * ν))
        ((y.2.2.2.1 * ξ * (asmF' K K' β ν y ξ / (β * ν)) - (mMu K ν y.2.2.2.1 y.2.2.1 -
          exp (asmW K K' β ν y ξ)) * (asmF K K' β ν y ξ / (β * ν))) / ν) ξ ∧
      HasDerivAt (asmW K K' β ν y) (asmW' K K' β ν y ξ) ξ ∧
      HasDerivAt (asmW' K K' β ν y) (y.2.2.2.1 * ξ * asmW' K K' β ν y ξ -
        β * exp (asmW K K' β ν y ξ) * (asmF K K' β ν y ξ / (β * ν)) + 2 * y.2.2.2.1) ξ := by
    intro ξ hξ
    obtain ⟨k1, k2, k3, k4⟩ := hode ξ hξ.1
    refine ⟨k1.div_const _, (k2.div_const _).congr_deriv ?_, k3, k4.congr_deriv ?_⟩
    · field_simp
    · field_simp
  have hℓ0' : (0 : ℝ) ≤ aEll β y := hℓ0.le.trans hℓℓ.le
  have hV0 : asmF K K' β ν y 0 / (β * ν) = 1 := by
    rw [(hasm 0 hℓ0').1, hU0]; field_simp
  have hV'0 : asmF' K K' β ν y 0 / (β * ν) = 0 := by
    rw [(hasm 0 hℓ0').2.1, hU'0]; simp
  have hv'0 : asmW' K K' β ν y 0 = 0 := by
    rw [(hasm 0 hℓ0').2.2.2, hw'0]
  have huq := huniq (fun ξ => asmF K K' β ν y ξ / (β * ν)) (fun ξ => asmF' K K' β ν y ξ / (β * ν))
    (asmW K K' β ν y) (asmW' K K' β ν y) hode' hV0 hV'0 hv'0 rfl hcls
  have hval : ∀ ξ ∈ Icc 0 (rcEll βh y), U ξ = asmF K K' β ν y ξ / (β * ν) ∧ w ξ = asmW K K' β ν y ξ :=
    fun ξ hξ => ⟨(huq ξ hξ).1.symm, (huq ξ hξ).2.symm⟩
  intro ξ hmem
  refine ⟨(hval ξ hmem).1, ?_, (hval ξ hmem).2, ?_⟩
  · exact deriv_eq_of_eqOn_Icc hℓ0 hmem (hNode _ hmem).1 (hode' _ hmem).1
      (fun ξ hξ => (hval ξ hξ).1)
  · exact deriv_eq_of_eqOn_Icc hℓ0 hmem (hNode _ hmem).2.2.1 (hode' _ hmem).2.2.1
      (fun ξ hξ => (hval ξ hξ).2)

/-! ### The recut hot region -/

set_option maxHeartbeats 4000000 in
/-- **The recut hot region.** Let `(f, f', w, w')` be a hot solution of the cut `Ẑ` with the
parameters `(a, μ, λ̂, ŝ)`, `R̂ > R`. Then on `[R̂, ∞)` it is the assembled profile, together with the
derivatives: the profile has the right edge values, positive fuel, the Riccati class of
the standard cut, and the finer temperature bound `0 ≤ w' - v_a ≤ 11(P²A/a)x^{α-3}`, which is
below the radius `δ(βh)/x²` of the cut `Ẑ`. -/
lemma recut_hot {β βh ν : ℝ} {y : V5} {f f' w w' : ℝ → ℝ}
    (hH : HotRegionSol ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) innerC0 β y.1 y.2.1
      (hPiece K β ν y).1 (hPiece K β ν y).2.1 (hPiece K β ν y).2.2.1 (hPiece K β ν y).2.2.2)
    (hN : HotRegionSol ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) innerC0 βh
      (rcLam K K' β βh ν y) (rcS K K' β βh ν y) f f' w w')
    (hode : ∀ ξ ≥ 0, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmF K K' β ν y)
      (asmF' K K' β ν y) (asmW K K' β ν y) (asmW' K K' β ν y) ξ)
    (hpos : ∀ ξ ≥ 0, 0 < asmF K K' β ν y ξ)
    (hℓR : aEll β y ≤ aR β y) (hR1 : 1 ≤ aR β y) (hRR : aR β y < rcR βh y)
    (hα : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1)
    (hδ : 11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) ≤ hotδ βh)
    (hfR : asmF K K' β ν y (rcR βh y) = hotA βh (rcLam K K' β βh ν y) (rcS K K' β βh ν y))
    (hwR : asmW K K' β ν y (rcR βh y) =
      hotwp ν y.2.2.2.1 βh (rcLam K K' β βh ν y) (rcS K K' β βh ν y)) :
    ∀ x ≥ rcR βh y, f x = asmF K K' β ν y x ∧ f' x = asmF' K K' β ν y x ∧
      w x = asmW K K' β ν y x ∧ w' x = asmW' K K' β ν y x := by
  have eR' : rcR βh y = hotR innerC0 βh y.2.2.2.1 := rfl
  have eR : aR β y = hotR innerC0 β y.2.2.2.1 := rfl
  -- the assembled profile beyond `R`
  have hasm : ∀ x, aR β y < x → asmF K K' β ν y x = (hPiece K β ν y).1 x ∧
      asmF' K K' β ν y x = (hPiece K β ν y).2.1 x ∧
      asmW K K' β ν y x = (hPiece K β ν y).2.2.1 x ∧
      asmW' K K' β ν y x = (hPiece K β ν y).2.2.2 x := by
    intro x hx
    unfold asmF asmF' asmW asmW'
    simp only [glue3_right hℓR hx]
    all_goals trivial
  obtain ⟨-, -, -, -, hcl2, htemp, -, -, -, -, -, -, -, -, -⟩ := hH
  obtain ⟨hNode, -, -, -, -, -, -, -, -, -, -, -, -, -, huniq⟩ := hN
  rw [← eR] at hcl2 htemp
  rw [← eR'] at hNode huniq
  have hR'0 : 0 ≤ rcR βh y := by linarith
  have hode' : ∀ x ≥ rcR βh y, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν
      (asmF K K' β ν y) (asmF' K K' β ν y) (asmW K K' β ν y)
      (asmW' K K' β ν y) x := fun x hx => hode x (by linarith)
  have hcl1' : ∀ x ≥ rcR βh y, |asmW' K K' β ν y x - vA y.2.2.2.1 x| ≤ hotδ βh / x ^ 2 := by
    intro x hx
    have hxR : aR β y < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    rw [(hasm x hxR).2.2.2]
    obtain ⟨t1, t2⟩ := htemp x hxR.le
    have hxa : x ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ x := by
      calc x ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hα
        _ = x := Real.rpow_one x
    have hc0 : 0 ≤ 11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) := by
      have := t1.trans t2
      have h3 : 0 < x ^ 3 := by positivity
      by_contra hneg
      push Not at hneg
      have h4 : 11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) *
          x ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) / x ^ 3 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hx0 _)) h3
      linarith
    have h1 : 11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) *
        x ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) / x ^ 3 ≤ hotδ βh / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) *
          x ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ hotδ βh * x :=
        mul_le_mul hδ hxa (Real.rpow_nonneg hx0.le _) ((hc0.trans hδ))
      have e : x ^ 3 = x * x ^ 2 := by ring
      rw [e]
      nlinarith [sq_nonneg x]
    rw [abs_of_nonneg t1]
    linarith
  have hcl2' : ∀ x ≥ rcR βh y, |-asmF' K K' β ν y x / asmF K K' β ν y x -
      rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) (fun y' => exp (asmW K K' β ν y y')) x| ≤
        6 / x := by
    intro x hx
    have hxR : aR β y < x := by linarith
    obtain ⟨e1, e2, e3, -⟩ := hasm x hxR
    have hr : rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) (fun y' => exp (asmW K K' β ν y y')) x =
        rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
          (fun y' => exp ((hPiece K β ν y).2.2.1 y')) x := by
      simp only [rhoR, Qf, e3]
    rw [hr, e1, e2]
    exact hcl2 x hxR.le
  have huq := huniq (asmF K K' β ν y) (asmF' K K' β ν y) (asmW K K' β ν y) (asmW' K K' β ν y)
    hode' hfR hwR (fun x hx => hpos x (by linarith)) hcl1' hcl2'
  have hval : ∀ x ≥ rcR βh y, f x = asmF K K' β ν y x ∧ w x = asmW K K' β ν y x :=
    fun x hx => ⟨(huq x hx).1.symm, (huq x hx).2.symm⟩
  intro x hx
  have hmem : x ∈ Ici (rcR βh y) := hx
  refine ⟨(hval x hx).1, ?_, (hval x hx).2, ?_⟩
  · exact deriv_eq_of_eqOn_Ici hmem (hNode _ hx).1 (hode' _ hx).1
      (fun x hx => (hval x hx).1)
  · exact deriv_eq_of_eqOn_Ici hmem (hNode _ hx).2.2.1 (hode' _ hx).2.2.1
      (fun x hx => (hval x hx).2)

end ThermoBlowup
