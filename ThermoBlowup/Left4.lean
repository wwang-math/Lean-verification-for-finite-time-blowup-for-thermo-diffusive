/-
# Lemma `centralv4:pole-count` with the regularized determinant `det₂`

Restates and proves Lemma `centralv4:pole-count` (equation `centralv4:countformula`, paper line
6287) using the Hilbert–Schmidt regularized Carleman–Fredholm determinant `det₂(I - S(z))`
developed in `Left4a.lean`:

* **Single-circle form (`centralv4_pole_count_circle`)**: for any `CoupledProfile P`, `a > 0`,
  `ν ∈ [1/2, 1]`, resolvents `Γ`, `Φ`, `R` of `A = 𝒜₁`, `T = 𝒜_ν + μ - E`, `𝓛`, and any circle
  `C(c, r)` (`r > 0`) contained in `nonEig A ∩ nonEig T` on which `I - S(z)` is invertible:
  1. `C(c, r)` lies in the resolvent set `nonEig 𝓛` (derived, not assumed);
  2. `det₂(I - S(z))` is holomorphic on `V = nonEig A ∩ nonEig T` (an open neighborhood of the
     boundary, with no interior meromorphy assumption), is zero-free on `C(c, r)`, and equals
     `det₂(I - K(z))` everywhere on `V`;
  3. the Riesz projections `rieszP R c r`, `rieszP Φ c r`, `rieszP Γ c r` have finite rank
     (derived via compactness of Hilbert–Schmidt operators, not assumed);
  4. `n_𝓛(B(c, r)) = n_T(B(c, r)) + n_A(B(c, r)) + wind_{C(c, r)} det₂(I - S(z))`.

* **Multiply-connected region form (`centralv4_pole_count_multi`)**: for any bounded perforated
  disc `𝒰 = ball c₀ r₀ \ ⋃ k : Fin m, closedBall (c k) (r k)` bounded by `m + 1` disjoint circles
  (`closedBall (c k) (r k) ⊆ ball c₀ r₀`, inner closed discs pairwise disjoint):
  1. every boundary circle lies in `nonEig 𝓛`;
  2. `multiRieszP R c₀ r₀ c r`, `multiRieszP Φ c₀ r₀ c r`, `multiRieszP Γ c₀ r₀ c r` are
     finite-rank idempotents fixing eigenvectors in `𝒰` and killing eigenvectors outside
     `closure 𝒰`;
  3. `n_𝓛(𝒰) = n_T(𝒰) + n_A(𝒰) + wind_{∂𝒰} det₂(I - S(z))`.

* **Non-vacuity for the constructed family (`centralv4_pole_count_family_example`)**: on the
  central circle `|z| = ρa` (`0 < ρ ≤ 1/32`) for the constructed `ColdFamily`, all hypotheses hold,
  `wind det₂(I - S(z)) = 0`, and `n_𝓛 = n_T + n_A + 0 = 2`.
-/
import ThermoBlowup.Left4a
import ThermoBlowup.CentralTraceCount

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup.Left

open ThermoBlowup ThermoBlowup.BasisTrace

/-! ## 1. Compactness of scalar and coupled resolvents from Hilbert–Schmidt resolvents -/

section ResolventsCompact

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The coupled resolvent `R z` is compact at every `z` where `Γ z` and `Φ z` are Hilbert–Schmidt
and `I - S(z)` is invertible. -/
lemma isCompactOperator_coupled_resolvent (P : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
    (hΓHS : IsHS (hermiteBasis ha) (Γ z)) :
    IsCompactOperator (R z : 𝓗 × 𝓗 → 𝓗 × 𝓗) := by
  have hΦHS : IsHS (hermiteBasis ha) (Φ z) := isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ hzΦ
  have hΓc : IsCompactOperator (Γ z : 𝓗 → 𝓗) := isCompactOperator_of_isHS (hermiteBasis ha) hΓHS
  have hΦc : IsCompactOperator (Φ z : 𝓗 → 𝓗) := isCompactOperator_of_isHS (hermiteBasis ha) hΦHS
  have hw0 : IsCompactOperator (wZero (P.Cm hν) Γ Φ z : 𝓗 × 𝓗 → 𝓗) := by
    unfold wZero
    exact (hΓc.comp_clm (ContinuousLinearMap.snd ℂ 𝓗 𝓗)).add
      (hΓc.comp_clm (((P.Cm hν).op : 𝓗 →L[ℂ] 𝓗).comp
        ((Φ z).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))))
  have hblkA : IsCompactOperator (blockA P.Bm (P.Cm hν) Γ Φ z : 𝓗 × 𝓗 → 𝓗 × 𝓗) := by
    unfold blockA
    have h1 : IsCompactOperator
        (((ContinuousLinearMap.inl ℂ 𝓗 𝓗).comp
          ((Φ z).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗 +
            (P.Bm.op : 𝓗 →L[ℂ] 𝓗).comp (wZero (P.Cm hν) Γ Φ z))) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) :
          𝓗 × 𝓗 → 𝓗 × 𝓗) :=
      (hΦc.comp_clm _).clm_comp (ContinuousLinearMap.inl ℂ 𝓗 𝓗)
    have h2 : IsCompactOperator
        (((ContinuousLinearMap.inr ℂ 𝓗 𝓗).comp (wZero (P.Cm hν) Γ Φ z) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) :
          𝓗 × 𝓗 → 𝓗 × 𝓗) :=
      hw0.clm_comp (ContinuousLinearMap.inr ℂ 𝓗 𝓗)
    exact h1.add h2
  have haOnec : IsCompactOperator (aOneF (P.Sr hν) P.ME Γ Φ z : 𝓗 → 𝓗) := by
    unfold aOneF aOne
    exact hΓc.comp_clm _
  have hblkB : IsCompactOperator (blockB (P.Sr hν) P.ME P.Bm Γ Φ z : 𝓗 → 𝓗 × 𝓗) := by
    unfold blockB
    have h1 : IsCompactOperator
        (((ContinuousLinearMap.inl ℂ 𝓗 𝓗).comp
          ((Φ z).comp ((P.Bm.op : 𝓗 →L[ℂ] 𝓗).comp (aOneF (P.Sr hν) P.ME Γ Φ z))) :
            𝓗 →L[ℂ] 𝓗 × 𝓗) : 𝓗 → 𝓗 × 𝓗) :=
      (hΦc.comp_clm _).clm_comp (ContinuousLinearMap.inl ℂ 𝓗 𝓗)
    have h2 : IsCompactOperator
        (((ContinuousLinearMap.inr ℂ 𝓗 𝓗).comp (aOneF (P.Sr hν) P.ME Γ Φ z) :
            𝓗 →L[ℂ] 𝓗 × 𝓗) : 𝓗 → 𝓗 × 𝓗) :=
      haOnec.clm_comp (ContinuousLinearMap.inr ℂ 𝓗 𝓗)
    exact h1.add h2
  rw [coupled_resolvent_rep P ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu]
  exact hblkA.add (hblkB.comp_clm _)

/-- Pointwise coupled invertibility from scalar invertibility and `I - S(z)` invertibility. -/
lemma mem_nonEig_coupled_of_schur (P : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
  intro w hw
  by_contra hw0
  obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
    (P.Sr hν) P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z hzΓ)
    (HΓ.right z hzΓ) (HΓ.left z hzΓ) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) hzΦ).mp ⟨w, hw0, hw⟩
  apply hg0
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  rw [map_zero]
  change g - schurOp (P.Sr hν) P.ME (Γ z) (Φ z) g = 0
  rw [hSg, sub_self]

/-- `det₂(I - K(z)) = det₂(I - S(z))` wherever `Γ z` is Hilbert–Schmidt. -/
theorem det2_kOp_eq_schurOp (ha : 0 < a) (sr ME : Mult) {Γ Φ : 𝓗 →L[ℂ] 𝓗}
    (hΓHS : IsHS (hermiteBasis ha) Γ) :
    det2 (hermiteBasis ha) (kOp sr ME Γ Φ) = det2 (hermiteBasis ha) (schurOp sr ME Γ Φ) := by
  rw [kOp_eq, schurOp_eq]
  have hA1 : IsHS (hermiteBasis ha) (aOne sr ME Γ Φ) :=
    (IsHS.mul_right (hermiteBasis ha) hΓHS _).1
  exact det2_comm (hermiteBasis ha) hA1 (sr.op : 𝓗 →L[ℂ] 𝓗)

end ResolventsCompact

/-! ## 2. Lemma `centralv4:pole-count` on a single circle -/

section SingleCircle

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Lemma `centralv4:pole-count` (single circle)** with the regularized determinant `det₂`:
if `z - A`, `z - T`, and `I - S(z)` are invertible along `C(c, r)` (`r > 0`), then:
1. `z - 𝓛` is invertible along `C(c, r)` (`sphere c r ⊆ nonEig 𝓛`);
2. `z ↦ det₂(I - S(z))` is holomorphic on `nonEig A ∩ nonEig T` (an open neighborhood of the
   circle; no interior meromorphy is assumed), zero-free on `C(c, r)`, and equals `det₂(I - K(z))`
   everywhere on `nonEig A ∩ nonEig T`;
3. the Riesz projections of `𝓛`, `T`, `A` on `C(c, r)` have finite rank;
4. `n_𝓛(B(c, r)) = n_T(B(c, r)) + n_A(B(c, r)) + wind_{C(c, r)} det₂(I - S(z))`. -/
theorem centralv4_pole_count_circle {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hΓS : sphere c r ⊆ nonEig (ouGenLin ha))
    (hΦS : sphere c r ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hunit : ∀ z ∈ sphere c r, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    let V := nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm)
    let S := fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)
    let K := fun z => kOp (P.Sr hν) P.ME (Γ z) (Φ z)
    sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
      IsOpen V ∧ sphere c r ⊆ V ∧
      DifferentiableOn ℂ (fun z => det2 (hermiteBasis ha) (S z)) V ∧
      (∀ z ∈ V, det2 (hermiteBasis ha) (K z) = det2 (hermiteBasis ha) (S z)) ∧
      (∀ z ∈ sphere c r, det2 (hermiteBasis ha) (S z) ≠ 0) ∧
      FiniteDimensional ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) ∧
      FiniteDimensional ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) ∧
      FiniteDimensional ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗)) ∧
      (Module.finrank ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
        (Module.finrank ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
          (Module.finrank ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
          circleWind (fun z => det2 (hermiteBasis ha) (S z)) c r := by
  intro V S K
  have hVo : IsOpen V := hΓo.inter hΦo
  have hSV : sphere c r ⊆ V := fun z hz => ⟨hΓS hz, hΦS hz⟩
  have hRS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) :=
    fun z hz => mem_nonEig_coupled_of_schur P ha hν1 hν2 hν HΓ HΦ (hΓS hz) (hΦS hz) (hunit z hz)
  have hz₀ : c + r ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  -- HS-continuity of `Γ`, `Φ`, and `S` on the entire open set `V`
  have h1re : -(a / 8) ≤ (1 : ℂ).re := by simp; linarith
  have h1Γ : (1 : ℂ) ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha h1re one_ne_zero
  have hΓhsV : HSContinuousOn (hermiteBasis ha) Γ V :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΓ h1Γ
      (isHS_thermal_resolvent ha HΓ h1Γ h1re one_ne_zero)
      (fun _ hz => hz.1) (hΓd.continuousOn.mono fun _ hz => hz.1)
  have hΦhsV : HSContinuousOn (hermiteBasis ha) Φ V :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΦ (hΦS hz₀)
      (isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ (hΦS hz₀))
      (fun _ hz => hz.2) (hΦd.continuousOn.mono fun _ hz => hz.2)
  have hΓhsS : HSContinuousOn (hermiteBasis ha) Γ (sphere c r) := hΓhsV.mono _ hSV
  have hΦhsS : HSContinuousOn (hermiteBasis ha) Φ (sphere c r) := hΦhsV.mono _ hSV
  have hΦcV : ContinuousOn Φ V := hΦd.continuousOn.mono fun _ hz => hz.2
  have hShsV : HSContinuousOn (hermiteBasis ha) S V := by
    have h1 : HSContinuousOn (hermiteBasis ha)
        (fun z => ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) *
          (Γ z * ((1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)))) V :=
      (hΓhsV.mul_right _ ((continuousOn_const.sub
        (continuousOn_const.mul hΦcV)).mul continuousOn_const)).mul_left _ continuousOn_const
    exact h1.congr_ct _ fun z _ => schurOp_eq_assoc (P.Sr hν) P.ME (Γ z) (Φ z)
  -- `S` is holomorphic on `V` with derivative `schurDeriv`
  have hSd : ∀ z ∈ V, HasDerivAt S (schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) z := fun z hz =>
    schurOp_hasDerivAt (P.Sr hν) P.ME
      (HΓ.hasDerivAt_of_differentiableOn hΓo hΓd hz.1)
      (HΦ.hasDerivAt_of_differentiableOn hΦo hΦd hz.2)
  -- Continuity of `J = (1 - S)⁻¹` and TC-continuity of `S'` and diagonal blocks on `sphere c r`
  have hSc : ContinuousOn S (sphere c r) := (hShsV.continuousOn _).mono hSV
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - S z)) (sphere c r) := by
    intro z hz
    have hu := hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - S w) (sphere c r) z :=
      continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => 1 - S w) (x := z) h2 h1
  obtain ⟨h11', h22', hS'tc⟩ := tc_blocks_abstract (hermiteBasis ha) hΓhsS hΦhsS hJc
    ((P.Sr hν).op) (P.ME.op) (P.Bm.op) ((P.Cm hν).op)
  have h11 : TCContinuousOn (hermiteBasis ha) (fun z => blk₁₁ (R z - (Φ z).prodMap (Γ z)))
      (sphere c r) :=
    h11'.congr_ct _ fun z hz => by
      rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz)
        (hRS hz) (hunit z hz)).1, aOneF_eq]
  have h22 : TCContinuousOn (hermiteBasis ha) (fun z => blk₂₂ (R z - (Φ z).prodMap (Γ z)))
      (sphere c r) :=
    h22'.congr_ct _ fun z hz => by
      rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz)
        (hRS hz) (hunit z hz)).2, aOneF_eq]
  -- `det₂` holomorphy, non-vanishing, `K/S` equality, and winding = trace index
  have hKS : ∀ z ∈ V, det2 (hermiteBasis ha) (K z) = det2 (hermiteBasis ha) (S z) := fun z hz =>
    det2_kOp_eq_schurOp ha (P.Sr hν) P.ME (hΓhsV.1 z hz)
  obtain ⟨hdet_diff, hdet_ne, hwind_eq⟩ := det2_winding_eq_trace_index (hermiteBasis ha) hr hVo hSV
    hSd hShsV hunit (hS'tc.congr_ct _ fun _ _ => rfl)
  -- Compactness and finite rank of all three Riesz projections
  have hΓcS : ContinuousOn Γ (sphere c r) := hΓd.continuousOn.mono hΓS
  have hΦcS : ContinuousOn Φ (sphere c r) := hΦd.continuousOn.mono hΦS
  have hRcS : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hRS
  have hRDc : ContinuousOn (fun z => (Φ z).prodMap (Γ z)) (sphere c r) := by
    have hL := (ContinuousLinearMap.prodMapL ℂ 𝓗 𝓗 𝓗 𝓗).continuous.comp_continuousOn
      (hΦcS.prodMk hΓcS)
    exact hL.congr fun _ _ => rfl
  have hPP := rieszP_idem HR hRo hRd hr hRS
  have hPΦ := rieszP_idem HΦ hΦo hΦd hr hΦS
  have hPΓ := rieszP_idem HΓ hΓo hΓd hr hΓS
  have hRc0 : IsCompactOperator (R (c + r) : 𝓗 × 𝓗 → 𝓗 × 𝓗) :=
    isCompactOperator_coupled_resolvent P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz₀) (hΦS hz₀) (hRS hz₀)
      (hunit _ hz₀) (hΓhsS.1 _ hz₀)
  have hfinR : FiniteDimensional ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) :=
    finiteDimensional_range_of_compact_idem
      (rieszP_compact HR hr.le hRS hRcS (hRS hz₀) hRc0) hPP
  have hfinΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) :=
    finiteDimensional_range_of_compact_idem
      (rieszP_compact HΦ hr.le hΦS hΦcS (hΦS hz₀)
        (isCompactOperator_of_isHS (hermiteBasis ha) (hΦhsS.1 _ hz₀))) hPΦ
  have hfinΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗)) :=
    finiteDimensional_range_of_compact_idem
      (rieszP_compact HΓ hr.le hΓS hΓcS (hΓS hz₀)
        (isCompactOperator_of_isHS (hermiteBasis ha) (hΓhsS.1 _ hz₀))) hPΓ
  -- Rank difference = trace index = winding number of `det₂(I - S(z))`
  have hP₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
      (rieszP Φ c r).prodMap (rieszP Γ c r) := rieszP_prodMap hr.le hΦcS hΓcS
  have hP₀P₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) c r *
      rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
        rieszP (fun z => (Φ z).prodMap (Γ z)) c r := by
    rw [hP₀]
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨p1, p2⟩ := p
    exact Prod.ext (congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T p1) hPΦ)
      (congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T p2) hPΓ)
  have hrank₀ : Module.finrank ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) =
        Module.finrank ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) +
          Module.finrank ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗)) := by
    rw [hP₀, finrank_range_prodMap]
  have hfin₀ : FiniteDimensional ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) := by
    rw [hP₀]; exact finiteDimensional_range_prodMap hfinΦ hfinΓ
  have hPdef : rieszP R c r = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R z := by
    simp only [rieszP, cInt, one_smul]
  have hP₀def : rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (Φ z).prodMap (Γ z) := by
    simp only [rieszP, cInt, one_smul]
  have hformula := rank_sub_rank_eq_circleIntegral (hermiteBasis ha) hr.le hRcS hRDc hPdef
    hP₀def hPP hP₀P₀ hfinR hfin₀ h11 h22
  rw [hrank₀, circleIntegral.integral_congr hr.le fun z hz =>
    btr₂_coupled_eq P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz) (hRS hz) (hunit z hz)
      (hΓhsS.1 z hz)] at hformula
  push_cast at hformula
  rw [← hwind_eq] at hformula
  refine ⟨hRS, hVo, hSV, hdet_diff, hKS, hdet_ne, hfinR, hfinΦ, hfinΓ, ?_⟩
  linear_combination hformula

end SingleCircle

/-! ## 3. Multiply-connected regions bounded by finitely many circles -/

section MultiCircle

/-- The Riesz projection of `R` on a perforated disc
`𝒰 = ball c₀ r₀ \ ⋃ k : Fin m, closedBall (c k) (r k)`:
outer circle positively oriented minus the `m` inner circles. -/
noncomputable def multiRieszP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : ℂ → E →L[ℂ] E) (c₀ : ℂ) (r₀ : ℝ) {m : ℕ}
    (c : Fin m → ℂ) (r : Fin m → ℝ) : E →L[ℂ] E :=
  rieszP R c₀ r₀ - ∑ k : Fin m, rieszP R (c k) (r k)

/-- The total boundary winding number `wind_{∂𝒰} f` on a perforated disc bounded by an outer
circle `C(c₀, r₀)` and `m` inner circles `C(c k, r k)`. -/
noncomputable def multiCircleWind (f : ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ) {m : ℕ}
    (c : Fin m → ℂ) (r : Fin m → ℝ) : ℂ :=
  circleWind f c₀ r₀ - ∑ k : Fin m, circleWind f (c k) (r k)

/-- Algebraic idempotence and range inclusion for `multiRieszP`:
if `P₀` is idempotent, each `P_k` is idempotent with `P_k P₀ = P₀ P_k = P_k`, and
`P_i P_j = 0` for `i ≠ j`, then `P_𝒰 = P₀ - ∑_k P_k` is idempotent and `P₀ P_𝒰 = P_𝒰`. -/
private lemma multiRieszP_idem_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U)
    {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ k, 0 < r k) (hS : ∀ k, sphere (c k) (r k) ⊆ U)
    (hin : ∀ k, closedBall (c k) (r k) ⊆ ball c₀ r₀)
    (hdisj : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j)) :
    let P := multiRieszP R c₀ r₀ c r
    P * P = P ∧ rieszP R c₀ r₀ * P = P ∧
      LinearMap.range (P : E →ₗ[ℂ] E) ≤ LinearMap.range (rieszP R c₀ r₀ : E →ₗ[ℂ] E) := by
  intro P
  set P₀ := rieszP R c₀ r₀
  set Q : Fin m → E →L[ℂ] E := fun k => rieszP R (c k) (r k)
  set S := ∑ k : Fin m, Q k
  have hP₀ : P₀ * P₀ = P₀ := rieszP_idem H hU hRd hr₀ hS₀
  have hQk : ∀ k, Q k * Q k = Q k := fun k => rieszP_idem H hU hRd (hr k) (hS k)
  have hQP₀ : ∀ k, Q k * P₀ = Q k := fun k =>
    rieszP_mul_of_inside H (hr k).le hr₀.le (hS k) hS₀
      (hRd.continuousOn.mono (hS k)) (hRd.continuousOn.mono hS₀) (hin k)
  have hP₀Q : ∀ k, P₀ * Q k = Q k := fun k =>
    rieszP_mul_of_outside H hr₀.le (hr k).le hS₀ (hS k)
      (hRd.continuousOn.mono hS₀) (hRd.continuousOn.mono (hS k)) (hin k)
  have hQij : ∀ i j, i ≠ j → Q i * Q j = 0 := fun i j hij =>
    rieszP_mul_of_disjoint H (hr i).le (hr j).le (hS i) (hS j)
      (hRd.continuousOn.mono (hS i)) (hRd.continuousOn.mono (hS j)) (hdisj i j hij)
  have hP₀S : P₀ * S = S := by
    dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hP₀Q k
  have hSP₀ : S * P₀ = S := by
    dsimp only [S]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => hQP₀ k
  have hSS : S * S = S := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hQk i
    · intro j _ hji; exact hQij i j hji.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPP : P * P = P := by
    change (P₀ - S) * (P₀ - S) = P₀ - S
    rw [sub_mul, mul_sub, mul_sub, hP₀, hP₀S, hSP₀, hSS]
    abel
  have hP₀P : P₀ * P = P := by
    change P₀ * (P₀ - S) = P₀ - S
    rw [mul_sub, hP₀, hP₀S]
  have hle : LinearMap.range (P : E →ₗ[ℂ] E) ≤ LinearMap.range (P₀ : E →ₗ[ℂ] E) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨P x, ?_⟩
    exact congrArg (fun T : E →L[ℂ] E => T x) hP₀P
  exact ⟨hPP, hP₀P, hle⟩

/-- Spectral characterization of `multiRieszP`: fixes eigenvectors with eigenvalues in
`𝒰 = ball c₀ r₀ \ ⋃ k, closedBall (c k) (r k)` and kills eigenvectors outside `closure 𝒰`. -/
theorem multiRieszP_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U)
    {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ k, 0 < r k) (hS : ∀ k, sphere (c k) (r k) ⊆ U)
    (hin : ∀ k, closedBall (c k) (r k) ⊆ ball c₀ r₀)
    (hdisj : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j))
    (u : D) {lam : ℂ} (hu : T u = lam • (u : E)) :
    (dist lam c₀ < r₀ ∧ (∀ k, r k < dist lam (c k)) →
        multiRieszP R c₀ r₀ c r u = u) ∧
      (r₀ < dist lam c₀ → multiRieszP R c₀ r₀ c r u = 0) ∧
      (∀ k₀, dist lam (c k₀) < r k₀ → multiRieszP R c₀ r₀ c r u = 0) := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  have hRck := fun k => hRd.continuousOn.mono (hS k)
  refine ⟨fun ⟨h0, hk⟩ => ?_, fun hout => ?_, fun k₀ hk₀ => ?_⟩
  · unfold multiRieszP
    rw [_root_.sub_apply, _root_.sum_apply, rieszP_eigen_in H hr₀.le hS₀ hRc₀ u hu h0]
    have hsum : ∑ k : Fin m, rieszP R (c k) (r k) u = 0 :=
      Finset.sum_eq_zero fun k _ => rieszP_eigen_out H (hr k).le (hS k) (hRck k) u hu (hk k)
    rw [hsum, sub_zero]
  · unfold multiRieszP
    rw [_root_.sub_apply, _root_.sum_apply, rieszP_eigen_out H hr₀.le hS₀ hRc₀ u hu hout]
    have hsum : ∑ k : Fin m, rieszP R (c k) (r k) u = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk_out : r k < dist lam (c k) := by
        by_contra hle; push Not at hle
        have := hin k (mem_closedBall.mpr hle)
        rw [mem_ball] at this; linarith
      exact rieszP_eigen_out H (hr k).le (hS k) (hRck k) u hu hk_out
    rw [hsum, sub_zero]
  · unfold multiRieszP
    have h0 : dist lam c₀ < r₀ := mem_ball.mp (hin k₀ (ball_subset_closedBall (mem_ball.mpr hk₀)))
    rw [_root_.sub_apply, _root_.sum_apply, rieszP_eigen_in H hr₀.le hS₀ hRc₀ u hu h0]
    have hsum : ∑ k : Fin m, rieszP R (c k) (r k) u = (u : E) := by
      rw [Finset.sum_eq_single k₀]
      · exact rieszP_eigen_in H (hr k₀).le (hS k₀) (hRck k₀) u hu hk₀
      · intro k _ hkk₀
        have hk_out : r k < dist lam (c k) := by
          have hsep := hdisj k₀ k hkk₀.symm
          have htri := dist_triangle (c k₀) lam (c k)
          rw [dist_comm (c k₀) lam] at htri
          linarith
        exact rieszP_eigen_out H (hr k).le (hS k) (hRck k) u hu hk_out
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hsum, sub_self]

/-- Rank additivity of `multiRieszP` on a Hilbert space `H` (via `btr_idem`). -/
private lemma finrank_multiRieszP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {D : Submodule ℂ H} {T : D →ₗ[ℂ] H}
    {U : Set ℂ} {R : ℂ → H →L[ℂ] H}
    (Hres : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U)
    (hf₀ : FiniteDimensional ℂ (LinearMap.range (rieszP R c₀ r₀ : H →ₗ[ℂ] H)))
    {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ k, 0 < r k) (hS : ∀ k, sphere (c k) (r k) ⊆ U)
    (hin : ∀ k, closedBall (c k) (r k) ⊆ ball c₀ r₀)
    (hdisj : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j))
    (hfk : ∀ k, FiniteDimensional ℂ (LinearMap.range (rieszP R (c k) (r k) : H →ₗ[ℂ] H))) :
    FiniteDimensional ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H →ₗ[ℂ] H)) ∧
      (Module.finrank ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H →ₗ[ℂ] H)) : ℂ) =
        (Module.finrank ℂ (LinearMap.range (rieszP R c₀ r₀ : H →ₗ[ℂ] H)) : ℂ) -
          ∑ k : Fin m, (Module.finrank ℂ (LinearMap.range (rieszP R (c k) (r k) : H →ₗ[ℂ] H)) : ℂ) := by
  obtain ⟨hPP, -, hle⟩ := multiRieszP_idem_aux Hres hU hRd hr₀ hS₀ hr hS hin hdisj
  have hfP : FiniteDimensional ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨hfP, ?_⟩
  have hbP := (btr_idem b hPP hfP).2
  have hb0 := btr_idem b (rieszP_idem Hres hU hRd hr₀ hS₀) hf₀
  have hbk := fun k => btr_idem b (rieszP_idem Hres hU hRd (hr k) (hS k)) (hfk k)
  have hsum_tc : ∀ s : Finset (Fin m),
      IsTC b (∑ k ∈ s, rieszP R (c k) (r k)) ∧
        btr b (∑ k ∈ s, rieszP R (c k) (r k)) = ∑ k ∈ s, btr b (rieszP R (c k) (r k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [isTC_zero, btr]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(hbk a).1.add b ih.1, by rw [btr_add b (hbk a).1 ih.1, ih.2]⟩
  rw [← hbP, multiRieszP, btr_sub b hb0.1 (hsum_tc Finset.univ).1, (hsum_tc Finset.univ).2, hb0.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (hbk k).2

/-- Rank additivity of `multiRieszP` on a product Hilbert space `H × H` (via `btr₂_idem`). -/
private lemma finrank_multiRieszP_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {D : Submodule ℂ (H × H)} {T : D →ₗ[ℂ] H × H}
    {U : Set ℂ} {R : ℂ → H × H →L[ℂ] H × H}
    (Hres : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U)
    (hf₀ : FiniteDimensional ℂ (LinearMap.range (rieszP R c₀ r₀ : H × H →ₗ[ℂ] H × H)))
    {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ k, 0 < r k) (hS : ∀ k, sphere (c k) (r k) ⊆ U)
    (hin : ∀ k, closedBall (c k) (r k) ⊆ ball c₀ r₀)
    (hdisj : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j))
    (hfk : ∀ k, FiniteDimensional ℂ (LinearMap.range (rieszP R (c k) (r k) : H × H →ₗ[ℂ] H × H))) :
    FiniteDimensional ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H × H →ₗ[ℂ] H × H)) ∧
      (Module.finrank ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H × H →ₗ[ℂ] H × H)) : ℂ) =
        (Module.finrank ℂ (LinearMap.range (rieszP R c₀ r₀ : H × H →ₗ[ℂ] H × H)) : ℂ) -
          ∑ k : Fin m,
            (Module.finrank ℂ (LinearMap.range (rieszP R (c k) (r k) : H × H →ₗ[ℂ] H × H)) : ℂ) := by
  obtain ⟨hPP, -, hle⟩ := multiRieszP_idem_aux Hres hU hRd hr₀ hS₀ hr hS hin hdisj
  have hfP : FiniteDimensional ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : H × H →ₗ[ℂ] H × H)) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨hfP, ?_⟩
  have hbP := (btr₂_idem b hPP hfP).2.2
  have hb0 := btr₂_idem b (rieszP_idem Hres hU hRd hr₀ hS₀) hf₀
  have hbk := fun k => btr₂_idem b (rieszP_idem Hres hU hRd (hr k) (hS k)) (hfk k)
  have hblk_sum : ∀ s : Finset (Fin m),
      IsTC b (blk₁₁ (∑ k ∈ s, rieszP R (c k) (r k))) ∧
        IsTC b (blk₂₂ (∑ k ∈ s, rieszP R (c k) (r k))) ∧
        btr₂ b (∑ k ∈ s, rieszP R (c k) (r k)) = ∑ k ∈ s, btr₂ b (rieszP R (c k) (r k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_, ?_⟩
      · have h0 : blk₁₁ (0 : H × H →L[ℂ] H × H) = 0 := by ext x; simp [blk₁₁]
        rw [Finset.sum_empty, h0]; exact isTC_zero b
      · have h0 : blk₂₂ (0 : H × H →L[ℂ] H × H) = 0 := by ext x; simp [blk₂₂]
        rw [Finset.sum_empty, h0]; exact isTC_zero b
      · have h1 : blk₁₁ (0 : H × H →L[ℂ] H × H) = 0 := by ext x; simp [blk₁₁]
        have h2 : blk₂₂ (0 : H × H →L[ℂ] H × H) = 0 := by ext x; simp [blk₂₂]
        simp [btr₂, h1, h2, btr]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, blk₁₁_add, blk₂₂_add]
      refine ⟨(hbk a).1.add b ih.1, (hbk a).2.1.add b ih.2.1, ?_⟩
      unfold btr₂
      rw [blk₁₁_add, blk₂₂_add, btr_add b (hbk a).1 ih.1, btr_add b (hbk a).2.1 ih.2.1]
      unfold btr₂ at ih
      linear_combination ih.2.2
  have hS := hblk_sum Finset.univ
  rw [← hbP, multiRieszP]
  unfold btr₂
  rw [blk₁₁_sub, blk₂₂_sub, btr_sub b hb0.1 hS.1, btr_sub b hb0.2.1 hS.2.1]
  have h1 : btr b (blk₁₁ (rieszP R c₀ r₀)) - btr b (blk₁₁ (∑ k, rieszP R (c k) (r k))) +
      (btr b (blk₂₂ (rieszP R c₀ r₀)) - btr b (blk₂₂ (∑ k, rieszP R (c k) (r k)))) =
      btr₂ b (rieszP R c₀ r₀) - btr₂ b (∑ k, rieszP R (c k) (r k)) := by
    unfold btr₂; ring
  rw [h1, hb0.2.2, hS.2.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (hbk k).2.2

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Lemma `centralv4:pole-count` (bounded region with finitely many circular boundary
components)**:
for `𝒰 = ball c₀ r₀ \ ⋃ k : Fin m, closedBall (c k) (r k)` with `closedBall (c k) (r k) ⊆ ball c₀ r₀`
and pairwise disjoint inner closed discs, suppose `z - A`, `z - T`, and `I - S(z)` are invertible on
every boundary component `∂𝒰 = sphere c₀ r₀ ∪ ⋃ k, sphere (c k) (r k)`. Then:
1. `z - 𝓛` is invertible on every boundary component of `∂𝒰`;
2. `z ↦ det₂(I - S(z))` is holomorphic on `V = nonEig A ∩ nonEig T` (an open neighborhood of `∂𝒰`),
   equals `det₂(I - K(z))` on `V`, and is zero-free on every boundary component of `∂𝒰`;
3. `multiRieszP R c₀ r₀ c r`, `multiRieszP Φ c₀ r₀ c r`, `multiRieszP Γ c₀ r₀ c r` are finite-rank
   idempotents (fixing eigenvectors in `𝒰` and killing eigenvectors outside `closure 𝒰`);
4. **(equation `centralv4:countformula`)**
   `n_𝓛(𝒰) = n_T(𝒰) + n_A(𝒰) + wind_{∂𝒰} det₂(I - S(z))`. -/
theorem centralv4_pole_count_multi {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ k, 0 < r k)
    (hin : ∀ k, closedBall (c k) (r k) ⊆ ball c₀ r₀)
    (hdisj : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j))
    (hΓS₀ : sphere c₀ r₀ ⊆ nonEig (ouGenLin ha))
    (hΦS₀ : sphere c₀ r₀ ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hunit₀ : ∀ z ∈ sphere c₀ r₀, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
    (hΓSk : ∀ k, sphere (c k) (r k) ⊆ nonEig (ouGenLin ha))
    (hΦSk : ∀ k, sphere (c k) (r k) ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hunitk : ∀ k, ∀ z ∈ sphere (c k) (r k), IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    let V := nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm)
    let S := fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)
    let K := fun z => kOp (P.Sr hν) P.ME (Γ z) (Φ z)
    let bdry := sphere c₀ r₀ ∪ ⋃ k : Fin m, sphere (c k) (r k)
    bdry ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
      IsOpen V ∧ bdry ⊆ V ∧
      DifferentiableOn ℂ (fun z => det2 (hermiteBasis ha) (S z)) V ∧
      (∀ z ∈ V, det2 (hermiteBasis ha) (K z) = det2 (hermiteBasis ha) (S z)) ∧
      (∀ z ∈ bdry, det2 (hermiteBasis ha) (S z) ≠ 0) ∧
      multiRieszP R c₀ r₀ c r * multiRieszP R c₀ r₀ c r = multiRieszP R c₀ r₀ c r ∧
      multiRieszP Φ c₀ r₀ c r * multiRieszP Φ c₀ r₀ c r = multiRieszP Φ c₀ r₀ c r ∧
      multiRieszP Γ c₀ r₀ c r * multiRieszP Γ c₀ r₀ c r = multiRieszP Γ c₀ r₀ c r ∧
      FiniteDimensional ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) ∧
      FiniteDimensional ℂ (LinearMap.range (multiRieszP Φ c₀ r₀ c r : 𝓗 →ₗ[ℂ] 𝓗)) ∧
      FiniteDimensional ℂ (LinearMap.range (multiRieszP Γ c₀ r₀ c r : 𝓗 →ₗ[ℂ] 𝓗)) ∧
      (Module.finrank ℂ (LinearMap.range (multiRieszP R c₀ r₀ c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
        (Module.finrank ℂ (LinearMap.range (multiRieszP Φ c₀ r₀ c r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
          (Module.finrank ℂ (LinearMap.range (multiRieszP Γ c₀ r₀ c r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
          multiCircleWind (fun z => det2 (hermiteBasis ha) (S z)) c₀ r₀ c r := by
  intro V S K bdry
  obtain ⟨hRS₀, hVo, hSV₀, hdiff, hKS, hne₀, hfR₀, hfΦ₀, hfΓ₀, hcnt₀⟩ :=
    centralv4_pole_count_circle HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo hr₀ hΓS₀ hΦS₀ hunit₀
  have hk := fun k =>
    centralv4_pole_count_circle HΓ hΓd hΓo HΦ hΦd hΦo HR hRd hRo (hr k) (hΓSk k) (hΦSk k)
      (hunitk k)
  have hRS_bdry : bdry ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
    intro z hz
    rcases hz with hz0 | hzk
    · exact hRS₀ hz0
    · obtain ⟨k, hkz⟩ := mem_iUnion.mp hzk
      exact (hk k).1 hkz
  have hSV_bdry : bdry ⊆ V := by
    intro z hz
    rcases hz with hz0 | hzk
    · exact hSV₀ hz0
    · obtain ⟨k, hkz⟩ := mem_iUnion.mp hzk
      exact (hk k).2.2.1 hkz
  have hne_bdry : ∀ z ∈ bdry, det2 (hermiteBasis ha) (S z) ≠ 0 := by
    intro z hz
    rcases hz with hz0 | hzk
    · exact hne₀ z hz0
    · obtain ⟨k, hkz⟩ := mem_iUnion.mp hzk
      exact (hk k).2.2.2.2.2.1 z hkz
  have hRSk : ∀ k, sphere (c k) (r k) ⊆
      nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := fun k => (hk k).1
  have hidR := (multiRieszP_idem_aux HR hRo hRd hr₀ hRS₀ hr hRSk hin hdisj).1
  have hidΦ := (multiRieszP_idem_aux HΦ hΦo hΦd hr₀ hΦS₀ hr hΦSk hin hdisj).1
  have hidΓ := (multiRieszP_idem_aux HΓ hΓo hΓd hr₀ hΓS₀ hr hΓSk hin hdisj).1
  obtain ⟨hfR, hrkR⟩ := finrank_multiRieszP_prod (hermiteBasis ha) HR hRo hRd hr₀ hRS₀ hfR₀
    hr hRSk hin hdisj fun k => (hk k).2.2.2.2.2.2.1
  obtain ⟨hfΦ, hrkΦ⟩ := finrank_multiRieszP (hermiteBasis ha) HΦ hΦo hΦd hr₀ hΦS₀ hfΦ₀
    hr hΦSk hin hdisj fun k => (hk k).2.2.2.2.2.2.2.1
  obtain ⟨hfΓ, hrkΓ⟩ := finrank_multiRieszP (hermiteBasis ha) HΓ hΓo hΓd hr₀ hΓS₀ hfΓ₀
    hr hΓSk hin hdisj fun k => (hk k).2.2.2.2.2.2.2.2.1
  have hsum_cnt : ∑ k : Fin m,
      (Module.finrank ℂ (LinearMap.range (rieszP R (c k) (r k) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) =
      (∑ k : Fin m, (Module.finrank ℂ (LinearMap.range (rieszP Φ (c k) (r k) : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ)) +
      (∑ k : Fin m, (Module.finrank ℂ (LinearMap.range (rieszP Γ (c k) (r k) : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ)) +
      (∑ k : Fin m, circleWind (fun z => det2 (hermiteBasis ha) (S z)) (c k) (r k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (hk k).2.2.2.2.2.2.2.2.2
  refine ⟨hRS_bdry, hVo, hSV_bdry, hdiff, hKS, hne_bdry, hidR, hidΦ, hidΓ, hfR, hfΦ, hfΓ, ?_⟩
  rw [hrkR, hrkΦ, hrkΓ, multiCircleWind, hcnt₀, hsum_cnt]
  ring

end MultiCircle

/-! ## 4. Non-vacuity: instantiation on the constructed family's central circle -/

section FamilyInstantiation

/-- **Non-vacuity of Lemma `centralv4:pole-count` on the constructed family**:
for any `ColdFamily K K'`, `ν ∈ [1/2, 1)`, `0 < μ₀ ≤ (1 - ν)/400`, and `0 < ρ ≤ 1/32`,
for all sufficiently large `β`, the family's coupled profile `(P, Γ, Φ, R)` satisfies every
hypothesis of `centralv4_pole_count_circle` on `|z| = ρa`, with
`wind_{|z| = ρa} det₂(I - S(z)) = 0` and `n_𝓛 = n_T + n_A + 0 = 2`. -/
theorem centralv4_pole_count_family_example {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν μ₀ ρ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀)
    (hμ₀s : μ₀ ≤ (1 - ν) / 400) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
        let a := (mZero K K' β ν).2.2.2.1
        let hν0 : 0 < ν := by linarith
        let S := fun z => schurOp (P.Sr hν0) P.ME (Γ z) (Φ z)
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))
          (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))) R ∧
        sphere (0 : ℂ) (ρ * a) ⊆
          nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)) ∧
        circleWind (fun z => det2 (hermiteBasis ha) (S z)) 0 (ρ * a) = 0 ∧
        (Module.finrank ℂ (LinearMap.range (rieszP R 0 (ρ * a) :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) : ℂ) =
          (Module.finrank ℂ (LinearMap.range (rieszP Φ 0 (ρ * a) :
              Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) : ℂ) +
            (Module.finrank ℂ (LinearMap.range (rieszP Γ 0 (ρ * a) :
              Lp ℂ 2 (ouMeasure a) →ₗ[ℂ] Lp ℂ 2 (ouMeasure a))) : ℂ) +
            circleWind (fun z => det2 (hermiteBasis ha) (S z)) 0 (ρ * a) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R 0 (ρ * a) :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 2 := by
  obtain ⟨β₁, Kc, -, hdata⟩ := central_count_family_data hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF (Kc + 1) hμ₀
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, -, hPE, hPμ', hPF, D⟩ := hdata β (le_of_max_le_left hβ)
  obtain ⟨haA, -, -⟩ := hlarge β (le_of_max_le_right hβ) ν ⟨hν1, hν2.le⟩
  have h2 := central_count_two D (by linarith)
  have hcnt := centralv4_pole_count_circle D.HΓ D.hΓd D.hΓo D.HΦ D.hΦd D.hΦo
    D.HR D.hRd D.hRo D.hr D.hΓS D.hΦS D.hunit
  have hν0 : 0 < ν := by linarith
  have hwind0 : circleWind (fun z => det2 (hermiteBasis ha)
      (schurOp (P.Sr hν0) P.ME (Γ z) (Φ z))) 0 (ρ * (mZero K K' β ν).2.2.2.1) = 0 := by
    have hEq := hcnt.2.2.2.2.2.2.2.2.2
    rw [h2, D.hrankΦ, D.hrankΓ] at hEq
    push_cast at hEq
    linear_combination -hEq
  exact ⟨ha, P, Γ, Φ, R, hPE, hPμ', hPF, D.HΓ, D.HΦ, D.HR, hcnt.1, hwind0,
    hcnt.2.2.2.2.2.2.2.2.2, h2⟩

end FamilyInstantiation

end ThermoBlowup.Left
