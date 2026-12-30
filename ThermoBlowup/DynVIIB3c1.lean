/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3c1): Exact Unstable ODEs (`#47 uc8:exactODE`)

Delivers 2 of the 19 Part VIIB statements from `DynStmtR5.lean`:
- `#47` `uc8_exactODE_of` (`uc8:exactODE`, `uc8_exactODE_statement''` adding `IsPhysCutoff C.R χ`)
- `#49` `uc8_forcing_of`  (`uc8:forcing`,  `DynStmtR5.uc8_forcing_statement'`)

Also defines the shared `PF`-only `Need.profile_H1_H9_Q` and `Need.unstableparamv4_rows` predicates
and reusable helpers (`enlargeCuts`, `pinCoeff_frame_eq_one`, `frameVarpi_le_of_H1`,
`prepFnNorm_mono_K`, `augYNormWithDeriv_mono_M`, `hasDerivAt_factorJ`, `R_norms_in_sharpTube`)
consumed by `DynVIIB3c2.lean` (`#50 uc8:outgoing`) and `DynVIIB4*.lean` (`#56–#59`).
-/
import ThermoBlowup.DynVIIB3b3

open Real Set Filter Topology MeasureTheory Complex Metric
open scoped ContDiff Pointwise
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Repaired `#47 uc8:exactODE` statement & `Need.*` predicates -/

/-- **Repaired Lemma `uc8:exactODE` (paper line 27681).**
Adds `IsPhysCutoff C.R χ` (matching `fimiv7_unstableODE_statement'` in `DynStmtR4.lean` and
`uc8_centralODE_statement''` in `DynVIIB2.lean`), which was omitted in
`DynStmtR5.uc8_exactODE_statement'` and is necessary for the cutoff field `V = χ_s Z` to solve
`(uc8:Ueq)` (`fimiv7:unstableODE`). -/
def uc8_exactODE_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (Np : PosPoly),
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s ∧
        (Np.eval (refA ν (y.β s)))⁻¹ ≤ refP ν (y.β s) * gw (refA ν (y.β s)) 1) →
      ExactGaugeH3On PF ρ χ F T y (Icc s₀ S) s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let as := refA ν (y.β s)
        let Ps := refP ν (y.β s)
        let es := ys.speedE ν ρ
        let εs := ys.eps ν ρ
        let Ss := PF.five (y.β s) hβ
        let Ru := ys.remRu PF ρ χ F T hβ
        let Rv := ys.remRv PF ρ χ F T hβ
        let Wu := ys.filtWu PF ρ χ F T hβ
        let Wv := ys.filtWv PF ρ χ F T hβ
        let RX : H2Space as :=
          (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))
        let WX : H2Space as :=
          (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
        (∀ j ∈ frameModes,
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
            ((Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * ys.frameA PF ρ χ F T hβ j +
              uc8ForcingFrame PF ρ χ F T y (Icc s₀ S) s hβ j) s) ∧
        HasDerivAt (fun t =>
            if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
          ((Ss.eig .fast + εs - es * modeGamma PF (y.β s) .fast) * ys.fastZf PF ρ χ F T hβ +
            uc8ForcingFast PF ρ χ F T y (Icc s₀ S) s hβ) s ∧
        Ss.projUnstable (WX, (y.k s : ℂ)) =
          ∑ j ∈ frameModes,
            (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j +
          ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast ∧
        (∀ j ∈ frameModes,
          Ss.augYNormWithDeriv C.M
              ((((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
              (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
            N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as *
              |ys.frameA PF ρ χ F T hβ j| ∧
          ‖rieszP (PF.coupled (y.β s) hβ).res (Ss.eig j : ℂ) (Ss.rad j) RX‖ ≤
            N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j|) ∧
        Ss.augYNormWithDeriv C.M
            (((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast)
            (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) ≤
          N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| ∧
        ‖rieszP (PF.coupled (y.β s) hβ).res (Ss.eig .fast : ℂ) (Ss.rad .fast) RX‖ =
          |ys.fastZf PF ρ χ F T hβ|

namespace Need

/-- **Parts III–IV canonical profile hypotheses `(H1)–(H9)`, `(Q)`, and `(Q')` aligned with `PF`**
(uncounted Tracks G/R: `assemblev3`, `QualHypQ`, `QualHypQ'_cont`). -/
def profile_H1_H9_Q {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Np₀ : PosPoly) (ch₀ Cf₀ cf₀ ηh₀ : ℝ),
    0 < ch₀ ∧ 0 < Cf₀ ∧ 0 < cf₀ ∧ 1 ≤ Np₀.coeff 0 ∧
    ∀ (C : CutsData), ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np₀ ch₀ Cf₀ cf₀ ηh₀ ∧
        QualHypQ'_cont (PF.coupled β hβ) ∧
        ∀ j ∈ unstableModes, QualHypQ (PF.five β hβ) j

/-- **Parts III–IV unstable parameter differentiation, prepared static profile sources,
frame eigenvalue asymptotic `λ₁/a → 1`, and unstable right-limit continuity on `PF`**
(`ampparamv4:domain`, `frozenallv4:five`, `mixedsourcev4:Mprepared`, `geomprepv4:prepared`,
`centralenvv4:prepared`, `fimiv7:rho2`, `rc9:reg`). -/
def unstableparamv4_rows {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  2 / 3 < ν → ν < 1 →
  ∃ (βstar : ℝ), βmin ≤ βstar ∧
    -- (1) Frame normalization identity `ϰ_j = -γ_j` (from `ℓ_β(φ_j) = 1` + `φ̇_j = S_j 𝓛̇ φ_j + γ_j φ_j`)
    --     and `λ₁ / a → 1` (`frozenallv4:five`, paper line 8940)
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      (∀ j ∈ frameModes, uc8Kappa PF β hβ j = -modeGamma PF β j) ∧
      (∀ i ∈ centralModes, ∀ u v : ℝ → ℝ,
        ((PF.five β hβ).psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).im = 0)) ∧
    Tendsto (fun β => if h : βmin ≤ β then (PF.five β h).eig .frame1 / refA ν β else 1)
      atTop (𝓝 1) ∧
    -- (2) Static prepared norms for `M_{i'} = Q φ̇_{i'}`, `Ḟ_a`, `χ_{i'}`, frame `F_a` pairing,
    --     and central column regularity (`mixedsourcev4:Mprepared`, `geomprepv4:prepared`, `fimiv7:rho2`)
    (∀ (C : CutsData), ∃ (N : PosPoly) (βC : ℝ), βstar ≤ βC ∧
      ∀ β (hβ : βmin ≤ β), βC ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        (∀ i ∈ centralModes,
          MemLp (fun x => (phiDotU PF β i x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (phiDotV PF β i x : ℂ)) 2 (ouMeasure a) ∧
          Measurable (projPhiDotU PF β hβ i) ∧ Measurable (projPhiDotV PF β hβ i) ∧
          IsPrepFinite P C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ∧
          prepFnNorm a P C.H C.Jsp C.Kout (projPhiDotU PF β hβ i) (projPhiDotV PF β hβ i) ≤
            N.eval a * √P ∧
          x2Norm a (phiDotU PF β i) (phiDotV PF β i) ≤ N.eval a ∧
          Measurable (S.chiU i) ∧
          IsPrepFinite P C.Jsp C.Kout (S.chiU i) (fun _ => 0) ∧
          prepFnNorm a P C.H C.Jsp C.Kout (S.chiU i) (fun _ => 0) ≤ N.eval a * √P ∧
          Measurable (dilOp (S.chiU i)) ∧ Measurable (dilOp (S.chiV i)) ∧
          ContDiff ℝ ∞ (S.phiU i) ∧ ContDiff ℝ ∞ (S.phiV i) ∧
          (∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval a * P * (1 + x) ^ 2)) ∧
        Measurable (refSdotU ν β) ∧ Measurable (refSdotV ν β) ∧
        Measurable (refFaDotU ν β) ∧ Measurable (refFaDotV ν β) ∧
        IsPrepFinite P C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ∧
        prepFnNorm a P C.H C.Jsp C.Kout (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ 2 ∧
        (∀ j ∈ frameModes, |S.psiFn j (refFaU ν β) (refFaV ν β)| ≤ N.eval a)) ∧
    -- (3) Unstable-mode continuity & right-limit preservation at `s₀` (`ampparamv4:domain`, `rc9:reg`)
    (∀ (s₀ S : ℝ) (β : ℝ → ℝ), s₀ < S → ContinuousOn β (Icc s₀ S) →
      (∀ t ∈ Icc s₀ S, βstar ≤ β t) →
      (∀ j ∈ unstableModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).eig j else 0) (Icc s₀ S)) ∧
      (∀ j ∈ frameModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then uc8Kappa PF (β t) ht j else 0) (Icc s₀ S)) ∧
      ContinuousOn (fun t => modeGamma PF (β t) .fast) (Icc s₀ S) ∧
      (∀ j ∈ unstableModes, ∀ i ∈ centralModes,
        ContinuousOn (fun t => if ht : βmin ≤ β t then
          (PF.five (β t) ht).psiFn j (phiDotU PF (β t) i) (phiDotV PF (β t) i) else 0) (Icc s₀ S)) ∧
      (∀ (u v : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (u t) ∧ Measurable (v t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => u t x) (Icc s₀ S) ∧ ContinuousOn (fun t => v t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |u t x| + |v t x| ≤ M * (1 + x) ^ k) →
        ∀ j ∈ unstableModes,
          ContinuousOn (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (u t) (v t) else 0)
            (Icc s₀ S)) ∧
      (∀ (gu gv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (gu t) ∧ Measurable (gv t)) →
        (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] s₀) (𝓝 (gu s₀ x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] s₀) (𝓝 (gv s₀ x))) →
        (∃ (δ M : ℝ) (k : ℕ), 0 < δ ∧ s₀ + δ ≤ S ∧
          ∀ t ∈ Icc s₀ (s₀ + δ), ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then (PF.five (β t) ht).psiFn j (gu t) (gv t) else 0)
            (𝓝[>] s₀) (𝓝 ((PF.five (β s₀) hβ₀).psiFn j (gu s₀) (gv s₀)))) ∧
      (∀ (Ru Rv : ℝ → ℝ → ℝ),
        (∀ t ∈ Icc s₀ S, Measurable (Ru t) ∧ Measurable (Rv t)) →
        (∀ x ≥ 0, ContinuousOn (fun t => Ru t x) (Icc s₀ S) ∧ ContinuousOn (fun t => Rv t x) (Icc s₀ S)) →
        (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Ru t x| + |Rv t x| ≤ M * (1 + x) ^ k) →
        ∀ (hβ₀ : βmin ≤ β s₀), ∀ j ∈ unstableModes,
          Tendsto (fun t => if ht : βmin ≤ β t then modeLdotSjR PF (β t) ht j (Ru t) (Rv t) else 0)
            (𝓝[>] s₀) (𝓝 (modeLdotSjR PF (β s₀) hβ₀ j (Ru s₀) (Rv s₀)))))

end Need

/-! ### 2. Shared Helpers for Parts 3c1, 3c2, 4a, 4b -/

section Shared3c

private lemma abs_innerC0_le : |innerC0| ≤ 5 / 4 :=
  abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩

/-- Enlarge `C.Kin`, `C.M`, `C.Kout`, `C.K` of a `CutsData` so `Kstar ≤ C'.Kin` while keeping
`H`, `Jsp`, `R`, `Kminus`, `Kplus` unchanged and `C.Kin ≤ C'.Kin`, `C.M ≤ C'.M`. -/
noncomputable def enlargeCuts (C : CutsData) (Kstar : ℝ) : CutsData :=
  let Kin' := max C.Kin Kstar
  let M' := max C.M (Kin' + 3)
  let Kout' := 8 * (Kin' + |innerC0| + 1)
  let K' := max C.K (max (Kout' + 2) (4 * (M' + 1) + 3 * |innerC0| + 1))
  { H := C.H
    Jsp := C.Jsp
    H0 := C.H0
    Xc := C.Xc
    Jf := C.Jf
    Kf := C.Kf
    kL := C.kL
    kR := C.kR
    K0 := C.K0
    K1 := C.K1
    Kh := C.Kh
    Kg := C.Kg
    Kc := C.Kc
    Kin := Kin'
    M := M'
    Kout := Kout'
    K := K'
    R := C.R
    Kminus := C.Kminus
    Kplus := C.Kplus
    hH := C.hH
    hJsp := C.hJsp
    hH0 := C.hH0
    hXc_pos := C.hXc_pos
    hXc_sq := C.hXc_sq
    hJf := C.hJf
    hKf := C.hKf
    hkL := C.hkL
    hkLR := C.hkLR
    hK0 := C.hK0
    hK01 := C.hK01
    hKh := C.hKh
    hKhg := C.hKhg
    hKc := C.hKc
    hKin_gt_K1 := lt_of_lt_of_le C.hKin_gt_K1 (le_max_left _ _)
    hKin_gt_Kg := lt_of_lt_of_le C.hKin_gt_Kg (le_max_left _ _)
    hKin_gt_kR := lt_of_lt_of_le C.hKin_gt_kR (le_max_left _ _)
    hKin_gt_prof := le_trans C.hKin_gt_prof (le_max_left _ _)
    hM_pos := lt_of_lt_of_le C.hM_pos (le_max_left _ _)
    hM_gt_Kin := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    hM_gt_Kc := lt_of_lt_of_le C.hM_gt_Kc (le_max_left _ _)
    hKout_eq := rfl
    hK_ge_out := le_trans (le_max_left _ _) (le_max_right _ _)
    hK_ge_M := le_trans (le_max_right _ _) (le_max_right _ _)
    hK_ge_Kf := le_trans C.hK_ge_Kf (le_max_left _ _)
    hR_pos := C.hR_pos
    hKminus_pos := C.hKminus_pos
    hKmp := C.hKmp }

lemma enlargeCuts_H (C : CutsData) (Kstar : ℝ) : (enlargeCuts C Kstar).H = C.H := rfl
lemma enlargeCuts_Jsp (C : CutsData) (Kstar : ℝ) : (enlargeCuts C Kstar).Jsp = C.Jsp := rfl
lemma enlargeCuts_Kin_ge_self (C : CutsData) (Kstar : ℝ) : C.Kin ≤ (enlargeCuts C Kstar).Kin := le_max_left _ _
lemma enlargeCuts_Kin_ge_star (C : CutsData) (Kstar : ℝ) : Kstar ≤ (enlargeCuts C Kstar).Kin := le_max_right _ _
lemma enlargeCuts_M_ge_self (C : CutsData) (Kstar : ℝ) : C.M ≤ (enlargeCuts C Kstar).M := le_max_left _ _

/-- For `j ∈ frameModes`, `S.pinCoeff j = 1` directly from `hnorm_frame1`, `hnorm_frame2`. -/
lemma pinCoeff_frame_eq_one {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hj : j ∈ frameModes) :
    S.pinCoeff j = 1 := by
  simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact S.hnorm_frame1
  · exact S.hnorm_frame2

/-- Unconditional real scalar multiplication for `R10.toLpOU` when `c ≠ 0` (no `MemLp` needed!). -/
lemma toLpOU_smul_ne_zero {a c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    R10.toLpOU a (fun x => ((c * f x : ℝ) : ℂ)) =
      (c : ℂ) • R10.toLpOU a (fun x => (f x : ℂ)) := by
  by_cases hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)
  · exact toLpOU_smul c hf
  · have hcf : ¬ MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun h => by
      apply hf
      have h1 : MemLp (fun x => (c⁻¹ : ℂ) * ((c * f x : ℝ) : ℂ)) 2 (ouMeasure a) := h.const_mul (c⁻¹ : ℂ)
      exact h1.ae_eq (Eventually.of_forall fun x => by
        rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc, Complex.ofReal_one, one_mul])
    simp only [R10.toLpOU, hf, hcf, ↓reduceDIte, smul_zero]

/-- Unconditional real scalar multiplication for `S.psiFn` when `c ≠ 0`. -/
lemma psiFn_smul_ne_zero {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {c : ℝ} (hc : c ≠ 0) (u v : ℝ → ℝ) :
    S.psiFn i (fun x => c * u x) (fun x => c * v x) = c * S.psiFn i u v := by
  unfold FiveModeData.psiFn
  rw [toLpOU_smul_ne_zero hc u, toLpOU_smul_ne_zero hc v, ← Prod.smul_mk, map_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Monotonicity of `S.augYNormWithDeriv M` in `M` on `formDomain`. -/
lemma augYNormWithDeriv_mono_M {ν β a M₁ M₂ : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hP1 : 1 ≤ refP ν β) (hM : M₁ ≤ M₂)
    (hstrip_ne : (R10.obsStrip (refP ν β) M₁).Nonempty)
    (out : AugSpace a) (kDeriv : ℂ) (hfd : R10.pairFormDomain D.ha out.1) :
    S.augYNormWithDeriv M₁ out kDeriv ≤ S.augYNormWithDeriv M₂ out kDeriv := by
  unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm R10.y0Norm R10.stripSup
  have hP0 : 0 < refP ν β := lt_of_lt_of_le zero_lt_one hP1
  have hsub : R10.obsStrip (refP ν β) M₁ ⊆ R10.obsStrip (refP ν β) M₂ := fun x hx => by
    refine ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM (Real.log_nonneg hP1))⟩
  have hbdd := R10.stripSup_bddAbove (M := M₂) hP0 hfd
  have hle : sSup ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) '' R10.obsStrip (refP ν β) M₁) ≤
      sSup ((fun x => ‖(ouRep D.ha out.1.1 x, ouRep D.ha out.1.2 x)‖) '' R10.obsStrip (refP ν β) M₂) :=
    csSup_le_csSup hbdd (hstrip_ne.image _) (Set.image_mono hsub)
  linarith only [hle]

/-- Scaling of `prepFnNorm` by a real scalar `c`. -/
lemma prepFnNorm_smul_real {a P H J K : ℝ} (hP0 : 0 < P) (hcut : 0 ≤ cutPoint K P)
    (c : ℝ) (gu gv : ℝ → ℝ) :
    prepFnNorm a P H J K (fun x => c * gu x) (fun x => c * gv x) =
      |c| * prepFnNorm a P H J K gu gv := by
  have hx2 : x2Norm a (fun x => c * gu x) (fun x => c * gv x) = |c| * x2Norm a gu gv := by
    unfold x2Norm
    have hfun : (fun x => ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
        fun x => c ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by funext x; ring
    rw [hfun, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hs1 : sSup ((fun x => |c * gu x| + |c * gv x|) '' Icc (0 : ℝ) 3) =
      |c| * sSup ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
    have himg : (fun x => |c * gu x| + |c * gv x|) '' Icc (0 : ℝ) 3 =
        |c| • ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, abs_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨|gu x| + |gv x|, ⟨x, hx, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  have hs2 : sSup ((fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (cutPoint K P)) =
      |c| * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K P)) := by
    have himg : (fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (cutPoint K P) =
        |c| • ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K P)) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, abs_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨(1 + x) ^ (-J) * |gu x|, ⟨x, hx, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]
  unfold prepFnNorm prepNorm
  change √P * x2Norm a (fun x => c * gu x) (fun x => c * gv x) +
      sSup ((fun x => |c * gu x| + |c * gv x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (cutPoint K P)) =
    |c| * (√P * x2Norm a gu gv + sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (cutPoint K P)))
  have _ := hcut; have _ := hP0
  rw [hx2, hs1, hs2]; ring

/-- Triangle inequality for `prepFnNorm` under `IsPrepFinite` and `MemLp`. -/
lemma prepFnNorm_add_le {a P H J K : ℝ} (ha0 : 0 < a) (hP0 : 0 < P) (hcut : 0 ≤ cutPoint K P)
    {u1 v1 u2 v2 : ℝ → ℝ}
    (hm1u : Measurable u1) (hm1v : Measurable v1) (hm2u : Measurable u2) (hm2v : Measurable v2)
    (hlp1u : MemLp (fun x => (u1 x : ℂ)) 2 (ouMeasure a))
    (hlp1v : MemLp (fun x => (v1 x : ℂ)) 2 (ouMeasure a))
    (hlp2u : MemLp (fun x => (u2 x : ℂ)) 2 (ouMeasure a))
    (hlp2v : MemLp (fun x => (v2 x : ℂ)) 2 (ouMeasure a))
    (hf1 : IsPrepFinite P J K u1 v1) (hf2 : IsPrepFinite P J K u2 v2) :
    prepFnNorm a P H J K (fun x => u1 x + u2 x) (fun x => v1 x + v2 x) ≤
      prepFnNorm a P H J K u1 v1 + prepFnNorm a P H J K u2 v2 := by
  have hi1 : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0) := by
    have h1 := integrableOn_sq_of_memLp hlp1u
    have h2 := integrableOn_sq_of_memLp hlp1v
    convert h1.add h2 using 1; ext x; simp only [Pi.add_apply]; ring
  have hi2 : IntegrableOn (fun x => (u2 x ^ 2 + v2 x ^ 2) * gw a x) (Ioi 0) := by
    have h1 := integrableOn_sq_of_memLp hlp2u
    have h2 := integrableOn_sq_of_memLp hlp2v
    convert h1.add h2 using 1; ext x; simp only [Pi.add_apply]; ring
  have _ := ha0
  have hx2 := x2Norm_add_le hm1u hm2u hm1v hm2v hi1 hi2
  have hb1a : BddAbove ((fun x => |u1 x| + |v1 x|) '' Icc (0 : ℝ) 3) :=
    let ⟨M, hM⟩ := hf1.1; ⟨M, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hM x hx⟩
  have hb1b : BddAbove ((fun x => |u2 x| + |v2 x|) '' Icc (0 : ℝ) 3) :=
    let ⟨M, hM⟩ := hf2.1; ⟨M, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hM x hx⟩
  have hs1 : sSup ((fun x => |u1 x + u2 x| + |v1 x + v2 x|) '' Icc (0 : ℝ) 3) ≤
      sSup ((fun x => |u1 x| + |v1 x|) '' Icc (0 : ℝ) 3) +
      sSup ((fun x => |u2 x| + |v2 x|) '' Icc (0 : ℝ) 3) := by
    refine csSup_le ⟨|u1 0 + u2 0| + |v1 0 + v2 0|, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : |u1 x| + |v1 x| ≤ sSup ((fun x => |u1 x| + |v1 x|) '' Icc (0 : ℝ) 3) :=
      le_csSup hb1a ⟨x, hx, rfl⟩
    have h2 : |u2 x| + |v2 x| ≤ sSup ((fun x => |u2 x| + |v2 x|) '' Icc (0 : ℝ) 3) :=
      le_csSup hb1b ⟨x, hx, rfl⟩
    linarith [abs_add_le (u1 x) (u2 x), abs_add_le (v1 x) (v2 x)]
  have hb2a : BddAbove ((fun x => (1 + x) ^ (-J) * |u1 x|) '' Ici (cutPoint K P)) :=
    let ⟨M, hM⟩ := hf1.2; ⟨M, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hM x hx⟩
  have hb2b : BddAbove ((fun x => (1 + x) ^ (-J) * |u2 x|) '' Ici (cutPoint K P)) :=
    let ⟨M, hM⟩ := hf2.2; ⟨M, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hM x hx⟩
  have hs2 : sSup ((fun x => (1 + x) ^ (-J) * |u1 x + u2 x|) '' Ici (cutPoint K P)) ≤
      sSup ((fun x => (1 + x) ^ (-J) * |u1 x|) '' Ici (cutPoint K P)) +
      sSup ((fun x => (1 + x) ^ (-J) * |u2 x|) '' Ici (cutPoint K P)) := by
    refine csSup_le ⟨(1 + cutPoint K P) ^ (-J) * |u1 (cutPoint K P) + u2 (cutPoint K P)|,
      ⟨cutPoint K P, self_mem_Ici, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ 1 + x := by linarith only [hcut, show cutPoint K P ≤ x from hx]
    have hpow : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg hx0 (-J)
    have h1 : (1 + x) ^ (-J) * |u1 x| ≤ sSup ((fun x => (1 + x) ^ (-J) * |u1 x|) '' Ici (cutPoint K P)) :=
      le_csSup hb2a ⟨x, hx, rfl⟩
    have h2 : (1 + x) ^ (-J) * |u2 x| ≤ sSup ((fun x => (1 + x) ^ (-J) * |u2 x|) '' Ici (cutPoint K P)) :=
      le_csSup hb2b ⟨x, hx, rfl⟩
    calc (1 + x) ^ (-J) * |u1 x + u2 x|
        ≤ (1 + x) ^ (-J) * (|u1 x| + |u2 x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hpow
      _ = (1 + x) ^ (-J) * |u1 x| + (1 + x) ^ (-J) * |u2 x| := by ring
      _ ≤ _ := add_le_add h1 h2
  unfold prepFnNorm prepNorm
  change √P * x2Norm a (fun x => u1 x + u2 x) (fun x => v1 x + v2 x) +
      sSup ((fun x => |u1 x + u2 x| + |v1 x + v2 x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u1 x + u2 x|) '' Ici (cutPoint K P)) ≤
    (√P * x2Norm a u1 v1 + sSup ((fun x => |u1 x| + |v1 x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u1 x|) '' Ici (cutPoint K P))) +
    (√P * x2Norm a u2 v2 + sSup ((fun x => |u2 x| + |v2 x|) '' Icc 0 3) +
      P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |u2 x|) '' Ici (cutPoint K P)))
  have h1 := mul_le_mul_of_nonneg_left hx2 (Real.sqrt_nonneg P)
  have h2 := mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg hP0.le H)
  linarith only [h1, hs1, h2]

lemma isPrepFinite_of_poly4 {P J K M : ℝ} (hJ : 4 ≤ J) (hcut : 0 ≤ cutPoint K P) (hM : 0 ≤ M)
    {gu gv : ℝ → ℝ} (hbd : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ 4) :
    IsPrepFinite P J K gu gv := by
  refine ⟨⟨M * 4 ^ 4, fun x hx => (hbd x hx.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4) hM)⟩,
    ⟨M, fun x hx => ?_⟩⟩
  have hx0 : 0 ≤ x := hcut.trans hx
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have hu : |gu x| ≤ M * (1 + x) ^ 4 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hbd x hx0)
  have hpow : (1 + x) ^ (-J) * (1 + x) ^ (4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (by linarith only [hx0])]
    exact (Real.rpow_le_rpow_of_exponent_le h1x (by linarith only [hJ])).trans_eq (Real.rpow_zero _)
  calc (1 + x) ^ (-J) * |gu x|
      ≤ (1 + x) ^ (-J) * (M * (1 + x) ^ 4) := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (by linarith only [hx0]) _)
    _ = M * ((1 + x) ^ (-J) * (1 + x) ^ (4 : ℝ)) := by
        rw [show (1 + x) ^ (4 : ℝ) = (1 + x) ^ 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]; ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow hM
    _ = M := mul_one M

/-- Compare `frameVarpi` for canonical `Np₀` against any `Np` satisfying `(Np.eval a)⁻¹ ≤ P * gw a 1`. -/
lemma frameVarpi_le_of_H1 {ν β lam : ℝ} {Np₀ Np : PosPoly}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ refA ν β) (hP8 : 10 ^ 8 ≤ refP ν β)
    (hμ1 : refMu ν β ≤ refA ν β / 4) (hlam : (9 / 10) * refA ν β ≤ lam)
    (hlogP10 : 10 ≤ Real.log (refP ν β)) (hNp0_c0 : 1 ≤ Np₀.coeff 0)
    (hH1_up : refP ν β * gw (refA ν β) 1 ≤ Np₀.eval (refA ν β))
    (hH1_lo : (Np.eval (refA ν β))⁻¹ ≤ refP ν β * gw (refA ν β) 1) :
    frameVarpi ν β lam Np₀ ≤ (Np₀.eval (refA ν β)) ^ 2 * frameVarpi ν β lam Np := by
  set a := refA ν β
  set P := refP ν β
  have ha0 : 0 < a := by linarith only [ha5]
  have hP0 : 0 < P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hNp0_ge1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp0_c0.trans hle
  have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
  have hprod : 1 ≤ Np.eval a * Np₀.eval a := by
    have h1 : (Np.eval a)⁻¹ ≤ Np₀.eval a := hH1_lo.trans hH1_up
    have h2 := mul_le_mul_of_nonneg_left h1 hNp_pos.le
    rwa [mul_inv_cancel₀ hNp_pos.ne'] at h2
  have hbase : Np₀.eval a * P ≤ (Np₀.eval a) ^ 2 * (Np.eval a * P) := by
    have h1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by linarith only [hNp0_ge1]) hP0.le)
    linarith only [h1, show Np₀.eval a * P * (Np.eval a * Np₀.eval a) = (Np₀.eval a) ^ 2 * (Np.eval a * P) by ring]
  set γ : ℝ := ν⁻¹ * frameDelta ν β lam
  have hγ_nn : 0 ≤ γ := by
    unfold γ frameDelta
    have h2 : 0 ≤ 2 / Real.log P := div_nonneg (by norm_num) (by linarith only [hlogP10])
    exact mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) h2)
  have hγ_le1 : γ ≤ 1 := by
    unfold γ frameDelta
    have h1 : 1 - (lam - refMu ν β) / a ≤ 7 / 20 := by
      have : (13 / 20) * a ≤ lam - refMu ν β := by linarith only [hlam, hμ1]
      have : 13 / 20 ≤ (lam - refMu ν β) / a := (le_div_iff₀ ha0).mpr this
      linarith only [this]
    have h2 : max 0 (1 - (lam - refMu ν β) / a) ≤ 7 / 20 := max_le (by norm_num) h1
    have h3 : 2 / Real.log P ≤ 1 / 5 := by rw [div_le_iff₀ (by linarith only [hlogP10])]; linarith only [hlogP10]
    have hνinv : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    have hsum : max 0 (1 - (lam - refMu ν β) / a) + 2 / Real.log P ≤ 11 / 20 := by linarith only [h2, h3]
    calc ν⁻¹ * (max 0 (1 - (lam - refMu ν β) / a) + 2 / Real.log P)
        ≤ (3 / 2) * (11 / 20) := mul_le_mul hνinv hsum (add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith only [hlogP10]))) (by norm_num)
      _ ≤ 1 := by norm_num
  unfold frameVarpi
  change (Np₀.eval a * P) ^ γ ≤ (Np₀.eval a) ^ 2 * (Np.eval a * P) ^ γ
  calc (Np₀.eval a * P) ^ γ
      ≤ ((Np₀.eval a) ^ 2 * (Np.eval a * P)) ^ γ := Real.rpow_le_rpow (by positivity) hbase hγ_nn
    _ = ((Np₀.eval a) ^ 2) ^ γ * (Np.eval a * P) ^ γ := Real.mul_rpow (sq_nonneg _) (by positivity)
    _ ≤ (Np₀.eval a) ^ 2 * (Np.eval a * P) ^ γ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        have hsq1 : 1 ≤ (Np₀.eval a) ^ 2 := by nlinarith only [hNp0_ge1]
        exact (Real.rpow_le_rpow_of_exponent_le hsq1 hγ_le1).trans_eq (Real.rpow_one _)

/-- Along `ChartCtx` with `β` in the asymptotic regime, `t ↦ (y.state t).eps ν ρ` is continuous on
`Icc s₀ S`, and `y.factorJ ν ρ s₀` is positive with derivative `ε(s) * J(s)` on `Ioo s₀ S`. -/
lemma hasDerivAt_factorJ {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S) :
    ∃ β₁ : ℝ, 1 < β₁ ∧
      ((∀ t ∈ Icc s₀ S, β₁ ≤ y.β t) →
        ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) ∧
        ∀ s ∈ Ioo s₀ S,
          0 < y.factorJ ν ρ s₀ s ∧
          HasDerivAt (y.factorJ ν ρ s₀) ((y.state s).eps ν ρ * y.factorJ ν ρ s₀ s) s) := by
  have hρ0 : (0 : ℝ) < ρ := by positivity
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  refine ⟨max βsc βsh, lt_of_lt_of_le hβsc1 (le_max_left _ _), fun hβall => ?_⟩
  have hc_a : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ :=
      hsc (y.β t) (le_trans (le_max_left _ _) (hβall t ht))
    exact ha'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ :=
      hsharp (y.β t) (le_trans (le_max_right _ _) (hβall t ht)) ν ⟨hν12, hν1.le⟩
    exact hμ'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
  have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ S) :=
    Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)
  have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
    unfold ChartState.B chartB
    exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
      fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
  have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
    unfold ChartState.speedE chartSpeed
    have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ S) := by
      unfold calWdot
      have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
      exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne')
    exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
      ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => (sub_pos.mpr (hCtx.denom_pos t ht)).ne'
  have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := hc_e.add (hc_A.mul hc_μ)
  refine ⟨hc_ε, fun s hs => ⟨Real.exp_pos _, ?_⟩⟩
  have hint : IntervalIntegrable (fun t => (y.state t).eps ν ρ) volume s₀ s :=
    (hc_ε.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t => (y.state t).eps ν ρ) (𝓝 s) volume :=
    (hc_ε.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hcont_at : ContinuousAt (fun t => (y.state t).eps ν ρ) s := hc_ε.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hd_int : HasDerivAt (fun t => ∫ r in s₀..t, (y.state r).eps ν ρ) ((y.state s).eps ν ρ) s :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hd_exp := hd_int.exp
  refine hd_exp.congr_deriv ?_
  unfold ChartTraj.factorJ; ring

set_option maxHeartbeats 600000 in
/-- Interior cut-field `C¹` and `MemLp` properties under `ChartCtx` alone (without `ContDiff ℝ 1 F₀, T₀`),
using `0 < y.τ s` for `s ∈ Ioo s₀ S`. -/
lemma cut_fields_interior_memLp {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s S : ℝ}
    (hν0 : 0 < ν) (hχ : IsPhysCutoff C.R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S) (hs : s ∈ Ioo s₀ S)
    (hSP : SteadyProfile (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)))
    (ha0 : 0 < refA ν (y.β s)) :
    let ys := y.state s
    let a := ys.a ν
    let lam := ys.lam ρ
    let Zu := ys.rawZu ν ρ F
    let Zv := ys.rawZv ν ρ T
    let Vu := ys.cutVu ν ρ χ F
    let Vv := ys.cutVv ν ρ χ T
    ContDiff ℝ 1 Zu ∧ ContDiff ℝ 1 Zv ∧
    MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (dilOp Vu x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (dilOp Vv x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (((nonlinExpOnlyU ν (y.β s) Vu Vv x + χ (lam * x) * lawRemLhU ν ρ ys Vu Vv x) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (((nonlinExpOnlyV ν (y.β s) Vu Vv x + χ (lam * x) * lawRemLhV ν ρ ys Vu Vv x) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => ((-(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
      2 * lam * deriv χ (lam * x) * deriv Zu x)) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => ((-(lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
      2 * lam * deriv χ (lam * x) * deriv Zv x) : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (nonlinCommU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => (nonlinCommV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := by
  dsimp only
  set ys := y.state s; set β := y.β s; set a := refA ν β; set lam := ys.lam ρ
  have hβ_ys : ys.β = β := rfl
  have hτ_ys : ys.τ = y.τ s := rfl
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hlam0 : 0 < lam := Real.exp_pos _
  -- `0 < y.τ s` by MVT on `[s₀, s]` since `τ' = lam^2 > 0`
  have hτ_pos : 0 < y.τ s := by
    have hτ₀ := (hCtx.τ_mem s₀ ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩).1
    have hcont : ContinuousOn y.τ (Icc s₀ s) := hCtx.cont_τ.mono (Icc_subset_Icc le_rfl hs.2.le)
    have hdiff : ∀ t ∈ Ioo s₀ s, HasDerivAt y.τ ((y.state t).phiTau ρ) t := fun t ht =>
      (hCtx.deriv_τ t ⟨ht.1.le, le_trans ht.2.le hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (lt_trans ht.2 hs.2))
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope y.τ (fun t => (y.state t).phiTau ρ) hs.1 hcont hdiff
    have hphi_pos : 0 < (y.state c).phiTau ρ := sq_pos_of_pos (Real.exp_pos _)
    have hsub : 0 < y.τ s - y.τ s₀ := by
      have := (div_eq_iff (sub_pos.mpr hs.1).ne').mp hslope.symm
      rw [this]; exact mul_pos hphi_pos (sub_pos.mpr hs.1)
    linarith only [hτ₀, hsub]
  have hτ_lt : y.τ s < τmax := (hCtx.τ_mem s hs_cc).2
  have hF_c1 : ContDiff ℝ 1 (F (y.τ s)) := (hCtx.sol.contDiffSpace_F (y.τ s) ⟨hτ_pos, hτ_lt⟩).of_le (by norm_num)
  have hT_c1 : ContDiff ℝ 1 (T (y.τ s)) := (hCtx.sol.contDiffSpace_T (y.τ s) ⟨hτ_pos, hτ_lt⟩).of_le (by norm_num)
  have hf_c1 : ContDiff ℝ 1 (profF ν β) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (steady_even hSP hν0 x).1.differentiableAt, ?_⟩
    have heq : deriv (profF ν β) = profF' ν β := funext fun x => (steady_even hSP hν0 x).1.deriv
    rw [heq]; exact continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt
  have hw_c1 : ContDiff ℝ 1 (profW ν β) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (steady_even hSP hν0 x).2.2.1.differentiableAt, ?_⟩
    have heq : deriv (profW ν β) = profW' ν β := funext fun x => (steady_even hSP hν0 x).2.2.1.deriv
    rw [heq]; exact continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt
  have hZu_c1 : ContDiff ℝ 1 (ys.rawZu ν ρ F) := by
    unfold ChartState.rawZu; rw [hτ_ys, hβ_ys]
    exact (contDiff_const.mul (hF_c1.comp (contDiff_const.mul contDiff_id))).sub hf_c1
  have hZv_c1 : ContDiff ℝ 1 (ys.rawZv ν ρ T) := by
    unfold ChartState.rawZv; rw [hτ_ys, hβ_ys]
    exact ((contDiff_const.mul ((hT_c1.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub hw_c1).add contDiff_const
  have hχ_c2 : ContDiff ℝ 2 (fun x => χ (lam * x)) :=
    (hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
  have hVu_c1 : ContDiff ℝ 1 (ys.cutVu ν ρ χ F) := (hχ_c2.of_le (by simp)).mul hZu_c1
  have hVv_c1 : ContDiff ℝ 1 (ys.cutVv ν ρ χ T) := (hχ_c2.of_le (by simp)).mul hZv_c1
  have hmem_bdd_supp : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 2 * C.R / lam < x → g x = 0) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := fun g hg hzero => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * C.R / lam)).exists_bound_of_continuousOn hg.continuousOn
    refine memLp_of_poly_bound (M := max M 0) (k := 0) ha0 (le_max_right _ _) hg.measurable fun x hx => ?_
    simp only [pow_zero, mul_one]
    rcases le_or_gt x (2 * C.R / lam) with hle | hgt
    · have := hM x ⟨hx, hle⟩; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
    · rw [hzero x hgt, abs_zero]; exact le_max_right _ _
  have hχ_zero : ∀ x, 2 * C.R / lam < x → χ (lam * x) = 0 := fun x hx => by
    apply hχ.2.2.2.2
    have hx0 : 0 < x := lt_trans (by positivity [C.hR_pos]) hx
    rw [abs_of_nonneg (mul_nonneg hlam0.le hx0.le)]
    linarith [(div_lt_iff₀ hlam0).mp hx]
  have hχ'_zero : ∀ x, 2 * C.R / lam < x → deriv χ (lam * x) = 0 := fun x hx => by
    have hgt : 2 * C.R < lam * x := by linarith [(div_lt_iff₀ hlam0).mp hx]
    have hev : χ =ᶠ[𝓝 (lam * x)] (fun _ => 0) :=
      Filter.eventually_of_mem (eventually_gt_nhds hgt) fun z hz => by
        apply hχ.2.2.2.2; rw [abs_of_pos (lt_trans (mul_pos two_pos C.hR_pos) hz)]; exact hz.le
    rw [hev.deriv_eq, deriv_const]
  have hχ''_zero : ∀ x, 2 * C.R / lam < x → deriv (deriv χ) (lam * x) = 0 := fun x hx => by
    have hgt : 2 * C.R < lam * x := by linarith [(div_lt_iff₀ hlam0).mp hx]
    have hev : deriv χ =ᶠ[𝓝 (lam * x)] (fun _ => 0) :=
      Filter.eventually_of_mem (eventually_gt_nhds hgt) fun z hz => by
        have hev2 : χ =ᶠ[𝓝 z] (fun _ => 0) :=
          Filter.eventually_of_mem (eventually_gt_nhds hz) fun w hw => by
            apply hχ.2.2.2.2; rw [abs_of_pos (lt_trans (mul_pos two_pos C.hR_pos) hw)]; exact hw.le
        rw [hev2.deriv_eq, deriv_const]
    rw [hev.deriv_eq, deriv_const]
  have hVu_zero : ∀ x, 2 * C.R / lam < x → ys.cutVu ν ρ χ F x = 0 := fun x hx => by
    unfold ChartState.cutVu; rw [hχ_zero x hx, zero_mul]
  have hVv_zero : ∀ x, 2 * C.R / lam < x → ys.cutVv ν ρ χ T x = 0 := fun x hx => by
    unfold ChartState.cutVv; rw [hχ_zero x hx, zero_mul]
  have hdVu_zero : ∀ x, 2 * C.R / lam < x → dilOp (ys.cutVu ν ρ χ F) x = 0 := fun x hx => by
    unfold dilOp
    have hev : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.eventually_of_mem (eventually_gt_nhds hx) fun z hz => hVu_zero z hz
    rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  have hdVv_zero : ∀ x, 2 * C.R / lam < x → dilOp (ys.cutVv ν ρ χ T) x = 0 := fun x hx => by
    unfold dilOp
    have hev : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.eventually_of_mem (eventually_gt_nhds hx) fun z hz => hVv_zero z hz
    rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  have hχ_c : Continuous (fun x => χ (lam * x)) := hχ_c2.continuous
  have hχ'_c : Continuous (fun x => deriv χ (lam * x)) :=
    (hχ.1.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id)
  have hχ''_c : Continuous (fun x => deriv (deriv χ) (lam * x)) := by
    have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (hχ.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    exact (h2.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id)
  have hE_c : Continuous (profEvalE ν β) := Real.continuous_exp.comp hw_c1.continuous
  have hyh_c : Continuous (ys.yh ν) := by unfold ChartState.yh; rw [hβ_ys]; exact hw_c1.continuous.sub continuous_const
  have hnl_c : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
      Continuous (nonlinExpOnlyU ν β u v) ∧ Continuous (nonlinExpOnlyV ν β u v) ∧
      Continuous (lawRemLhU ν ρ ys u v) ∧ Continuous (lawRemLhV ν ρ ys u v) := fun u v hu hv => by
    have hQB : Continuous (fun x => lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) := by
      unfold lawQB
      exact ((continuous_const.mul ((((continuous_const.add ((hyh_c.add hv).div_const _)).pow ρ).sub continuous_const))).sub
        (hyh_c.add hv))
    have h1 : Continuous (fun x => profF ν β x * (Real.exp (v x) - 1 - v x) + u x * (Real.exp (v x) - 1)) :=
      (hf_c1.continuous.mul (((Real.continuous_exp.comp hv).sub continuous_const).sub hv)).add
        (hu.mul ((Real.continuous_exp.comp hv).sub continuous_const))
    have h2 : Continuous (fun x => profEvalE ν β x * (profF ν β x + u x) * Real.exp (v x) *
        (Real.exp (lawQB ρ (ys.B ρ) (ys.yh ν x + v x)) - 1)) :=
      (((hE_c.mul (hf_c1.continuous.add hu)).mul (Real.continuous_exp.comp hv)).mul
        ((Real.continuous_exp.comp hQB).sub continuous_const))
    exact ⟨(hE_c.mul h1).neg, (continuous_const.mul hE_c).mul h1, h2.neg,
      (((continuous_const.mul hE_c).mul (hf_c1.continuous.add hu)).mul (Real.continuous_exp.comp hv)).mul
        ((Real.continuous_exp.comp hQB).sub continuous_const)⟩
  have hnlV := hnl_c _ _ hVu_c1.continuous hVv_c1.continuous
  have hnlZ := hnl_c _ _ hZu_c1.continuous hZv_c1.continuous
  have hnlV_zero : ∀ x, 2 * C.R / lam < x →
      nonlinExpOnlyU ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x = 0 ∧
      nonlinExpOnlyV ν β (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x = 0 := fun x hx => by
    unfold nonlinExpOnlyU nonlinExpOnlyV
    rw [hVu_zero x hx, hVv_zero x hx, Real.exp_zero]; simp
  have hdiffU_c : Continuous (fun x => -(ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZu ν ρ F) x))) :=
    (continuous_const.mul (((continuous_const.mul hχ''_c).mul hZu_c1.continuous).add
      ((continuous_const.mul hχ'_c).mul (hZu_c1.continuous_deriv (by simp))))).neg
  have hdiffV_c : Continuous (fun x => -(lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
      2 * lam * deriv χ (lam * x) * deriv (ys.rawZv ν ρ T) x)) :=
    (((continuous_const.mul hχ''_c).mul hZv_c1.continuous).add
      ((continuous_const.mul hχ'_c).mul (hZv_c1.continuous_deriv (by simp)))).neg
  have hcommU_c : Continuous (nonlinCommU ν ρ χ F T ys) := by
    unfold nonlinCommU; rw [hβ_ys]; exact ((hχ_c.mul hnlZ.1).sub hnlV.1).add (hχ_c.mul (hnlZ.2.2.1.sub hnlV.2.2.1))
  have hcommV_c : Continuous (nonlinCommV ν ρ χ F T ys) := by
    unfold nonlinCommV; rw [hβ_ys]; exact ((hχ_c.mul hnlZ.2.1).sub hnlV.2.1).add (hχ_c.mul (hnlZ.2.2.2.sub hnlV.2.2.2))
  refine ⟨hZu_c1, hZv_c1,
    hmem_bdd_supp _ hVu_c1.continuous hVu_zero,
    hmem_bdd_supp _ hVv_c1.continuous hVv_zero,
    hmem_bdd_supp _ (continuous_id.mul (hVu_c1.continuous_deriv (by simp))).neg hdVu_zero,
    hmem_bdd_supp _ (continuous_id.mul (hVv_c1.continuous_deriv (by simp))).neg hdVv_zero,
    hmem_bdd_supp _ (hnlV.1.add (hχ_c.mul hnlV.2.2.1)) (fun x hx => by
      rw [(hnlV_zero x hx).1, hχ_zero x hx, zero_mul, add_zero]),
    hmem_bdd_supp _ (hnlV.2.1.add (hχ_c.mul hnlV.2.2.2)) (fun x hx => by
      rw [(hnlV_zero x hx).2, hχ_zero x hx, zero_mul, add_zero]),
    hmem_bdd_supp _ hdiffU_c (fun x hx => by rw [hχ''_zero x hx, hχ'_zero x hx]; ring),
    hmem_bdd_supp _ hdiffV_c (fun x hx => by rw [hχ''_zero x hx, hχ'_zero x hx]; ring),
    hmem_bdd_supp _ hcommU_c (fun x hx => by
      unfold nonlinCommU; dsimp only; rw [hβ_ys, hχ_zero x hx, (hnlV_zero x hx).1]; ring),
    hmem_bdd_supp _ hcommV_c (fun x hx => by
      unfold nonlinCommV; dsimp only; rw [hβ_ys, hχ_zero x hx, (hnlV_zero x hx).2]; ring)⟩

set_option maxHeartbeats 600000 in
/-- `R`-norm bounds `(uc8:Rnorms)` in `SharpTubeOn` (`paper.txt` line 27764):
`x2Norm ((1+x) R) ≤ 5 X_* 𝒮 + C_P Δ`, `IsPrepFinite P C.Jsp C.Kin Ru Rv`, and
`prepFnNorm R / √P ≤ (X_* + 17 C_P) 𝒮`. -/
lemma R_norms_in_sharpTube {ν : ℝ} {ρ : ℕ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) (χ : ℝ → ℝ)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (_hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (M₀ : PosPoly) (sp : SharpTubeParams) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s s₁ : ℝ),
        s ∈ Icc s₀ s₁ → β₁ ≤ y.β s →
        SharpTubeOn PF ρ C χ M₀ sp F T y I s₀ s₁ →
        ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let calS := ambientS P Δ
          let Ru := ys.remRu PF ρ χ F T hβ
          let Rv := ys.remRv PF ρ χ F T hβ
          Continuous Ru → Continuous Rv →
          IsPrepFinite P C.Jsp C.Kin Ru Rv ∧
          x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) ≤
            (5 * sp.Xstar.eval a + sp.CP.eval a) * calS ∧
          prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P ≤
            (sp.Xstar.eval a + 17 * sp.CP.eval a) * calS := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  have h32p : 0 < 3 / 2 - pExp ρ := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ (by linarith only [hν23]) (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  -- `M₀(a) * β^{3/2 - p} ≥ 1` eventually (so `√P * Δ ≤ P * Δ^2 ≤ calS`)
  have hM0_c0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨β_sq, hβ_sq⟩ := eventually_poly_rpow_neg_le hν12 hν1 h32p hM0_c0 (PosPoly.const 1 one_pos)
  -- `(1 + x)^6 * exp(-a x^2 / 2)` for `x ≥ 3` bounded by `P^{-4}`
  obtain ⟨M6, hM6_eq⟩ : ∃ M6 : ℝ, M6 = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 6 * gw 1 x := ⟨_, rfl⟩
  have hM6_int : IntegrableOn (fun x : ℝ => (1 + x) ^ 6 * gw 1 x) (Ioi 0) :=
    ((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 6).integrableOn one_pos
      (((continuousOn_const.add continuousOn_id).pow 6))
  have hM6_nn : 0 ≤ M6 := by
    rw [hM6_eq]; exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 6) (gw_pos 1 x).le
  -- Choose `β_tail` so `2 * (M6 + 1) * P^2 * exp(-9 (a - 1) / 2) ≤ 1`
  -- Since `P ≤ exp(a)` (`a ≥ 50000`), `P^2 * exp(-9 (a - 1) / 2) ≤ exp(2 a - 4 a) = exp(-2 a)`!
  let β_tail : ℝ := Real.exp (max (Real.log (2 * (M6 + 1) + 1) + 10) 100)
  let β₁ : ℝ := max (max βmin βsc) (max β_sq β_tail)
  refine ⟨β₁, le_trans (le_max_left _ _) (le_max_left _ _), fun F T y I s₀ s s₁ hs hβs hST hβ => ?_⟩
  dsimp only; intro hRu_c hRv_c
  set ys := y.state s; set a := ys.a ν; set P := ys.P ν; set Δ := deltaScale M₀ ρ a (y.β s)
  set calS := ambientS P Δ; set Ru := ys.remRu PF ρ χ F T hβ; set Rv := ys.remRv PF ρ χ F T hβ
  have hsc_b := hsc (y.β s) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs)
  have ha5 : 50000 ≤ a := hsc_b.1
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hsc_b.2.2.2.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hβP : y.β s ≤ P := hsc_b.2.2.2.2.2.1
  have hβpos : 0 < y.β s := lt_trans zero_lt_one (lt_of_lt_of_le hβsc1 (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβs))
  have hP_ea : P ≤ Real.exp a := by
    have h1 := hsc_b.2.2.2.2.2.2.2.2.1 -- `P ≤ 4 √a exp(a/2)`
    have h2 : 4 * √a ≤ Real.exp (a / 2) := by
      have h3 : (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
      have h4 : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; nlinarith only [ha5]
      nlinarith only [h3, h4, ha5]
    calc P ≤ 4 * √a * Real.exp (a / 2) := h1
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hcalS_ge_Δ : Δ ≤ calS := le_add_of_nonneg_right (by positivity)
  have hsqPΔ_le_calS : √P * Δ ≤ calS := by
    have h1 : 1 ≤ √P * Δ := by
      have hβ_le := hβ_sq (y.β s) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs)
      rw [PosPoly.eval_const, one_mul] at hβ_le
      have hM0_ge : M₀.coeff 0 ≤ M₀.eval a := by
        unfold PosPoly.eval
        have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => M₀.coeff k * a ^ k)
          (fun k _ => mul_nonneg (M₀.nonneg k) (pow_nonneg ha0.le k)) h0
      have hsqP_ge : (y.β s) ^ (1 / 2 : ℝ) ≤ √P := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hβpos.le hβP (by norm_num)
      have hpow : (y.β s) ^ (1 / 2 : ℝ) * (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (3 / 2 - pExp ρ) := by
        rw [← Real.rpow_add hβpos]; congr 1; ring
      have hinv : (M₀.coeff 0)⁻¹ ≤ (y.β s) ^ (3 / 2 - pExp ρ) := by
        have h2 := mul_le_mul_of_nonneg_right hβ_le (Real.rpow_nonneg hβpos.le (3 / 2 - pExp ρ))
        rw [← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero] at h2
        exact (inv_le_iff_one_le_mul₀' hM0_c0).mpr h2
      have h3 : 1 ≤ M₀.coeff 0 * (y.β s) ^ (3 / 2 - pExp ρ) := by
        have := mul_le_mul_of_nonneg_left hinv hM0_c0.le
        rwa [mul_inv_cancel₀ hM0_c0.ne'] at this
      calc (1 : ℝ) ≤ M₀.coeff 0 * (y.β s) ^ (3 / 2 - pExp ρ) := h3
        _ ≤ M₀.eval a * (y.β s) ^ (3 / 2 - pExp ρ) := mul_le_mul_of_nonneg_right hM0_ge (Real.rpow_nonneg hβpos.le _)
        _ = (y.β s) ^ (1 / 2 : ℝ) * (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) := by rw [← hpow]; ring
        _ ≤ √P * Δ := mul_le_mul_of_nonneg_right hsqP_ge hΔpos.le
    have h2 : √P * Δ ≤ P * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg P) hΔpos.le)
      rw [mul_one] at this
      exact this.trans_eq (by rw [show √P * Δ * (√P * Δ) = (√P * √P) * Δ ^ 2 by ring, Real.mul_self_sqrt hP0.le])
    exact h2.trans (le_add_of_nonneg_left hΔpos.le)
  have hst := hST s hs hβ
  have hT3 : ∀ x ≥ 0, |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := fun x hx => by
    have h := hst.2.2.2.1 x hx
    linarith [abs_nonneg (ys.filtWu PF ρ χ F T hβ x), abs_nonneg (ys.filtWv PF ρ χ F T hβ x)]
  have hcut0 : 0 ≤ cutPoint C.Kin P := by
    unfold cutPoint
    have hKin0 : 0 ≤ C.Kin := by linarith only [C.hH, C.hKin_gt_prof]
    have hc0 := abs_innerC0_le
    have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have h1 : -(P / 2) ≤ C.Kin * Real.log P - innerC0 := by
      have := le_abs_self innerC0; have : 0 ≤ C.Kin * Real.log P := mul_nonneg hKin0 hlog0
      linarith only [this, ‹innerC0 ≤ |innerC0|›, hc0, hP8]
    have h2 : -(1 / 2 : ℝ) ≤ (C.Kin * Real.log P - innerC0) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
    linarith only [h2]
  have hT3p : ∀ x ≥ cutPoint C.Kin P, P ^ C.H * (1 + x) ^ (-C.Jsp) * |Ru x| ≤ sp.CP.eval a * P * Δ := fun x hx => by
    have h := hst.2.2.2.2.1 x hx
    have hnn : 0 ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg (by linarith only [hcut0, hx]) _)
    have hle : P ^ C.H * (1 + x) ^ (-C.Jsp) * |Ru x| ≤ P ^ C.H * (1 + x) ^ (-C.Jsp) * (|ys.filtWu PF ρ χ F T hβ x| + |Ru x|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hnn
    exact hle.trans h
  have hT6 : x2Norm a Ru Rv ≤ sp.Xstar.eval a * calS := hst.2.2.2.2.2.2.2.1
  have hfin : IsPrepFinite P C.Jsp C.Kin Ru Rv :=
    isPrepFinite_of_poly4 C.hJsp hcut0 (by have := sp.CP.eval_nonneg ha0.le; positivity)
      (fun x hx => (hT3 x hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hx]) (by norm_num : 2 ≤ 4))
        (by have := sp.CP.eval_nonneg ha0.le; positivity)))
  -- Bound `x2Norm a ((1+x)Ru) ((1+x)Rv)` by splitting `Ioi 0 = Ioc 0 3 ∪ Ioi 3`
  have pRu : PolyGrowth Ru := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hT3 x hx)⟩
  have pRv : PolyGrowth Rv := ⟨sp.CP.eval a * P * Δ, 2, fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hT3 x hx)⟩
  have hi_tot : IntegrableOn (fun x => (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) (Ioi 0) :=
    (((((PolyGrowth.const 1 |>.add PolyGrowth.id').mul pRu).pow 2).add
      (((PolyGrowth.const 1 |>.add PolyGrowth.id').mul pRv).pow 2)).integrableOn ha0
      ((((continuousOn_const.add continuousOn_id).mul hRu_c.continuousOn).pow 2).add
        (((continuousOn_const.add continuousOn_id).mul hRv_c.continuousOn).pow 2)))
  have hi_R : IntegrableOn (fun x => (Ru x ^ 2 + Rv x ^ 2) * gw a x) (Ioi 0) :=
    ((pRu.pow 2).add (pRv.pow 2)).integrableOn ha0 ((hRu_c.continuousOn.pow 2).add (hRv_c.continuousOn.pow 2))
  have hsplit : ∫ x in Ioi (0 : ℝ), (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x =
      (∫ x in Ioc (0 : ℝ) 3, (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) +
      (∫ x in Ioi (3 : ℝ), (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi_tot.mono_set Ioc_subset_Ioi_self) (hi_tot.mono_set (Ioi_subset_Ioi (by norm_num))),
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3)]
  have hpart1 : ∫ x in Ioc (0 : ℝ) 3, (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x ≤
      16 * (sp.Xstar.eval a * calS) ^ 2 := by
    have h1 : ∫ x in Ioc (0 : ℝ) 3, (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x ≤
        ∫ x in Ioc (0 : ℝ) 3, 16 * ((Ru x ^ 2 + Rv x ^ 2) * gw a x) := by
      refine setIntegral_mono_on (hi_tot.mono_set Ioc_subset_Ioi_self)
        ((hi_R.mono_set Ioc_subset_Ioi_self).const_mul 16) measurableSet_Ioc fun x hx => ?_
      have h16 : (1 + x) ^ 2 ≤ 16 := by nlinarith only [hx.1, hx.2]
      have hnn : 0 ≤ (Ru x ^ 2 + Rv x ^ 2) * gw a x := mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
      calc (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x
          = (1 + x) ^ 2 * ((Ru x ^ 2 + Rv x ^ 2) * gw a x) := by ring
        _ ≤ 16 * ((Ru x ^ 2 + Rv x ^ 2) * gw a x) := mul_le_mul_of_nonneg_right h16 hnn
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc (0 : ℝ) 3, (Ru x ^ 2 + Rv x ^ 2) * gw a x ≤
        ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw a x :=
      setIntegral_mono_set hi_R (Eventually.of_forall fun x => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
        (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
    have hsq : ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw a x ≤ (sp.Xstar.eval a * calS) ^ 2 := by
      have := pow_le_pow_left₀ (x2Norm_nonneg a Ru Rv) hT6 2
      rwa [x2Norm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)] at this
    linarith only [h1, h2, hsq]
  have hpart2 : ∫ x in Ioi (3 : ℝ), (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x ≤
      (sp.CP.eval a * Δ) ^ 2 := by
    have hexp_sm : (sp.CP.eval a * P * Δ) ^ 2 * Real.exp (-(9 * (a - 1) / 2)) * M6 ≤ (sp.CP.eval a * Δ) ^ 2 := by
      have ha_tail : Real.log (2 * (M6 + 1) + 1) + 10 ≤ a := by
        have h1 : β_tail ≤ y.β s := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs
        have h2 : max (Real.log (2 * (M6 + 1) + 1) + 10) 100 ≤ Real.log (y.β s) := by
          rw [← Real.log_exp (max (Real.log (2 * (M6 + 1) + 1) + 10) 100)]
          exact Real.log_le_log (Real.exp_pos _) h1
        exact (le_max_left _ _).trans (h2.trans hsc_b.2.1)
      have hP2_exp : P ^ 2 * Real.exp (-(9 * (a - 1) / 2)) * M6 ≤ 1 := by
        have h1 : P ^ 2 ≤ Real.exp (2 * a) := by
          calc P ^ 2 ≤ Real.exp a ^ 2 := pow_le_pow_left₀ hP0.le hP_ea 2
            _ = Real.exp (2 * a) := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp (2 * a) * Real.exp (-(9 * (a - 1) / 2)) ≤ Real.exp (-a) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith only [ha5]
        have h3 : M6 ≤ Real.exp a := by
          have h4 : 2 * (M6 + 1) + 1 ≤ Real.exp a := by
            rw [← Real.exp_log (by positivity : 0 < 2 * (M6 + 1) + 1)]
            exact Real.exp_le_exp.mpr (by linarith only [ha_tail])
          linarith only [h4, hM6_nn]
        calc P ^ 2 * Real.exp (-(9 * (a - 1) / 2)) * M6
            ≤ (Real.exp (2 * a) * Real.exp (-(9 * (a - 1) / 2))) * M6 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hM6_nn
          _ ≤ Real.exp (-a) * Real.exp a := mul_le_mul h2 h3 hM6_nn (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (sp.CP.eval a * P * Δ) ^ 2 * Real.exp (-(9 * (a - 1) / 2)) * M6
          = (sp.CP.eval a * Δ) ^ 2 * (P ^ 2 * Real.exp (-(9 * (a - 1) / 2)) * M6) := by ring
        _ ≤ (sp.CP.eval a * Δ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hP2_exp (sq_nonneg _)
        _ = (sp.CP.eval a * Δ) ^ 2 := mul_one _
    have h1 : ∫ x in Ioi (3 : ℝ), (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x ≤
        ∫ x in Ioi (3 : ℝ), ((sp.CP.eval a * P * Δ) ^ 2 * Real.exp (-(9 * (a - 1) / 2))) *
          ((1 + x) ^ 6 * gw 1 x) := by
      refine setIntegral_mono_on (hi_tot.mono_set (Ioi_subset_Ioi (by norm_num)))
        ((hM6_int.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _) measurableSet_Ioi fun x hx => ?_
      have hx3 : 3 < x := mem_Ioi.mp hx
      have hsq : Ru x ^ 2 + Rv x ^ 2 ≤ (sp.CP.eval a * P * Δ * (1 + x) ^ 2) ^ 2 := by
        have h := hT3 x (by linarith only [hx3])
        have hsq' : (|Ru x| + |Rv x|) ^ 2 ≤ (sp.CP.eval a * P * Δ * (1 + x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
        nlinarith only [hsq', sq_abs (Ru x), sq_abs (Rv x), mul_nonneg (abs_nonneg (Ru x)) (abs_nonneg (Rv x))]
      have hgw : gw a x ≤ Real.exp (-(9 * (a - 1) / 2)) * gw 1 x := by
        unfold gw; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h9 : 9 < x ^ 2 := by nlinarith only [hx3]
        nlinarith only [h9, ha5]
      calc (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x
          = (1 + x) ^ 2 * (Ru x ^ 2 + Rv x ^ 2) * gw a x := by ring
        _ ≤ (1 + x) ^ 2 * (sp.CP.eval a * P * Δ * (1 + x) ^ 2) ^ 2 *
              (Real.exp (-(9 * (a - 1) / 2)) * gw 1 x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hgw (gw_pos a x).le (by positivity)
        _ = (sp.CP.eval a * P * Δ) ^ 2 * Real.exp (-(9 * (a - 1) / 2)) *
              ((1 + x) ^ 6 * gw 1 x) := by ring
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioi (3 : ℝ), (1 + x) ^ 6 * gw 1 x ≤ M6 := by
      rw [hM6_eq]
      exact setIntegral_mono_set hM6_int
        (Eventually.of_forall fun x => by
          by_cases hx0 : 0 ≤ x
          · exact mul_nonneg (pow_nonneg (by linarith only [hx0]) 6) (gw_pos 1 x).le
          · exact mul_nonneg (Even.pow_nonneg ⟨3, rfl⟩ _) (gw_pos 1 x).le)
        (Eventually.of_forall fun _ hx => Ioi_subset_Ioi (by norm_num) hx)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hexp_sm)
  have hwx2 : x2Norm a (fun x => (1 + x) * Ru x) (fun x => (1 + x) * Rv x) ≤
      (5 * sp.Xstar.eval a + sp.CP.eval a) * calS := by
    unfold x2Norm; rw [hsplit]
    have hsum : (∫ x in Ioc (0 : ℝ) 3, (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) +
          (∫ x in Ioi (3 : ℝ), (((1 + x) * Ru x) ^ 2 + ((1 + x) * Rv x) ^ 2) * gw a x) ≤
        ((5 * sp.Xstar.eval a + sp.CP.eval a) * calS) ^ 2 := by
      have hCP_nn : 0 ≤ sp.CP.eval a := sp.CP.eval_nonneg ha0.le
      have hXs_nn : 0 ≤ sp.Xstar.eval a := sp.Xstar.eval_nonneg ha0.le
      have hΔ2 : (sp.CP.eval a * Δ) ^ 2 ≤ (sp.CP.eval a * calS) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcalS_ge_Δ hCP_nn) 2
      have h1 : 16 * (sp.Xstar.eval a * calS) ^ 2 + (sp.CP.eval a * calS) ^ 2 ≤
          ((5 * sp.Xstar.eval a + sp.CP.eval a) * calS) ^ 2 := by
        have hcross : 0 ≤ 9 * (sp.Xstar.eval a * calS) ^ 2 + 10 * (sp.Xstar.eval a * calS) * (sp.CP.eval a * calS) := by
          have : 0 ≤ calS := by linarith only [hΔpos, hcalS_ge_Δ]
          positivity
        linarith only [hcross, show ((5 * sp.Xstar.eval a + sp.CP.eval a) * calS) ^ 2 =
          25 * (sp.Xstar.eval a * calS) ^ 2 + 10 * (sp.Xstar.eval a * calS) * (sp.CP.eval a * calS) +
          (sp.CP.eval a * calS) ^ 2 by ring]
      linarith only [hpart1, hpart2, hΔ2, h1]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by
      have h1 := sp.Xstar.eval_nonneg ha0.le
      have h2 := sp.CP.eval_nonneg ha0.le
      have h3 : 0 ≤ calS := by linarith only [hΔpos, hcalS_ge_Δ]
      positivity))
  -- Bound `prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P`
  have hprep : prepFnNorm a P C.H C.Jsp C.Kin Ru Rv / √P ≤ (sp.Xstar.eval a + 17 * sp.CP.eval a) * calS := by
    have hsqP0 : 0 < √P := Real.sqrt_pos.mpr hP0
    have hs1 : sSup ((fun x => |Ru x| + |Rv x|) '' Icc (0 : ℝ) 3) ≤ 16 * sp.CP.eval a * P * Δ := by
      refine csSup_le ⟨|Ru 0| + |Rv 0|, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      calc |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2 := hT3 x hx.1
        _ ≤ sp.CP.eval a * P * Δ * 16 :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hx.1, hx.2]) (by have := sp.CP.eval_nonneg ha0.le; positivity)
        _ = 16 * sp.CP.eval a * P * Δ := by ring
    have hs2 : P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Ru x|) '' Ici (cutPoint C.Kin P)) ≤
        sp.CP.eval a * P * Δ := by
      have hPH0 : 0 < P ^ C.H := Real.rpow_pos_of_pos hP0 C.H
      rw [← le_div_iff₀' hPH0]
      refine csSup_le ⟨(1 + cutPoint C.Kin P) ^ (-C.Jsp) * |Ru (cutPoint C.Kin P)|,
        ⟨cutPoint C.Kin P, self_mem_Ici, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hPH0, ← mul_assoc]
      exact hT3p x hx
    unfold prepFnNorm prepNorm
    change (√P * x2Norm a Ru Rv + sSup ((fun x => |Ru x| + |Rv x|) '' Icc 0 3) +
        P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |Ru x|) '' Ici (cutPoint C.Kin P))) / √P ≤ _
    have hP_div : P * Δ / √P = √P * Δ := by
      rw [div_eq_iff hsqP0.ne']; rw [show √P * Δ * √P = (√P * √P) * Δ by ring, Real.mul_self_sqrt hP0.le]
    rw [div_le_iff₀ hsqP0]
    have h1 : √P * x2Norm a Ru Rv ≤ sp.Xstar.eval a * calS * √P := by
      have := mul_le_mul_of_nonneg_left hT6 hsqP0.le; linarith only [this]
    have h2 : 17 * sp.CP.eval a * P * Δ ≤ 17 * sp.CP.eval a * calS * √P := by
      have hCP_nn : 0 ≤ sp.CP.eval a := sp.CP.eval_nonneg ha0.le
      have h3 : P * Δ = (√P * Δ) * √P := by rw [show √P * Δ * √P = (√P * √P) * Δ by ring, Real.mul_self_sqrt hP0.le]
      rw [mul_assoc (17 * sp.CP.eval a) P Δ, h3]
      have h4 := mul_le_mul_of_nonneg_right hsqPΔ_le_calS hsqP0.le
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 17 * sp.CP.eval a by positivity)
      linarith only [h5]
    linarith only [h1, hs1, hs2, h2]
  exact ⟨hfin, hwx2, hprep⟩

end Shared3c

/-! ### 3. Proof of `#47 uc8:exactODE` (`uc8_exactODE_of`) -/

section ExactODE

set_option maxHeartbeats 1200000 in
/-- **#47 Lemma `uc8:exactODE` (`uc8_exactODE_statement''`, paper line 27681)** chaining
`fimiv7_unstableODE_statement'`, `uc8_pinned_of`, `uc8_fast_of`, `UnstableForcing.exactODE_fast`,
and the literal Parts III–IV `Need.*` predicates. -/
theorem uc8_exactODE_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hunstable : fimiv7_unstableODE_statement' PF ρ C.R χ)
    (hfive : Need.frozenallv4_five PF)
    (hfast : Need.fasttransferv4_contour PF)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : Need.unstableparamv4_rows PF) :
    uc8_exactODE_statement'' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ Np
  have hν23le : 2 / 3 ≤ ν := hν23.le
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨βunst, hβunst_min, hunst_all⟩ := hunstable hρ C.hR_pos hχ
  obtain ⟨Np₀, ch₀, Cf₀, cf₀, ηh₀, hch₀, hCf₀, hcf₀, hNp₀_c0, hprof_C⟩ := hprof hν23le hν1
  obtain ⟨Kpin, _, hpin_K⟩ := uc8_pinned_of PF hfive hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ C.H hch₀ hCf₀ hcf₀ (by linarith [C.hH])
  let C' : CutsData := enlargeCuts C Kpin
  obtain ⟨Npin, βpin, _, hpin_all⟩ := hpin_K C' le_rfl (enlargeCuts_Kin_ge_star C Kpin)
  obtain ⟨_, Nfast, βfast_u, _, _, hfast_u_all⟩ := uc8_fast_of PF C hfive hfast hν23le hν1 Np₀ ch₀ Cf₀ cf₀ ηh₀ hch₀ hCf₀ hcf₀
  obtain ⟨βprofC, _, hprofC_all⟩ := hprof_C C
  obtain ⟨βprofC', _, hprofC'_all⟩ := hprof_C C'
  obtain ⟨βrows, _, hrows_id, _, hrows_C, _⟩ := hrows hν23 hν1
  obtain ⟨NrowsC, βrowsC, _, hrowsC_all⟩ := hrows_C C
  obtain ⟨Npair, βpair, _, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨_, _, _, βfast, _, _, _, hfast_all⟩ := hfast hν23le hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨_, βyh, _, _, hyh_all⟩ := yh_xNorm_le hν12 hν1
  obtain ⟨βsh, hsharp⟩ := fixedCut_sharp canonColdFamily
  -- Dominating polynomial `N` for `(uc8:Pplus)` column/Riesz norms
  let Dmax : ℕ := max (Npin.deg + 2 * Np₀.deg) Nfast.deg
  let K_coef : ℝ := 2 * (Npin.eval 1 * (Np₀.eval 1) ^ 2 + Nfast.eval 1 + 1)
  have hK_pos : 0 < K_coef := by
    have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    positivity
  let N : PosPoly := polyDom K_coef hK_pos Dmax
  let βstar : ℝ := max (max (max (max βmin βunst) (max βpin βfast_u))
    (max (max βprofC βprofC') (max βrows βrowsC)))
    (max (max (max βpair βfive) (max βfast βreg)) (max (max βsc βst) (max βyh (max βsh (Real.exp 10)))))
  have hβstar_min : βmin ≤ βstar :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N, βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hCtx hβall hH3 s hs hβ => ?_⟩
  -- Unpack threshold inequalities for all `t ∈ Icc s₀ S` and specifically at `s`
  have hβt : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht => (hβall t ht).1
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_star : βstar ≤ y.β s := hβt s hs_cc
  have hβ_unst_all : ∀ t ∈ Icc s₀ S, βunst ≤ y.β t := fun t ht =>
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans (hβt t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ S, max βsc βsh ≤ y.β t := fun t ht =>
    max_le
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans (hβt t ht))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans (hβt t ht))
  have hβs_pin : βpin ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_fu : βfast_u ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pC : βprofC ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pC' : βprofC' ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_rows : βrows ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_rowsC : βrowsC ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs_star
  have hβs_pair : βpair ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_five : βfive ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_fast : βfast ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_reg : βreg ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_sc : βsc ≤ y.β s := le_trans (le_max_left _ _) (hβ_sc_all s hs_cc)
  have hβs_st : βst ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_yh : βyh ≤ y.β s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs_star
  have hβs_e10 : Real.exp 10 ≤ y.β s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans hβs_star
  set ys := y.state s
  set as := refA ν (y.β s)
  set Ps := refP ν (y.β s)
  set μs := refMu ν (y.β s)
  set es := ys.speedE ν ρ
  set εs := ys.eps ν ρ
  set Ds := PF.coupled (y.β s) hβ
  set Ss := PF.five (y.β s) hβ
  set Js := y.factorJ ν ρ s₀ s
  set Ru := ys.remRu PF ρ χ F T hβ
  set Rv := ys.remRv PF ρ χ F T hβ
  set Wu := ys.filtWu PF ρ χ F T hβ
  set Wv := ys.filtWv PF ρ χ F T hβ
  set RX : H2Space as := (R10.toLpOU as (fun x => (Ru x : ℂ)), R10.toLpOU as (fun x => (Rv x : ℂ)))
  set WX : H2Space as := (R10.toLpOU as (fun x => (Wu x : ℂ)), R10.toLpOU as (fun x => (Wv x : ℂ)))
  have hreg_b := hreg_all (y.β s) hβs_reg
  have hsc_b := hsc_all (y.β s) hβs_sc
  have ha5 : 50000 ≤ as := hreg_b.1
  have ha1 : 1 ≤ as := by linarith only [ha5]
  have ha0 : 0 < as := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ Ps := hreg_b.2.1
  have hP1 : 1 ≤ Ps := by linarith only [hP8]
  have hP0 : 0 < Ps := by linarith only [hP8]
  have hμ1 : μs ≤ as / 4 := hreg_b.2.2.2.2.2.2.2.1
  have hlogP10 : 10 ≤ Real.log Ps := by
    have h1 : 10 ≤ Real.log (y.β s) := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hβs_e10
    have h2 : Real.log (y.β s) ≤ Real.log Ps := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 10) hβs_e10) hreg_b.2.2.1
    linarith only [h1, h2]
  -- Derivative of `J(t) = y.factorJ ν ρ s₀ t` at `s`
  have hJ_deriv_at : 0 < Js ∧ HasDerivAt (y.factorJ ν ρ s₀) (εs * Js) s := by
    have hρ0 : (0 : ℝ) < ρ := by positivity
    have hc_a : ContinuousOn (fun t => (y.state t).a ν) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a', ha', _, _, _⟩, _⟩ :=
        hsc_all (y.β t) (le_trans (le_max_left _ _) (hβ_sc_all t ht))
      exact ha'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
    have hc_μ : ContinuousOn (fun t => (y.state t).mu ν) (Icc s₀ S) := fun t ht => by
      obtain ⟨_, _, μ', _, _, hμ', _, _, _, _, _⟩ :=
        hsharp (y.β t) (le_trans (le_max_right _ _) (hβ_sc_all t ht)) ν ⟨hν12, hν1.le⟩
      exact hμ'.continuousAt.comp_continuousWithinAt (hCtx.cont_β t ht)
    have hc_A : ContinuousOn (fun t => (y.state t).A) (Icc s₀ S) :=
      Real.continuous_exp.comp_continuousOn (hCtx.cont_h.const_mul 2)
    have hc_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ S) := by
      unfold ChartState.B chartB
      exact (hCtx.cont_β.div (hCtx.cont_K.const_mul (ρ : ℝ)) fun t ht => (mul_pos hρ0 (hCtx.K_pos t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t ht)) (mul_pos hρ0 (hCtx.K_pos t ht))).ne'
    have hc_e : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ S) := by
      unfold ChartState.speedE chartSpeed
      have hc_Wd : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ S) := by
        unfold calWdot
        have hlogβ := hCtx.cont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t ht)).ne'
        exact continuousOn_const.add (continuousOn_const.div hlogβ fun t ht => (Real.log_pos (hCtx.β_gt_one t ht)).ne')
      exact (hc_A.mul ((hc_a.const_mul 2).sub ((hc_B.const_mul (pExp ρ)).mul hc_μ))).div
        ((hc_B.const_mul (pExp ρ)).sub hc_Wd) fun t ht => (sub_pos.mpr (hCtx.denom_pos t ht)).ne'
    have hc_ε : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := hc_e.add (hc_A.mul hc_μ)
    refine ⟨Real.exp_pos _, ?_⟩
    have hint : IntervalIntegrable (fun t => (y.state t).eps ν ρ) volume s₀ s :=
      (hc_ε.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable
    have hcont_at : ContinuousAt (fun t => (y.state t).eps ν ρ) s := hc_ε.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hd_int : HasDerivAt (fun t => ∫ r in s₀..t, (y.state r).eps ν ρ) εs s :=
      intervalIntegral.integral_hasDerivAt_right hint
        ((hc_ε.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) hcont_at
    exact hd_int.exp.congr_deriv (by unfold Js ChartTraj.factorJ; ring)
  have hJs_pos : 0 < Js := hJ_deriv_at.1
  have hJs_ne : Js ≠ 0 := hJs_pos.ne'
  -- Obtain `fimiv7:unstableODE` at `s`
  have hunst_s := (hunst_all F₀ T₀ F T τmax y s₀ S hCtx hβ_unst_all hH3 s hs hβ).1
  -- `MemLp` of `sourceGU_u'/v'`, `S.phiU/V i`, `phiDotU/V i`, `refFaU/V`, `Ru/Rv` at `s`
  have hSP := hst (y.β s) hβs_st ν ⟨hν12, hν1.le⟩
  obtain ⟨_, _, hVu_m, hVv_m, hdVu_m, hdVv_m, hnlV_u_m, hnlV_v_m, hdiffU_m, hdiffV_m, hcommU_m, hcommV_m⟩ :=
    cut_fields_interior_memLp (C := C) hν0 hχ hCtx hs hSP ha0
  have hpair_s := hpair_all (y.β s) hβ hβs_pair
  have hprof_m := hpair_s.2.2.2.2.2
  have hyh_m : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure as) := by
    have h0 := (hyh_all (y.β s) hβs_yh 0 (by simp)).2.2.1
    have hconst : MemLp (fun _ : ℝ => ((-(2 * y.h s) : ℝ) : ℂ)) 2 (ouMeasure as) :=
      memLp_of_poly_bound (M := |2 * y.h s|) (k := 0) ha0 (abs_nonneg _) measurable_const
        (fun _ _ => by rw [pow_zero, mul_one, abs_neg])
    have heq : (fun x => (ys.yh ν x : ℂ)) =
        fun x => ((profW ν (y.β s) x - (calW (y.β s) + 2 * 0) : ℝ) : ℂ) + ((-(2 * y.h s) : ℝ) : ℂ) := by
      funext x; unfold ChartState.yh ChartState.Wh; dsimp only [ys, ChartTraj.state]; push_cast; ring
    rw [heq]; exact h0.add hconst
  have hmul1χ : ∀ f : ℝ → ℝ, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) 2 (ouMeasure as) := fun f hf => by
    have hc1χ : Continuous (fun x => (1 - χ (ys.lam ρ * x) : ℝ)) :=
      continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
    have hmeas : AEStronglyMeasurable (fun x => (((1 - χ (ys.lam ρ * x)) * f x : ℝ) : ℂ)) (ouMeasure as) :=
      ((Complex.continuous_ofReal.comp hc1χ).measurable.aestronglyMeasurable).mul
        hf.aestronglyMeasurable |>.congr (Eventually.of_forall fun x => by simp [Complex.ofReal_mul])
    refine hf.mono hmeas (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hχb := hχ.2.2.1 (ys.lam ρ * x)
    have h1χ : |1 - χ (ys.lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hχb.2])]; linarith only [hχb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h1χ
  have hadd_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf hg => by
    convert hf.add hg using 1; ext x; simp [Pi.add_apply]
  have hsub_m : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((f x - g x : ℝ) : ℂ)) 2 (ouMeasure as) := fun hf hg => by
    convert hf.sub hg using 1; ext x; simp [Pi.sub_apply]
  have hsmul_m : ∀ (c : ℝ) {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure as) →
      MemLp (fun x => ((c * f x : ℝ) : ℂ)) 2 (ouMeasure as) := fun c _ hf => by
    simpa only [Complex.ofReal_mul] using hf.const_mul (c : ℂ)
  have hcutResU_m : MemLp (fun x => (y.cutResU' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    set c := y.cVelOn ν (Icc s₀ S) s
    have heq : y.cutResU' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((-(ν * (ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZu ν ρ F x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x))) +
          nonlinCommU ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaU ν (y.β s) x)) -
          (1 - χ (ys.lam ρ * x)) * (2 * μs * ys.b * refF0U ν (y.β s) x) -
          (1 - χ (ys.lam ρ * x)) * (es * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) := by
      funext x; unfold ChartTraj.cutResU' nonlinCommU; dsimp only [ys, es, c]
      have hμ_eq : (y.state s).mu ν = μs := rfl
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hμ_eq, hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffU_m hcommU_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.2.1))) (hmul1χ _ (hsmul_m _ hprof_m.1))
  have hcutResV_m : MemLp (fun x => (y.cutResV' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    set c := y.cVelOn ν (Icc s₀ S) s
    have heq : y.cutResV' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((-(ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * ys.rawZv ν ρ T x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x)) +
          nonlinCommV ν ρ χ F T ys x) -
          (1 - χ (ys.lam ρ * x)) * (c * refFaV ν (y.β s) x)) -
          (1 - χ (ys.lam ρ * x)) * (εs * ys.yh ν x) -
          (1 - χ (ys.lam ρ * x)) * (es * (-(refSdotV ν (y.β s) x))) := by
      funext x; unfold ChartTraj.cutResV' nonlinCommV; dsimp only [ys, es, εs, c]
      have hβ_eq : (y.state s).β = y.β s := rfl
      rw [hβ_eq]; ring
    rw [heq]
    exact hsub_m (hsub_m (hsub_m (hadd_m hdiffV_m hcommV_m) (hmul1χ _ (hsmul_m _ hprof_m.2.2.2.2.2.1)))
      (hmul1χ _ (hsmul_m _ hyh_m))) (hmul1χ _ (hsmul_m _ hprof_m.2.1))
  have hgu_m : MemLp (fun x => (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    have heq : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s = fun x =>
        ((((((y.cVelOn ν (Icc s₀ S) s * dilOp (ys.cutVu ν ρ χ F) x +
            (nonlinExpOnlyU ν (y.β s) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
              χ (ys.lam ρ * x) * lawRemLhU ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) +
            es * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)) -
            μs * ys.cutVu ν ρ χ F x) +
            (ys.b * es) * refFaDotU ν (y.β s) x) +
            (ys.b * (2 * derivWithin y.h (Icc s₀ S) s - εs)) * refFaU ν (y.β s) x) +
            y.cutResU' ν ρ χ F T (Icc s₀ S) s x) := by
      funext x; unfold ChartTraj.sourceGU_u'; dsimp only [ys, es, εs]
      have hμ_eq : (y.state s).mu ν = μs := rfl
      rw [hμ_eq]
    rw [heq]
    exact hadd_m (hadd_m (hadd_m (hsub_m (hadd_m (hadd_m (hsmul_m _ hdVu_m) hnlV_u_m)
      (hsmul_m _ hprof_m.1)) (hsmul_m _ hVu_m)) (hsmul_m _ hprof_m.2.2.1))
      (hsmul_m _ hprof_m.2.2.2.2.1)) hcutResU_m
  have hgv_m : MemLp (fun x => (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure as) := by
    have heq : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s = fun x =>
        (((((y.cVelOn ν (Icc s₀ S) s * dilOp (ys.cutVv ν ρ χ T) x +
            (nonlinExpOnlyV ν (y.β s) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x +
              χ (ys.lam ρ * x) * lawRemLhV ν ρ ys (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) x)) +
            εs * ys.yh ν x) +
            es * (-(refSdotV ν (y.β s) x))) +
            (ys.b * es) * refFaDotV ν (y.β s) x) +
            (ys.b * (2 * derivWithin y.h (Icc s₀ S) s - εs)) * refFaV ν (y.β s) x) +
            y.cutResV' ν ρ χ F T (Icc s₀ S) s x := by
      funext x; unfold ChartTraj.sourceGU_v'; dsimp only [ys, es, εs]; ring
    rw [heq]
    exact hadd_m (hadd_m (hadd_m (hadd_m (hadd_m (hadd_m (hsmul_m _ hdVv_m) hnlV_v_m)
      (hsmul_m _ hyh_m)) (hsmul_m _ hprof_m.2.1)) (hsmul_m _ hprof_m.2.2.2.1))
      (hsmul_m _ hprof_m.2.2.2.2.2.1)) hcutResV_m
  have hphi_w := phi_memLp_of_five Ss .weak
  have hphi_a := phi_memLp_of_five Ss .amp
  have hrowsC_s := hrowsC_all (y.β s) hβ hβs_rowsC
  have hpd_w := hrowsC_s.1 .weak (by simp [centralModes])
  have hpd_a := hrowsC_s.1 .amp (by simp [centralModes])
  -- Helper: `Ss.psiFn j (S.phiU i) (S.phiV i) = 0` for `j ∈ unstableModes`, `i ∈ centralModes`
  have hpsi_phi_zero : ∀ j ∈ unstableModes, ∀ i ∈ centralModes,
      Ss.psiFn j (Ss.phiU i) (Ss.phiV i) = 0 := fun j hj i hi => by
    have hne : j ≠ i := by
      simp only [unstableModes, centralModes, Finset.mem_insert, Finset.mem_singleton] at hj hi
      rcases hj with rfl | rfl | rfl <;> rcases hi with rfl | rfl <;> decide
    have htoLp : (R10.toLpOU as (fun x => (Ss.phiU i x : ℂ)),
        R10.toLpOU as (fun x => (Ss.phiV i x : ℂ))) = (Ss.phi i : H2Space as) :=
      (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi i).2) (Ss.hphi_real i)).symm
    unfold FiveModeData.psiFn
    rw [htoLp, Ss.hbiorth j i, ite_eq_right_iff.mpr fun h => (hne h).elim, Complex.zero_re]
  -- Helper: `Ss.psiFn j (dividedH_u') (dividedH_v') = Js⁻¹ * uc8PsiHNat ... j` for `j ∈ unstableModes`
  have hpsi_divH : ∀ j ∈ unstableModes,
      Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ)
        (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ) =
      Js⁻¹ * uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j := fun j hj => by
    set gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s
    set gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s
    have hdiv_u : dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ =
        fun x => Js⁻¹ *
          (((((gu x - Ss.psiFn .weak gu gv * Ss.phiU .weak x) -
              Ss.psiFn .amp gu gv * Ss.phiU .amp x) -
              (es * psiDotFn PF (y.β s) .weak Ru Rv) * Ss.phiU .weak x) -
              (es * psiDotFn PF (y.β s) .amp Ru Rv) * Ss.phiU .amp x) -
              ((es * ys.modeQ PF ρ χ F T hβ .weak) * projPhiDotU PF (y.β s) hβ .weak x +
               (es * ys.modeQ PF ρ χ F T hβ .amp) * projPhiDotU PF (y.β s) hβ .amp x)) := by
      funext x; unfold dividedH_u' centralModes; dsimp only [ys, es, Js, Ss, gu, gv, Ru, Rv]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
    have hdiv_v : dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ =
        fun x => Js⁻¹ *
          (((((gv x - Ss.psiFn .weak gu gv * Ss.phiV .weak x) -
              Ss.psiFn .amp gu gv * Ss.phiV .amp x) -
              (es * psiDotFn PF (y.β s) .weak Ru Rv) * Ss.phiV .weak x) -
              (es * psiDotFn PF (y.β s) .amp Ru Rv) * Ss.phiV .amp x) -
              ((es * ys.modeQ PF ρ χ F T hβ .weak) * projPhiDotV PF (y.β s) hβ .weak x +
               (es * ys.modeQ PF ρ χ F T hβ .amp) * projPhiDotV PF (y.β s) hβ .amp x)) := by
      funext x; unfold dividedH_v' centralModes; dsimp only [ys, es, Js, Ss, gu, gv, Ru, Rv]
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
    have hproj_m : ∀ i ∈ centralModes,
        MemLp (fun x => (projPhiDotU PF (y.β s) hβ i x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (projPhiDotV PF (y.β s) hβ i x : ℂ)) 2 (ouMeasure as) ∧
        Ss.psiFn j (projPhiDotU PF (y.β s) hβ i) (projPhiDotV PF (y.β s) hβ i) =
          Ss.psiFn j (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) := fun i hi => by
      have hi_m := hrowsC_s.1 i hi
      have hequ : projPhiDotU PF (y.β s) hβ i = fun x =>
          (phiDotU PF (y.β s) i x - Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiU .weak x) -
            Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiU .amp x := by
        funext x; unfold projPhiDotU centralModes; dsimp only [Ss]; rw [Finset.sum_pair (by decide)]; ring
      have heqv : projPhiDotV PF (y.β s) hβ i = fun x =>
          (phiDotV PF (y.β s) i x - Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiV .weak x) -
            Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i) * Ss.phiV .amp x := by
        funext x; unfold projPhiDotV centralModes; dsimp only [Ss]; rw [Finset.sum_pair (by decide)]; ring
      have mu1 := hsub_m hi_m.1 (hsmul_m (Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_w.1)
      have mv1 := hsub_m hi_m.2.1 (hsmul_m (Ss.psiFn .weak (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_w.2)
      have mu2 := hsub_m mu1 (hsmul_m (Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_a.1)
      have mv2 := hsub_m mv1 (hsmul_m (Ss.psiFn .amp (phiDotU PF (y.β s) i) (phiDotV PF (y.β s) i)) hphi_a.2)
      refine ⟨hequ ▸ mu2, heqv ▸ mv2, ?_⟩
      rw [hequ, heqv, psiFn_sub Ss j mu1 mv1 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
        psiFn_sub Ss j hi_m.1 hi_m.2.1 (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
        psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
        hpsi_phi_zero j hj .weak (by simp [centralModes]),
        hpsi_phi_zero j hj .amp (by simp [centralModes])]
      ring
    have hmw := hproj_m .weak (by simp [centralModes])
    have hma := hproj_m .amp (by simp [centralModes])
    have mu1 := hsub_m hgu_m (hsmul_m (Ss.psiFn .weak gu gv) hphi_w.1)
    have mv1 := hsub_m hgv_m (hsmul_m (Ss.psiFn .weak gu gv) hphi_w.2)
    have mu2 := hsub_m mu1 (hsmul_m (Ss.psiFn .amp gu gv) hphi_a.1)
    have mv2 := hsub_m mv1 (hsmul_m (Ss.psiFn .amp gu gv) hphi_a.2)
    have mu3 := hsub_m mu2 (hsmul_m (es * psiDotFn PF (y.β s) .weak Ru Rv) hphi_w.1)
    have mv3 := hsub_m mv2 (hsmul_m (es * psiDotFn PF (y.β s) .weak Ru Rv) hphi_w.2)
    have mu4 := hsub_m mu3 (hsmul_m (es * psiDotFn PF (y.β s) .amp Ru Rv) hphi_a.1)
    have mv4 := hsub_m mv3 (hsmul_m (es * psiDotFn PF (y.β s) .amp Ru Rv) hphi_a.2)
    have mu5 := hadd_m (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .weak) hmw.1)
      (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .amp) hma.1)
    have mv5 := hadd_m (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .weak) hmw.2.1)
      (hsmul_m (es * ys.modeQ PF ρ χ F T hβ .amp) hma.2.1)
    rw [hdiv_u, hdiv_v, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
    congr 1
    rw [psiFn_sub Ss j mu4 mv4 mu5 mv5,
      psiFn_sub Ss j mu3 mv3 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
      psiFn_sub Ss j mu2 mv2 (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
      psiFn_sub Ss j mu1 mv1 (hsmul_m _ hphi_a.1) (hsmul_m _ hphi_a.2),
      psiFn_sub Ss j hgu_m hgv_m (hsmul_m _ hphi_w.1) (hsmul_m _ hphi_w.2),
      psiFn_add Ss j (hsmul_m _ hmw.1) (hsmul_m _ hmw.2.1) (hsmul_m _ hma.1) (hsmul_m _ hma.2.1),
      psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
      psiFn_smul Ss j _ hphi_w.1 hphi_w.2, psiFn_smul Ss j _ hphi_a.1 hphi_a.2,
      psiFn_smul Ss j _ hmw.1 hmw.2.1, psiFn_smul Ss j _ hma.1 hma.2.1,
      hpsi_phi_zero j hj .weak (by simp [centralModes]),
      hpsi_phi_zero j hj .amp (by simp [centralModes]),
      hmw.2.2, hma.2.2]
    unfold uc8PsiHNat centralModes
    dsimp only [ys, Ss, es, gu, gv]
    rw [Finset.sum_pair (by decide)]
    ring
  -- Helper: `modeLdotSjR PF (y.β s) hβ j barRu barRv = Js⁻¹ * modeLdotSjR PF (y.β s) hβ j Ru Rv`
  have hLdot_scale : ∀ j ∈ unstableModes,
      modeLdotSjR PF (y.β s) hβ j (fun x => Ru x / Js) (fun x => Rv x / Js) =
        Js⁻¹ * modeLdotSjR PF (y.β s) hβ j Ru Rv := fun j _ => by
    unfold modeLdotSjR
    dsimp only
    have hbarX : (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
        R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ))) = ((Js⁻¹ : ℝ) : ℂ) • RX := by
      have hu : (fun x => ((Ru x / Js : ℝ) : ℂ)) = fun x => ((Js⁻¹ * Ru x : ℝ) : ℂ) := by
        funext x; rw [div_eq_inv_mul]
      have hv : (fun x => ((Rv x / Js : ℝ) : ℂ)) = fun x => ((Js⁻¹ * Rv x : ℝ) : ℂ) := by
        funext x; rw [div_eq_inv_mul]
      rw [hu, hv, toLpOU_smul_ne_zero (inv_ne_zero hJs_ne), toLpOU_smul_ne_zero (inv_ne_zero hJs_ne)]; rfl
    change Ss.psiFn j (linOpDotPtU ν (y.β s)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).1 |x|).re)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).2 |x|).re))
      (linOpDotPtV ν (y.β s)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).1 |x|).re)
        (fun x => (ouRep Ds.ha (Ss.reducedRes j (R10.toLpOU as (fun x => ((Ru x / Js : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((Rv x / Js : ℝ) : ℂ)))).2 |x|).re)) = _
    rw [hbarX, map_smul]
    obtain ⟨hYdom, _⟩ := reducedRes_dom_and_eq Ss j RX
    have hfd := R10.pairFormDomain.of_ouDomain hYdom
    have hfd_s : R10.pairFormDomain Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX) :=
      ⟨smul_mem_formDomain Ds.ha _ hfd.1, smul_mem_formDomain Ds.ha _ hfd.2⟩
    have hrep1 : (fun x => (ouRep Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).1 |x|).re) =
        fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re := by
      funext x
      rw [show (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).1 = ((Js⁻¹ : ℝ) : ℂ) • (Ss.reducedRes j RX).1 from rfl,
        ouRep_smul_of_mem Ds.ha _ hfd.1 hfd_s.1 (abs_nonneg x), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hrep2 : (fun x => (ouRep Ds.ha (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re := by
      funext x
      rw [show (((Js⁻¹ : ℝ) : ℂ) • Ss.reducedRes j RX).2 = ((Js⁻¹ : ℝ) : ℂ) • (Ss.reducedRes j RX).2 from rfl,
        ouRep_smul_of_mem Ds.ha _ hfd.2 hfd_s.2 (abs_nonneg x), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrep1, hrep2]
    have hLu : linOpDotPtU ν (y.β s)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * linOpDotPtU ν (y.β s)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) x := by
      funext x; unfold linOpDotPtU dilOp; rw [deriv_const_mul_field]; ring
    have hLv : linOpDotPtV ν (y.β s)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => Js⁻¹ * (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) =
        fun x => Js⁻¹ * linOpDotPtV ν (y.β s)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).1 |x|).re)
          (fun x => (ouRep Ds.ha (Ss.reducedRes j RX).2 |x|).re) x := by
      funext x; unfold linOpDotPtV dilOp; rw [deriv_const_mul_field]; ring
    rw [hLu, hLv, psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
  -- Unified product-rule ODE for `t ↦ J(t) * zeta j t = if ht then ψ_j(R(t)) else 0`
  have hprod_ode : ∀ j ∈ unstableModes,
      HasDerivAt (fun t =>
          if ht : βmin ≤ y.β t then
            (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
          else 0)
        ((Ss.eig j + εs - es * modeGamma PF (y.β s) j) * Ss.psiFn j Ru Rv +
          (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv)) s := by
    intro j hj
    obtain ⟨hrow, hzeta_d⟩ := hunst_s j hj
    have hmul := hJ_deriv_at.2.mul hzeta_d
    have hcongr : (fun t =>
        if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
        else 0) =
      fun t => y.factorJ ν ρ s₀ t *
        (if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j
            (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
            (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
        else 0) := by
      funext t
      by_cases ht : βmin ≤ y.β t
      · simp only [ht, ↓reduceDIte]
        have hJt_ne : y.factorJ ν ρ s₀ t ≠ 0 := (Real.exp_pos _).ne'
        have hu : (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
            fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRu PF ρ χ F T ht x := by
          funext x; rw [div_eq_inv_mul]
        have hv : (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t) =
            fun x => (y.factorJ ν ρ s₀ t)⁻¹ * (y.state t).remRv PF ρ χ F T ht x := by
          funext x; rw [div_eq_inv_mul]
        rw [hu, hv, psiFn_smul_ne_zero _ j (inv_ne_zero hJt_ne), ← mul_assoc, mul_inv_cancel₀ hJt_ne, one_mul]
      · simp only [ht, ↓reduceDIte, mul_zero]
    rw [hcongr]
    refine hmul.congr_deriv ?_
    have hzeta_s : (if ht : βmin ≤ y.β s then
          (PF.five (y.β s) ht).psiFn j (fun x => (y.state s).remRu PF ρ χ F T ht x / Js)
            (fun x => (y.state s).remRv PF ρ χ F T ht x / Js) else 0) =
        Js⁻¹ * Ss.psiFn j Ru Rv := by
      simp only [hβ, ↓reduceDIte]
      have hu : (fun x => Ru x / Js) = fun x => Js⁻¹ * Ru x := by funext x; rw [div_eq_inv_mul]
      have hv : (fun x => Rv x / Js) = fun x => Js⁻¹ * Rv x := by funext x; rw [div_eq_inv_mul]
      rw [show (y.state s).remRu PF ρ χ F T hβ = Ru from rfl,
          show (y.state s).remRv PF ρ χ F T hβ = Rv from rfl, hu, hv,
          psiFn_smul_ne_zero Ss j (inv_ne_zero hJs_ne)]
    rw [hrow]
    dsimp only
    change εs * Js * _ + Js * (Ss.eig j * _ +
        Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ)
          (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ) +
        es * (-(modeGamma PF (y.β s) j * _) +
          modeLdotSjR PF (y.β s) hβ j (fun x => Ru x / Js) (fun x => Rv x / Js))) = _
    rw [hzeta_s, hpsi_divH j hj, hLdot_scale j hj]
    field_simp [hJs_ne]; ring
  -- Part 1: `(uc8:aODE)` for `j ∈ frameModes` (using `S.pinCoeff j = 1` and `uc8Kappa = -modeGamma`)
  have haODE : ∀ j ∈ frameModes,
      HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0)
        ((Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * ys.frameA PF ρ χ F T hβ j +
          uc8ForcingFrame PF ρ χ F T y (Icc s₀ S) s hβ j) s := fun j hj => by
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hfun : (fun t => if ht : βmin ≤ y.β t then (y.state t).frameA PF ρ χ F T ht j else 0) =
        fun t => if ht : βmin ≤ y.β t then
          (PF.five (y.β t) ht).psiFn j ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht)
        else 0 := by
      funext t
      by_cases ht : βmin ≤ y.β t
      · simp only [ht, ↓reduceDIte]; unfold ChartState.frameA; dsimp only [ChartTraj.state]
        rw [pinCoeff_frame_eq_one (PF.five (y.β t) ht) hj, one_mul]
      · simp only [ht, ↓reduceDIte]
    rw [hfun]
    refine (hprod_ode j hj_unst).congr_deriv ?_
    have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
    have hκ : uc8Kappa PF (y.β s) hβ j = -modeGamma PF (y.β s) j := (hrows_id (y.β s) hβ hβs_rows).1 j hj
    unfold ChartState.frameA uc8ForcingFrame
    dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
    change (Ss.eig j + εs - es * modeGamma PF (y.β s) j) * Ss.psiFn j Ru Rv +
        (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv) =
      (Ss.eig j + εs + es * uc8Kappa PF (y.β s) hβ j) * (Ss.pinCoeff j * Ss.psiFn j Ru Rv) +
        Ss.pinCoeff j * (uc8PsiHNat PF ρ χ F T y (Icc s₀ S) s hβ j + es * modeLdotSjR PF (y.β s) hβ j Ru Rv)
    rw [hcj, hκ]; ring
  -- Part 2: `(uc8:zODE)` for `.fast`
  have hzODE : HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).fastZf PF ρ χ F T ht else 0)
      ((Ss.eig .fast + εs - es * modeGamma PF (y.β s) .fast) * ys.fastZf PF ρ χ F T hβ +
        uc8ForcingFast PF ρ χ F T y (Icc s₀ S) s hβ) s :=
    hprod_ode .fast (by simp [unstableModes])
  -- Part 3: `(uc8:Pplus)`
  have hRu_m : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure as) := by
    have heq : Ru = fun x => ((ys.cutVu ν ρ χ F x + ys.b * refFaU ν (y.β s) x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
      funext x; unfold Ru ChartState.remRu ChartState.augUu; dsimp only [ys, Ss, ChartTraj.state]
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVu_m (hsmul_m _ hprof_m.2.2.2.2.1)) (hsmul_m _ hphi_w.1)) (hsmul_m _ hphi_a.1)
  have hRv_m : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure as) := by
    have heq : Rv = fun x => ((ys.cutVv ν ρ χ T x + ys.b * refFaV ν (y.β s) x) -
        ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x) -
        ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
      funext x; unfold Rv ChartState.remRv ChartState.augUv; dsimp only [ys, Ss, ChartTraj.state]
    rw [heq]
    exact hsub_m (hsub_m (hadd_m hVv_m (hsmul_m _ hprof_m.2.2.2.2.2.1)) (hsmul_m _ hphi_w.2)) (hsmul_m _ hphi_a.2)
  have hWX_eq : WX + (y.k s : ℂ) • refColAt ν (y.β s) as = RX := by
    have hWu_eq : Wu = fun x => Ru x - y.k s * refFaU ν (y.β s) x := rfl
    have hWv_eq : Wv = fun x => Rv x - y.k s * refFaV ν (y.β s) x := rfl
    have hWX_sub : WX = RX - (y.k s : ℂ) • refColAt ν (y.β s) as := by
      unfold WX RX refColAt
      rw [hWu_eq, hWv_eq, toLpOU_sub hRu_m (hsmul_m _ hprof_m.2.2.2.2.1),
        toLpOU_sub hRv_m (hsmul_m _ hprof_m.2.2.2.2.2.1),
        toLpOU_smul _ hprof_m.2.2.2.2.1, toLpOU_smul _ hprof_m.2.2.2.2.2.1]
      rfl
    rw [hWX_sub, sub_add_cancel]
  have hfast_s := hfast_all (y.β s) hβ hβs_fast
  have hPsi_real : ∀ j ∈ unstableModes, Ss.PsiAug j (WX, (y.k s : ℂ)) = ((Ss.psiFn j Ru Rv : ℝ) : ℂ) := fun j hj => by
    unfold FiveModeData.PsiAug
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd']
    rw [hWX_eq]
    exact Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 j hj Ru Rv)
  have hPplus : Ss.projUnstable (WX, (y.k s : ℂ)) =
      ∑ j ∈ frameModes, (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j +
      ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast := by
    unfold FiveModeData.projUnstable unstableModes frameModes
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_pair (by decide),
      hPsi_real .frame1 (by simp [unstableModes]),
      hPsi_real .frame2 (by simp [unstableModes]),
      hPsi_real .fast (by simp [unstableModes])]
    have h1 : ys.frameA PF ρ χ F T hβ .frame1 / Ss.pinCoeff .frame1 = Ss.psiFn .frame1 Ru Rv := by
      unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
      change Ss.pinCoeff .frame1 * Ss.psiFn .frame1 Ru Rv / Ss.pinCoeff .frame1 = Ss.psiFn .frame1 Ru Rv
      rw [pinCoeff_frame_eq_one Ss (by simp [frameModes])]; ring
    have h2 : ys.frameA PF ρ χ F T hβ .frame2 / Ss.pinCoeff .frame2 = Ss.psiFn .frame2 Ru Rv := by
      unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
      change Ss.pinCoeff .frame2 * Ss.psiFn .frame2 Ru Rv / Ss.pinCoeff .frame2 = Ss.psiFn .frame2 Ru Rv
      rw [pinCoeff_frame_eq_one Ss (by simp [frameModes])]; ring
    rw [h1, h2]; abel
  -- Part 4: Frame & fast column/Riesz norms
  have hprofC_s := hprofC_all (y.β s) hβ hβs_pC
  have hprofC'_s := hprofC'_all (y.β s) hβ hβs_pC'
  have hfive_s := hfive_all (y.β s) hβ hβs_five
  have hpin_eval : Npin.eval as * (Np₀.eval as) ^ 2 ≤ N.eval as := by
    have h1 : Npin.eval as ≤ Npin.eval 1 * as ^ Npin.deg := PosPoly.eval_le_eval_one_mul_pow Npin ha1
    have h2 : Np₀.eval as ≤ Np₀.eval 1 * as ^ Np₀.deg := PosPoly.eval_le_eval_one_mul_pow Np₀ ha1
    have h3 : (Np₀.eval as) ^ 2 ≤ (Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg) := by
      calc (Np₀.eval as) ^ 2 ≤ (Np₀.eval 1 * as ^ Np₀.deg) ^ 2 := pow_le_pow_left₀ (Np₀.eval_nonneg ha0.le) h2 2
        _ = (Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg) := by rw [mul_pow, ← pow_mul]; ring
    have h4 : Npin.eval as * (Np₀.eval as) ^ 2 ≤ Npin.eval 1 * (Np₀.eval 1) ^ 2 * as ^ (Npin.deg + 2 * Np₀.deg) := by
      have hm := mul_le_mul h1 h3 (sq_nonneg _) (by have := Npin.eval_pos zero_le_one; positivity)
      rw [pow_add]; linarith only [hm, show Npin.eval 1 * as ^ Npin.deg * ((Np₀.eval 1) ^ 2 * as ^ (2 * Np₀.deg)) =
        Npin.eval 1 * (Np₀.eval 1) ^ 2 * (as ^ Npin.deg * as ^ (2 * Np₀.deg)) by ring]
    have h5 : Npin.eval 1 * (Np₀.eval 1) ^ 2 ≤ K_coef := by
      have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
      unfold K_coef; nlinarith only [this, ‹0 < Npin.eval 1›, ‹0 < Np₀.eval 1›]
    have h6 : as ^ (Npin.deg + 2 * Np₀.deg) ≤ as ^ Dmax := pow_le_pow_right₀ ha1 (le_max_left _ _)
    exact h4.trans ((mul_le_mul h5 h6 (by positivity) hK_pos.le).trans (polyDom_eval_ge hK_pos Dmax ha1))
  have hNp0_ge1 : 1 ≤ Np₀.eval as := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval as := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * as ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  have hNpin_le_N : Npin.eval as ≤ N.eval as := by
    have hsq : 1 ≤ (Np₀.eval as) ^ 2 := by nlinarith only [hNp0_ge1]
    exact (le_mul_of_one_le_right (Npin.eval_nonneg ha0.le) hsq).trans hpin_eval
  have hNfast_le_N : Nfast.eval as ≤ N.eval as := by
    have h1 : Nfast.eval as ≤ Nfast.eval 1 * as ^ Nfast.deg := PosPoly.eval_le_eval_one_mul_pow Nfast ha1
    have h2 : Nfast.eval 1 ≤ K_coef := by
      have := Npin.eval_pos zero_le_one; have := Np₀.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
      unfold K_coef; nlinarith only [this, ‹0 < Npin.eval 1›, ‹0 < Np₀.eval 1›]
    exact h1.trans ((mul_le_mul h2 (pow_le_pow_right₀ ha1 (le_max_right _ _)) (by positivity) hK_pos.le).trans
      (polyDom_eval_ge hK_pos Dmax ha1))
  have hstrip_ne_C : (R10.obsStrip Ps C.M).Nonempty := by
    have hCM10 : 10 ≤ C.M := by have := C.hH; have := C.hKin_gt_prof; have := C.hM_gt_Kin; linarith
    refine ⟨1, zero_le_one, ?_⟩
    simp only [sub_self, mul_zero, add_zero]
    have hc0 := abs_innerC0_le
    nlinarith only [hc0, hCM10, hlogP10]
  have hframe_norms : ∀ j ∈ frameModes,
      Ss.augYNormWithDeriv C.M
          ((((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) • Ss.PhiAug j)
          (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) ≤
        N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j| ∧
      ‖rieszP Ds.res (Ss.eig j : ℂ) (Ss.rad j) RX‖ ≤
        N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j| := fun j hj => by
    have hj_unst : j ∈ unstableModes := by
      simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl <;> simp
    have hpin_j := hpin_all (y.β s) hβ hβs_pin hprofC'_s.1 j hj (hprofC'_s.2.2 j hj_unst)
    have hcj : Ss.pinCoeff j = 1 := pinCoeff_frame_eq_one Ss hj
    have hlam_lo : (9 / 10) * as ≤ Ss.eig j := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hfive_s.2.2.2.2.2.2.1
      · linarith only [hfive_s.2.2.2.2.2.2.2.2.1, ha0]
    have hϖ_cmp : frameVarpi ν (y.β s) (Ss.eig j) Np₀ ≤
        (Np₀.eval as) ^ 2 * frameVarpi ν (y.β s) (Ss.eig j) Np :=
      frameVarpi_le_of_H1 hν23le ha5 hP8 hμ1 hlam_lo hlogP10 hNp₀_c0
        hprofC'_s.1.1.2.1 (hβall s hs_cc).2
    have hfd_Phi : R10.pairFormDomain Ds.ha (Ss.PhiAug j).1 :=
      R10.pairFormDomain.of_ouDomain (Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    refine ⟨?_, ?_⟩
    · have hk_eq : (((Ss.eig j * ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j * Ss.kMode j : ℝ) : ℂ)) =
          (((ys.frameA PF ρ χ F T hβ j / Ss.pinCoeff j : ℝ) : ℂ)) * (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hk_eq, augYNormWithDeriv_smul Ss hP0 hstrip_ne_C _ _ _ hfd_Phi,
        Complex.norm_real, Real.norm_eq_abs, hcj, div_one]
      have hmono := augYNormWithDeriv_mono_M Ss hP1 (enlargeCuts_M_ge_self C Kpin) hstrip_ne_C
        (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ)) hfd_Phi
      have hrj := hpin_j.2.2.2.2.2.2.2.2.2.2.1
      rw [hcj, abs_one, mul_one] at hrj
      calc |ys.frameA PF ρ χ F T hβ j| * Ss.augYNormWithDeriv C.M (Ss.PhiAug j) (((Ss.eig j * Ss.kMode j : ℝ) : ℂ))
          ≤ |ys.frameA PF ρ χ F T hβ j| * (Npin.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np₀ * as) :=
            mul_le_mul_of_nonneg_left (hmono.trans hrj) (abs_nonneg _)
        _ ≤ |ys.frameA PF ρ χ F T hβ j| *
              (Npin.eval as * ((Np₀.eval as) ^ 2 * frameVarpi ν (y.β s) (Ss.eig j) Np) * as) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hϖ_cmp (Npin.eval_nonneg ha0.le)) ha0.le) (abs_nonneg _)
        _ = (Npin.eval as * (Np₀.eval as) ^ 2) * (frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j|) := by ring
        _ ≤ N.eval as * (frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j|) :=
            mul_le_mul_of_nonneg_right hpin_eval (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _) ha0.le) (abs_nonneg _))
        _ = N.eval as * frameVarpi ν (y.β s) (Ss.eig j) Np * as * |ys.frameA PF ρ χ F T hβ j| := by ring
    · rw [Ss.hpsi_riesz j RX, norm_smul]
      have hpsi_eq : Ss.psi j RX = ((Ss.psiFn j Ru Rv : ℝ) : ℂ) :=
        Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 j hj_unst Ru Rv)
      have hphi_norm : ‖(Ss.phi j : H2Space as)‖ ≤ Npin.eval as * √Ps := by
        have htoLp := (pair_eq_toLpOU_of_real Ds.ha (R10.pairFormDomain.of_ouDomain (Ss.phi j).2) (Ss.hphi_real j)).symm
        have hpm := phi_memLp_of_five Ss j
        have h1 : ‖(Ss.phi j : H2Space as)‖ ≤ x2Norm as (Ss.phiU j) (Ss.phiV j) := by
          rw [← htoLp]; exact norm_pair_toLpOU_le_x2Norm hpm.1 hpm.2
        have h2 := hpin_j.2.2.2.2.1
        rw [hcj, abs_one, mul_one] at h2
        exact h1.trans h2
      rw [hpsi_eq, Complex.norm_real, Real.norm_eq_abs]
      have ha_eq : ys.frameA PF ρ χ F T hβ j = Ss.psiFn j Ru Rv := by
        unfold ChartState.frameA; dsimp only [ys, Ss, Ru, Rv, ChartTraj.state]
        change Ss.pinCoeff j * Ss.psiFn j Ru Rv = Ss.psiFn j Ru Rv
        rw [hcj, one_mul]
      rw [← ha_eq]
      calc |ys.frameA PF ρ χ F T hβ j| * ‖(Ss.phi j : H2Space as)‖
          ≤ |ys.frameA PF ρ χ F T hβ j| * (Npin.eval as * √Ps) :=
            mul_le_mul_of_nonneg_left hphi_norm (abs_nonneg _)
        _ ≤ |ys.frameA PF ρ χ F T hβ j| * (N.eval as * √Ps) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNpin_le_N (Real.sqrt_nonneg _)) (abs_nonneg _)
        _ = N.eval as * √Ps * |ys.frameA PF ρ χ F T hβ j| := by ring
  have hfast_aug : Ss.augYNormWithDeriv C.M
      (((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) • Ss.PhiAug .fast)
      (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) ≤
      N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| := by
    have hfu := hfast_u_all (y.β s) hβ hβs_fu hprofC_s.1 hprofC_s.2.1.toQualHypQ'
    have hfd_Phi : R10.pairFormDomain Ds.ha (Ss.PhiAug .fast).1 :=
      R10.pairFormDomain.of_ouDomain (Submodule.sub_mem _ (Ss.phi .fast).2 (Submodule.smul_mem _ _ Ss.hFa_dom))
    have hk_eq : (((Ss.eig .fast * ys.fastZf PF ρ χ F T hβ * Ss.kMode .fast : ℝ) : ℂ)) =
        ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) * (((Ss.eig .fast * Ss.kMode .fast : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hk_eq, augYNormWithDeriv_smul Ss hP0 hstrip_ne_C _ _ _ hfd_Phi, Complex.norm_real, Real.norm_eq_abs]
    calc |ys.fastZf PF ρ χ F T hβ| * Ss.augYNormWithDeriv C.M (Ss.PhiAug .fast) (((Ss.eig .fast * Ss.kMode .fast : ℝ) : ℂ))
        ≤ |ys.fastZf PF ρ χ F T hβ| * (Nfast.eval as * Ps) :=
          mul_le_mul_of_nonneg_left hfu.2.2.1 (abs_nonneg _)
      _ ≤ |ys.fastZf PF ρ χ F T hβ| * (N.eval as * Ps) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNfast_le_N hP0.le) (abs_nonneg _)
      _ = N.eval as * Ps * |ys.fastZf PF ρ χ F T hβ| := by ring
  have hfast_riesz : ‖rieszP Ds.res (Ss.eig .fast : ℂ) (Ss.rad .fast) RX‖ =
      |ys.fastZf PF ρ χ F T hβ| := by
    rw [Ss.hpsi_riesz .fast RX, norm_smul, Ss.hnorm_fast, mul_one]
    have hpsi_eq : Ss.psi .fast RX = ((ys.fastZf PF ρ χ F T hβ : ℝ) : ℂ) :=
      Complex.ext rfl (hfast_s.2.2.1.2.2.2.2.1 .fast (by simp [unstableModes]) Ru Rv)
    rw [hpsi_eq, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨haODE, hzODE, hPplus, hframe_norms, hfast_aug, hfast_riesz⟩

end ExactODE

/-! ### 4. Proof of `#49 uc8:forcing` (`uc8_forcing_of`) -/

section Forcing

/-- Pointwise norm bound `‖R10.burnSource ν D.prof h‖ ≤ 4 * P * ‖h‖` when `2/3 ≤ ν` and `E ≤ 6 P^2`. -/
lemma burnSource_norm_le {ν β a P : ℝ} {D : ProfileCoupledData ν β a}
    (hν23 : 2 / 3 ≤ ν) (hP0 : 0 < P) (hE6 : ∀ x ≥ 0, profEvalE ν β x ≤ 6 * P ^ 2)
    (h : HSpace a) :
    ‖R10.burnSource ν D.prof h‖ ≤ 4 * P * ‖h‖ := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have hνinv : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  have hSE : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) h‖ ≤ √6 * P * ‖h‖ := by
    have hle : ∀ᵐ x ∂(ouMeasure a), ‖((D.prof.SE.op h : HSpace a) : ℝ → ℂ) x‖ ≤ (√6 * P) * ‖(h : ℝ → ℂ) x‖ := by
      have hae_pos : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
        rw [ouMeasure, ae_withDensity_iff (measurable_ouDensity a)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _ using hx
      filter_upwards [D.prof.SE.op_ae h, hae_pos] with x hop hx
      rw [hop, norm_mul, show D.prof.SE.f x = √(D.prof.E x) from rfl,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hE_eq : D.prof.E x = profEvalE ν β x := by rw [D.hE_eq, profEvalE_eq_profE hx.le]
      rw [hE_eq]
      have hsq : √(profEvalE ν β x) ≤ √6 * P := by
        calc √(profEvalE ν β x) ≤ √(6 * P ^ 2) := Real.sqrt_le_sqrt (hE6 x hx.le)
          _ = √6 * P := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0.le]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    have heLp : eLpNorm ((D.prof.SE.op h : HSpace a) : ℝ → ℂ) 2 (ouMeasure a) ≤
        ENNReal.ofReal (√6 * P) * eLpNorm (h : ℝ → ℂ) 2 (ouMeasure a) := by
      have hsm : eLpNorm ((√6 * P : ℝ) • (h : ℝ → ℂ)) 2 (ouMeasure a) =
          ENNReal.ofReal (√6 * P) * eLpNorm (h : ℝ → ℂ) 2 (ouMeasure a) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      rw [← hsm]
      have hmono : eLpNorm ((D.prof.SE.op h : HSpace a) : ℝ → ℂ) 2 (ouMeasure a) ≤
          eLpNorm ((√6 * P : ℝ) • (h : ℝ → ℂ)) 2 (ouMeasure a) := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [hle] with x hx
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ √6 * P by positivity)] using hx
      exact hmono
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm ((D.prof.SE.op h : HSpace a) : ℝ → ℂ) 2 (ouMeasure a)).toReal
        ≤ (ENNReal.ofReal (√6 * P) * eLpNorm (h : ℝ → ℂ) 2 (ouMeasure a)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h)) heLp
      _ = √6 * P * (eLpNorm (h : ℝ → ℂ) 2 (ouMeasure a)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [R10.burnSource_apply, Prod.norm_def, norm_neg, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hν0.le]
  have hsq6 : √6 ≤ 8 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hmax : max 1 ν⁻¹ ≤ 3 / 2 := max_le (by norm_num) hνinv
  have h1 : ‖D.prof.SE.op h‖ ≤ 4 * P * ‖h‖ :=
    hSE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hsq6]) hP0.le) (norm_nonneg _))
  have h2 : ν⁻¹ * ‖D.prof.SE.op h‖ ≤ 4 * P * ‖h‖ := by
    calc ν⁻¹ * ‖D.prof.SE.op h‖ ≤ (3 / 2) * (√6 * P * ‖h‖) :=
          mul_le_mul hνinv hSE (norm_nonneg _) (by norm_num)
      _ ≤ (3 / 2) * ((8 / 3) * P * ‖h‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq6 hP0.le) (norm_nonneg _)) (by norm_num)
      _ = 4 * P * ‖h‖ := by ring
  exact max_le h1 h2

lemma uc8_forcing_alg_split
    (xres xburn xprof xpin6 xpin60 xpin xE3 xfast xrows xpair xNg c0 cy cq a : ℝ) :
    (xNg * xres * (1 + cq * xpin6) +
        xres * xburn + 2 * xpin + 4 * xres * xprof +
        xres * (2 + xpair + 17 + cq * xrows) +
        xNg * xres * xrows +
        xNg * (4 * a * xNg + 2 * xNg + 1) * xrows +
        xres + cq * xres * xrows + 2 * xE3 * (6 + 18) =
      (xNg * xres) + (xNg * xres * cq * xpin6) +
      (xres * xburn) + 2 * xpin + 4 * (xres * xprof) +
      20 * xres + (xres * xpair) + 2 * (xres * cq * xrows) +
      (xNg * xres * xrows) + 4 * (a * xNg * xNg * xrows) +
      2 * (xNg * xNg * xrows) + (xNg * xrows) + 48 * xE3) ∧
    (c0 * xNg * (1 + cq * xpin60) +
        4 * c0 * xburn + c0 + c0 * (xpair + 2 * cy) +
        c0 * (2 + xpair + cq * xrows) +
        c0 * xNg * xpair +
        2 * c0 * xNg * (4 * a * xNg + 2 * xNg + 1) * xpair +
        c0 + c0 * cq * xrows + xfast * 6 =
      (c0 * xNg) + (c0 * xNg * cq * xpin60) + 4 * (c0 * xburn) +
      4 * c0 + 2 * (c0 * xpair) + 2 * (c0 * cy) + 2 * (c0 * cq * xrows) +
      3 * (c0 * xNg * xpair) + 8 * (c0 * (a * xNg * xNg * xpair)) +
      4 * (c0 * xNg * xNg * xpair) + 6 * xfast) :=
  ⟨by ring, by ring⟩

set_option maxHeartbeats 600000 in
/-- Opaque-variable polynomial domination for `uc8_forcing_of` (preventing `whnf` blowup). -/
lemma uc8_forcing_poly_dom
    {Nres Nburn Nprof Npin6 Npin60 Npin NE3 Nfast Nrows Npair Ng : PosPoly}
    {C0 Cy C_q : ℝ} {a : ℝ} (ha1 : 1 ≤ a)
    (hC0 : 0 < C0) (hCy : 0 < Cy) (hCq : 0 < C_q) :
    let B : ℝ := 1 + C0 + Cy + C_q + Nres.eval 1 + Nburn.eval 1 + Nprof.eval 1 +
      Npin6.eval 1 + Npin60.eval 1 + Npin.eval 1 + NE3.eval 1 + Nfast.eval 1 +
      Nrows.eval 1 + Npair.eval 1 + Ng.eval 1
    let D : ℕ := 2 * (Nres.deg + Nburn.deg + Nprof.deg + Npin6.deg + Npin60.deg +
      Npin.deg + NE3.deg + Nfast.deg + Nrows.deg + Npair.deg + Ng.deg + 4)
    let K : ℝ := 200 * B ^ 5
    -- Frame terms
    Ng.eval a * Nres.eval a * (1 + C_q * Npin6.eval a) +
      Nres.eval a * Nburn.eval a + 2 * Npin.eval a +
      4 * Nres.eval a * Nprof.eval a +
      Nres.eval a * (2 + Npair.eval a + 17 + C_q * Nrows.eval a) +
      Ng.eval a * Nres.eval a * Nrows.eval a +
      Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Nrows.eval a +
      Nres.eval a +
      C_q * Nres.eval a * Nrows.eval a +
      2 * NE3.eval a * (6 + 18) ≤ K * a ^ D ∧
    -- Fast terms
    C0 * Ng.eval a * (1 + C_q * Npin60.eval a) +
      4 * C0 * Nburn.eval a + C0 +
      C0 * (Npair.eval a + 2 * Cy) +
      C0 * (2 + Npair.eval a + C_q * Nrows.eval a) +
      C0 * Ng.eval a * Npair.eval a +
      2 * C0 * Ng.eval a * (4 * a * Ng.eval a + 2 * Ng.eval a + 1) * Npair.eval a +
      C0 +
      C0 * C_q * Nrows.eval a +
      Nfast.eval a * 6 ≤ K * a ^ D := by
  intro B D K
  have ha0 : 0 < a := by linarith only [ha1]
  have hB1 : 1 ≤ B := by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one
    have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one
    unfold B; linarith
  have hB_pos : 0 < B := by linarith only [hB1]
  have hp : ∀ (p : PosPoly), p.eval 1 ≤ B → p.deg ≤ D / 4 → p.eval a ≤ B * a ^ p.deg := fun p hp _ =>
    (PosPoly.eval_le_eval_one_mul_pow p ha1).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  -- Shorthand bounds on every polynomial and scalar by `B * a^d`
  have b_C0 : C0 ≤ B := by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one
    have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one
    unfold B; linarith
  have b_Cy : Cy ≤ B := by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one
    have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one
    unfold B; linarith
  have b_Cq : C_q ≤ B := by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one
    have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one
    have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one
    unfold B; linarith
  -- Bound each `p.eval a` by `B * a ^ (D / 4)` using `p.deg ≤ D / 4`? Wait: `4 * p.deg ≤ D` doesn't hold for `D = 2 * sum`,
  -- instead bound each `p.eval a` by `B * a ^ p.deg` and sum exponents cleanly via `hmon`!
  have b_poly : ∀ (p : PosPoly), p.eval 1 ≤ B → p.eval a ≤ B * a ^ p.deg := fun p hp =>
    (PosPoly.eval_le_eval_one_mul_pow p ha1).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have e_res : Nres.eval a ≤ B * a ^ Nres.deg := b_poly Nres (by
    have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_burn : Nburn.eval a ≤ B * a ^ Nburn.deg := b_poly Nburn (by
    have := Nres.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_prof : Nprof.eval a ≤ B * a ^ Nprof.deg := b_poly Nprof (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Npin6.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_pin6 : Npin6.eval a ≤ B * a ^ Npin6.deg := b_poly Npin6 (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_pin60 : Npin60.eval a ≤ B * a ^ Npin60.deg := b_poly Npin60 (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_pin : Npin.eval a ≤ B * a ^ Npin.deg := b_poly Npin (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := NE3.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_E3 : NE3.eval a ≤ B * a ^ NE3.deg := b_poly NE3 (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_fast : Nfast.eval a ≤ B * a ^ Nfast.deg := b_poly Nfast (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_rows : Nrows.eval a ≤ B * a ^ Nrows.deg := b_poly Nrows (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one; have := Npair.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_pair : Npair.eval a ≤ B * a ^ Npair.deg := b_poly Npair (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one
    have := Ng.eval_pos zero_le_one; unfold B; linarith)
  have e_Ng : Ng.eval a ≤ B * a ^ Ng.deg := b_poly Ng (by
    have := Nres.eval_pos zero_le_one; have := Nburn.eval_pos zero_le_one; have := Nprof.eval_pos zero_le_one
    have := Npin6.eval_pos zero_le_one; have := Npin60.eval_pos zero_le_one; have := Npin.eval_pos zero_le_one
    have := NE3.eval_pos zero_le_one; have := Nfast.eval_pos zero_le_one; have := Nrows.eval_pos zero_le_one
    have := Npair.eval_pos zero_le_one; unfold B; linarith)
  -- Make `B` opaque so `B ^ 5` NEVER expands during `ring`!
  obtain ⟨Bo, hBo⟩ : ∃ Bo : ℝ, Bo = B := ⟨B, rfl⟩
  rw [← hBo] at hB1 hB_pos b_C0 b_Cy b_Cq e_res e_burn e_prof e_pin6 e_pin60 e_pin e_E3 e_fast e_rows e_pair e_Ng
  have hmon : ∀ {k d : ℕ}, k ≤ 5 → d ≤ D → Bo ^ k * a ^ d ≤ Bo ^ 5 * a ^ D := fun hk hd =>
    mul_le_mul (pow_le_pow_right₀ hB1 hk) (pow_le_pow_right₀ ha1 hd) (by positivity) (by positivity)
  obtain ⟨M, hM_eq⟩ : ∃ M, M = Bo ^ 5 * a ^ D := ⟨_, rfl⟩
  have hmon' : ∀ {k d : ℕ}, k ≤ 5 → d ≤ D → Bo ^ k * a ^ d ≤ M := fun hk hd => hM_eq ▸ hmon hk hd
  have h1_le_M : 1 ≤ M := by
    have := hmon' (k := 0) (d := 0) (by omega) (by omega); simpa using this
  -- Uniformly bound each `p.eval a` by `Bo * a^d` and combine into multiples of `M`
  have p_le : ∀ (p : PosPoly), p.eval a ≤ Bo * a ^ p.deg → p.deg ≤ D → p.eval a ≤ M := fun p h hd =>
    h.trans (by simpa only [pow_one] using hmon' (k := 1) (d := p.deg) (by omega) hd)
  have mul2 : ∀ (x y : ℝ) (dx dy : ℕ), 0 ≤ x → 0 ≤ y → x ≤ Bo * a ^ dx → y ≤ Bo * a ^ dy →
      dx + dy ≤ D → x * y ≤ M := fun x y dx dy hx hy h1 h2 hd => by
    have := mul_le_mul h1 h2 hy (by positivity)
    calc x * y ≤ Bo ^ 2 * a ^ (dx + dy) := by
          rw [pow_add]; linarith only [this, show Bo * a ^ dx * (Bo * a ^ dy) = Bo ^ 2 * (a ^ dx * a ^ dy) by ring]
      _ ≤ M := hmon' (by omega) hd
  have mul3 : ∀ (x y z : ℝ) (dx dy dz : ℕ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ Bo * a ^ dx → y ≤ Bo * a ^ dy → z ≤ Bo * a ^ dz → dx + dy + dz ≤ D → x * y * z ≤ M :=
    fun x y z dx dy dz hx hy hz h1 h2 h3 hd => by
      have m1 := mul_le_mul h1 h2 hy (by positivity)
      have m2 := mul_le_mul m1 h3 hz (by positivity)
      calc x * y * z ≤ Bo ^ 3 * a ^ (dx + dy + dz) := by
            rw [pow_add, pow_add]
            linarith only [m2, show Bo * a ^ dx * (Bo * a ^ dy) * (Bo * a ^ dz) = Bo ^ 3 * (a ^ dx * a ^ dy * a ^ dz) by ring]
        _ ≤ M := hmon' (by omega) hd
  have mul4 : ∀ (w x y z : ℝ) (dw dx dy dz : ℕ), 0 ≤ w → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      w ≤ Bo * a ^ dw → x ≤ Bo * a ^ dx → y ≤ Bo * a ^ dy → z ≤ Bo * a ^ dz →
      dw + dx + dy + dz ≤ D → w * x * y * z ≤ M :=
    fun w x y z dw dx dy dz hw hx hy hz h0 h1 h2 h3 hd => by
      have m1 := mul_le_mul h0 h1 hx (by positivity)
      have m2 := mul_le_mul m1 h2 hy (by positivity)
      have m3 := mul_le_mul m2 h3 hz (by positivity)
      calc w * x * y * z ≤ Bo ^ 4 * a ^ (dw + dx + dy + dz) := by
            rw [pow_add, pow_add, pow_add]
            linarith only [m3, show Bo * a ^ dw * (Bo * a ^ dx) * (Bo * a ^ dy) * (Bo * a ^ dz) =
              Bo ^ 4 * (a ^ dw * a ^ dx * a ^ dy * a ^ dz) by ring]
        _ ≤ M := hmon' (by omega) hd
  have hC0_b : C0 ≤ Bo * a ^ 0 := by simpa using b_C0
  have hCy_b : Cy ≤ Bo * a ^ 0 := by simpa using b_Cy
  have hCq_b : C_q ≤ Bo * a ^ 0 := by simpa using b_Cq
  have ha_b : a ≤ Bo * a ^ 1 := by rw [pow_one]; exact le_mul_of_one_le_left ha0.le hB1
  have nn_res := Nres.eval_nonneg ha0.le; have nn_burn := Nburn.eval_nonneg ha0.le
  have nn_prof := Nprof.eval_nonneg ha0.le; have nn_pin6 := Npin6.eval_nonneg ha0.le
  have nn_pin60 := Npin60.eval_nonneg ha0.le; have nn_pin := Npin.eval_nonneg ha0.le
  have nn_E3 := NE3.eval_nonneg ha0.le; have nn_fast := Nfast.eval_nonneg ha0.le
  have nn_rows := Nrows.eval_nonneg ha0.le; have nn_pair := Npair.eval_nonneg ha0.le
  have nn_Ng := Ng.eval_nonneg ha0.le
  have hK_eq : K * a ^ D = 200 * M := by rw [hM_eq]; unfold K; rw [← hBo]; ring
  rw [hK_eq]
  constructor
  · have f1a : Ng.eval a * Nres.eval a ≤ M := mul2 _ _ _ _ nn_Ng nn_res e_Ng e_res (by omega)
    have f1b : Ng.eval a * Nres.eval a * C_q * Npin6.eval a ≤ M := mul4 _ _ _ _ _ _ _ _ nn_Ng nn_res hCq.le nn_pin6 e_Ng e_res hCq_b e_pin6 (by omega)
    have f2 : Nres.eval a * Nburn.eval a ≤ M := mul2 _ _ _ _ nn_res nn_burn e_res e_burn (by omega)
    have f3 : Npin.eval a ≤ M := p_le Npin e_pin (by omega)
    have f4 : Nres.eval a * Nprof.eval a ≤ M := mul2 _ _ _ _ nn_res nn_prof e_res e_prof (by omega)
    have f5a : Nres.eval a ≤ M := p_le Nres e_res (by omega)
    have f5b : Nres.eval a * Npair.eval a ≤ M := mul2 _ _ _ _ nn_res nn_pair e_res e_pair (by omega)
    have f5c : Nres.eval a * C_q * Nrows.eval a ≤ M := mul3 _ _ _ _ _ _ nn_res hCq.le nn_rows e_res hCq_b e_rows (by omega)
    have f6 : Ng.eval a * Nres.eval a * Nrows.eval a ≤ M := mul3 _ _ _ _ _ _ nn_Ng nn_res nn_rows e_Ng e_res e_rows (by omega)
    have f7a : a * Ng.eval a * Ng.eval a * Nrows.eval a ≤ M := mul4 _ _ _ _ _ _ _ _ ha0.le nn_Ng nn_Ng nn_rows ha_b e_Ng e_Ng e_rows (by omega)
    have f7b : Ng.eval a * Ng.eval a * Nrows.eval a ≤ M := mul3 _ _ _ _ _ _ nn_Ng nn_Ng nn_rows e_Ng e_Ng e_rows (by omega)
    have f7c : Ng.eval a * Nrows.eval a ≤ M := mul2 _ _ _ _ nn_Ng nn_rows e_Ng e_rows (by omega)
    have f9 : NE3.eval a ≤ M := p_le NE3 e_E3 (by omega)
    have hsplit := (uc8_forcing_alg_split (Nres.eval a) (Nburn.eval a) (Nprof.eval a) (Npin6.eval a)
      (Npin60.eval a) (Npin.eval a) (NE3.eval a) (Nfast.eval a) (Nrows.eval a) (Npair.eval a)
      (Ng.eval a) C0 Cy C_q a).1
    linarith only [hsplit, f1a, f1b, f2, f3, f4, f5a, f5b, f5c, f6, f7a, f7b, f7c, f9, h1_le_M]
  · have g1a : C0 * Ng.eval a ≤ M := mul2 _ _ _ _ hC0.le nn_Ng hC0_b e_Ng (by omega)
    have g1b : C0 * Ng.eval a * C_q * Npin60.eval a ≤ M := mul4 _ _ _ _ _ _ _ _ hC0.le nn_Ng hCq.le nn_pin60 hC0_b e_Ng hCq_b e_pin60 (by omega)
    have g2 : C0 * Nburn.eval a ≤ M := mul2 _ _ _ _ hC0.le nn_burn hC0_b e_burn (by omega)
    have g3 : C0 ≤ M := b_C0.trans (by simpa only [pow_one, pow_zero, mul_one] using hmon' (k := 1) (d := 0) (by omega) (by omega))
    have g4a : C0 * Npair.eval a ≤ M := mul2 _ _ _ _ hC0.le nn_pair hC0_b e_pair (by omega)
    have g4b : C0 * Cy ≤ M := mul2 _ _ _ _ hC0.le hCy.le hC0_b hCy_b (by omega)
    have g5 : C0 * C_q * Nrows.eval a ≤ M := mul3 _ _ _ _ _ _ hC0.le hCq.le nn_rows hC0_b hCq_b e_rows (by omega)
    have g6 : C0 * Ng.eval a * Npair.eval a ≤ M := mul3 _ _ _ _ _ _ hC0.le nn_Ng nn_pair hC0_b e_Ng e_pair (by omega)
    have g7a : C0 * (a * Ng.eval a * Ng.eval a * Npair.eval a) ≤ M := by
      have m1 := mul_le_mul hC0_b ha_b ha0.le (by positivity)
      have m2 := mul_le_mul m1 e_Ng nn_Ng (by positivity)
      have m3 := mul_le_mul m2 e_Ng nn_Ng (by positivity)
      have m4 := mul_le_mul m3 e_pair nn_pair (by positivity)
      calc C0 * (a * Ng.eval a * Ng.eval a * Npair.eval a)
          ≤ Bo ^ 5 * a ^ (1 + Ng.deg + Ng.deg + Npair.deg) := by
            simp only [pow_zero, mul_one, pow_one] at m4
            rw [pow_add, pow_add, pow_add, pow_one]
            linarith only [m4, show Bo * (Bo * a) * (Bo * a ^ Ng.deg) * (Bo * a ^ Ng.deg) * (Bo * a ^ Npair.deg) =
              Bo ^ 5 * (a * a ^ Ng.deg * a ^ Ng.deg * a ^ Npair.deg) by ring]
        _ ≤ M := hmon' (by omega) (by omega)
    have g7b : C0 * Ng.eval a * Ng.eval a * Npair.eval a ≤ M := mul4 _ _ _ _ _ _ _ _ hC0.le nn_Ng nn_Ng nn_pair hC0_b e_Ng e_Ng e_pair (by omega)
    have g9 : Nfast.eval a ≤ M := p_le Nfast e_fast (by omega)
    have hsplit := (uc8_forcing_alg_split (Nres.eval a) (Nburn.eval a) (Nprof.eval a) (Npin6.eval a)
      (Npin60.eval a) (Npin.eval a) (NE3.eval a) (Nfast.eval a) (Nrows.eval a) (Npair.eval a)
      (Ng.eval a) C0 Cy C_q a).2
    linarith only [hsplit, g1a, g1b, g2, g3, g4a, g4b, g5, g6, g7a, g7b, g9, h1_le_M]

end Forcing

end ThermoBlowup.Dyn.VIIB
