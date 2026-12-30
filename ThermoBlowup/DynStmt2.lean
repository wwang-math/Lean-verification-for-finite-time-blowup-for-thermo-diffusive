/-
Copyright (c) 2026. All rights reserved.

# Track D (D1, Part B): Dynamic setting, spectral/augmented operators, tubes, and the 4-parameter family

This file completes Deliverable D1 of Track D (namespace `ThermoBlowup.Dyn`), building on
`DynStmt1.lean`, the shared Round 10 operator-level definitions in `R10Defs.lean` (`Y₀` norm,
normalized pin `ℓ`, filtered outputs `(k_z, W_z, v_z)`, `y0C2Norm`, `PreparedLow`),
`SemigroupAug.lean` (`augOp`, `augmented_isSectorial_nonEig`, `Sectorial.semigroup`),
`ColdRawFamily.lean`, `Stability.lean`, and `Brouwer.lean`:

* Operator-level coupled profile, five-mode spectral data, artificial operator `𝒜`, frozen
  augmented operator `B_s = augOp`, split kernel `𝖪_s`, causal kernel `e^{B_s t} P_s^-`, and
  `ProfileFamily` across `[βmin, ∞)` (paper lines 8925–8975, 25342–25347, 26011–26146).
* Chart state `y = (β, K, h, k, τ)`, derived chart scalars `(q, Θ, B, 𝒲, 𝒲̇, λ, A, b, e, ε, y_h)`,
  raw/cut/filtered/augmented fields `(Z, V, U, q_i, R, W, 𝔞_1, 𝔞_2, 𝔷_f)`, gauge defect `G(y)`
  (`rc9:G`), phase derivative `∂_h G` (`rc9:dhG`), chart velocities `(Φ_β, Φ_K, Φ_k, Φ_τ)`,
  time-dependent trajectory data, integrating factor `J(s)`, and exact source terms (`𝒩_exp`,
  `𝒩_V`, `𝒢_U`, `H^♮`, `𝔉_s`, `𝔥`, `𝔥^0`).
* Standing conditional inputs `(H1)–(H3)` (`fimiv7:standing`), profile hypotheses `(H1)–(H9)`
  (`uc8:profile`, `uc8:central`), qualitative hypotheses `(Q)/(Q')`, nonlinear inputs `(N1)–(N5)`,
  coarse tube `(T1)–(T6)` (`fimiv7:tube`), sharpened tube `uc8:tube` + `(T9)`, tube inputs
  `(TI1)–(TI3)` (`rc9:regional`), negligible fields (`uc8:negligible`), initial form `(I0)`
  (`uc8:I0`).
* Four-parameter family `D(α)` (`uc8:family`, `rc9:datum`), parameter range (`rc9:ranges`),
  ordered shooting constants `(0)–(vi)` (`rc9:mainsec`), shooting coordinates `Y` (`uc8:theta`)
  and normalized tube functional `φ` encoding `(P1)–(P4)` as `φ ≤ 1`.
-/
import ThermoBlowup.DynStmt1
import ThermoBlowup.R10Defs
import ThermoBlowup.SemigroupAug
import ThermoBlowup.Brouwer
import ThermoBlowup.Stability
import ThermoBlowup.ColdRawFamily

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### Operator-level coupled linearization, five modes, and frozen augmented semigroup -/

/-- The weighted Gaussian Hilbert space `X = L²((0, ∞), e^{-ax²/2} dx)` over `ℂ`. -/
noncomputable abbrev HSpace (a : ℝ) := Lp ℂ 2 (ouMeasure a)

/-- The product Hilbert space `X² = X × X` over `ℂ`. -/
noncomputable abbrev H2Space (a : ℝ) := HSpace a × HSpace a

/-- The augmented Hilbert space `X² × ℂ` on which `B_s = augOp` acts (paper line 26027). -/
noncomputable abbrev AugSpace (a : ℝ) := H2Space a × ℂ

/-- The three unstable modes `{1, 2, f}` of `𝓛_β` and `B_s` (paper line 26032). -/
def unstableModes : Finset ModeIdx := {.frame1, .frame2, .fast}

/-- The two central modes `{s, amp}` of `𝓛_β` (paper line 25343). -/
def centralModes : Finset ModeIdx := {.weak, .amp}

/-- The four selected modes `{1, 2, f, amp}` of the four-parameter family (paper line 28969). -/
def selectedModes : Finset ModeIdx := {.frame1, .frame2, .fast, .amp}

/-- The coupled linearization `𝓛 = coupledLin` attached to a `CoupledProfile` at `(a, ν)`. -/
noncomputable def profileLinOp {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (prof : CoupledProfile) :
    (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] H2Space a :=
  coupledLin ha hν1 hν2 prof.Vm prof.Bm
    (prof.Cm (ν := ν) (by linarith)) (prof.Rm (ν := ν) (by linarith))

/-- Scalar & profile-function component of `ProfileCoupledData` (free of `Lp` so structure kernel
checking is instant). -/
structure ProfileBase (ν β a : ℝ) : Type where
  ha_eq : a = refA ν β
  ha : 0 < a
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  prof : CoupledProfile
  hE_eq : prof.E = profE canonK canonK' β ν (mZero canonK canonK' β ν)
  hF_eq : prof.F = fun x =>
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)
  hμ_eq : prof.μ = refMu ν β

/-- Abstract global compact resolvent package for an unbounded linear operator `T : D →ₗ[ℂ] E` on
a Banach space `E`. Parameterizing by `E` avoids unfolding `Lp` in structure positivity checks. -/
structure ResolventData (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ E) (T : D →ₗ[ℂ] E) : Type where
  res : ℂ → (E →L[ℂ] E)
  hres : IsResolventOn T (nonEig T) res
  hres_diff : DifferentiableOn ℂ res (nonEig T)
  hres_open : IsOpen (nonEig T)
  hres_cpt : ∀ z, IsCompactOperator (res z)

/-- Coupled profile and global compact resolvent data of `𝓛_β = coupledLin` at `(ν, β)` with
parameter `a = refA ν β`. -/
noncomputable def ProfileCoupledData (ν β a : ℝ) : Type :=
  Σ base : ProfileBase ν β a,
    ResolventData (H2Space a) ((ouDomain base.ha).prod (ouDomain base.ha))
      (profileLinOp base.ha base.hν1 base.hν2 base.prof)

namespace ProfileCoupledData

variable {ν β a : ℝ} (D : ProfileCoupledData ν β a)

lemma ha_eq (D : ProfileCoupledData ν β a) : a = refA ν β := D.1.ha_eq
lemma ha (D : ProfileCoupledData ν β a) : 0 < a := D.1.ha
lemma hν1 (D : ProfileCoupledData ν β a) : 1 / 2 ≤ ν := D.1.hν1
lemma hν2 (D : ProfileCoupledData ν β a) : ν ≤ 1 := D.1.hν2
def prof (D : ProfileCoupledData ν β a) : CoupledProfile := D.1.prof
lemma hE_eq (D : ProfileCoupledData ν β a) :
    D.prof.E = profE canonK canonK' β ν (mZero canonK canonK' β ν) := D.1.hE_eq
lemma hF_eq (D : ProfileCoupledData ν β a) : D.prof.F = fun x =>
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := D.1.hF_eq
lemma hμ_eq (D : ProfileCoupledData ν β a) : D.prof.μ = refMu ν β := D.1.hμ_eq

/-- The linear operator `𝓛_β = coupledLin` of a `ProfileCoupledData`. -/
noncomputable abbrev linOp (D : ProfileCoupledData ν β a) :
    (ouDomain D.ha).prod (ouDomain D.ha) →ₗ[ℂ] H2Space a :=
  profileLinOp D.ha D.hν1 D.hν2 D.prof

/-- The global holomorphic compact resolvent `R(z) = (z - 𝓛_β)⁻¹` on `nonEig 𝓛_β`. -/
noncomputable def res (D : ProfileCoupledData ν β a) : ℂ → (H2Space a →L[ℂ] H2Space a) := D.2.res

lemma hres (D : ProfileCoupledData ν β a) : IsResolventOn D.linOp (nonEig D.linOp) D.res := D.2.hres
lemma hres_diff (D : ProfileCoupledData ν β a) :
    DifferentiableOn ℂ D.res (nonEig D.linOp) := D.2.hres_diff
lemma hres_open (D : ProfileCoupledData ν β a) : IsOpen (nonEig D.linOp) := D.2.hres_open
lemma hres_cpt (D : ProfileCoupledData ν β a) : ∀ z, IsCompactOperator (D.res z) := D.2.hres_cpt

end ProfileCoupledData

/-- Real-valued normalized pin `ℓ(u, v) = pinRaw wPin P v / pinNormDenom wPin P w'` for real
functions `(u, v)` at profile `(ν, β)`, reusing `HighCoeffStated.pinRaw` and
`R10.pinNormDenom` (paper lines 4264–4266, 25343). -/
noncomputable def pinFnAt (wPin : ℝ → ℝ) (ν β : ℝ) (_u v : ℝ → ℝ) : ℝ :=
  pinRaw wPin (refP ν β) v / R10.pinNormDenom wPin (refP ν β) (profW' ν β)

/-- The reference scaling column `F_a = (-x f', -x w' - 2)` in `X²` via `R10.refCol`
(paper line 25315). -/
noncomputable def refColAt (ν β a : ℝ) : H2Space a :=
  R10.refCol a (profF' ν β) (profW' ν β)

/-- Abstract five-mode spectral and augmented-semigroup package over a complex Banach space `E`
and its augmented space `E × ℂ`. -/
structure FiveModeDataOn (a : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (Dom : Submodule ℂ E) (T : Dom →ₗ[ℂ] E) (res : ℂ → E →L[ℂ] E)
    (DomB : Submodule ℂ (E × ℂ)) (TB : ℝ → DomB →ₗ[ℂ] (E × ℂ))
    (ellFn : E → ℂ) (evalU0 : E → ℝ) (isRealFn : E → Prop) : Type where
  /-- The five simple real eigenvalues `λ_s, λ_amp, λ_1, λ_2, λ_f`. -/
  eig : ModeIdx → ℝ
  /-- Radii of isolating eigenvalue-free Riesz circles centered at `eig i`. -/
  rad : ModeIdx → ℝ
  hrad_pos : ∀ i, 0 < rad i
  hcirc : ∀ i, Metric.sphere (eig i : ℂ) (rad i) ⊆ nonEig T
  hdisj : ∀ i j, i ≠ j → rad i + rad j < |eig i - eig j|
  /-- Central Riesz circle `C(0, r₀)` enclosing `λ_s` and `λ_amp` and no other spectrum of `T`. -/
  centralRad : ℝ
  hcentralRad_pos : 0 < centralRad
  hcentralCirc : Metric.sphere (0 : ℂ) centralRad ⊆ nonEig T
  hcentral_in : ∀ i ∈ centralModes, |eig i| < centralRad
  hcentral_out : ∀ i ∈ unstableModes, centralRad < |eig i|
  hcentral_split : rieszP res 0 centralRad =
    rieszP res (eig .weak : ℂ) (rad .weak) + rieszP res (eig .amp : ℂ) (rad .amp)
  /-- No other spectrum of `T` lies in `Re z ≥ -a / 32`. -/
  hspec_only : ∀ (u : Dom) (z : ℂ), (u : E) ≠ 0 → T u = z • (u : E) →
    -(a / 32) ≤ z.re → ∃ i : ModeIdx, z = (eig i : ℂ)
  /-- Normalized eigenvectors `φ_i ∈ Dom`. -/
  phi : ModeIdx → Dom
  hphi_eig : ∀ i, T (phi i) = (eig i : ℂ) • (phi i : E)
  /-- Biorthogonal left eigenrows `ψ_i : E →L[ℂ] ℂ`. -/
  psi : ModeIdx → (E →L[ℂ] ℂ)
  hpsi_riesz : ∀ i U, rieszP res (eig i : ℂ) (rad i) U = psi i U • (phi i : E)
  hbiorth : ∀ i j, psi i (phi j : E) = if i = j then 1 else 0
  /-- Normalizations: `‖φ_s‖ = 1`, `φ_{amp,u}(0) = 1`, `ℓ φ_1 = ℓ φ_2 = 1`, `‖φ_f‖ = 1`. -/
  hnorm_weak : ‖(phi .weak : E)‖ = 1
  hnorm_amp : evalU0 (phi .amp : E) = 1
  hnorm_frame1 : (ellFn (phi .frame1 : E)).re = 1
  hnorm_frame2 : (ellFn (phi .frame2 : E)).re = 1
  hnorm_fast : ‖(phi .fast : E)‖ = 1
  /-- Realness of the eigenfunctions. -/
  hphi_real : ∀ i, isRealFn (phi i : E)
  /-- Sign of the eigenvalues: `λ_s < 0` and `λ_1, λ_2, λ_f > 0`. -/
  heig_weak_neg : eig .weak < 0
  heig_pos : ∀ i ∈ unstableModes, 0 < eig i
  /-- Sectorial resolvent data `(RB, ωB, θB, MB)` for `B_s = TB centralRad`. -/
  resB : ℂ → ((E × ℂ) →L[ℂ] (E × ℂ))
  ωB : ℝ
  θB : ℝ
  MB : ℝ
  hresB : Sectorial.IsSectorial (TB centralRad) (nonEig (TB centralRad)) resB ωB θB MB

/-- The five-mode spectral and augmented-semigroup package at profile `(ν, β)` with `a = refA ν β`
(`frozenallv4:five`, `fimiv7:spectral`, `SemigroupAug.augmented_isSectorial_nonEig`,
paper lines 8925–8975, 25342–25347, 26011–26146, 29703).

Every mode's eigenvalue, Riesz projection `rieszP D.res`, normalized eigenvector `φ_i`,
biorthogonal row `ψ_i`, artificial operator `𝒜 = artificialLin`, frozen augmented operator
`B_s = SemigroupReal.augOp`, and analytic semigroup `Sectorial.semigroup` is pinned directly
to the realized operators of the project. -/
noncomputable def FiveModeData (ν β a : ℝ) (wPin : ℝ → ℝ) (D : ProfileCoupledData ν β a) : Type :=
  Σ' (hP_pos : 0 < refP ν β) (hwPin : IsPinWeight wPin)
     (hFa_dom : refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha)),
    FiveModeDataOn a (H2Space a) ((ouDomain D.ha).prod (ouDomain D.ha)) D.linOp D.res
      (SemigroupReal.augDom D.ha)
      (fun r₀ => SemigroupReal.augOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
        (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
        D.res 0 r₀ (a : ℂ)
        (R10.pinCLM a wPin (refP ν β) (profW' ν β) hP_pos hwPin.1.continuous hwPin.2.1)
        ⟨refColAt ν β a, hFa_dom⟩ (refP ν β : ℂ))
      (R10.pinX D.ha wPin (refP ν β) (profW' ν β))
      (fun u => (ouRep D.ha u.1 0).re)
      (fun u => ∀ x, 0 ≤ x → (ouRep D.ha u.1 x).im = 0 ∧ (ouRep D.ha u.2 x).im = 0)

namespace FiveModeData

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma hP_pos (S : FiveModeData ν β a wPin D) : 0 < refP ν β := S.1
lemma hwPin (S : FiveModeData ν β a wPin D) : IsPinWeight wPin := S.2.1
lemma hFa_dom (S : FiveModeData ν β a wPin D) :
    refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha) := S.2.2.1
def eig (S : FiveModeData ν β a wPin D) : ModeIdx → ℝ := S.2.2.2.eig
def rad (S : FiveModeData ν β a wPin D) : ModeIdx → ℝ := S.2.2.2.rad
lemma hrad_pos (S : FiveModeData ν β a wPin D) : ∀ i, 0 < S.rad i := S.2.2.2.hrad_pos
lemma hcirc (S : FiveModeData ν β a wPin D) :
    ∀ i, Metric.sphere (S.eig i : ℂ) (S.rad i) ⊆ nonEig D.linOp := S.2.2.2.hcirc
lemma hdisj (S : FiveModeData ν β a wPin D) :
    ∀ i j, i ≠ j → S.rad i + S.rad j < |S.eig i - S.eig j| := S.2.2.2.hdisj
def centralRad (S : FiveModeData ν β a wPin D) : ℝ := S.2.2.2.centralRad
lemma hcentralRad_pos (S : FiveModeData ν β a wPin D) : 0 < S.centralRad := S.2.2.2.hcentralRad_pos
lemma hcentralCirc (S : FiveModeData ν β a wPin D) :
    Metric.sphere (0 : ℂ) S.centralRad ⊆ nonEig D.linOp := S.2.2.2.hcentralCirc
lemma hcentral_in (S : FiveModeData ν β a wPin D) :
    ∀ i ∈ centralModes, |S.eig i| < S.centralRad := S.2.2.2.hcentral_in
lemma hcentral_out (S : FiveModeData ν β a wPin D) :
    ∀ i ∈ unstableModes, S.centralRad < |S.eig i| := S.2.2.2.hcentral_out
lemma hcentral_split (S : FiveModeData ν β a wPin D) : rieszP D.res 0 S.centralRad =
    rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) + rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) :=
  S.2.2.2.hcentral_split
lemma hspec_only (S : FiveModeData ν β a wPin D) :
    ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (z : ℂ),
    (u : H2Space a) ≠ 0 → D.linOp u = z • (u : H2Space a) →
    -(a / 32) ≤ z.re → ∃ i : ModeIdx, z = (S.eig i : ℂ) := S.2.2.2.hspec_only
noncomputable def phi (S : FiveModeData ν β a wPin D) :
    ModeIdx → (ouDomain D.ha).prod (ouDomain D.ha) := S.2.2.2.phi
lemma hphi_eig (S : FiveModeData ν β a wPin D) :
    ∀ i, D.linOp (S.phi i) = (S.eig i : ℂ) • (S.phi i : H2Space a) := S.2.2.2.hphi_eig
noncomputable def psi (S : FiveModeData ν β a wPin D) : ModeIdx → (H2Space a →L[ℂ] ℂ) := S.2.2.2.psi
lemma hpsi_riesz (S : FiveModeData ν β a wPin D) : ∀ i U, rieszP D.res (S.eig i : ℂ) (S.rad i) U =
    S.psi i U • (S.phi i : H2Space a) := S.2.2.2.hpsi_riesz
lemma hbiorth (S : FiveModeData ν β a wPin D) :
    ∀ i j, S.psi i (S.phi j : H2Space a) = if i = j then 1 else 0 := S.2.2.2.hbiorth
lemma hnorm_weak (S : FiveModeData ν β a wPin D) : ‖(S.phi .weak : H2Space a)‖ = 1 := S.2.2.2.hnorm_weak
lemma hnorm_amp (S : FiveModeData ν β a wPin D) :
    (ouRep D.ha (S.phi .amp : H2Space a).1 0).re = 1 := S.2.2.2.hnorm_amp
lemma hnorm_frame1 (S : FiveModeData ν β a wPin D) :
    (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .frame1 : H2Space a)).re = 1 :=
  S.2.2.2.hnorm_frame1
lemma hnorm_frame2 (S : FiveModeData ν β a wPin D) :
    (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .frame2 : H2Space a)).re = 1 :=
  S.2.2.2.hnorm_frame2
lemma hnorm_fast (S : FiveModeData ν β a wPin D) : ‖(S.phi .fast : H2Space a)‖ = 1 := S.2.2.2.hnorm_fast
lemma hphi_real (S : FiveModeData ν β a wPin D) : ∀ i x, 0 ≤ x →
    (ouRep D.ha (S.phi i : H2Space a).1 x).im = 0 ∧ (ouRep D.ha (S.phi i : H2Space a).2 x).im = 0 :=
  S.2.2.2.hphi_real
lemma heig_weak_neg (S : FiveModeData ν β a wPin D) : S.eig .weak < 0 := S.2.2.2.heig_weak_neg
lemma heig_pos (S : FiveModeData ν β a wPin D) : ∀ i ∈ unstableModes, 0 < S.eig i := S.2.2.2.heig_pos
noncomputable def resB (S : FiveModeData ν β a wPin D) :
    ℂ → (AugSpace a →L[ℂ] AugSpace a) := S.2.2.2.resB
def ωB (S : FiveModeData ν β a wPin D) : ℝ := S.2.2.2.ωB
def θB (S : FiveModeData ν β a wPin D) : ℝ := S.2.2.2.θB
def MB (S : FiveModeData ν β a wPin D) : ℝ := S.2.2.2.MB

variable (S : FiveModeData ν β a wPin D)

/-- The continuous linear pin functional `ℓ : X² →L[ℂ] ℂ` from `R10.pinCLM`. -/
noncomputable def ellCLM : H2Space a →L[ℂ] ℂ :=
  R10.pinCLM a wPin (refP ν β) (profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1

/-- The artificial operator `𝒜 = 𝓛 Q - a Π` (`artificialLin`, paper line 25345). -/
noncomputable def artOp : (ouDomain D.ha).prod (ouDomain D.ha) →ₗ[ℂ] H2Space a :=
  SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ)

/-- The realized frozen augmented operator `B_s = SemigroupReal.augOp` (`fimiv7:Bs`,
paper line 26013). -/
noncomputable def augLinOp : SemigroupReal.augDom D.ha →ₗ[ℂ] AugSpace a :=
  SemigroupReal.augOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.res 0 S.centralRad (a : ℂ) S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (refP ν β : ℂ)

lemma hresB : Sectorial.IsSectorial S.augLinOp (nonEig S.augLinOp) S.resB S.ωB S.θB S.MB :=
  S.2.2.2.hresB

/-- The analytic semigroup `e^{t B_s}` on `X² × ℂ` (paper line 26140, `Sectorial.semigroup`). -/
noncomputable def augSemigroup (t : ℝ) : AugSpace a →L[ℂ] AugSpace a :=
  Sectorial.semigroup S.resB S.ωB S.θB t

/-- Even real-valued fuel component of `φ_i(x)`. -/
noncomputable def phiU (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRep D.ha (S.phi i : H2Space a).1 |x|).re

/-- Even real-valued temperature component of `φ_i(x)`. -/
noncomputable def phiV (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRep D.ha (S.phi i : H2Space a).2 |x|).re

/-- Pin value `c_i = ℓ φ_i` via `R10.pinX` (paper line 25344). -/
noncomputable def pinCoeff (i : ModeIdx) : ℝ :=
  (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a)).re

/-- Fuel component of the pinned column `χ_i = φ_i - c_i F_a` (paper line 25344). -/
noncomputable def chiU (i : ModeIdx) (x : ℝ) : ℝ :=
  S.phiU i x - S.pinCoeff i * refFaU ν β x

/-- Temperature component of the pinned column `χ_i = φ_i - c_i F_a` (paper line 25344). -/
noncomputable def chiV (i : ModeIdx) (x : ℝ) : ℝ :=
  S.phiV i x - S.pinCoeff i * refFaV ν β x

/-- Pinned column `χ_i = Q_p φ_i = φ_i - (ℓ φ_i) F_a` in `X²` via `R10.pinProj`. -/
noncomputable def chiX2 (i : ModeIdx) : H2Space a :=
  R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) (S.phi i : H2Space a)

/-- The central Riesz projection `Π = Π_s + Π_amp` on `X²` (paper line 25344). -/
noncomputable def projCentral : H2Space a →L[ℂ] H2Space a :=
  rieszP D.res 0 S.centralRad

/-- The complementary projection `Q = I - Π` on `X²` (paper line 25345). -/
noncomputable def projComp : H2Space a →L[ℂ] H2Space a :=
  ContinuousLinearMap.id ℂ (H2Space a) - S.projCentral

/-- The pin-central row `σ = c_s ψ_s + c_amp ψ_amp` on `X²` (paper line 25851). -/
noncomputable def sigmaRow : H2Space a →L[ℂ] ℂ :=
  ((S.pinCoeff .weak : ℝ) : ℂ) • S.psi .weak +
    ((S.pinCoeff .amp : ℝ) : ℂ) • S.psi .amp

/-- The real pairing `ψ_i(u, v)` evaluated on real functions via `R10.toLpOU`. -/
noncomputable def psiFn (i : ModeIdx) (u v : ℝ → ℝ) : ℝ :=
  (S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re

/-- The real pairing `σ(u, v) = c_s ψ_s(u, v) + c_amp ψ_amp(u, v)` (paper line 25851). -/
noncomputable def sigmaFn (u v : ℝ → ℝ) : ℝ :=
  S.pinCoeff .weak * S.psiFn .weak u v + S.pinCoeff .amp * S.psiFn .amp u v

/-- The gauge denominator `δ_G = 1 - σ(F_a)` (paper line 25853). -/
noncomputable def deltaG : ℝ := 1 - S.sigmaFn (refFaU ν β) (refFaV ν β)

/-- The augmented filter weight `k_j = P c_j / (λ_j + P)` (paper line 26040). -/
noncomputable def kMode (j : ModeIdx) : ℝ :=
  refP ν β * S.pinCoeff j / (S.eig j + refP ν β)

/-- The augmented right eigenvector `Φ_j = (φ_j - k_j F_a, k_j) ∈ X² × ℂ` (paper line 26040). -/
noncomputable def PhiAug (j : ModeIdx) : AugSpace a :=
  ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a, (S.kMode j : ℂ))

/-- The augmented left eigenrow `Ψ_j(W, k) = ψ_j(W + k F_a)` on `X² × ℂ` (paper line 26041). -/
noncomputable def PsiAug (j : ModeIdx) : AugSpace a →L[ℂ] ℂ :=
  (S.psi j).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
    (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a))

/-- The unstable projection `P_s^+ = ∑_{j ∈ {1,2,f}} Φ_j Ψ_j` on `X² × ℂ` (paper line 26047). -/
noncomputable def projUnstable : AugSpace a →L[ℂ] AugSpace a :=
  ∑ j ∈ unstableModes, (S.PsiAug j).smulRight (S.PhiAug j)

/-- The stable projection `P_s^- = I - P_s^+` on `X² × ℂ` (paper line 26048). -/
noncomputable def projStable : AugSpace a →L[ℂ] AugSpace a :=
  ContinuousLinearMap.id ℂ (AugSpace a) - S.projUnstable

/-- The split kernel `𝖪_s(t) = e^{B_s t} P_s^- 1_{t > 0} - ∑_j e^{λ_j t} Φ_j Ψ_j 1_{t < 0}`
(`fimiv7:kernel`, paper line 26145). -/
noncomputable def splitKernel (t : ℝ) (x : AugSpace a) : AugSpace a :=
  if 0 < t then
    S.augSemigroup t (S.projStable x)
  else if t < 0 then
    -(∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j x • S.PhiAug j))
  else 0

/-- The causal stable kernel `e^{B_s t} P_s^- 1_{t > 0}` (Proposition `ct17:causal`,
equation `uc8:forwardrep`, paper lines 28245, 28687). -/
noncomputable def causalKernel (t : ℝ) (x : AugSpace a) : AugSpace a :=
  if 0 < t then S.augSemigroup t (S.projStable x) else 0

/-- The reduced inverse `S_j = (λ_j - 𝓛_β)⁻¹ (I - Π_j)` for a mode `j` on `X²`
(`uc8:Sj`, paper line 27496), defined via the Riesz contour `(2πi)⁻¹ ∮_{C_j} (λ_j - z)⁻¹ R(z) dz`
on `(I - Π_j) X²`. -/
noncomputable def modeRedInv (j : ModeIdx) : H2Space a →L[ℂ] H2Space a :=
  -((2 * Real.pi * Complex.I)⁻¹ •
    cInt D.res (fun z => (z - (S.eig j : ℂ))⁻¹) (S.eig j : ℂ) (S.rad j))

end FiveModeData

/-- A coherent family of coupled operators, five-mode spectral packages, and augmented semigroups
over `[βmin, ∞)` for a fixed admissible diffusivity `ν` and pin weight `wPin`
(provided by `frozenallv4:five`, `SemigroupAug.augmented_isSectorial_nonEig`, and `rc9:reg`). -/
noncomputable def ProfileFamily (ν : ℝ) (wPin : ℝ → ℝ) (βmin : ℝ) : Type :=
  Σ' (_hβmin : 1 < βmin) (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1) (_hwPin : IsPinWeight wPin),
    ∀ β, βmin ≤ β →
      Σ D : ProfileCoupledData ν β (refA ν β), FiveModeData ν β (refA ν β) wPin D

namespace ProfileFamily

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

lemma hβmin (PF : ProfileFamily ν wPin βmin) : 1 < βmin := PF.1
lemma hν1 (PF : ProfileFamily ν wPin βmin) : 1 / 2 ≤ ν := PF.2.1
lemma hν2 (PF : ProfileFamily ν wPin βmin) : ν < 1 := PF.2.2.1
lemma hwPin (PF : ProfileFamily ν wPin βmin) : IsPinWeight wPin := PF.2.2.2.1

noncomputable def coupled (PF : ProfileFamily ν wPin βmin) (β : ℝ) (hβ : βmin ≤ β) :
    ProfileCoupledData ν β (refA ν β) :=
  (PF.2.2.2.2 β hβ).1

noncomputable def five (PF : ProfileFamily ν wPin βmin) (β : ℝ) (hβ : βmin ≤ β) :
    FiveModeData ν β (refA ν β) wPin (PF.coupled β hβ) :=
  (PF.2.2.2.2 β hβ).2

end ProfileFamily

/-! ### Chart state, physical fields, raw/cut/filtered/augmented decompositions, and velocities -/

/-- A point `y = (β, K, h, k, τ)` in the chart state space `𝒰_θ` (paper line 30232). -/
structure ChartState where
  β : ℝ
  K : ℝ
  h : ℝ
  k : ℝ
  τ : ℝ

namespace ChartState

/-- Fuel-temperature conversion factor `q = β / K` (paper line 30235). -/
noncomputable def q (y : ChartState) : ℝ := y.β / y.K

/-- Reference temperature amplitude `Θ = (β / (ρ K))^{1 / (ρ - 1)}` (paper line 30236). -/
noncomputable def Theta (ρ : ℕ) (y : ChartState) : ℝ :=
  (y.β / ((ρ : ℝ) * y.K)) ^ (1 / ((ρ : ℝ) - 1))

/-- Exponent `B = (β / (ρ K))^p = Θ^ρ` reusing `Chart.chartB` (paper line 30236). -/
noncomputable def B (ρ : ℕ) (y : ChartState) : ℝ := chartB ρ y.β y.K

/-- Phase factor `A = e^{2h}` (paper line 30237). -/
noncomputable def A (y : ChartState) : ℝ := Real.exp (2 * y.h)

/-- Phase offset `b = (A - 1) / 2` (paper line 30237). -/
noncomputable def b (y : ChartState) : ℝ := (Real.exp (2 * y.h) - 1) / 2

/-- Spatial scale `λ = exp((𝒲(β) - B) / 2 + h)` (paper line 30237). -/
noncomputable def lam (ρ : ℕ) (y : ChartState) : ℝ :=
  Real.exp ((calW y.β - chartB ρ y.β y.K) / 2 + y.h)

/-- Shifted anchor `𝒲_h = 𝒲(β) + 2h` (paper line 20971). -/
noncomputable def Wh (y : ChartState) : ℝ := calW y.β + 2 * y.h

/-- Reference drift `a = a(β)` at `y`. -/
noncomputable def a (ν : ℝ) (y : ChartState) : ℝ := refA ν y.β

/-- Reference fuel constant `μ = μ(β)` at `y`. -/
noncomputable def mu (ν : ℝ) (y : ChartState) : ℝ := refMu ν y.β

/-- Reference scale `P = P_b(β) = P_*(a(β))` at `y`. -/
noncomputable def P (ν : ℝ) (y : ChartState) : ℝ := refP ν y.β

/-- Chart speed `e = A (2a - p B μ) / (p B - 𝒲̇)` reusing `Chart.chartSpeed`
(paper line 30250). -/
noncomputable def speedE (ν : ℝ) (ρ : ℕ) (y : ChartState) : ℝ :=
  chartSpeed y.A (y.a ν) (pExp ρ * y.B ρ) (y.mu ν) (calWdot y.β)

/-- Effective growth rate `ε = e + A μ` (paper line 25303). -/
noncomputable def eps (ν : ℝ) (ρ : ℕ) (y : ChartState) : ℝ :=
  y.speedE ν ρ + y.A * y.mu ν

/-- Shifted thermal profile `y_h(x) = w_{0,β}(x) - 𝒲(β) - 2h` (paper line 20971). -/
noncomputable def yh (ν : ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  profW ν y.β x - y.Wh

/-- Scaled cutoff radius `Ξ = R / λ` (paper line 24217). -/
noncomputable def Xi (ρ : ℕ) (R : ℝ) (y : ChartState) : ℝ := R / y.lam ρ

/-- The raw fuel perturbation `Z_u(x) = (q / L) F(τ, λ x) - f_β(x)` (`L = ν⁻¹`, so `q / L = q ν`,
paper line 30239). -/
noncomputable def rawZu (ν : ℝ) (ρ : ℕ) (F : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  y.q * ν * F y.τ (y.lam ρ * x) - profF ν y.β x

/-- The raw temperature perturbation `Z_v(x) = q (T(τ, λ x) - Θ) - w_{0,β}(x) + 𝒲(β) + 2h`
(paper line 30240). -/
noncomputable def rawZv (ν : ℝ) (ρ : ℕ) (T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  y.q * (T y.τ (y.lam ρ * x) - y.Theta ρ) - profW ν y.β x + y.Wh

/-- Full scaled fuel `𝓕(x) = f_β(x) + Z_u(x) = (q / L) F(τ, λ x)` (paper line 21000). -/
noncomputable def fullFuel (ν : ℝ) (ρ : ℕ) (F : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  y.q * ν * F y.τ (y.lam ρ * x)

/-- Cut-off raw field `V = (V_u, V_v) = χ(λ x) Z(x)` (paper line 30241). -/
noncomputable def cutVu (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  χ (y.lam ρ * x) * y.rawZu ν ρ F x

noncomputable def cutVv (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  χ (y.lam ρ * x) * y.rawZv ν ρ T x

/-- Augmented shifted field `U = V + b F_a` (paper line 30241). -/
noncomputable def augUu (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  y.cutVu ν ρ χ F x + y.b * refFaU ν y.β x

noncomputable def augUv (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  y.cutVv ν ρ χ T x + y.b * refFaV ν y.β x

/-- Modal coefficient `q_i = ψ_i(U)` at state `y` (paper line 25827). -/
noncomputable def modeQ {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (i : ModeIdx) : ℝ :=
  (PF.five y.β hβ).psiFn i (y.augUu ν ρ χ F) (y.augUv ν ρ χ T)

/-- Projected field `R = Q U = U - q_s φ_s - q_amp φ_amp` (paper line 30241). -/
noncomputable def remRu {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (x : ℝ) : ℝ :=
  y.augUu ν ρ χ F x -
    y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).phiU .weak x -
    y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).phiU .amp x

noncomputable def remRv {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (x : ℝ) : ℝ :=
  y.augUv ν ρ χ T x -
    y.modeQ PF ρ χ F T hβ .weak * (PF.five y.β hβ).phiV .weak x -
    y.modeQ PF ρ χ F T hβ .amp * (PF.five y.β hβ).phiV .amp x

/-- Filtered field `W = R - k F_a` (paper line 30241). -/
noncomputable def filtWu {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (x : ℝ) : ℝ :=
  y.remRu PF ρ χ F T hβ x - y.k * refFaU ν y.β x

noncomputable def filtWv {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (x : ℝ) : ℝ :=
  y.remRv PF ρ χ F T hβ x - y.k * refFaV ν y.β x

/-- Frame shooting coordinates `𝔞_j = c_j ψ_j(R)` (`j ∈ {1, 2}`, paper lines 27684, 30378). -/
noncomputable def frameA {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) (j : ModeIdx) : ℝ :=
  (PF.five y.β hβ).pinCoeff j *
    (PF.five y.β hβ).psiFn j (y.remRu PF ρ χ F T hβ) (y.remRv PF ρ χ F T hβ)

/-- Fast shooting coordinate `𝔷_f = ψ_f(R)` (paper lines 27684, 30379). -/
noncomputable def fastZf {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) : ℝ :=
  (PF.five y.β hβ).psiFn .fast (y.remRu PF ρ χ F T hβ) (y.remRv PF ρ χ F T hβ)

/-- The gauge defect `d = G(y) = b - k - σ(U) = b - k - ℓ(Π U)` (`rc9:G`, paper line 30246). -/
noncomputable def gaugeG {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) : ℝ :=
  y.b - y.k - (PF.five y.β hβ).sigmaFn (y.augUu ν ρ χ F) (y.augUv ν ρ χ T)

/-- The phase derivative of the constraint
`∂_h G(y) = A + σ(D V) - 2 b σ(F_a) - σ((1 - χ(λ·)) F_a)` (`rc9:dhG`, paper line 30268). -/
noncomputable def dPhaseG {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) : ℝ :=
  let S := PF.five y.β hβ
  y.A + S.sigmaFn (dilOp (y.cutVu ν ρ χ F)) (dilOp (y.cutVv ν ρ χ T)) -
    2 * y.b * S.sigmaFn (refFaU ν y.β) (refFaV ν y.β) -
    S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
      (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)

/-- Chart velocity `Φ_β = β e` (paper line 30250). -/
noncomputable def phiBeta (ν : ℝ) (ρ : ℕ) (y : ChartState) : ℝ := y.β * y.speedE ν ρ

/-- Chart velocity `Φ_K = -A μ K` (paper line 30251). -/
noncomputable def phiK (ν : ℝ) (y : ChartState) : ℝ := -(y.A * y.mu ν * y.K)

/-- Chart velocity `Φ_k = P (ℓ R - k)` (paper line 30251). -/
noncomputable def phik {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β) : ℝ :=
  y.P ν * (pinFnAt wPin ν y.β (y.remRu PF ρ χ F T hβ) (y.remRv PF ρ χ F T hβ) - y.k)

/-- Chart velocity `Φ_τ = λ²` (paper line 30251). -/
noncomputable def phiTau (ρ : ℕ) (y : ChartState) : ℝ := (y.lam ρ) ^ 2

/-- Membership in the chart state open domain `𝒰_θ` for `K₀`, `β_ch`, and maximal physical
existence time `τ_max` (paper line 30232). -/
def memDomain (βch K₀ : ℝ) (τmax : EReal) (y : ChartState) : Prop :=
  βch < y.β ∧ K₀ / 4 < y.K ∧ y.K < 2 * K₀ ∧ -1 / 4 < y.h ∧ y.h < 1 / 4 ∧
    0 ≤ y.τ ∧ (y.τ : EReal) < τmax

end ChartState

/-! ### Nonlinearity, exact raw/cut/augmented sources, and trajectories on `[s₀, S]` -/

/-- The super-exponential law remainder `Q_B(z) = B ((1 + z / (ρ B))^ρ - 1) - z`
(paper line 25696, matching `ColdRaw.rawExp` and `HotFuelInitialFamily.hfQ`). -/
noncomputable def lawQB (ρ : ℕ) (B z : ℝ) : ℝ :=
  B * ((1 + z / ((ρ : ℝ) * B)) ^ ρ - 1) - z

/-- The burning density `h_χ = χ √E { (f + u) exp(v + Q_B(y_h + v)) - f - u - f v }`
(paper line 25620). -/
noncomputable def burnDensity (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  let f := profF ν y.β x
  let u := y.rawZu ν ρ F x
  let v := y.rawZv ν ρ T x
  let yh := y.yh ν x
  χ (y.lam ρ * x) * √(profEvalE ν y.β x) *
    ((f + u) * Real.exp (v + lawQB ρ (y.B ρ) (yh + v)) - f - u - f * v)

/-- The exponential reaction nonlinearity `𝒩_exp(V) = (-1, L) √E h_χ` (paper lines 25622, 25845). -/
noncomputable def nonlinExpU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  -(√(profEvalE ν y.β x) * burnDensity ν ρ χ F T y x)

noncomputable def nonlinExpV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (x : ℝ) : ℝ :=
  ν⁻¹ * √(profEvalE ν y.β x) * burnDensity ν ρ χ F T y x

/-- A chart trajectory `y : ℝ → ChartState` on an interval `[s₀, s₁]` (or `[s₀, s_max)`),
paired with its physical solution `(F, T)` and chart time derivatives. -/
structure ChartTraj where
  β : ℝ → ℝ
  K : ℝ → ℝ
  h : ℝ → ℝ
  k : ℝ → ℝ
  τ : ℝ → ℝ

namespace ChartTraj

/-- Evaluate the chart state `y(s) = (β(s), K(s), h(s), k(s), τ(s))` at time `s`. -/
def state (y : ChartTraj) (s : ℝ) : ChartState := ⟨y.β s, y.K s, y.h s, y.k s, y.τ s⟩

/-- Phase velocity `c(s) = 2 a(β(s)) b(s) - h'(s)` (paper line 25303). -/
noncomputable def cVel (ν : ℝ) (y : ChartTraj) (s : ℝ) : ℝ :=
  2 * refA ν (y.β s) * (y.state s).b - deriv y.h s

/-- Effective drift `a_eff(s) = a(β(s)) + c(s)` (paper line 25303). -/
noncomputable def aEff (ν : ℝ) (y : ChartTraj) (s : ℝ) : ℝ :=
  refA ν (y.β s) + y.cVel ν s

/-- Integrating factor `J(s) = exp(∫_{s₀}^s ε(t) dt)` solving `J(s₀) = 1`, `J'/J = ε`
(paper line 25976). -/
noncomputable def factorJ (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) : ℝ :=
  Real.exp (∫ t in s₀..s, (y.state t).eps ν ρ)

/-- The exact cutoff residual `ℐ_cut` of equation `cutresv6:residual` (paper lines 24913–24930)
for a trajectory `y` with physical cutoff `χ`:
`ℐ_cut = [ν χ'' Z_u + 2ν χ' Z_u' - c x χ' Z_u - χ' (λ_s/λ) x Z_u - ...]`
encoded directly as the exact commutator `(∂_s - (𝓛_β + ε)) V - χ (∂_s - (𝓛_β + ε)) Z` minus
the absorbed `c D V` and `b F_a` terms, i.e. the exact algebraic residual so that equation
`fimiv7:Uequation` (`U_s = (𝓛_β + ε) U + 𝒢_U`) holds identically on classical solutions. -/
noncomputable def cutResU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVel ν s
  let aeff := y.aEff ν s
  let Zu := ys.rawZu ν ρ F
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(ν * (lam ^ 2 * chi'' * Zu x + 2 * lam * chi' * deriv Zu x))) +
    c * x * lam * chi' * Zu x + (aeff - refA ν (y.β s)) * (1 - χ (lam * x)) * refFaU ν (y.β s) x -
    (1 - χ (lam * x)) * (ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) +
      2 * refMu ν (y.β s) * ys.b * refF0U ν (y.β s) x)

noncomputable def cutResV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let lam := ys.lam ρ
  let c := y.cVel ν s
  let aeff := y.aEff ν s
  let Zv := ys.rawZv ν ρ T
  let chi' := deriv χ (lam * x)
  let chi'' := deriv (deriv χ) (lam * x)
  (-(lam ^ 2 * chi'' * Zv x + 2 * lam * chi' * deriv Zv x)) +
    c * x * lam * chi' * Zv x + (aeff - refA ν (y.β s)) * (1 - χ (lam * x)) * refFaV ν (y.β s) x -
    (1 - χ (lam * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x)

/-- The `c`-free cutoff residual `ℐ^0_cut = ℐ_cut + c (1 - χ_s) F_a` (paper line 30280). -/
noncomputable def cutRes0U (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  y.cutResU ν ρ χ F s x + y.cVel ν s * (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x

noncomputable def cutRes0V (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  y.cutResV ν ρ χ T s x + y.cVel ν s * (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x

/-- The full source `𝒢_U = (𝒢_{U,u}, 𝒢_{U,v})` of equation `fimiv7:Uequation` (paper line 25842):
`𝒢_U = c D V + 𝒩_V + e(F_0 - Ṡ) + ε(0, y_h) - μ E_{11} V + b e Ḟ_a + b (2 h_s - ε) F_a + ℐ_cut`. -/
noncomputable def sourceGU_u (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVel ν s
  let hs := deriv y.h s
  c * dilOp (ys.cutVu ν ρ χ F) x + nonlinExpU ν ρ χ F T ys x +
    ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
    refMu ν (y.β s) * ys.cutVu ν ρ χ F x +
    ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaU ν (y.β s) x +
    y.cutResU ν ρ χ F s x

noncomputable def sourceGU_v (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s x : ℝ) : ℝ :=
  let ys := y.state s
  let c := y.cVel ν s
  let hs := deriv y.h s
  c * dilOp (ys.cutVv ν ρ χ T) x + nonlinExpV ν ρ χ F T ys x +
    ys.speedE ν ρ * (refF0V ν (y.β s) x - refSdotV ν (y.β s) x) +
    ys.eps ν ρ * ys.yh ν x +
    ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
    ys.b * (2 * hs - ys.eps ν ρ) * refFaV ν (y.β s) x +
    y.cutResV ν ρ χ T s x

/-- Exact chart trajectory condition on a time set `I` (`[s₀, s₁]` or `[s₀, s_max)`),
matching Section `rc9:local` / Proposition `rc9:chart` (paper lines 30253–30260). -/
def IsChartTrajOn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (βch K₀ : ℝ) (τmax : EReal) (F T : ℝ → ℝ → ℝ)
    (_s₀ : ℝ) (I : Set ℝ) (y : ChartTraj) : Prop :=
  (∀ s ∈ I, (y.state s).memDomain βch K₀ τmax) ∧
  (∀ s ∈ I, βmin ≤ y.β s) ∧
  ContinuousOn y.β I ∧ ContinuousOn y.K I ∧ ContinuousOn y.h I ∧
    ContinuousOn y.k I ∧ ContinuousOn y.τ I ∧
  (∀ s ∈ I, HasDerivWithinAt y.β ((y.state s).phiBeta ν ρ) I s) ∧
  (∀ s ∈ I, HasDerivWithinAt y.K ((y.state s).phiK ν) I s) ∧
  (∀ s ∈ I, ∃ h', HasDerivWithinAt y.h h' I s) ∧
  (∀ s ∈ I, ∀ hβ : βmin ≤ y.β s,
    HasDerivWithinAt y.k ((y.state s).phik PF ρ χ F T hβ) I s) ∧
  (∀ s ∈ I, HasDerivWithinAt y.τ ((y.state s).phiTau ρ) I s) ∧
  (∀ s ∈ I, ∀ hβ : βmin ≤ y.β s, (y.state s).gaugeG PF ρ χ F T hβ = 0) ∧
  (∀ s ∈ I, ∀ hβ : βmin ≤ y.β s, 0 < (y.state s).dPhaseG PF ρ χ F T hβ)

end ChartTraj

/-! ### Standing conditional inputs, profile hypotheses, and tubes -/

/-- **(H1) Chart gauge** on an interval `[s₀, S]` (paper `coldtrajv5:gauge`, `fimiv7:standing`,
lines 20968, 25353–25355). -/
def ChartGaugeH1 (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) (M₀ Ng : PosPoly)
    (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ S,
    let ys := y.state s
    let a := ys.a ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧
    0 ≤ ys.speedE ν ρ ∧ ys.speedE ν ρ ≤ Ng.eval a * (y.β s) ^ (-pExp ρ) ∧
    |ys.b| + |y.h s| + |y.cVel ν s| ≤ Ng.eval a * Δ

/-- **(H3) Exact constraint gauge and scalar filter** on `[s₀, S]` (paper `fimiv7:standing`,
lines 25361–25365). -/
def ExactGaugeH3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) ∧
  (∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s, (y.state s).gaugeG PF ρ χ F T hβ = 0) ∧
  (∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
    HasDerivWithinAt y.k ((y.state s).phik PF ρ χ F T hβ) (Icc s₀ S) s) ∧
  (∀ hβ₀ : βmin ≤ y.β s₀,
    y.k s₀ = pinFnAt wPin ν (y.β s₀)
      ((y.state s₀).remRu PF ρ χ F T hβ₀) ((y.state s₀).remRv PF ρ χ F T hβ₀))

/-- **Nonlinear regional inputs (N1)–(N5)** at a time `s` (paper Section `fimiv7:nonlinear`,
lines 25629–25653). -/
def NonlinearInputsN1_N5 (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (M₀ Nδ Nn : PosPoly) (Cstar S0 : ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) : Prop :=
  let a := y.a ν
  let P := y.P ν
  let B := y.B ρ
  let Δ := deltaScale M₀ ρ a y.β
  let δ := Nδ.eval a * Δ
  let ζ := cutPoint (-C.Kc) P
  let bh := cutPoint C.Kh P
  let wf := sSup (profW ν y.β '' Ici 0)
  let d := fun x => wf - profW ν y.β x
  let u := y.rawZu ν ρ F
  let v := y.rawZv ν ρ T
  let E := profEvalE ν y.β
  let f := profF ν y.β
  -- (N1) Cold
  (4 ≤ S0 ∧ ∀ x ∈ Icc 0 ζ,
    |v x| ≤ Nn.eval a * Δ * (1 + d x) ∧ d x ≤ Nn.eval a * P ∧
    gwNu a ν x * |deriv u x| ≤ Nn.eval a * y.mu ν * P * Δ ∧ E x ≤ P ^ (-S0)) ∧
  -- (N2) Strip
  (∀ x ∈ Icc ζ bh, |u x| + |v x| ≤ Nn.eval a * Δ ∧
    gw a x ≤ Nn.eval a / P ∧ E x ≤ Nn.eval a * P ^ 2 ∧ f x ≤ Nn.eval a) ∧
  -- (N3) Hot
  (∀ x ∈ Icc bh (2 * y.Xi ρ C.R),
    let E0 := E x * Real.exp (lawQB ρ B (y.yh ν x))
    let Fbar := Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x)
    0 ≤ y.fullFuel ν ρ F x ∧ y.fullFuel ν ρ F x ≤ Fbar ∧ f x ≤ Fbar ∧
    -(Nn.eval a * δ * √(x / bh)) ≤ v x ∧ v x ≤ 2 * δ ∧ 0 ≤ T y.τ (y.lam ρ * x)) ∧
  -- (N4) Depth observation
  (∀ (j : ℕ) (c : ℝ), 0 ≤ c → ∀ H' : ℝ, 0 ≤ H' → ∃ NH : PosPoly,
    ∀ x ≥ 0, χ (y.lam ρ * x) ≠ 0 →
      √(E x) * Real.exp (lawQB ρ B (y.yh ν x)) * (1 + d x) ^ j * Real.exp (c * δ * d x) ≤
        NH.eval a * √(E x) + P ^ (-H')) ∧
  -- (N5) Reference fuel & smallness on support
  (xNorm a f ≤ Nn.eval a * P ∧ xNorm a (fun x => √(E x) * f x) ≤ Nn.eval a ∧
    ∀ x ∈ Icc 0 bh, χ (y.lam ρ * x) ≠ 0 → |y.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B)

/-- **(H2) Standing regional hypotheses** on `[s₀, S]` (paper `fimiv7:standing`,
lines 25356–25360): the regional comparisons of `rawprepv5:theorem` (`(N1)–(N5)` and physical
temperature cap `0 ≤ T ≤ C_cap Θ` of `hottempv5:reserve`, plus cutoff/gradient reserves). -/
def RegionalHypH2 (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (M₀ Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ S,
    NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state s) ∧
    (∀ X, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ) ∧
    (∀ X, 0 ≤ F (y.τ s) X)

/-- **Profile hypotheses (H1)–(H9)** at profile `(ν, β)` on strip `|η| ≤ Z = K log P`
(paper `uc8:profile`, lines 26980–27007; `uc8:central`, lines 27972–27984). -/
def ProfileHypH1_H9 (ν β : ℝ) (C : CutsData) (Np : PosPoly) (ch Cf cf ηh : ℝ) : Prop :=
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let L := ν⁻¹
  let Z := C.K * Real.log P
  let xc := cutPoint (-C.K) P
  let f := profF ν β
  let E := profEvalE ν β
  let qβ := fun x => E x / (ν * P ^ 2)
  -- (H1)
  ((Np.eval a)⁻¹ ≤ P * gw a 1 ∧ P * gw a 1 ≤ Np.eval a ∧
   (Np.eval a)⁻¹ * P ^ (-L) ≤ μ ∧ μ ≤ Np.eval a * P ^ (-L) ∧
   ∀ x ∈ Icc 0 xc, 0 < f x ∧ f x ≤ f 0 ∧ f 0 ≤ P) ∧
  -- (H2)
  (∀ x ≥ 0, |etaCoord P x| ≤ Z →
    |qβ x - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
      |f x - innerTheta (etaCoord P x)| ≤
      Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg) ∧
  -- (H3)
  ((∀ x ≥ 0, ηh ≤ etaCoord P x → x ≤ 2 →
      ch ≤ qβ x * (1 - f x) ∧ f x ≤ Cf * Real.exp (-(cf * (etaCoord P x - ηh)))) ∧
   (∀ x ≥ 2, ch * P ^ 2 * (1 + x) ^ (-2 : ℝ) ≤ E x ∧ E x ≤ Cf * P ^ 2 * (1 + x) ^ (-2 : ℝ) ∧
      E x * f x ≤ Real.exp (-(cf * P)) * (1 + x)⁻¹)) ∧
  -- (H4)
  (∀ x ∈ Icc 0 xc, E x ≤ Cf * P ^ 2 * Real.exp (-Z)) ∧
  -- (H5)
  (∀ x ≥ 0, |etaCoord P x| ≤ Z →
    |refFaU ν β x / P - (-(deriv innerTheta (etaCoord P x)))| +
      |refFaV ν β x / P - deriv innerTheta (etaCoord P x)| ≤ Np.eval a / P) ∧
  -- (H6)
  ((∀ x ≥ 0, |etaCoord P x| ≤ Z → |refSdotV ν β x| ≤ Np.eval a) ∧
   (∀ x ≥ 2, |refSdotV ν β x| ≤ Cf) ∧
   (∀ x ∈ Icc 0 xc, |refDot (fun β' => profEvalE ν β' x) β| ≤ Cf * P * E x)) ∧
  -- (H7)
  (x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
      x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Np.eval a * P ∧
   x2Norm a (dilOp (refFaU ν β)) (dilOp (refFaV ν β)) +
      x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ Np.eval a * P ∧
   ∀ x ∈ Icc 0 3, |refFaDotU ν β x| + |refFaDotV ν β x| ≤ Np.eval a * P ^ 2) ∧
  -- (H8)
  ((∀ x ∈ Icc 0 xc,
      gwNu a ν x * (|f x - refSdotU ν β x| + |dilOp f x| + |dilOp (refSdotU ν β) x|) ≤
        Np.eval a * μ * P) ∧
   (∀ x ≥ 0, (L * f x / β) ≤ Cf * (1 + x) ^ (1 / 4 : ℝ))) ∧
  -- (H9)
  ((∀ x ∈ Icc 0 xc, |refFaV ν β x| ≤ Np.eval a * (1 + x ^ 2 / gw a x)) ∧
   (∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ Np.eval a * P * (1 + x)))

/-- **Qualitative hypothesis (Q)** for an eigenmode `φ_j` (paper line 27216). -/
def QualHypQ {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) : Prop :=
  ∃ Cφ : ℝ, ∀ x ≥ 0, |S.phiU j x| + |S.phiV j x| + |deriv (S.phiU j) x| + |deriv (S.phiV j) x| ≤
    Cφ * (1 + x)

/-- **Qualitative hypothesis (Q')** for `(λ - 𝓛_β) Y = g` (paper line 27227). -/
def QualHypQ' {ν β a : ℝ} (D : ProfileCoupledData ν β a) : Prop :=
  ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)) (gu gv : ℝ → ℝ),
    a / 8 ≤ lam → ContDiff ℝ ∞ gu → ContDiff ℝ ∞ gv →
    (∃ Cg : ℝ, ∃ kg : ℕ, ∀ x ≥ 0, |gu x| + |gv x| ≤ Cg * (1 + x) ^ kg) →
    (lam : ℂ) • (Y : H2Space a) - D.linOp Y =
      (R10.toLpOU a (fun x => (gu x : ℂ)), R10.toLpOU a (fun x => (gv x : ℂ))) →
    ∃ CY : ℝ, ∃ kY : ℕ, ∀ x ≥ 0,
      ‖ouRep D.ha (Y : H2Space a).1 x‖ + ‖ouRep D.ha (Y : H2Space a).2 x‖ +
        ‖deriv (ouRep D.ha (Y : H2Space a).1) x‖ + ‖deriv (ouRep D.ha (Y : H2Space a).2) x‖ ≤
        CY * (1 + x) ^ kY

/-- Parameters of the coarse tube `(T1)–(T6)` (`fimiv7:tube`, paper lines 25370–25384). -/
structure CoarseTubeParams where
  CD : PosPoly
  CZ : PosPoly
  CP : PosPoly
  K : PosPoly
  K1 : PosPoly
  Qstar : PosPoly
  Xstar : PosPoly

/-- The polynomial combination `ℭ = 1 + C_P + K₁ + X_* + (1 + C_D + C_Z + K + Q_*)²`
(paper line 26643). -/
def CoarseTubeParams.frakC (tp : CoarseTubeParams) (a : ℝ) : ℝ :=
  1 + tp.CP.eval a + tp.K1.eval a + tp.Xstar.eval a +
    (1 + tp.CD.eval a + tp.CZ.eval a + tp.K.eval a + tp.Qstar.eval a) ^ 2

/-- **The coarse tube (T1)–(T6)** on `[s₀, S]` (`fimiv7:tube`, paper lines 25370–25384). -/
def CoarseTube {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (tp : CoarseTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ S : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    let DWu := dilOp Wu
    let DWv := dilOp Wv
    -- (T1)
    prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
      tp.CD.eval a ∧
    (∀ x ≥ 0, |DWu x| + |DWv x| ≤ tp.CD.eval a * P * Δ * (1 + x) ^ 4) ∧
    -- (T2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv ≤ tp.CZ.eval a * Δ ∧
    -- (T3)
    (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2) ∧
    -- (T4)
    |y.k s| ≤ tp.K.eval a * Δ ∧ |deriv y.k s| ≤ tp.K1.eval a * Δ ∧
    -- (T5)
    |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤
      tp.Qstar.eval a * P * Δ ∧
    -- (T6)
    x2Norm a Ru Rv ≤ tp.Xstar.eval a * P * Δ

/-- Parameters of the sharpened tube `uc8:tube` + `(T9)` (paper lines 27744–27759, 28005–28010).
Here `ϑ_s = Ps.recip`, `ε_amp = Pamp.recip`, `ε_f = Pf.recip` are reciprocals of positive
polynomials (`PosPoly`), matching paper lines 30462–30470. -/
structure SharpTubeParams where
  CD : PosPoly
  CZ : PosPoly
  CP : PosPoly
  CG : PosPoly
  K : PosPoly
  K1 : PosPoly
  Xstar : PosPoly
  /-- Reciprocal polynomial `ϑ_s(a) = 1 / Ps(a)` for `|q_s| ≤ ϑ_s P Δ`. -/
  Ps : PosPoly
  /-- Reciprocal polynomial `ε_amp(a) = 1 / Pamp(a)` for `|q_amp| ≤ ε_amp P Δ`. -/
  Pamp : PosPoly
  /-- Reciprocal polynomial `ε_f(a) = 1 / Pf(a)` for `|𝔷_f| ≤ ε_f Δ / P`. -/
  Pf : PosPoly
  /-- Frame tube radii `ε₁, ε₂ > 0` (`ε₁ = ε₂ = 1` in step `(iii)`). -/
  eps1 : ℝ
  eps2 : ℝ
  heps1 : 0 < eps1
  heps2 : 0 < eps2
  hPs1 : 1 ≤ Ps.coeff 0
  hPamp1 : 1 ≤ Pamp.coeff 0
  hPf1 : 1 ≤ Pf.coeff 0

/-- The polynomial expression `ℭ₀ := 1 + (1 + C_Z + K)(C_D + 1) + K + K₁`
(`uc8:closeX`, paper line 28768). -/
def SharpTubeParams.frakC0 (sp : SharpTubeParams) (a : ℝ) : ℝ :=
  1 + (1 + sp.CZ.eval a + sp.K.eval a) * (sp.CD.eval a + 1) + sp.K.eval a + sp.K1.eval a

/-- The polynomial expression `ℭ` of Part VIIB (paper line 27755): a fixed polynomial in
`C_D, C_Z, C_P, C_G, K, K₁, X_*` (using `Q_* ≤ 1`). -/
def SharpTubeParams.frakC (sp : SharpTubeParams) (a : ℝ) : ℝ :=
  1 + sp.CP.eval a + sp.CG.eval a + sp.K1.eval a + sp.Xstar.eval a +
    (1 + sp.CD.eval a + sp.CZ.eval a + sp.K.eval a + 1) ^ 2

/-- **The sharpened tube `uc8:tube` + `(T9)`** on `[s₀, s₁]` (paper lines 27744–27754,
28005–28010). -/
def SharpTube {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ : PosPoly) (sp : SharpTubeParams)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop :=
  ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let calS := ambientS P Δ
    let Δb := deltaFlat ρ P Δ
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    let DVu := dilOp (ys.cutVu ν ρ χ F)
    let DVv := dilOp (ys.cutVv ν ρ χ T)
    let DWu := dilOp Wu
    let DWv := dilOp Wv
    let xc := cutPoint (-C.K) P
    -- (T1)
    prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
      sp.CD.eval a ∧
    (∀ x ≥ 0, |DWu x| + |DWv x| ≤ sp.CD.eval a * P * Δ * (1 + x) ^ 4) ∧
    -- (T2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv ≤ sp.CZ.eval a * Δ ∧
    -- (T3)
    (∀ x ≥ 0, |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤ sp.CP.eval a * P * Δ * (1 + x) ^ 2) ∧
    -- (T3^+)
    (∀ x ≥ cutPoint C.Kin P,
      P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ sp.CP.eval a * P * Δ) ∧
    -- (T4)
    |y.k s| ≤ sp.K.eval a * Δ ∧ |deriv y.k s| ≤ sp.K1.eval a * Δ ∧
    -- (T6) at scale `𝒮 = Δ + P Δ²`
    x2Norm a Ru Rv ≤ sp.Xstar.eval a * calS ∧
    -- (T7)
    |ys.modeQ PF ρ χ F T hβ .weak| ≤ sp.Ps.recip a * P * Δ ∧
    |ys.modeQ PF ρ χ F T hβ .amp| ≤ sp.Pamp.recip a * P * Δ ∧
    -- (T8)
    |ys.frameA PF ρ χ F T hβ .frame1| ≤ sp.eps1 * Δb ∧
    |ys.frameA PF ρ χ F T hβ .frame2| ≤ sp.eps2 * Δb ∧
    |ys.fastZf PF ρ χ F T hβ| ≤ sp.Pf.recip a * Δ / P ∧
    -- (T9)
    (∀ x ∈ Icc 0 xc,
      |DVu x| ≤ sp.CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
      |DVv x| ≤ sp.CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
    (∀ x ≥ xc, |DVu x| + |DVv x| ≤ sp.CG.eval a * P * Δ * (1 + x) ^ 4)

/-- **Tube inputs (TI1)–(TI3)** for regional closure (Section `rc9:regional`,
paper lines 29918–29925). -/
def TubeInputsTI {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ Ng : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop :=
  ChartGaugeH1 ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ ∧
  ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    -- (TI2)
    y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ 2 * Δ ∧
    -- (TI3)
    ys.gaugeG PF ρ χ F T hβ = 0 ∧
    |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ

/-- **Definition `uc8:negligible` (Negligible fields)** (paper lines 28438–28444):
A `C²` field `ρ = (ρ_u, ρ_v)` is negligible of order `H₀` at `β₀` if for every later profile
`β ≥ β₀` and every `λ_* ∈ [a/2, 3a]`,
`‖(λ_* - 𝒜_β) ρ‖_{𝒢_β^{out}} + P_β |ℓ_β ρ| + √P_β ‖ρ‖_{X_β²} ≤ P_{β₀}^{-H₀} (P_β / P_{β₀})^{H + 4}`. -/
def IsNegligible {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (ρu ρv : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ρu ∧ ContDiff ℝ 2 ρv ∧
  ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
    let a := refA ν β
    let P := refP ν β
    let P₀ := refP ν β₀
    let S := PF.five β hβ
    let ρX : H2Space a := (R10.toLpOU a (fun x => (ρu x : ℂ)), R10.toLpOU a (fun x => (ρv x : ℂ)))
    ∃ hdom : ρX ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
    ∀ lamStar ∈ Icc (a / 2) (3 * a),
      let res := (lamStar : ℂ) • ρX - S.artOp ⟨ρX, hdom⟩
      let resU := fun x => (ouRep (PF.coupled β hβ).ha res.1 |x|).re
      let resV := fun x => (ouRep (PF.coupled β hβ).ha res.2 |x|).re
      prepFnNorm a P C.H C.Jsp C.Kout resU resV +
        P * |pinFnAt wPin ν β ρu ρv| + √P * x2Norm a ρu ρv ≤
        P₀ ^ (-C.H0) * (P / P₀) ^ (C.H + 4)

/-- **Initial augmented form (I0)** (`uc8:I0`, paper lines 28749–28755):
`(W, k)(s₀) = ∑_{j ∈ {1,2,f}} α_j Φ_j^{(s₀)} + κ₀ (-F_{s₀}, 1) + (ρ₀, 0)` with `ρ₀` negligible
of order `H₀` at `β₀` and `|κ₀| ≤ N(a₀) [a₀ P₀⁻¹ (|α₁ c₁| + |α₂ c₂|) + |α_f| + P₀^{-H₀}]`. -/
def InitFormI0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (Ninit : PosPoly)
    (F T : ℝ → ℝ → ℝ) (y₀ : ChartState) (hβ₀ : βmin ≤ y₀.β)
    (α₁ α₂ αf : ℝ) : Prop :=
  let S := PF.five y₀.β hβ₀
  let a₀ := y₀.a ν
  let P₀ := y₀.P ν
  ∃ (κ₀ : ℝ) (ρ₀u ρ₀v : ℝ → ℝ),
    IsNegligible PF C y₀.β ρ₀u ρ₀v ∧
    |κ₀| ≤ Ninit.eval a₀ *
      (a₀ * P₀⁻¹ * (|α₁ * S.pinCoeff .frame1| + |α₂ * S.pinCoeff .frame2|) +
        |αf| + P₀ ^ (-C.H0)) ∧
    (∀ x, y₀.filtWu PF ρ χ F T hβ₀ x =
      α₁ * (S.phiU .frame1 x - S.kMode .frame1 * refFaU ν y₀.β x) +
      α₂ * (S.phiU .frame2 x - S.kMode .frame2 * refFaU ν y₀.β x) +
      αf * (S.phiU .fast x - S.kMode .fast * refFaU ν y₀.β x) -
      κ₀ * refFaU ν y₀.β x + ρ₀u x) ∧
    (∀ x, y₀.filtWv PF ρ χ F T hβ₀ x =
      α₁ * (S.phiV .frame1 x - S.kMode .frame1 * refFaV ν y₀.β x) +
      α₂ * (S.phiV .frame2 x - S.kMode .frame2 * refFaV ν y₀.β x) +
      αf * (S.phiV .fast x - S.kMode .fast * refFaV ν y₀.β x) -
      κ₀ * refFaV ν y₀.β x + ρ₀v x) ∧
    y₀.k = α₁ * S.kMode .frame1 + α₂ * S.kMode .frame2 + αf * S.kMode .fast + κ₀

/-! ### Four-parameter family of initial data `rc9:datum` and shooting tube `(P1)–(P5)` -/

/-- Parameter vector `α = (α₁, α₂, α_f, α_amp) : Fin 4 → ℝ` in the range `rc9:ranges`
(paper line 29715):
`|α₁|, |α₂| ≤ 2 Δ_♭`, `|α_f| ≤ 2 ε_f Δ / P`, `|α_amp| ≤ 2 ε_amp P Δ`. -/
def InAlphaRange (ρ : ℕ) (M₀ Pf Pamp : PosPoly) (a P β : ℝ) (α : Fin 4 → ℝ) : Prop :=
  let Δ := deltaScale M₀ ρ a β
  let Δb := deltaFlat ρ P Δ
  |α 0| ≤ 2 * Δb ∧ |α 1| ≤ 2 * Δb ∧
  |α 2| ≤ 2 * Pf.recip a * Δ / P ∧
  |α 3| ≤ 2 * Pamp.recip a * P * Δ

/-- Initial phase offset `b₀(α) = ∑_{i ∈ {1,2,f,amp}} α_i c_i` (`uc8:family`, paper line 28967). -/
noncomputable def familyB0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) : ℝ :=
  let S := PF.five β₀ hβ₀
  α 0 * S.pinCoeff .frame1 + α 1 * S.pinCoeff .frame2 +
    α 2 * S.pinCoeff .fast + α 3 * S.pinCoeff .amp

/-- Initial phase `h₀(α) = (1/2) log(1 + 2 b₀(α))` (`uc8:family`, paper line 28967). -/
noncomputable def familyH0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) : ℝ :=
  Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) / 2

/-- Truncated perturbation `z(α) = 𝖳 (∑_{i ∈ {1,2,f,amp}} α_i χ_i)` (`uc8:family`,
paper line 28968). -/
noncomputable def familyZ {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (β₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  let S := PF.five β₀ hβ₀
  let P₀ := refP ν β₀
  let Zf := C.Kf * Real.log P₀
  let sumU := fun x =>
    α 0 * S.chiU .frame1 x + α 1 * S.chiU .frame2 x +
      α 2 * S.chiU .fast x + α 3 * S.chiU .amp x
  let sumV := fun x =>
    α 0 * S.chiV .frame1 x + α 1 * S.chiV .frame2 x +
      α 2 * S.chiV .fast x + α 3 * S.chiV .amp x
  truncOp (kappa1Cutoff C.Xc) (kappa2Cutoff Zf) P₀ sumU sumV

/-- Initial chart state `y_init(α) = (β₀, K₀, h₀(α), 0, 0)` (with `k` later matched to `ℓ R(s₀)`). -/
noncomputable def initStateOfAlpha {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) : ChartState :=
  ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, 0, 0⟩

/-- Fuel initial datum `F₀(α; X) = (L / q₀) χ(X) [f + z_u(α)](|X| / λ₀)` of `rc9:datum`
(paper line 29705). -/
noncomputable def familyF0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀)
    (α : Fin 4 → ℝ) (X : ℝ) : ℝ :=
  let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
  let z := familyZ PF C β₀ hβ₀ α
  (ν⁻¹ / y₀.q) * χ X * (profF ν β₀ (|X| / y₀.lam ρ) + z.1 (|X| / y₀.lam ρ))

/-- Temperature initial datum `T₀(α; X) = χ(X) { Θ₀ + [y_h + z_v(α)](|X| / λ₀) / q₀ }` of
`rc9:datum` (paper line 29706). -/
noncomputable def familyT0 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀)
    (α : Fin 4 → ℝ) (X : ℝ) : ℝ :=
  let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
  let z := familyZ PF C β₀ hβ₀ α
  χ X * (y₀.Theta ρ + (y₀.yh ν (|X| / y₀.lam ρ) + z.2 (|X| / y₀.lam ρ)) / y₀.q)

/-- Base fuel datum `F_{base}(X)` (`α = 0`, `z = 0`, paper `hottempv5:basedata`). -/
noncomputable def baseF0 (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (β₀ K₀ h₀ X : ℝ) : ℝ :=
  let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
  (ν⁻¹ / y₀.q) * χ X * profF ν β₀ (|X| / y₀.lam ρ)

/-- Base temperature datum `T_{base}(X)` (`α = 0`, `z = 0`, paper `hottempv5:basedata`). -/
noncomputable def baseT0Fn (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (β₀ K₀ h₀ X : ℝ) : ℝ :=
  let y₀ : ChartState := ⟨β₀, K₀, h₀, 0, 0⟩
  χ X * (y₀.Theta ρ + y₀.yh ν (|X| / y₀.lam ρ) / y₀.q)

/-- The ordered constants `(0)–(vi)` of Section `rc9:mainsec` (paper lines 30412–30451). -/
structure ShootingConstants where
  cuts : CutsData
  /-- Reciprocal polynomial `ε_amp = 1 / Pamp` (`(i)`). -/
  Pamp : PosPoly
  /-- Reciprocal polynomial `ϑ_s = 1 / Ps` (`(i)`). -/
  Ps : PosPoly
  /-- Tube scale polynomial `M₀` (`(ii)`). -/
  M0 : PosPoly
  /-- Reciprocal polynomial `ε_f = 1 / Pf` (`(iii)`). -/
  Pf : PosPoly
  /-- Gauge polynomial `N_c` (`(iv)`). -/
  Nc : PosPoly
  /-- Chart gauge polynomial `N_g` (`(iv)`). -/
  Ng : PosPoly
  /-- Regional closure constants `C_D, C_P, C_G` (`(v)`). -/
  CD : PosPoly
  CP : PosPoly
  CG : PosPoly
  /-- Ambient `X²` tube constant `X_*` (`(v)`). -/
  Xstar : PosPoly
  hPamp1 : 1 ≤ Pamp.coeff 0
  hPs1 : 1 ≤ Ps.coeff 0
  hPf1 : 1 ≤ Pf.coeff 0

/-- The `SharpTubeParams` associated to a `ShootingConstants` choice (step `(v)`:
`C_Z = K = K₁ = 1`, `ε₁ = ε₂ = 1`, paper line 30448). -/
def ShootingConstants.toSharpParams (sc : ShootingConstants) : SharpTubeParams where
  CD := sc.CD
  CZ := PosPoly.const 1 one_pos
  CP := sc.CP
  CG := sc.CG
  K := PosPoly.const 1 one_pos
  K1 := PosPoly.const 1 one_pos
  Xstar := sc.Xstar
  Ps := sc.Ps
  Pamp := sc.Pamp
  Pf := sc.Pf
  eps1 := 1
  eps2 := 1
  heps1 := one_pos
  heps2 := one_pos
  hPs1 := sc.hPs1
  hPamp1 := sc.hPamp1
  hPf1 := sc.hPf1

/-- The four normalized shooting coordinates
`Y(s) = (𝔞₁ / Δ_♭, 𝔞₂ / Δ_♭, P 𝔷_f / (ε_f Δ), q_amp / (ε_amp P Δ))` (paper line 30482).
Since `ε_f = Pf.recip = (Pf.eval)⁻¹` and `ε_amp = Pamp.recip = (Pamp.eval)⁻¹`, dividing by `ε_f`
and `ε_amp` is multiplying by `Pf.eval a` and `Pamp.eval a`. -/
noncomputable def shootingY {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants) (F T : ℝ → ℝ → ℝ)
    (y : ChartState) (hβ : βmin ≤ y.β) : Fin 4 → ℝ :=
  let a := y.a ν
  let P := y.P ν
  let Δ := deltaScale sc.M0 ρ a y.β
  let Δb := deltaFlat ρ P Δ
  fun i => match i with
  | ⟨0, _⟩ => y.frameA PF ρ χ F T hβ .frame1 / Δb
  | ⟨1, _⟩ => y.frameA PF ρ χ F T hβ .frame2 / Δb
  | ⟨2, _⟩ => sc.Pf.eval a * (P * y.fastZf PF ρ χ F T hβ / Δ)
  | ⟨3, _⟩ => sc.Pamp.eval a * (y.modeQ PF ρ χ F T hβ .amp / (P * Δ))

/-- The normalized tube functional `φ(s)` encoding `(P1)–(P4)` as `φ(s) ≤ 1` (and strict
`(P1)–(P4)` as `φ(s) < 1`), matching `ShootingData.φ` of `Shooting.lean` (paper lines 30488–30493):
* `(P1)` `|c| / (N_c Δ) ≤ 1`,
* `(P2)` `‖W‖_{Y₀} / Δ ≤ 1`, `|k| / Δ ≤ 1`, `|k'| / Δ ≤ 1`,
* `(P3)` `‖R‖_{X²} / (X_* 𝒮) ≤ 1`,
* `(P4)` `|q_s| / (ϑ_s P Δ) = P_s(a) |q_s| / (P Δ) ≤ 1`. -/
noncomputable def shootingPhi {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s : ℝ) (hβ : βmin ≤ y.β s) : ℝ :=
  let ys := y.state s
  let a := ys.a ν
  let P := ys.P ν
  let Δ := deltaScale sc.M0 ρ a (y.β s)
  let calS := ambientS P Δ
  let Wu := ys.filtWu PF ρ χ F T hβ
  let Wv := ys.filtWv PF ρ χ F T hβ
  let Ru := ys.remRu PF ρ χ F T hβ
  let Rv := ys.remRv PF ρ χ F T hβ
  max (|y.cVel ν s| / (sc.Nc.eval a * Δ))
    (max (y0FnNorm a P sc.cuts.M (profEvalE ν (y.β s)) Wu Wv / Δ)
      (max (|y.k s| / Δ)
        (max (|deriv y.k s| / Δ)
          (max (x2Norm a Ru Rv / (sc.Xstar.eval a * calS))
            (sc.Ps.eval a * |ys.modeQ PF ρ χ F T hβ .weak| / (P * Δ))))))

/-- Explicit equivalence: `shootingPhi ≤ 1` iff `(P1)–(P4)` hold at time `s` (when `a, P, Δ > 0`). -/
lemma shootingPhi_le_one_iff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {sc : ShootingConstants} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {s : ℝ} (hβ : βmin ≤ y.β s)
    (ha : 0 ≤ (y.state s).a ν) (hP : 0 < (y.state s).P ν)
    (hΔ : 0 < deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s)) :
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let Δ := deltaScale sc.M0 ρ a (y.β s)
    let calS := ambientS P Δ
    let Wu := ys.filtWu PF ρ χ F T hβ
    let Wv := ys.filtWv PF ρ χ F T hβ
    let Ru := ys.remRu PF ρ χ F T hβ
    let Rv := ys.remRv PF ρ χ F T hβ
    shootingPhi PF ρ χ sc F T y s hβ ≤ 1 ↔
      |y.cVel ν s| ≤ sc.Nc.eval a * Δ ∧
      y0FnNorm a P sc.cuts.M (profEvalE ν (y.β s)) Wu Wv ≤ Δ ∧
      |y.k s| ≤ Δ ∧ |deriv y.k s| ≤ Δ ∧
      x2Norm a Ru Rv ≤ sc.Xstar.eval a * calS ∧
      |ys.modeQ PF ρ χ F T hβ .weak| ≤ sc.Ps.recip a * P * Δ := by
  unfold shootingPhi
  dsimp only
  set ys := y.state s
  set a := ys.a ν
  set P := ys.P ν
  set Δ := deltaScale sc.M0 ρ a (y.β s)
  set calS := ambientS P Δ
  have hNc : 0 < sc.Nc.eval a * Δ := mul_pos (sc.Nc.eval_pos ha) hΔ
  have hS : 0 < calS := by unfold calS ambientS; positivity
  have hX : 0 < sc.Xstar.eval a * calS := mul_pos (sc.Xstar.eval_pos ha) hS
  have hPΔ : 0 < P * Δ := mul_pos hP hΔ
  have hPs : 0 < sc.Ps.eval a := sc.Ps.eval_pos ha
  simp only [max_le_iff, div_le_one hNc, div_le_one hΔ, div_le_one hX, div_le_one hPΔ]
  have hq : sc.Ps.eval a * |ys.modeQ PF ρ χ F T hβ .weak| ≤ P * Δ ↔
      |ys.modeQ PF ρ χ F T hβ .weak| ≤ sc.Ps.recip a * P * Δ := by
    unfold PosPoly.recip
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hPs]
  rw [hq]

/-- Explicit equivalence: `shootingY ∈ cube 4` iff `(P5)` holds at time `s`. -/
lemma shootingY_mem_cube_iff {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {χ : ℝ → ℝ} {sc : ShootingConstants} {F T : ℝ → ℝ → ℝ}
    {y : ChartState} (hβ : βmin ≤ y.β)
    (ha : 0 ≤ y.a ν) (hP : 0 < y.P ν)
    (hΔ : 0 < deltaScale sc.M0 ρ (y.a ν) y.β) :
    let a := y.a ν
    let P := y.P ν
    let Δ := deltaScale sc.M0 ρ a y.β
    let Δb := deltaFlat ρ P Δ
    shootingY PF ρ χ sc F T y hβ ∈ cube 4 ↔
      |y.frameA PF ρ χ F T hβ .frame1| ≤ Δb ∧
      |y.frameA PF ρ χ F T hβ .frame2| ≤ Δb ∧
      |y.fastZf PF ρ χ F T hβ| ≤ sc.Pf.recip a * Δ / P ∧
      |y.modeQ PF ρ χ F T hβ .amp| ≤ sc.Pamp.recip a * P * Δ := by
  dsimp only
  set a := y.a ν
  set P := y.P ν
  set Δ := deltaScale sc.M0 ρ a y.β
  set Δb := deltaFlat ρ P Δ
  have hΔb : 0 < Δb := mul_pos hΔ (Real.rpow_pos_of_pos hP _)
  have hPΔ : 0 < P * Δ := mul_pos hP hΔ
  have hPf : 0 < sc.Pf.eval a := sc.Pf.eval_pos ha
  have hPamp : 0 < sc.Pamp.eval a := sc.Pamp.eval_pos ha
  have h0 : |y.frameA PF ρ χ F T hβ .frame1 / Δb| ≤ 1 ↔ |y.frameA PF ρ χ F T hβ .frame1| ≤ Δb := by
    rw [abs_div, abs_of_pos hΔb, div_le_one hΔb]
  have h1 : |y.frameA PF ρ χ F T hβ .frame2 / Δb| ≤ 1 ↔ |y.frameA PF ρ χ F T hβ .frame2| ≤ Δb := by
    rw [abs_div, abs_of_pos hΔb, div_le_one hΔb]
  have h2 : |sc.Pf.eval a * (P * y.fastZf PF ρ χ F T hβ / Δ)| ≤ 1 ↔
      |y.fastZf PF ρ χ F T hβ| ≤ sc.Pf.recip a * Δ / P := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hPf, abs_of_pos hP, abs_of_pos hΔ]
    unfold PosPoly.recip
    rw [mul_div_assoc', div_le_one hΔ, ← mul_assoc, le_div_iff₀ hP]
    constructor <;> intro h
    · have h1' : sc.Pf.eval a * (|y.fastZf PF ρ χ F T hβ| * P) ≤ Δ := by linarith
      have h2' := (le_div_iff₀' hPf).mpr h1'
      rwa [div_eq_inv_mul] at h2'
    · have h1' : |y.fastZf PF ρ χ F T hβ| * P ≤ Δ / sc.Pf.eval a := by
        rwa [div_eq_inv_mul]
      have h2' := (le_div_iff₀' hPf).mp h1'
      linarith
  have h3 : |sc.Pamp.eval a * (y.modeQ PF ρ χ F T hβ .amp / (P * Δ))| ≤ 1 ↔
      |y.modeQ PF ρ χ F T hβ .amp| ≤ sc.Pamp.recip a * P * Δ := by
    rw [abs_mul, abs_div, abs_of_pos hPamp, abs_of_pos hPΔ]
    unfold PosPoly.recip
    rw [mul_div_assoc', div_le_one hPΔ, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hPamp]
  rw [cube, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro h
    refine ⟨h0.mp ?_, h1.mp ?_, h2.mp ?_, h3.mp ?_⟩
    · simpa only [shootingY, Real.norm_eq_abs] using h 0
    · simpa only [shootingY, Real.norm_eq_abs] using h 1
    · simpa only [shootingY, Real.norm_eq_abs] using h 2
    · simpa only [shootingY, Real.norm_eq_abs] using h 3
  · rintro ⟨c0, c1, c2, c3⟩ i
    fin_cases i
    · simpa only [shootingY, Real.norm_eq_abs] using h0.mpr c0
    · simpa only [shootingY, Real.norm_eq_abs] using h1.mpr c1
    · simpa only [shootingY, Real.norm_eq_abs] using h2.mpr c2
    · simpa only [shootingY, Real.norm_eq_abs] using h3.mpr c3

/-- **The tube conditions (P1)–(P5)** at time `s` (paper lines 30488–30493). -/
def TubeP1_P5 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (sc : ShootingConstants) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s : ℝ) (hβ : βmin ≤ y.β s) : Prop :=
  shootingY PF ρ χ sc F T (y.state s) hβ ∈ cube 4 ∧
  shootingPhi PF ρ χ sc F T y s hβ ≤ 1

end ThermoBlowup.Dyn
