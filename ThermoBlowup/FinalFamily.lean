import ThermoBlowup.DynPF1
import ThermoBlowup.SignFlip

/-!
# The final profile family: the interface

`Dyn.PF.canonPF_of_framePin_ne_zero` fixes the weak and the fast column by the sign of a Hermite coefficient, which
need not be continuous in `β`. The dynamical statements differentiate the columns along `β = β(s)`, so the final
family uses the same objects with signs `σ_i(β)` for which the columns, the rows and the eigenvalues are `C¹` in `β`.

* `signedPF`: the canonical family on `[β₁, ∞)` with the weak and the fast column multiplied by signs.
* `FinalData ν wPin`: a signed canonical family together with its named eigenvalues and the `C¹` dependence of its
  columns and rows on `β` (normalization factors `g_i = 1`: the columns of the family themselves are `C¹`).
* `FinalData.PF`: the profile family of these data, for which all dynamical statements are to be proved.
-/

open Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn.PF ThermoBlowup.Modes ThermoBlowup.Exact

section Abstract

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin β₁ : ℝ} (PF' : ProfileFamily' ν wPin βmin) (hβ₁ : βmin ≤ β₁)
  (hpin : ∀ β (hβ : β₁ ≤ β), (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
    (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
  (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β))

lemma signed_eig (β : ℝ) (hβ : β₁ ≤ β) (i : ModeIdx) :
    (((PF'.toProfileFamily hβ₁ hpin).flip σ hσ).five β hβ).eig i = (PF'.five β (hβ₁.trans hβ)).eig i := rfl

lemma signed_rad (β : ℝ) (hβ : β₁ ≤ β) (i : ModeIdx) :
    (((PF'.toProfileFamily hβ₁ hpin).flip σ hσ).five β hβ).rad i = (PF'.five β (hβ₁.trans hβ)).rad i := rfl

lemma signed_centralRad (β : ℝ) (hβ : β₁ ≤ β) :
    (((PF'.toProfileFamily hβ₁ hpin).flip σ hσ).five β hβ).centralRad =
      (PF'.five β (hβ₁.trans hβ)).centralRad := rfl

end Abstract

variable {ν : ℝ} {wPin : ℝ → ℝ}

/-- The canonical family on `[β₁, ∞)` with the weak and the fast column multiplied by signs `σ_i(β)`. -/
noncomputable def signedPF {β₁ : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) (hwPin : IsPinWeight wPin)
    (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0)
    (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β)) : ProfileFamily ν wPin β₁ :=
  (canonPF_of_framePin_ne_zero hL1 hL2 hwPin hβ₁ hpin).flip σ hσ

/-- **The data of the final family**: a signed canonical family whose eigenvalues are the named ones and whose
columns, rows and eigenvalues are `C¹` in `β`. -/
structure FinalData (ν : ℝ) (wPin : ℝ → ℝ) where
  hL1 : 1 < ν⁻¹
  hL2 : ν⁻¹ < 1 + canonEpsStar
  hwPin : IsPinWeight wPin
  β₁ : ℝ
  hβ₁ : canonBetaMin ν ≤ β₁
  hpin : ∀ β (hβ : β₁ ≤ β),
    ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
    ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0
  σ : ℝ → ModeIdx → ℝ
  hσ : ∀ β, IsSign (σ β)
  lam : ModeIdx → ℝ → ℝ
  named : IsNamed (signedPF hL1 hL2 hwPin hβ₁ hpin σ hσ) lam
  smooth : SmoothModes (signedPF hL1 hL2 hwPin hβ₁ hpin σ hσ) lam
  g_one : ∀ i β, smooth.g i β = 1

namespace FinalData

variable (Φ : FinalData ν wPin)

/-- The canonical family underlying the final family. -/
noncomputable def base : ProfileFamily ν wPin Φ.β₁ :=
  canonPF_of_framePin_ne_zero Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin

/-- **The final profile family.** -/
noncomputable def PF : ProfileFamily ν wPin Φ.β₁ :=
  signedPF Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin Φ.σ Φ.hσ

/-- The final family is the canonical family with signs; rewrite with this lemma and then use
`ProfileFamily.flip_coupled`, `ProfileFamily.flip_five` and the lemmas `FiveModeData.flip_*`. -/
lemma PF_eq : Φ.PF = Φ.base.flip Φ.σ Φ.hσ := rfl

lemma isNamed : IsNamed Φ.PF Φ.lam := Φ.named

lemma eig_eq (β : ℝ) (hβ : Φ.β₁ ≤ β) (i : ModeIdx) : (Φ.PF.five β hβ).eig i = canonEig ν β i :=
  signed_eig (canonPF' Φ.hL1 Φ.hL2 Φ.hwPin) Φ.hβ₁ Φ.hpin Φ.σ Φ.hσ β hβ i

lemma rad_eq (β : ℝ) (hβ : Φ.β₁ ≤ β) (i : ModeIdx) : (Φ.PF.five β hβ).rad i = canonRad ν β i :=
  signed_rad (canonPF' Φ.hL1 Φ.hL2 Φ.hwPin) Φ.hβ₁ Φ.hpin Φ.σ Φ.hσ β hβ i

lemma centralRad_eq (β : ℝ) (hβ : Φ.β₁ ≤ β) : (Φ.PF.five β hβ).centralRad = 1 / 32 * refA ν β :=
  signed_centralRad (canonPF' Φ.hL1 Φ.hL2 Φ.hwPin) Φ.hβ₁ Φ.hpin Φ.σ Φ.hσ β hβ

lemma lam_eq (β : ℝ) (hβ : Φ.β₁ ≤ β) (i : ModeIdx) : Φ.lam i β = canonEig ν β i :=
  (Φ.isNamed.eig_eq β hβ i).symm.trans (Φ.eig_eq β hβ i)

/-- The columns, rows and eigenvalues of the final family are `C¹` in `β`. -/
noncomputable def modes : SmoothModes Φ.PF Φ.lam := Φ.smooth

lemma modes_g (i : ModeIdx) (β : ℝ) : Φ.modes.g i β = 1 := Φ.g_one i β

include Φ in
lemma hν1 : 1 / 2 ≤ ν := (nu_bounds_of_canonEpsStar Φ.hL1 Φ.hL2).1

include Φ in
lemma hν2 : ν < 1 := (nu_bounds_of_canonEpsStar Φ.hL1 Φ.hL2).2.1

include Φ in
lemma two_thirds_lt : 2 / 3 < ν := by
  have h0 : 0 < ν := by linarith [Φ.hν1]
  have h1 : ν⁻¹ < 3 / 2 := by linarith [Φ.hL2, canonEpsStar_le_half]
  have h2 := (inv_lt_comm₀ h0 (by norm_num)).mp h1
  norm_num at h2
  linarith

end FinalData

end ThermoBlowup.Dyn.Final
