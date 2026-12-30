/-
# Task O (self-assigned), part 2: the burning rows on the whole interval `[0, x(Z)]`

The hypotheses of the local frame rows (`local_frame`) are bundled in `CutRows` (the native data
on a cut `Z`, its cut identification with the scalar data, the cold solution, the cold
smallness `0 ≤ E ≤ ε_E`, the sector constants and the hot lower bound of `E`). For a burning
source `|g| ≤ s|h|`, `s² ≤ ΛE`, with `Y = Φ_zg`:

* `CutRows.row_le`: `|√m(y)Y(y)| ≤ K(Λ)‖h‖` for every `y ∈ [0, x(Z)]`, cold side included
  (`K = e^{768}L + (1 + e^{768})C_c`, `L = √(72e²ΛC_trZ/(νP)) + C_c`,
  `C_c = 128R^{−1/2}√(Λε_Ex_c)`);
* `CutRows.frame_le`: for every `x ∈ [0, B]`, `B = x(Z)`,
  `|B_zY(x)| ≤ ν'e^{ax²/4}K‖h‖ + 2¹⁶(1 + x)²e^{aB²/4}K‖h‖ +
     √(3·2¹⁶·6!(1 + x)⁶√R/m(x))·√(256Λ‖h‖²/(c²P²))`.
-/
import ThermoBlowup.SectorFrame

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval Nat

namespace ThermoBlowup.SectorFrame

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar CutDecomp GreenIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The data of the burning rows on a sector cut**: the hypotheses of `local_frame` except the
source and the frame parameters. -/
structure CutRows (a : ℝ) where
  N : Native
  D : ScalarData a
  Z : ℝ
  hNa : N.a = a
  hNν : N.ν = D.ν
  hc : N.Cut Z
  haZ : 2 * N.a * Z ≤ N.P
  hc₀Z : |N.c₀| ≤ Z
  hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2)
  hRa : 10 * a ≤ ‖N.z‖
  hμμ : D.μ = N.μ
  gc : ℝ → ℂ
  gc1 : ℝ → ℂ
  gc2 : ℝ → ℂ
  hgc : ∀ x, HasDerivAt gc (gc1 x) x
  hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x
  hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x
  hneu : gc1 0 = 0
  hg0 : gc 0 = 1
  hgb : gc (N.xx (-Z)) ≠ 0
  hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P
  hσ96 : N.σ ≤ 1 / 96
  ha4 : 4 ≤ a
  hR196 : 196 * a ^ 2 ≤ ‖N.z‖
  εE : ℝ
  hεE : εE ≤ 1
  hVc : ContinuousOn (fun x => N.μ - D.V x) (Icc 0 (N.xx (-Z)))
  hV0 : ∀ x ∈ Icc 0 (N.xx (-Z)), 0 ≤ N.μ - D.V x
  hVε : ∀ x ∈ Icc 0 (N.xx (-Z)), N.μ - D.V x ≤ εE
  hR4225 : 4225 ≤ ‖N.z‖
  haB : 2 * (a * N.xx Z) ≤ √‖N.z‖ / 65
  c : ℝ
  hc0 : 0 < c
  hhot : ∀ y, N.xx Z < y → c ^ 2 * N.P ^ 2 / (1 + y) ^ 2 ≤ N.μ - D.V y

namespace CutRows

variable (C : CutRows a)

/-- The cold cut `x_c = x(−Z)`. -/
noncomputable def xc : ℝ := C.N.xx (-C.Z)

/-- The hot cut `B = x(Z)`. -/
noncomputable def B : ℝ := C.N.xx C.Z

/-- The cold constant `C_c = 128R^{−1/2}√(Λε_Ex_c)`. -/
noncomputable def Ccold (Λ : ℝ) : ℝ := 128 / √‖C.N.z‖ * √(Λ * C.εE * C.xc)

/-- The row constant on the cut `L = √(72e²ΛC_trZ/(νP)) + C_c`. -/
noncomputable def Lrow (Λ : ℝ) : ℝ :=
  √(72 * Real.exp 2 * Λ * C.N.Ctr * C.Z / (C.D.ν * C.N.P)) + C.Ccold Λ

/-- The row constant on `[0, x(Z)]`: `K = e^{768}L + (1 + e^{768})C_c`. -/
noncomputable def Krow (Λ : ℝ) : ℝ := Real.exp 768 * C.Lrow Λ + (1 + Real.exp 768) * C.Ccold Λ

lemma Z_pos : 0 < C.Z := by linarith [C.hc.Z_pos]

lemma xc_ge : 1 / 2 ≤ C.xc := by
  have h1 := C.hc.hZP
  have hP := C.N.hP
  have h2 := le_abs_self C.N.c₀
  have h3 : -(1 / 2 : ℝ) ≤ (-C.Z - C.N.c₀) / C.N.P := by
    rw [le_div_iff₀ hP]; linarith
  simp only [xc, Native.xx]
  linarith

lemma xc_pos : 0 < C.xc := lt_of_lt_of_le (by norm_num) C.xc_ge

lemma xc_le_one : C.xc ≤ 1 := by
  have hP := C.N.hP
  have hZ := C.Z_pos
  simp only [xc, Native.xx]
  have : (-C.Z - C.N.c₀) / C.N.P ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [neg_abs_le C.N.c₀, C.hc₀Z]) hP.le
  linarith

lemma xc_le_B : C.xc ≤ C.B := C.N.xx_mono (by linarith [C.Z_pos])

lemma B_pos : 0 < C.B := lt_of_lt_of_le C.xc_pos C.xc_le_B

lemma good : C.D.Good C.N.z := good_of_native C.D C.hRa

lemma Ccold_nonneg (Λ : ℝ) : 0 ≤ C.Ccold Λ := by unfold Ccold; positivity

lemma Lrow_nonneg (Λ : ℝ) : 0 ≤ C.Lrow Λ := by
  unfold Lrow; have := C.Ccold_nonneg Λ; positivity

lemma Krow_nonneg (Λ : ℝ) : 0 ≤ C.Krow Λ := by
  unfold Krow; have := C.Ccold_nonneg Λ; have := C.Lrow_nonneg Λ; positivity

/-- **The burning rows on `[0, x(Z)]`**: `|√m(y)(Φ_zg)(y)| ≤ K(Λ)‖h‖`. -/
theorem row_le {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (C.N.μ - C.D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {y : ℝ} (hy : y ∈ Icc 0 C.B) :
    ‖conjRep C.D.ha (C.D.inv C.N.z g) y‖ ≤ C.Krow Λ * ‖h‖ := by
  have ha := C.D.ha
  have hP := C.N.hP
  have hZ := C.Z_pos
  have hgood := C.good
  have hxc0 : 0 ≤ C.xc := C.xc_pos.le
  have hxc1 := C.xc_le_one
  -- the hypotheses of the rows
  have hscut : ∀ t, -C.Z ≤ t → s (C.N.xx t) ^ 2 ≤ Λ * (C.D.ν * C.N.P ^ 2 * C.N.q t) := by
    intro t ht'
    have hν0 : 0 < C.D.ν := by linarith [C.D.hν1]
    rw [C.hq t ht', mul_div_cancel₀ _ (by positivity)]
    exact hsE _
  have hcoldb : ∀ y ∈ Ioc 0 C.xc, s y ^ 2 ≤ Λ * C.εE := fun y hy =>
    (hsE y).trans (mul_le_mul_of_nonneg_left (C.hVε y ⟨le_of_lt hy.1, hy.2⟩) hΛ)
  have hscold : IntegrableOn (fun y => s y ^ 2) (Ioc 0 C.xc) := by
    refine Measure.integrableOn_of_bounded (M := Λ * C.εE) (by simp [Real.volume_Ioc])
      (hsm.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcoldb y hy
  have hεc : ∫ y in Ioc 0 C.xc, s y ^ 2 ≤ Λ * C.εE * C.xc := by
    calc ∫ y in Ioc 0 C.xc, s y ^ 2 ≤ ∫ y in Ioc 0 C.xc, Λ * C.εE :=
          setIntegral_mono_on hscold (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc hcoldb
      _ = Λ * C.εE * C.xc := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  -- the rows on the cut
  have hrow : ∀ η' ∈ Icc (-C.Z) C.Z, ‖conjRep C.D.ha (C.D.inv C.N.z g) (C.N.xx η')‖ ≤
      C.Lrow Λ * ‖h‖ := fun η' hη' => by
    have := local_row C.N C.D C.hNa C.hNν C.hc C.haZ C.hq C.hRa C.hgc C.hgc1 C.hode C.hneu
      C.hgb C.hθ hsm hs0 hΛ hscut hscold hεc hgs hη'
    simpa only [Lrow, Ccold, xc, add_mul] using this
  have hK1 : C.Lrow Λ * ‖h‖ ≤ C.Krow Λ * ‖h‖ := by
    have h1 : 1 ≤ Real.exp 768 := Real.one_le_exp (by norm_num)
    have h2 := C.Lrow_nonneg Λ
    have h3 := C.Ccold_nonneg Λ
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold Krow; nlinarith
  rcases le_total y C.xc with hyc | hyc
  · -- the cold side
    have h1 := cold_rows C.D hgood C.N.hσ0 C.hσ96 C.N.hre C.ha4 C.hR196 C.N.hμ0 C.N.hμ1 hxc0
      hxc1 C.hεE C.hVc C.hV0 C.hVε C.hgc C.hgc1 C.hode C.hneu C.hg0 hsm hs0 hscold hεc hgs
      ⟨hy.1, hyc⟩
    have h2 := hrow (-C.Z) ⟨le_rfl, by linarith⟩
    calc ‖conjRep C.D.ha (C.D.inv C.N.z g) y‖
        ≤ Real.exp 768 * ‖conjRep C.D.ha (C.D.inv C.N.z g) C.xc‖ +
          (1 + Real.exp 768) * (128 / √‖C.N.z‖ * √(Λ * C.εE * C.xc) * ‖h‖) := h1
      _ ≤ Real.exp 768 * (C.Lrow Λ * ‖h‖) +
          (1 + Real.exp 768) * (C.Ccold Λ * ‖h‖) := by
          gcongr
          · exact h2
          · exact le_of_eq rfl
      _ = C.Krow Λ * ‖h‖ := by unfold Krow; ring
  · -- `y = x(η')` with `η' ∈ [−Z, Z]`
    set η' := ηOf C.N.P C.N.c₀ y with hη'
    have hxη : C.N.xx η' = y := xOf_ηOf hP.ne' C.N.c₀ y
    have hη'Z : η' ∈ Icc (-C.Z) C.Z := by
      constructor
      · exact le_of_not_gt fun hlt => by
          have := xx_lt_xx C.N hlt; rw [hxη] at this; simp only [xc] at hyc; linarith
      · exact le_of_not_gt fun hlt => by
          have := xx_lt_xx C.N hlt; rw [hxη] at this; have := hy.2; simp only [B] at this
          linarith
    have := hrow η' hη'Z
    rw [hxη] at this
    exact this.trans hK1

/-- **The local frame rows on `[0, x(Z)]`** (`burninterv4:local-E`, `burninterv4:local-r`, frame
parts, cold side included). -/
theorem frame_le {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsE : ∀ y, s y ^ 2 ≤ Λ * (C.N.μ - C.D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {ν' μ' : ℝ} (hν1' : 1 / 2 ≤ ν') (hν2' : ν' ≤ 1) (hμ0' : 0 ≤ μ') (hμ1' : μ' ≤ 1)
    {x : ℝ} (hx : x ∈ Icc 0 C.B) :
    ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g)) x‖ ≤
      ν' * Real.exp (a * x ^ 2 / 4) * (C.Krow Λ * ‖h‖) +
        2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * (C.Krow Λ * ‖h‖)) +
        √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) *
          √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2)) := by
  have ha := C.D.ha
  have hP := C.N.hP
  have hgood := C.good
  have ht : (thermalData C.D.ha).Good C.N.z := hgood
  have haR : a ^ 2 ≤ ‖C.N.z‖ := by have := C.hR196; nlinarith
  have hB0 : 0 ≤ C.B := C.B_pos.le
  have hx0 : 0 ≤ x := hx.1
  have hxB : x ≤ C.B := hx.2
  set K := C.Krow Λ * ‖h‖ with hKd
  have hK0 : 0 ≤ K := mul_nonneg (C.Krow_nonneg Λ) (norm_nonneg _)
  set S := Real.exp (a * C.B ^ 2 / 4) * K with hSd
  have hS0 : 0 ≤ S := by positivity
  set Y : ouDomain C.D.ha := ⟨C.D.inv C.N.z g, ScalarData.inv_mem hgood g⟩ with hYd
  set Yr := ouRep C.D.ha (Y : 𝓗) with hYr
  have hphys : ∀ y, ‖Yr y‖ = Real.exp (a * y ^ 2 / 4) * ‖conjRep C.D.ha (C.D.inv C.N.z g) y‖ := by
    intro y
    rw [hYr, ouRep_eq_conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hrow := fun y (hy : y ∈ Icc 0 C.B) => C.row_le hsm hs0 hΛ hsE hgs hy
  have hSb : ∀ y ∈ Ioc 0 C.B, ‖Yr y‖ ≤ S := by
    intro y hy
    rw [hphys y]
    have hE : Real.exp (a * y ^ 2 / 4) ≤ Real.exp (a * C.B ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have : y ^ 2 ≤ C.B ^ 2 := pow_le_pow_left₀ (le_of_lt hy.1) hy.2 2
      have := ha.le; nlinarith
    exact mul_le_mul hE (hrow y ⟨le_of_lt hy.1, hy.2⟩) (norm_nonneg _) (Real.exp_pos _).le
  -- the frame identity and the split at `B`
  have hfrid := frame_identity C.D.ha ht hx0 Y ν' μ'
  have I1 := integrableOn_phys_mul C.D.ha ht hx0 Y
  have I2 := integrableOn_dil_mul C.D.ha ht hx0 Y
  have IF : IntegrableOn (fun y => frameKernel C.D.ha ν' μ' C.N.z x y * Yr y) (Ioi 0) := by
    have := (I1.const_mul ((1 - ν') * C.N.z - μ')).sub
      (I2.const_mul ((((1 - ν') * a : ℝ) : ℂ)))
    refine IntegrableOn.congr_fun this (fun y _ => ?_) measurableSet_Ioi
    simp only [frameKernel, Pi.sub_apply]
    ring
  have hsplit : ∫ y in Ioi 0, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y =
      (∫ y in Ioc 0 C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y) +
        ∫ y in Ioi C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB0, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (IF.mono_set Ioc_subset_Ioi_self)
      (IF.mono_set (Ioi_subset_Ioi hB0))]
  have haB : 2 * (a * C.B) ≤ √‖C.N.z‖ / 65 := C.haB
  have hmid := frame_mid C.D.ha hν1' hν2' hμ0' hμ1' ht C.hR4225 haR hx0 hxB haB
    (IF.mono_set Ioc_subset_Ioi_self) hS0 hSb
  have hYf := mem_formDomain_of_ouDomain C.D.ha Y
  have hYm : AEStronglyMeasurable Yr (volume.restrict (Ioi C.B)) :=
    ((ouRep_spec C.D.ha hYf).1.mono (Ioi_subset_Ici hB0)).aestronglyMeasurable measurableSet_Ioi
  have hsE' : ∀ y, s y ^ 2 ≤ Λ * (C.D.μ - C.D.V y) := fun y => by rw [C.hμμ]; exact hsE y
  have hhot' : ∀ y, C.B < y → C.c ^ 2 * C.N.P ^ 2 / (1 + y) ^ 2 ≤ C.D.μ - C.D.V y :=
    fun y hy => by rw [C.hμμ]; exact C.hhot y hy
  obtain ⟨hmI, hmB⟩ := hot_mass C.D hgood hsm hs0 hΛ hsE' hgs hB0 C.hc0 hP hhot'
  obtain ⟨-, hhotb⟩ := frame_hot C.D.ha hν1' hν2' hμ0' hμ1' ht C.hR4225 haR hx0 hB0 hYm hmI
  have hYx : ‖Yr x‖ ≤ Real.exp (a * x ^ 2 / 4) * K := by
    rw [hphys x]
    exact mul_le_mul_of_nonneg_left (hrow x hx) (Real.exp_pos _).le
  -- assemble
  have hfr : ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ'
      (C.D.inv C.N.z g)) x = (ν' : ℂ) * Yr x +
        ((∫ y in Ioc 0 C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y) +
          ∫ y in Ioi C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y) := by
    rw [← hsplit]; exact hfrid
  rw [hfr]
  have hν'0 : 0 ≤ ν' := by linarith
  have hnorm : ‖(ν' : ℂ) * Yr x‖ ≤ ν' * Real.exp (a * x ^ 2 / 4) * K := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν'0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hYx hν'0
  have hhotb' : ‖∫ y in Ioi C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y‖ ≤
      √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) *
        √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2)) :=
    hhotb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmB) (Real.sqrt_nonneg _))
  calc ‖(ν' : ℂ) * Yr x + ((∫ y in Ioc 0 C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y) +
        ∫ y in Ioi C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y)‖
      ≤ ‖(ν' : ℂ) * Yr x‖ + (‖∫ y in Ioc 0 C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y‖ +
          ‖∫ y in Ioi C.B, frameKernel C.D.ha ν' μ' C.N.z x y * Yr y‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ν' * Real.exp (a * x ^ 2 / 4) * K + (2 ^ 16 * (1 + x) ^ 2 * S +
          √(3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ / ouW a x) *
            √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2))) :=
        add_le_add hnorm (add_le_add hmid hhotb')
    _ = _ := by rw [hSd]; ring

end CutRows

end ThermoBlowup.SectorFrame
