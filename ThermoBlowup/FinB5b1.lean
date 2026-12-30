/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 5b1): Helper Lemmas for `uc8:ambient` (`FinB5b.lean`)

Modular split of the helper lemmas of `DynVIIB4b1.lean` (`ellCLM_toLpOU_eq_pinFnAt`,
`ambient_y0C2_split`, `amb_frameVarpi_rpow_bound`, `init_coords_and_kappa0_bound`,
`ambient_decay_thresholds`, `ambient_initial_Y`, `ambient_initial_X`) so both `FinB5b1.lean`
and `FinB5b.lean` compile fast with peak RSS well below 5.5 GiB.
-/
import ThermoBlowup.FinS5b
import ThermoBlowup.DynVIIB4b1

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B.AmbHelpers

/-- Exact identity `S.ellCLM (toLpOU u, toLpOU v) = (pinFnAt wPin ν β u v : ℂ)` when `v ∈ L²(ouMeasure a)`. -/
lemma ellCLM_toLpOU_eq_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) {u v : ℝ → ℝ}
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.ellCLM (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) =
      (pinFnAt wPin ν β u v : ℂ) := by
  unfold FiveModeData.ellCLM R10.pinCLM R10.pinRawCLM pinFnAt pinRaw R10.toLpOU
  simp only [dite_eq_left, hv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [L2.inner_def]
  have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).toLp
      (R10.pinWeight a wPin (refP ν β)) : HSpace a) x) ((hv.toLp (fun x => (v x : ℂ)) : HSpace a) x))
      =ᵐ[ouMeasure a]
      fun x => starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ) := by
    filter_upwards [(R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).coeFn_toLp,
      hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure a]
  have h2 : (∫ x in Ioi (0 : ℝ), ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
    have hfun : (fun x => ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
        fun x => ((wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
      funext x
      simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
      have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
      push_cast; field_simp
    rw [hfun]
    exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [h2]; push_cast; ring

/-- Monotonicity of `MemLp f 2 (ouMeasure a)` as `a` increases (`ouW a₂ x ≤ ouW a₁ x`). -/
lemma memLp_ouMeasure_of_le {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a₁)) : MemLp f 2 (ouMeasure a₂) :=
  hf.mono_measure <| withDensity_mono <| Eventually.of_forall fun x => by
    dsimp only
    rw [ouW_eq_exp, ouW_eq_exp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hle, sq_nonneg x]))

/-- Polynomial-growth continuous real functions on `[0, ∞)` belong to `L²(ouMeasure a)`. -/
lemma memLp_of_contOn_poly {a M : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : 0 < a) (_hM : 0 ≤ M) (hcont : ContinuousOn f (Ici 0))
    (hbd : ∀ x ≥ 0, |f x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  have hmeas : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a) := by
    unfold ouMeasure
    exact ((Complex.continuous_ofReal.comp_continuousOn (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hpg : PolyGrowth (fun x => (f x) ^ 2) := ⟨M ^ 2, 2 * k, fun x hx => by
    have h1 := hbd x hx
    rw [abs_of_nonneg (sq_nonneg _), pow_mul]
    calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ (M * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * ((1 + x) ^ k) ^ 2 := mul_pow _ _ _
      _ = M ^ 2 * ((1 + x) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k 2]⟩
  have hi := hpg.integrableOn ha (hcont.pow 2)
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
  rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_exp]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold gw; ring

/-- `S.phiU j` and `S.phiV j` are continuous on `[0, ∞)` for every mode `j`. -/
lemma phi_continuousOn {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    ContinuousOn (S.phiU j) (Ici 0) ∧ ContinuousOn (S.phiV j) (Ici 0) := by
  have hfd := R10.pairFormDomain.of_ouDomain (S.phi j).2
  constructor
  · exact (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.1).1).congr fun x hx => by
      simp [FiveModeData.phiU, abs_of_nonneg (mem_Ici.mp hx)]
  · exact (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.2).1).congr fun x hx => by
      simp [FiveModeData.phiV, abs_of_nonneg (mem_Ici.mp hx)]

/-- Exact identity `(P : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ)` for
`j ∈ unstableModes`. -/
lemma ellCLM_PhiAug_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {j : ModeIdx} (hP_pos : 0 < refP ν β)
    (hlam_pos : 0 < S.eig j) (hFaV : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a)) :
    (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ) := by
  have hphi_eq : (S.phi j : H2Space a) =
      (R10.toLpOU a (fun x => (S.phiU j x : ℂ)), R10.toLpOU a (fun x => (S.phiV j x : ℂ))) :=
    pair_eq_toLpOU_of_real D.ha (R10.pairFormDomain.of_ouDomain (S.phi j).2) (S.hphi_real j)
  have hell_phi : S.ellCLM (S.phi j : H2Space a) = (S.pinCoeff j : ℂ) := by
    rw [hphi_eq, ellCLM_toLpOU_eq_pinFnAt S (phi_memLp_of_five S j).2, ← pinCoeff_eq_pinFnAt S j]
  have hell_Fa : S.ellCLM (refColAt ν β a) = 1 := by
    change S.ellCLM (R10.toLpOU a (fun x => (refFaU ν β x : ℂ)), R10.toLpOU a (fun x => (refFaV ν β x : ℂ))) = 1
    rw [ellCLM_toLpOU_eq_pinFnAt S hFaV, pinFnAt_refFa_eq_one S S.hnorm_frame1, Complex.ofReal_one]
  change (refP ν β : ℂ) * S.ellCLM ((S.phi j : H2Space a) - ((S.kMode j : ℝ) : ℂ) • refColAt ν β a) = _
  rw [map_sub, map_smul, smul_eq_mul, hell_phi, hell_Fa, mul_one]
  have hden : S.eig j + refP ν β ≠ 0 := (add_pos hlam_pos hP_pos).ne'
  have hr : refP ν β * (S.pinCoeff j - S.kMode j) = S.eig j * S.kMode j := by
    unfold FiveModeData.kMode; field_simp [hden]; ring
  exact_mod_cast hr

/-- Six-term triangle inequality for `R10.y0C2Norm` on `W = u_init + u_int + (u1 + u2 + uf)` and
`d_W = d_init + d_int + d_eps + (d1 + d2 + df)`. -/
lemma ambient_y0C2_split {a P M : ℝ} {ha : 0 < a} {Pr : CoupledProfile}
    (hP : 0 < P)
    {W u_init u_int u1 u2 uf : AugSpace a} {d_W d_init d_int d_eps d1 d2 df : ℂ}
    (hW : W = u_init + u_int + (u1 + u2 + uf))
    (hd : d_W = d_init + d_int + d_eps + (d1 + d2 + df))
    (hdom_init : R10.pairFormDomain ha u_init.1)
    (hdom_int : R10.pairFormDomain ha u_int.1)
    (hdom1 : R10.pairFormDomain ha u1.1)
    (hdom2 : R10.pairFormDomain ha u2.1)
    (hdomf : R10.pairFormDomain ha uf.1) :
    R10.y0C2Norm ha Pr P M (W.1, W.2, d_W) ≤
      R10.y0C2Norm ha Pr P M (u_init.1, u_init.2, d_init) +
      R10.y0C2Norm ha Pr P M (u_int.1, u_int.2, d_int) +
      ‖d_eps‖ +
      R10.y0C2Norm ha Pr P M (u1.1, u1.2, d1) +
      R10.y0C2Norm ha Pr P M (u2.1, u2.2, d2) +
      R10.y0C2Norm ha Pr P M (uf.1, uf.2, df) := by
  have hdom12 : R10.pairFormDomain ha (u1.1 + u2.1) := hdom1.add hdom2
  have hdom12f : R10.pairFormDomain ha (u1.1 + u2.1 + uf.1) := hdom12.add hdomf
  have hdom_ii : R10.pairFormDomain ha (u_init.1 + u_int.1) := hdom_init.add hdom_int
  have hW1 : W.1 = (u_init.1 + u_int.1) + (u1.1 + u2.1 + uf.1) := by rw [hW]; rfl
  have hW2 : W.2 = (u_init.2 + u_int.2) + (u1.2 + u2.2 + uf.2) := by rw [hW]; rfl
  have hy1 : R10.y0Norm ha Pr P M W.1 ≤
      R10.y0Norm ha Pr P M u_init.1 + R10.y0Norm ha Pr P M u_int.1 +
      R10.y0Norm ha Pr P M u1.1 + R10.y0Norm ha Pr P M u2.1 + R10.y0Norm ha Pr P M uf.1 := by
    rw [hW1]
    have t1 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom_ii hdom12f
    have t2 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom_init hdom_int
    have t3 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom12 hdomf
    have t4 := R10.y0Norm_add_le (Pr := Pr) (M := M) hP hdom1 hdom2
    linarith only [t1, t2, t3, t4]
  have hk : ‖W.2‖ ≤ ‖u_init.2‖ + ‖u_int.2‖ + ‖u1.2‖ + ‖u2.2‖ + ‖uf.2‖ := by
    rw [hW2]
    have t1 := norm_add_le (u_init.2 + u_int.2) (u1.2 + u2.2 + uf.2)
    have t2 := norm_add_le u_init.2 u_int.2
    have t3 := norm_add_le (u1.2 + u2.2) uf.2
    have t4 := norm_add_le u1.2 u2.2
    linarith only [t1, t2, t3, t4]
  have hd_le : ‖d_W‖ ≤ ‖d_init‖ + ‖d_int‖ + ‖d_eps‖ + ‖d1‖ + ‖d2‖ + ‖df‖ := by
    rw [hd]
    have t1 := norm_add_le (d_init + d_int + d_eps) (d1 + d2 + df)
    have t2 := norm_add_le (d_init + d_int) d_eps
    have t3 := norm_add_le d_init d_int
    have t4 := norm_add_le (d1 + d2) df
    have t5 := norm_add_le d1 d2
    linarith only [t1, t2, t3, t4, t5]
  unfold R10.y0C2Norm
  linarith only [hy1, hk, hd_le]

/-- Linearity of a `CLM` on a 5-term linear combination in `AugSpace a`. -/
lemma clm_lin5 {a : ℝ} (L : AugSpace a →L[ℂ] AugSpace a)
    (c1 c2 cf cκ : ℂ) (x1 x2 xf xp xρ : AugSpace a) :
    L (c1 • x1 + c2 • x2 + cf • xf + cκ • xp + xρ) =
      c1 • L x1 + c2 • L x2 + cf • L xf + cκ • L xp + L xρ := by
  simp only [map_add, map_smul]

/-- Five-term triangle + `M ≤ M'` monotonicity inequality for `FiveModeData.augYNorm`. -/
lemma augYNorm_lin5_le {ν β a M M' : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (hP1 : 1 ≤ refP ν β) (hMM' : M ≤ M')
    (hne : (R10.obsStrip (refP ν β) M).Nonempty) (α₁ α₂ αf κ₀ : ℝ)
    {o1 o2 of_ op oρ : AugSpace a}
    (h1 : R10.pairFormDomain D.ha o1.1) (h2 : R10.pairFormDomain D.ha o2.1)
    (hf : R10.pairFormDomain D.ha of_.1) (hp : R10.pairFormDomain D.ha op.1)
    (hρ : R10.pairFormDomain D.ha oρ.1) :
    S.augYNorm M ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op + oρ) ≤
      |α₁| * S.augYNorm M' o1 + |α₂| * S.augYNorm M' o2 +
      |αf| * S.augYNorm M' of_ + |κ₀| * S.augYNorm M' op + S.augYNorm M oρ := by
  have ha1 : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1).1 := by rw [Prod.smul_fst]; exact h1.smul _
  have ha2 : R10.pairFormDomain D.ha ((α₂ : ℂ) • o2).1 := by rw [Prod.smul_fst]; exact h2.smul _
  have haf : R10.pairFormDomain D.ha ((αf : ℂ) • of_).1 := by rw [Prod.smul_fst]; exact hf.smul _
  have hap : R10.pairFormDomain D.ha ((κ₀ : ℂ) • op).1 := by rw [Prod.smul_fst]; exact hp.smul _
  have h12 : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2).1 := by rw [Prod.fst_add]; exact ha1.add ha2
  have h12f : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_).1 := by rw [Prod.fst_add]; exact h12.add haf
  have h12fp : R10.pairFormDomain D.ha ((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op).1 := by rw [Prod.fst_add]; exact h12f.add hap
  have t1 := augYNorm_add_le S (M := M) h12fp hρ
  have t2 := augYNorm_add_le S (M := M) h12f hap
  have t3 := augYNorm_add_le S (M := M) h12 haf
  have t4 := augYNorm_add_le S (M := M) ha1 ha2
  have hmono : ∀ (o : AugSpace a), R10.pairFormDomain D.ha o.1 → S.augYNorm M o ≤ S.augYNorm M' o := fun o ho =>
    augYNormWithDeriv_mono_M S hP1 hMM' hne o _ ho
  have s1 := (augYNorm_smul_le S (M := M) (α₁ : ℂ) h1).trans
    (mul_le_mul_of_nonneg_left (hmono o1 h1) (norm_nonneg _))
  have s2 := (augYNorm_smul_le S (M := M) (α₂ : ℂ) h2).trans
    (mul_le_mul_of_nonneg_left (hmono o2 h2) (norm_nonneg _))
  have sf := (augYNorm_smul_le S (M := M) (αf : ℂ) hf).trans
    (mul_le_mul_of_nonneg_left (hmono of_ hf) (norm_nonneg _))
  have sp' := (augYNorm_smul_le S (M := M) (κ₀ : ℂ) hp).trans
    (mul_le_mul_of_nonneg_left (hmono op hp) (norm_nonneg _))
  simp only [Complex.norm_real, Real.norm_eq_abs] at s1 s2 sf sp'
  linarith only [t1, t2, t3, t4, s1, s2, sf, sp']

/-- Five-term triangle inequality for the first component norm `‖(·).1‖` in `AugSpace a`. -/
lemma fst_norm_lin5_le {a : ℝ} (α₁ α₂ αf κ₀ : ℝ) (o1 o2 of_ op oρ : AugSpace a) :
    ‖((α₁ : ℂ) • o1 + (α₂ : ℂ) • o2 + (αf : ℂ) • of_ + (κ₀ : ℂ) • op + oρ).1‖ ≤
      |α₁| * ‖o1.1‖ + |α₂| * ‖o2.1‖ + |αf| * ‖of_.1‖ + |κ₀| * ‖op.1‖ + ‖oρ.1‖ := by
  simp only [Prod.fst_add, Prod.smul_fst]
  have t1 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1 + (αf : ℂ) • of_.1 + (κ₀ : ℂ) • op.1) oρ.1
  have t2 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1 + (αf : ℂ) • of_.1) ((κ₀ : ℂ) • op.1)
  have t3 := norm_add_le ((α₁ : ℂ) • o1.1 + (α₂ : ℂ) • o2.1) ((αf : ℂ) • of_.1)
  have t4 := norm_add_le ((α₁ : ℂ) • o1.1) ((α₂ : ℂ) • o2.1)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs] at t1 t2 t3 t4
  linarith only [t1, t2, t3, t4]

/-- Density transfer of a pointwise inequality from `Ioo s₀ s₁` to `Icc s₀ s₁` for continuous functions. -/
lemma continuousOn_closure_Ioo_le {s₀ s₁ : ℝ} {f g : ℝ → ℝ}
    (hlt : s₀ < s₁) (hf : ContinuousOn f (Icc s₀ s₁)) (hg : ContinuousOn g (Icc s₀ s₁))
    (hle : ∀ s ∈ Ioo s₀ s₁, f s ≤ g s) : ∀ s ∈ Icc s₀ s₁, f s ≤ g s := by
  intro s hs
  have hmem : s ∈ closure (Ioo s₀ s₁) := by rw [closure_Ioo hlt.ne]; exact hs
  have : (𝓝[Ioo s₀ s₁] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hf' : Tendsto f (𝓝[Ioo s₀ s₁] s) (𝓝 (f s)) :=
    (hf s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  have hg' : Tendsto g (𝓝[Ioo s₀ s₁] s) (𝓝 (g s)) :=
    (hg s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  exact le_of_tendsto_of_tendsto hf' hg' (eventually_nhdsWithin_of_forall hle)

/-- `frameVarpi ν β ((PF.five β hβ).eig j) Np₀ ≤ Np₀.eval a * P ^ (ω / 2)` for `j ∈ frameModes`. -/
lemma amb_frameVarpi_rpow_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin)
    (hfive : Need.frozenallv4_five PF)
    (hrows1 : S.unstableparamv4_rows_part1 PF)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1)
    (Np₀ : PosPoly) (hNp₀_c0 : 1 ≤ Np₀.coeff 0) {ω_r : ℝ} (hω : 0 < ω_r) (hω2 : ω_r ≤ 2) :
    ∃ βϖ : ℝ, βmin ≤ βϖ ∧
      ∀ β (hβ : βmin ≤ β), βϖ ≤ β →
        ∀ j ∈ frameModes,
          frameVarpi ν β ((PF.five β hβ).eig j) Np₀ ≤ Np₀.eval (refA ν β) * (refP ν β) ^ (ω_r / 2) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨_, _, _, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βrows, _, _, hlim1⟩ := hrows1 hν23 hν1
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  set δ : ℝ := ν * ω_r / 6
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨βlam, hβlam⟩ := (Metric.tendsto_atTop.mp hlim1) δ hδ
  obtain ⟨βμ, hβμ⟩ := eventually_poly_rpow_neg_le hν12 hν1 (show (0 : ℝ) < 1 by norm_num)
    (show 0 < δ / 1024 by positivity) ((PosPoly.linear 1 1 one_pos zero_le_one).pow 2)
  let βlog : ℝ := Real.exp (2 / δ)
  let βϖ : ℝ := max (max (max βmin βfive) (max βrows βsc)) (max (max βlam βμ) βlog)
  refine ⟨βϖ, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβϖ j hj => ?_⟩
  have hβ_five : βfive ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβϖ
  have hβ_sc : βsc ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβϖ
  have hβ_lam : βlam ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβϖ
  have hβ_μ : βμ ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβϖ
  have hβ_log : βlog ≤ β := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβϖ
  have hsc := hsc_all β hβ_sc
  have hfv := hfive_all β hβ hβ_five
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  have ha5 : 50000 ≤ a := hsc.1
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hsc.2.2.2.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hβP : β ≤ P := hsc.2.2.2.2.2.1
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_log
  have hμ0 : 0 < μ := hsc.2.2.2.2.2.2.2.2.2.2.1
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
  have h2log : 2 / Real.log P ≤ δ := by
    have h1 : 2 / δ ≤ Real.log P := by
      have h0 : 2 / δ ≤ Real.log β := by rw [← Real.log_exp (2 / δ)]; exact Real.log_le_log (Real.exp_pos _) hβ_log
      exact h0.trans (Real.log_le_log hβpos hβP)
    rw [div_le_iff₀ hlogP_pos]
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    have hmul : δ * (2 / δ) = 2 := mul_div_cancel₀ 2 hδ.ne'
    linarith only [this, hmul]
  have hμa : μ / a ≤ δ := by
    have h1 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP_ge : β ≤ P ^ (1 / ν) := by
      have hνinv : 1 ≤ 1 / ν := by rw [one_le_div hν0]; exact hν1.le
      calc β ≤ P := hβP
        _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
        _ ≤ P ^ (1 / ν) := Real.rpow_le_rpow_of_exponent_le hP1 hνinv
    have hμβ : μ * β ≤ 1024 * a ^ 3 := (mul_le_mul_of_nonneg_left hP_ge hμ0.le).trans h1
    have hsm := hβμ β hβ_μ
    rw [PosPoly.eval_pow, PosPoly.eval_linear, one_mul] at hsm
    have ha_le : a ≤ 1 + a := by linarith only [ha0]
    have hsq : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ ha0.le ha_le 2
    have hsm' : a ^ 2 * β ^ (-1 : ℝ) ≤ δ / 1024 :=
      (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hβpos.le _)).trans hsm
    have hinv : β⁻¹ = β ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    rw [div_le_iff₀ ha0]
    have hμ_le : μ ≤ 1024 * a ^ 3 * β⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hβpos]; exact hμβ
    calc μ ≤ 1024 * a ^ 3 * β ^ (-1 : ℝ) := by rwa [← hinv]
      _ = 1024 * (a ^ 2 * β ^ (-1 : ℝ)) * a := by ring
      _ ≤ 1024 * (δ / 1024) * a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm' (by norm_num)) ha0.le
      _ = δ * a := by ring
  have h1lam : 1 - (PF.five β hβ).eig j / a ≤ δ := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have hd := hβlam β hβ_lam
      simp only [hβ, ↓reduceDIte, Real.dist_eq] at hd
      linarith only [(abs_lt.mp hd).1]
    · have hge : (18 / 10 : ℝ) * a ≤ (PF.five β hβ).eig .frame2 := hfv.2.2.2.2.2.2.2.2.1
      have hdiv : (18 / 10 : ℝ) ≤ (PF.five β hβ).eig .frame2 / a := (le_div_iff₀ ha0).mpr hge
      linarith only [hdiv, hδ]
  have hfD_le : frameDelta ν β ((PF.five β hβ).eig j) ≤ 3 * δ := by
    unfold frameDelta
    have hsub : 1 - ((PF.five β hβ).eig j - μ) / a = (1 - (PF.five β hβ).eig j / a) + μ / a := by
      field_simp [ha0.ne']; ring
    have hmax : max 0 (1 - ((PF.five β hβ).eig j - μ) / a) ≤ 2 * δ :=
      max_le (by linarith only [hδ]) (by rw [hsub]; linarith only [h1lam, hμa])
    linarith only [hmax, h2log]
  set γ : ℝ := ν⁻¹ * frameDelta ν β ((PF.five β hβ).eig j)
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ, frameDelta]
    exact mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) hlogP_pos.le))
  have hγ_le : γ ≤ ω_r / 2 := by
    dsimp only [γ]
    calc ν⁻¹ * frameDelta ν β ((PF.five β hβ).eig j)
        ≤ ν⁻¹ * (3 * δ) := mul_le_mul_of_nonneg_left hfD_le (inv_nonneg.mpr hν0.le)
      _ = ω_r / 2 := by dsimp only [δ]; field_simp [hν0.ne']; ring
  have hγ_le1 : γ ≤ 1 := by linarith only [hγ_le, hω2]
  have hNp1 : 1 ≤ Np₀.eval a := by
    have h0 : 0 ∈ Finset.range (Np₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : Np₀.coeff 0 ≤ Np₀.eval a := by
      unfold PosPoly.eval
      simpa only [pow_zero, mul_one] using Finset.single_le_sum (f := fun k => Np₀.coeff k * a ^ k)
        (fun k _ => mul_nonneg (Np₀.nonneg k) (pow_nonneg ha0.le k)) h0
    exact hNp₀_c0.trans hle
  unfold frameVarpi
  change (Np₀.eval a * P) ^ γ ≤ Np₀.eval a * P ^ (ω_r / 2)
  rw [Real.mul_rpow (by linarith only [hNp1]) hP0.le]
  exact mul_le_mul
    ((Real.rpow_le_rpow_of_exponent_le hNp1 hγ_le1).trans_eq (Real.rpow_one _))
    (Real.rpow_le_rpow_of_exponent_le hP1 hγ_le)
    (Real.rpow_nonneg hP0.le _) (by linarith only [hNp1])

/-- Extract `MemLp ρ₀u, ρ₀v`, `|α₁|, |α₂|, |αf|`, and the **`Ninit`-independent** bound on `|κ₀|`
directly from `InitFormI0`, `ExactGaugeH3On`, and `(T3), (T8)` at `s₀`. -/
lemma init_coords_and_kappa0_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nfc Npin Np₀ : PosPoly} {sp : SharpTubeParams} {C0 : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ : ℝ} {α₁ α₂ αf κ₀ : ℝ} {ρ₀u ρ₀v : ℝ → ℝ}
    (hβ₀ : βmin ≤ y.β s₀)
    (ha₀5 : 50000 ≤ refA ν (y.β s₀)) (hP₀8 : 10 ^ 8 ≤ refP ν (y.β s₀))
    (hC0 : 0 < C0) (hΔ₀_pos : 0 < deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀))
    (hH3_k0 : y.k s₀ = pinFnAt wPin ν (y.β s₀)
      ((y.state s₀).remRu PF ρ χ F T hβ₀) ((y.state s₀).remRv PF ρ χ F T hβ₀))
    (hT3_0 : ∀ x ≥ 0, |(y.state s₀).filtWu PF ρ χ F T hβ₀ x| + |(y.state s₀).filtWv PF ρ χ F T hβ₀ x| +
      |(y.state s₀).remRu PF ρ χ F T hβ₀ x| + |(y.state s₀).remRv PF ρ χ F T hβ₀ x| ≤
      sp.CP.eval (refA ν (y.β s₀)) * refP ν (y.β s₀) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) * (1 + x) ^ 2)
    (hT8_0 : |(y.state s₀).frameA PF ρ χ F T hβ₀ .frame1| ≤ sp.eps1 * deltaFlat ρ (refP ν (y.β s₀)) (deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ∧
      |(y.state s₀).frameA PF ρ χ F T hβ₀ .frame2| ≤ sp.eps2 * deltaFlat ρ (refP ν (y.β s₀)) (deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀)) ∧
      |(y.state s₀).fastZf PF ρ χ F T hβ₀| ≤ sp.Pf.recip (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) / refP ν (y.β s₀))
    (hNeg : IsNegligible PF C (y.β s₀) ρ₀u ρ₀v)
    (hWu : ∀ x, (y.state s₀).filtWu PF ρ χ F T hβ₀ x =
      α₁ * ((PF.five (y.β s₀) hβ₀).phiU .frame1 x - (PF.five (y.β s₀) hβ₀).kMode .frame1 * refFaU ν (y.β s₀) x) +
      α₂ * ((PF.five (y.β s₀) hβ₀).phiU .frame2 x - (PF.five (y.β s₀) hβ₀).kMode .frame2 * refFaU ν (y.β s₀) x) +
      αf * ((PF.five (y.β s₀) hβ₀).phiU .fast x - (PF.five (y.β s₀) hβ₀).kMode .fast * refFaU ν (y.β s₀) x) -
      κ₀ * refFaU ν (y.β s₀) x + ρ₀u x)
    (hWv : ∀ x, (y.state s₀).filtWv PF ρ χ F T hβ₀ x =
      α₁ * ((PF.five (y.β s₀) hβ₀).phiV .frame1 x - (PF.five (y.β s₀) hβ₀).kMode .frame1 * refFaV ν (y.β s₀) x) +
      α₂ * ((PF.five (y.β s₀) hβ₀).phiV .frame2 x - (PF.five (y.β s₀) hβ₀).kMode .frame2 * refFaV ν (y.β s₀) x) +
      αf * ((PF.five (y.β s₀) hβ₀).phiV .fast x - (PF.five (y.β s₀) hβ₀).kMode .fast * refFaV ν (y.β s₀) x) -
      κ₀ * refFaV ν (y.β s₀) x + ρ₀v x)
    (hk0 : y.k s₀ = α₁ * (PF.five (y.β s₀) hβ₀).kMode .frame1 +
      α₂ * (PF.five (y.β s₀) hβ₀).kMode .frame2 + αf * (PF.five (y.β s₀) hβ₀).kMode .fast + κ₀)
    (hlam1 : (9 / 10) * refA ν (y.β s₀) ≤ (PF.five (y.β s₀) hβ₀).eig .frame1 ∧
      (PF.five (y.β s₀) hβ₀).eig .frame1 ≤ (11 / 10) * refA ν (y.β s₀))
    (hlam2 : (18 / 10) * refA ν (y.β s₀) ≤ (PF.five (y.β s₀) hβ₀).eig .frame2 ∧
      (PF.five (y.β s₀) hβ₀).eig .frame2 ≤ (22 / 10) * refA ν (y.β s₀))
    (hcf_bd : |(PF.five (y.β s₀) hβ₀).pinCoeff .fast| ≤ Nfc.eval (refA ν (y.β s₀)))
    (hkf_bd : |(PF.five (y.β s₀) hβ₀).kMode .fast| ≤ Nfc.eval (refA ν (y.β s₀)) / refP ν (y.β s₀))
    (hpsi_fr : ∀ j ∈ frameModes, ‖(PF.five (y.β s₀) hβ₀).psi j‖ ≤
      2 * Npin.eval (refA ν (y.β s₀)) * Np₀.eval (refA ν (y.β s₀)) * refA ν (y.β s₀) * refP ν (y.β s₀))
    (hpsi_fa : ‖(PF.five (y.β s₀) hβ₀).psi .fast‖ ≤ C0) :
    let a₀ := refA ν (y.β s₀)
    let P₀ := refP ν (y.β s₀)
    let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
    let Δb₀ := deltaFlat ρ P₀ Δ₀
    MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure a₀) ∧
    MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure a₀) ∧
    |α₁| ≤ sp.eps1 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) ∧
    |α₂| ≤ sp.eps2 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) ∧
    |αf| ≤ sp.Pf.recip a₀ * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) ∧
    |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * Nfc.eval a₀ * |αf| + P₀ ^ (-C.H0) := by
  set β₀ := y.β s₀; set a₀ := refA ν β₀; set P₀ := refP ν β₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀; set Δb₀ := deltaFlat ρ P₀ Δ₀
  set S₀ := PF.five β₀ hβ₀
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  -- Exact decomposition of `R₀ = (Ru₀, Rv₀)`: all `Fa₀` terms cancel!
  set Ru₀ := (y.state s₀).remRu PF ρ χ F T hβ₀
  set Rv₀ := (y.state s₀).remRv PF ρ χ F T hβ₀
  have hRu_eq : ∀ x, Ru₀ x = α₁ * S₀.phiU .frame1 x + α₂ * S₀.phiU .frame2 x + αf * S₀.phiU .fast x + ρ₀u x := fun x => by
    have hw : (y.state s₀).filtWu PF ρ χ F T hβ₀ x = Ru₀ x - y.k s₀ * refFaU ν β₀ x := rfl
    have h1 := hWu x; rw [hw, hk0] at h1; linarith only [h1]
  have hRv_eq : ∀ x, Rv₀ x = α₁ * S₀.phiV .frame1 x + α₂ * S₀.phiV .frame2 x + αf * S₀.phiV .fast x + ρ₀v x := fun x => by
    have hw : (y.state s₀).filtWv PF ρ χ F T hβ₀ x = Rv₀ x - y.k s₀ * refFaV ν β₀ x := rfl
    have h1 := hWv x; rw [hw, hk0] at h1; linarith only [h1]
  -- Continuity and `MemLp` of `Ru₀, Rv₀`, hence `ρ₀u, ρ₀v`!
  have hRu_cont : ContinuousOn Ru₀ (Ici 0) := by
    have h1 := (phi_continuousOn S₀ .frame1).1; have h2 := (phi_continuousOn S₀ .frame2).1
    have hf := (phi_continuousOn S₀ .fast).1
    have hρc : ContinuousOn ρ₀u (Ici 0) := hNeg.1.continuous.continuousOn
    exact (((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).add (continuousOn_const.mul hf)).add hρc |>.congr
      fun x _ => hRu_eq x
  have hRv_cont : ContinuousOn Rv₀ (Ici 0) := by
    have h1 := (phi_continuousOn S₀ .frame1).2; have h2 := (phi_continuousOn S₀ .frame2).2
    have hf := (phi_continuousOn S₀ .fast).2
    have hρc : ContinuousOn ρ₀v (Ici 0) := hNeg.2.1.continuous.continuousOn
    exact (((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).add (continuousOn_const.mul hf)).add hρc |>.congr
      fun x _ => hRv_eq x
  have hM_nn : 0 ≤ sp.CP.eval a₀ * P₀ * Δ₀ := mul_nonneg (mul_nonneg (sp.CP.eval_nonneg ha₀0.le) hP₀0.le) hΔ₀_pos.le
  have hRu_mem : MemLp (fun x => (Ru₀ x : ℂ)) 2 (ouMeasure a₀) :=
    memLp_of_contOn_poly (k := 2) ha₀0 hM_nn hRu_cont fun x hx => by
      have h := hT3_0 x hx; linarith only [h, abs_nonneg ((y.state s₀).filtWu PF ρ χ F T hβ₀ x),
        abs_nonneg ((y.state s₀).filtWv PF ρ χ F T hβ₀ x), abs_nonneg (Rv₀ x)]
  have hRv_mem : MemLp (fun x => (Rv₀ x : ℂ)) 2 (ouMeasure a₀) :=
    memLp_of_contOn_poly (k := 2) ha₀0 hM_nn hRv_cont fun x hx => by
      have h := hT3_0 x hx; linarith only [h, abs_nonneg ((y.state s₀).filtWu PF ρ χ F T hβ₀ x),
        abs_nonneg ((y.state s₀).filtWv PF ρ χ F T hβ₀ x), abs_nonneg (Ru₀ x)]
  have hφ1_m := phi_memLp_of_five S₀ .frame1
  have hφ2_m := phi_memLp_of_five S₀ .frame2
  have hφf_m := phi_memLp_of_five S₀ .fast
  have hρu_mem : MemLp (fun x => (ρ₀u x : ℂ)) 2 (ouMeasure a₀) := by
    have hfun : (fun x => (ρ₀u x : ℂ)) = fun x =>
        (Ru₀ x : ℂ) - (((α₁ : ℂ) * (S₀.phiU .frame1 x : ℂ) + (α₂ : ℂ) * (S₀.phiU .frame2 x : ℂ)) +
          (αf : ℂ) * (S₀.phiU .fast x : ℂ)) := by
      funext x; have h := hRu_eq x; have h' : ρ₀u x = Ru₀ x - ((α₁ * S₀.phiU .frame1 x + α₂ * S₀.phiU .frame2 x) + αf * S₀.phiU .fast x) := by linarith only [h]
      rw [h']; push_cast; ring
    rw [hfun]
    exact hRu_mem.sub (((hφ1_m.1.const_mul _).add (hφ2_m.1.const_mul _)).add (hφf_m.1.const_mul _))
  have hρv_mem : MemLp (fun x => (ρ₀v x : ℂ)) 2 (ouMeasure a₀) := by
    have hfun : (fun x => (ρ₀v x : ℂ)) = fun x =>
        (Rv₀ x : ℂ) - (((α₁ : ℂ) * (S₀.phiV .frame1 x : ℂ) + (α₂ : ℂ) * (S₀.phiV .frame2 x : ℂ)) +
          (αf : ℂ) * (S₀.phiV .fast x : ℂ)) := by
      funext x; have h := hRv_eq x; have h' : ρ₀v x = Rv₀ x - ((α₁ * S₀.phiV .frame1 x + α₂ * S₀.phiV .frame2 x) + αf * S₀.phiV .fast x) := by linarith only [h]
      rw [h']; push_cast; ring
    rw [hfun]
    exact hRv_mem.sub (((hφ1_m.2.const_mul _).add (hφ2_m.2.const_mul _)).add (hφf_m.2.const_mul _))
  -- Exact `H2Space a₀` identity `R₀X = α₁ • φ₁ + α₂ • φ₂ + αf • φf + ρ₀X`
  set R₀X : H2Space a₀ := (R10.toLpOU a₀ (fun x => (Ru₀ x : ℂ)), R10.toLpOU a₀ (fun x => (Rv₀ x : ℂ)))
  set ρ₀X : H2Space a₀ := (R10.toLpOU a₀ (fun x => (ρ₀u x : ℂ)), R10.toLpOU a₀ (fun x => (ρ₀v x : ℂ)))
  have hφ_toLp : ∀ j, (S₀.phi j : H2Space a₀) =
      (R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ)), R10.toLpOU a₀ (fun x => (S₀.phiV j x : ℂ))) := fun j =>
    pair_eq_toLpOU_of_real (PF.coupled β₀ hβ₀).ha (R10.pairFormDomain.of_ouDomain (S₀.phi j).2) (S₀.hphi_real j)
  have hR₀X_eq : R₀X = (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀) + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀) +
      (αf : ℂ) • (S₀.phi .fast : H2Space a₀) + ρ₀X := by
    ext1
    · change R10.toLpOU a₀ (fun x => (Ru₀ x : ℂ)) =
        (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀).1 + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀).1 +
        (αf : ℂ) • (S₀.phi .fast : H2Space a₀).1 + R10.toLpOU a₀ (fun x => (ρ₀u x : ℂ))
      rw [hφ_toLp .frame1, hφ_toLp .frame2, hφ_toLp .fast]; dsimp only
      rw [R10.toLpOU_eq_of_memLp hRu_mem, R10.toLpOU_eq_of_memLp (a := a₀) hφ1_m.1,
        R10.toLpOU_eq_of_memLp (a := a₀) hφ2_m.1, R10.toLpOU_eq_of_memLp (a := a₀) hφf_m.1,
        R10.toLpOU_eq_of_memLp hρu_mem]
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
        ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRu_eq x]; push_cast; ring
    · change R10.toLpOU a₀ (fun x => (Rv₀ x : ℂ)) =
        (α₁ : ℂ) • (S₀.phi .frame1 : H2Space a₀).2 + (α₂ : ℂ) • (S₀.phi .frame2 : H2Space a₀).2 +
        (αf : ℂ) • (S₀.phi .fast : H2Space a₀).2 + R10.toLpOU a₀ (fun x => (ρ₀v x : ℂ))
      rw [hφ_toLp .frame1, hφ_toLp .frame2, hφ_toLp .fast]; dsimp only
      rw [R10.toLpOU_eq_of_memLp hRv_mem, R10.toLpOU_eq_of_memLp (a := a₀) hφ1_m.2,
        R10.toLpOU_eq_of_memLp (a := a₀) hφ2_m.2, R10.toLpOU_eq_of_memLp (a := a₀) hφf_m.2,
        R10.toLpOU_eq_of_memLp hρv_mem]
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
        ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRv_eq x]; push_cast; ring
  -- Negligible bounds at `β = β₀`: `|pinFnAt ρ₀| ≤ P₀^{-C.H0}` and `‖ρ₀X‖ ≤ P₀^{-C.H0}`
  have hNeg0 : |pinFnAt wPin ν β₀ ρ₀u ρ₀v| ≤ P₀ ^ (-C.H0) ∧ ‖ρ₀X‖ ≤ P₀ ^ (-C.H0) := by
    obtain ⟨hdom_ρ, hlam_ρ⟩ := hNeg.2.2 β₀ hβ₀ le_rfl
    have h := hlam_ρ a₀ ⟨by linarith only [ha₀0], by linarith only [ha₀0]⟩
    rw [div_self hP₀0.ne', Real.one_rpow, mul_one] at h
    have hcut_ge : -1 ≤ cutPoint C.Kout P₀ := by
      unfold cutPoint
      have hKout_nn : 0 ≤ C.Kout := by
        have h1 := C.hKout_eq
        have h2 : 0 ≤ C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        linarith only [h1, h2, abs_nonneg innerC0]
      have hnum : -1 ≤ (C.Kout * Real.log P₀ - innerC0) / P₀ := by
        rw [le_div_iff₀ hP₀0]; have := mul_nonneg hKout_nn (Real.log_nonneg hP₀1)
        linarith only [this, (abs_le.mp abs_innerC0_le).2, hP₀8]
      linarith only [hnum]
    let res := (a₀ : ℂ) • ρ₀X - S₀.artOp ⟨ρ₀X, hdom_ρ⟩
    have hpnn : 0 ≤ prepFnNorm a₀ P₀ C.H C.Jsp C.Kout
        (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.1 |x|).re)
        (fun x => (ouRep (PF.coupled β₀ hβ₀).ha res.2 |x|).re) :=
      prepFnNorm_nonneg hP₀0.le hcut_ge _ _
    have hxnn : 0 ≤ √P₀ * x2Norm a₀ ρ₀u ρ₀v := mul_nonneg (Real.sqrt_nonneg _) (x2Norm_nonneg _ _ _)
    have hpinn : 0 ≤ P₀ * |pinFnAt wPin ν β₀ ρ₀u ρ₀v| := mul_nonneg hP₀0.le (abs_nonneg _)
    have hsq1 : 1 ≤ √P₀ := by have := Real.sqrt_le_sqrt hP₀1; rwa [Real.sqrt_one] at this
    refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hP₀1).trans (by linarith only [h, hpnn, hxnn]), ?_⟩
    have hnorm := norm_pair_toLpOU_le_x2Norm hρu_mem hρv_mem
    have hx2_le : x2Norm a₀ ρ₀u ρ₀v ≤ P₀ ^ (-C.H0) :=
      (le_mul_of_one_le_left (x2Norm_nonneg _ _ _) hsq1).trans (by linarith only [h, hpnn, hpinn])
    exact hnorm.trans hx2_le
  -- Bound `|α₁|, |α₂|, |αf|` via biorthogonality `S₀.hbiorth` and `(T8)`
  have hP0_H0_8 : P₀ ^ (-C.H0) ≤ P₀ ^ (-8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP₀1 (by linarith only [C.hH0])
  have hP0_1_8 : P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) := by
    calc P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (1 : ℝ) * P₀ ^ (-8 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ (1 + (-8 : ℝ)) := (Real.rpow_add hP₀0 1 (-8)).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have hpsi_apply : ∀ j ∈ unstableModes,
      S₀.psiFn j Ru₀ Rv₀ = (if j = .frame1 then α₁ else if j = .frame2 then α₂ else αf) + S₀.psiFn j ρ₀u ρ₀v := fun j hj => by
    unfold FiveModeData.psiFn
    change (S₀.psi j R₀X).re = _
    rw [hR₀X_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      S₀.hbiorth j .frame1, S₀.hbiorth j .frame2, S₀.hbiorth j .fast]
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;>
      (simp [smul_eq_mul, Complex.add_re, Complex.ofReal_re]; rfl)
  have hα1 : |α₁| ≤ sp.eps1 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
    have h1 := hpsi_apply .frame1 (by simp [unstableModes]); simp only [↓reduceIte] at h1
    have hfr : (y.state s₀).frameA PF ρ χ F T hβ₀ .frame1 = S₀.psiFn .frame1 Ru₀ Rv₀ := by
      unfold ChartState.frameA; change S₀.pinCoeff .frame1 * S₀.psiFn .frame1 Ru₀ Rv₀ = _
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), one_mul]
    have hρ : |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
      have hb : |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ ‖S₀.psi .frame1‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .frame1).le_opNorm ρ₀X)
      have hps := hpsi_fr .frame1 (by simp [frameModes])
      calc |S₀.psiFn .frame1 ρ₀u ρ₀v| ≤ (2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀) * P₀ ^ (-8 : ℝ) :=
            hb.trans (mul_le_mul hps (hNeg0.2.trans hP0_H0_8) (norm_nonneg _)
              (by have := Npin.eval_nonneg ha₀0.le; have := Np₀.eval_nonneg ha₀0.le; positivity))
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by rw [hP0_1_8]
    have htri : |α₁| ≤ |S₀.psiFn .frame1 Ru₀ Rv₀| + |S₀.psiFn .frame1 ρ₀u ρ₀v| := by
      rw [show α₁ = S₀.psiFn .frame1 Ru₀ Rv₀ - S₀.psiFn .frame1 ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    rw [hfr] at hT8_0
    linarith only [htri, hT8_0.1, hρ]
  have hα2 : |α₂| ≤ sp.eps2 * Δb₀ + 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
    have h1 := hpsi_apply .frame2 (by simp [unstableModes]); simp only [show ModeIdx.frame2 ≠ .frame1 by decide, ↓reduceIte] at h1
    have hfr : (y.state s₀).frameA PF ρ χ F T hβ₀ .frame2 = S₀.psiFn .frame2 Ru₀ Rv₀ := by
      unfold ChartState.frameA; change S₀.pinCoeff .frame2 * S₀.psiFn .frame2 Ru₀ Rv₀ = _
      rw [pinCoeff_frame_eq_one S₀ (by simp [frameModes]), one_mul]
    have hρ : |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by
      have hb : |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ ‖S₀.psi .frame2‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .frame2).le_opNorm ρ₀X)
      have hps := hpsi_fr .frame2 (by simp [frameModes])
      calc |S₀.psiFn .frame2 ρ₀u ρ₀v| ≤ (2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀) * P₀ ^ (-8 : ℝ) :=
            hb.trans (mul_le_mul hps (hNeg0.2.trans hP0_H0_8) (norm_nonneg _)
              (by have := Npin.eval_nonneg ha₀0.le; have := Np₀.eval_nonneg ha₀0.le; positivity))
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
        _ = 2 * Npin.eval a₀ * Np₀.eval a₀ * a₀ * P₀ ^ (-7 : ℝ) := by rw [hP0_1_8]
    have htri : |α₂| ≤ |S₀.psiFn .frame2 Ru₀ Rv₀| + |S₀.psiFn .frame2 ρ₀u ρ₀v| := by
      rw [show α₂ = S₀.psiFn .frame2 Ru₀ Rv₀ - S₀.psiFn .frame2 ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    rw [hfr] at hT8_0
    linarith only [htri, hT8_0.2.1, hρ]
  have hαf : |αf| ≤ sp.Pf.recip a₀ * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) := by
    have h1 := hpsi_apply .fast (by simp [unstableModes])
    simp only [show ModeIdx.fast ≠ .frame1 by decide, show ModeIdx.fast ≠ .frame2 by decide, ↓reduceIte] at h1
    have hρ : |S₀.psiFn .fast ρ₀u ρ₀v| ≤ C0 * P₀ ^ (-8 : ℝ) := by
      have hb : |S₀.psiFn .fast ρ₀u ρ₀v| ≤ ‖S₀.psi .fast‖ * ‖ρ₀X‖ :=
        (Complex.abs_re_le_norm _).trans ((S₀.psi .fast).le_opNorm ρ₀X)
      exact hb.trans (mul_le_mul hpsi_fa (hNeg0.2.trans hP0_H0_8) (norm_nonneg _) hC0.le)
    have htri : |αf| ≤ |S₀.psiFn .fast Ru₀ Rv₀| + |S₀.psiFn .fast ρ₀u ρ₀v| := by
      rw [show αf = S₀.psiFn .fast Ru₀ Rv₀ - S₀.psiFn .fast ρ₀u ρ₀v by linarith only [h1]]
      exact abs_sub _ _
    have hfa : (y.state s₀).fastZf PF ρ χ F T hβ₀ = S₀.psiFn .fast Ru₀ Rv₀ := rfl
    rw [hfa] at hT8_0
    linarith only [htri, hT8_0.2.2, hρ]
  -- Exact formula for `κ₀` via `S₀.ellCLM R₀X` → `Ninit`-independent bound!
  have hκ₀_eq : κ₀ = α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) +
      αf * (S₀.pinCoeff .fast - S₀.kMode .fast) + pinFnAt wPin ν β₀ ρ₀u ρ₀v := by
    have hell := congrArg (fun u => (S₀.ellCLM u).re) hR₀X_eq
    have hL : (S₀.ellCLM R₀X).re = y.k s₀ := by
      rw [ellCLM_toLpOU_eq_pinFnAt S₀ hRv_mem, Complex.ofReal_re, ← hH3_k0]
    have hφc : ∀ j, S₀.ellCLM (S₀.phi j : H2Space a₀) = (S₀.pinCoeff j : ℂ) := fun j => by
      rw [hφ_toLp j, ellCLM_toLpOU_eq_pinFnAt S₀ (phi_memLp_of_five S₀ j).2, ← pinCoeff_eq_pinFnAt S₀ j]
    rw [hL, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      hφc .frame1, hφc .frame2, hφc .fast, ellCLM_toLpOU_eq_pinFnAt S₀ hρv_mem] at hell
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hell
    linarith only [hell, hk0]
  have hframe_diff : ∀ j ∈ frameModes, |S₀.pinCoeff j - S₀.kMode j| ≤ 3 * a₀ * P₀⁻¹ := fun j hj => by
    have hlam : 9 / 10 * a₀ ≤ S₀.eig j ∧ S₀.eig j ≤ 22 / 10 * a₀ := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨hlam1.1, by linarith only [hlam1.2, ha₀0]⟩
      · exact ⟨by linarith only [hlam2.1, ha₀0], hlam2.2⟩
    have hcj : S₀.pinCoeff j = 1 := pinCoeff_frame_eq_one S₀ hj
    have hpos : 0 < S₀.eig j + P₀ := by linarith only [hlam.1, ha₀5, hP₀8]
    have hle : |S₀.eig j| ≤ 3 * a₀ := by rw [abs_le]; constructor <;> linarith only [hlam.1, hlam.2, ha₀5]
    have heq : S₀.pinCoeff j - S₀.kMode j = S₀.eig j / (S₀.eig j + P₀) := by
      unfold FiveModeData.kMode; change S₀.pinCoeff j - P₀ * S₀.pinCoeff j / (S₀.eig j + P₀) = _
      rw [hcj]; field_simp [hpos.ne']; ring
    rw [heq, abs_div, abs_of_pos hpos, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hle hP₀0 (by linarith only [hlam.1, ha₀5])
  have hfast_diff : |S₀.pinCoeff .fast - S₀.kMode .fast| ≤ 2 * Nfc.eval a₀ := by
    have h1 := abs_sub (S₀.pinCoeff .fast) (S₀.kMode .fast)
    have h2 : |S₀.kMode .fast| ≤ Nfc.eval a₀ := hkf_bd.trans (div_le_self (Nfc.eval_nonneg ha₀0.le) hP₀1)
    linarith only [h1, hcf_bd, h2]
  have hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * Nfc.eval a₀ * |αf| + P₀ ^ (-C.H0) := by
    rw [hκ₀_eq]
    have t1 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2) + αf * (S₀.pinCoeff .fast - S₀.kMode .fast)) (pinFnAt wPin ν β₀ ρ₀u ρ₀v)
    have t2 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1) +
      α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2)) (αf * (S₀.pinCoeff .fast - S₀.kMode .fast))
    have t3 := abs_add_le (α₁ * (S₀.pinCoeff .frame1 - S₀.kMode .frame1))
      (α₂ * (S₀.pinCoeff .frame2 - S₀.kMode .frame2))
    rw [abs_mul] at t2; rw [abs_mul, abs_mul] at t3
    have d1 := mul_le_mul_of_nonneg_left (hframe_diff .frame1 (by simp [frameModes])) (abs_nonneg α₁)
    have d2 := mul_le_mul_of_nonneg_left (hframe_diff .frame2 (by simp [frameModes])) (abs_nonneg α₂)
    have df := mul_le_mul_of_nonneg_left hfast_diff (abs_nonneg αf)
    linarith only [t1, t2, t3, d1, d2, df, hNeg0.1]
  exact ⟨hρu_mem, hρv_mem, hα1, hα2, hαf, hκ₀_bd⟩

/-- `Tendsto (fun β => (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β)) atTop (𝓝 0)` for any `ξ₀ > 0`. -/
lemma tendsto_vartheta_frakC {ν ξ₀ : ℝ} (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hξ₀ : 0 < ξ₀)
    (sp : SharpTubeParams) :
    Tendsto (fun β => (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β)) atTop (𝓝 0) := by
  let Pfrak : PosPoly := PosPoly.add (PosPoly.const 1 one_pos)
    (PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.add sp.CP sp.CG) sp.K1) sp.Xstar)
      ((PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.const 1 one_pos) sp.CD) sp.CZ)
        (PosPoly.add sp.K (PosPoly.const 1 one_pos))).pow 2))
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨βsm, hβsm⟩ := eventually_poly_rpow_neg_le hν12 hν1 hξ₀ (half_pos hε) Pfrak
  refine ⟨max (max βsc βsm) 1, fun β hβ => ?_⟩
  have hsc := hsc_all β ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ)
  have hsm := hβsm β ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ)
  have ha0 : 0 < refA ν β := by linarith only [hsc.1]
  have hP0 : 0 < refP ν β := by linarith only [hsc.2.2.2.2.1]
  have hβP : β ≤ refP ν β := hsc.2.2.2.2.2.1
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hβ)
  have hfrak_nn : 0 ≤ sp.frakC (refA ν β) := by
    unfold SharpTubeParams.frakC
    have := sp.CP.eval_nonneg ha0.le; have := sp.CG.eval_nonneg ha0.le
    have := sp.K1.eval_nonneg ha0.le; have := sp.Xstar.eval_nonneg ha0.le; positivity
  have hfrak_le : sp.frakC (refA ν β) ≤ Pfrak.eval (refA ν β) := by
    unfold SharpTubeParams.frakC; dsimp only [Pfrak]
    simp only [PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; linarith only []
  have hrp : (refP ν β) ^ (-ξ₀) ≤ β ^ (-ξ₀) :=
    Real.rpow_le_rpow_of_nonpos hβpos hβP (by linarith only [hξ₀])
  have hval_nn : 0 ≤ (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β) :=
    mul_nonneg (Real.rpow_nonneg hP0.le _) hfrak_nn
  have hval_le : (refP ν β) ^ (-ξ₀) * sp.frakC (refA ν β) ≤ ε / 2 :=
    (mul_le_mul hrp hfrak_le hfrak_nn (Real.rpow_nonneg hβpos.le _)).trans (by linarith only [hsm])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  linarith only [hval_le, hε]

/-- Opaque smallness threshold lemma hiding all composite `PosPoly` constructions from `uc8_ambient_of`. -/
lemma ambient_decay_thresholds {ν : ℝ} {ρ : ℕ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hp1 : 1 < pExp ρ)
    (M₀ Np₀ N_ode N_init N_neg Nfc Npin NFa Nθ Nsharp : PosPoly) (sp : SharpTubeParams)
    {ξ₀ ce_hi cM0 cBlo C0 : ℝ}
    (hξ₀ : 0 < ξ₀) (hce : 0 < ce_hi) (hcM0 : 0 < cM0) (hcBlo : 0 < cBlo) (hC0 : 0 < C0) :
    ∃ βsm : ℝ, ∀ β ≥ βsm,
      let a := refA ν β
      let spC := sp.frakC a
      -- (0) `Δ ≤ 1 / 2` and `ce_hi * a * β ^ (-pExp ρ) ≤ 1`
      M₀.eval a * β ^ (-(pExp ρ - 1)) ≤ 1 / 2 ∧
      ce_hi * (1 + a) * β ^ (-pExp ρ) ≤ 1 ∧
      -- (Y1) Unstable frame modes
      (sp.eps1 + sp.eps2) * N_ode.eval a * Np₀.eval a * (1 + a) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y2) Causal interior `4 * interiorTheta`
      4 * Nθ.eval a * (M₀.eval a + 2 * (ce_hi + 1024) / cM0 * (1 + a) ^ 4 + 1024 * (1 + a) ^ 3 +
        2 * ce_hi * (1 + a) ^ 2 + 1 + 1024 * (1 + a) ^ 3 + (cBlo * cM0)⁻¹ + 1) *
        (2 * (1 + a)) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y3) Pair atom `|εs * y.k s|`
      4 * (ce_hi + 1024) * (1 + a) ^ 4 * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (Y4) Initial `Y` pieces (frame, fast, filter non-leading, negligible)
      2 * ce_hi * (1 + a) ^ 2 * N_init.eval a * Np₀.eval a *
        ((sp.eps1 + sp.eps2) + 4 * Npin.eval a * Np₀.eval a * (1 + a) * cM0⁻¹) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      N_init.eval a * (ce_hi * (1 + a) * (2 * (1 + a)) + C0 * ce_hi * (1 + a) * cM0⁻¹) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      (2 * N_init.eval a * Nfc.eval a * ce_hi * (1 + a) * (2 * (1 + a)) +
        2 * N_init.eval a * (3 * (1 + a) * (sp.eps1 + sp.eps2) +
          (12 * (1 + a) ^ 2 * Npin.eval a * Np₀.eval a + 2 * Nfc.eval a * C0 + 1) * cM0⁻¹)) *
        β ^ (-ξ₀) ≤ 1 / 16 ∧
      N_neg.eval a * cM0⁻¹ * β ^ (-ξ₀) ≤ 1 / 16 ∧
      -- (X1) `|k| ‖Fa‖` + unstable `X²`
      (2 * sp.K.eval a * NFa.eval a * cM0⁻¹ +
        4 * (sp.eps1 + sp.eps2) * (Npin.eval a + NFa.eval a) * cM0⁻¹ +
        4 * (1 + Nfc.eval a * NFa.eval a)) * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (X2) Sharp `X²` causal interior
      4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) * spC * β ^ (-ξ₀) ≤ 1 / 4 ∧
      -- (X3) Initial `X²` pieces (frame, fast, filter, negligible)
      4 * N_init.eval a * Np₀.eval a *
        ((sp.eps1 + sp.eps2) * (2 * ce_hi * (1 + a) ^ 2 / cM0) +
          4 * Npin.eval a * Np₀.eval a * (1 + a) * (2 * ce_hi * (1 + a) ^ 2) * cM0 ^ (-2 : ℝ)) *
        β ^ (-ξ₀) ≤ 1 / 16 ∧
      4 * N_init.eval a * (2 * ce_hi * (1 + a) ^ 2 / cM0 +
        2 * ce_hi * (1 + a) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β ^ (-ξ₀) ≤ 1 / 16 ∧
      4 * N_init.eval a * ((3 * (1 + a) * (sp.eps1 + sp.eps2) + 2 * Nfc.eval a) *
          (1 + 2 * ce_hi * (1 + a) ^ 2 / cM0) +
        (12 * (1 + a) ^ 2 * Npin.eval a * Np₀.eval a + 2 * Nfc.eval a * C0 + 1) *
          (1 + 2 * ce_hi * (1 + a) ^ 2) * cM0 ^ (-2 : ℝ)) * β ^ (-ξ₀) ≤ 1 / 8 ∧
      4 * N_neg.eval a * cM0 ^ (-2 : ℝ) * β ^ (-ξ₀) ≤ 1 / 4 := by
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let A2 : PosPoly := A1.pow 2
  let A3 : PosPoly := A1.pow 3
  let A4 : PosPoly := A1.pow 4
  let Pfrak : PosPoly := PosPoly.add (PosPoly.const 1 one_pos)
    (PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.add sp.CP sp.CG) sp.K1) sp.Xstar)
      ((PosPoly.add (PosPoly.add (PosPoly.add (PosPoly.const 1 one_pos) sp.CD) sp.CZ)
        (PosPoly.add sp.K (PosPoly.const 1 one_pos))).pow 2))
  let epsSum : ℝ := sp.eps1 + sp.eps2
  have hepsS : 0 < epsSum := add_pos sp.heps1 sp.heps2
  -- Build one dominating `PosPoly` for each `β ^ (-ξ₀)` clause, plus 2 for `(0)`
  let P0b : PosPoly := PosPoly.mul (PosPoly.const ce_hi hce) A1
  let PY1 : PosPoly := PosPoly.mul (PosPoly.const epsSum hepsS) (PosPoly.mul N_ode (PosPoly.mul Np₀ A1))
  let PY2_in : PosPoly := PosPoly.add M₀ (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * (ce_hi + 1024) / cM0) (by positivity)) A4) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2) (PosPoly.add
    (PosPoly.const 1 one_pos) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.add
    (PosPoly.const (cBlo * cM0)⁻¹ (by positivity)) (PosPoly.const 1 one_pos)))))))
  let PY2 : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num))
    (PosPoly.mul Nθ (PosPoly.mul PY2_in (PosPoly.mul (PosPoly.const 2 (by norm_num)) A1)))
  let PY3 : PosPoly := PosPoly.mul (PosPoly.const (4 * (ce_hi + 1024)) (by positivity)) A4
  let PpinA : PosPoly := PosPoly.mul Npin (PosPoly.mul Np₀ A1)
  let PY4a : PosPoly := PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity))
    (PosPoly.mul A2 (PosPoly.mul N_init (PosPoly.mul Np₀
      (PosPoly.add (PosPoly.const epsSum hepsS)
        (PosPoly.mul (PosPoly.const (4 * cM0⁻¹) (by positivity)) PpinA)))))
  let PY4b : PosPoly := PosPoly.mul N_init (PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2)
    (PosPoly.mul (PosPoly.const (C0 * ce_hi * cM0⁻¹) (by positivity)) A1))
  let PRk : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (12 : ℝ) (by norm_num)) (PosPoly.mul A2 (PosPoly.mul Npin Np₀)))
    (PosPoly.add (PosPoly.mul (PosPoly.const (2 * C0) (by positivity)) Nfc) (PosPoly.const 1 one_pos))
  let PY4c : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * ce_hi) (by positivity)) (PosPoly.mul N_init (PosPoly.mul Nfc A2)))
    (PosPoly.mul (PosPoly.const 2 (by norm_num)) (PosPoly.mul N_init (PosPoly.add
      (PosPoly.mul (PosPoly.const (3 * epsSum) (by positivity)) A1)
      (PosPoly.mul (PosPoly.const cM0⁻¹ (by positivity)) PRk))))
  let PY4d : PosPoly := PosPoly.mul (PosPoly.const cM0⁻¹ (by positivity)) N_neg
  let PX1 : PosPoly := PosPoly.add
    (PosPoly.mul (PosPoly.const (2 * cM0⁻¹) (by positivity)) (PosPoly.mul sp.K NFa)) (PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * epsSum * cM0⁻¹) (by positivity)) (PosPoly.add Npin NFa))
    (PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.add (PosPoly.const 1 one_pos) (PosPoly.mul Nfc NFa))))
  let PX2_in : PosPoly := PosPoly.add (PosPoly.const 2 (by norm_num)) (PosPoly.add
    (PosPoly.mul (PosPoly.const (4 * (ce_hi + 1024)) (by positivity)) (PosPoly.mul A4 A1)) (PosPoly.add
    (PosPoly.mul (PosPoly.const 1024 (by norm_num)) A3) (PosPoly.const (cM0 ^ (-2 : ℝ)) (by positivity))))
  let PX2 : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul Nsharp (PosPoly.mul PX2_in Pfrak))
  let PX3a : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init (PosPoly.mul Np₀
    (PosPoly.add
      (PosPoly.mul (PosPoly.const (epsSum * (2 * ce_hi / cM0)) (by positivity)) A2)
      (PosPoly.mul (PosPoly.const (8 * ce_hi * cM0 ^ (-2 : ℝ)) (by positivity)) (PosPoly.mul PpinA A2)))))
  let PX3b : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init
    (PosPoly.mul (PosPoly.const (2 * ce_hi / cM0 + 2 * ce_hi * C0 * cM0 ^ (-2 : ℝ)) (by positivity)) A2))
  let PX3c : PosPoly := PosPoly.mul (PosPoly.const 4 (by norm_num)) (PosPoly.mul N_init (PosPoly.add
    (PosPoly.mul (PosPoly.add (PosPoly.mul (PosPoly.const (3 * epsSum) (by positivity)) A1)
      (PosPoly.mul (PosPoly.const 2 (by norm_num)) Nfc))
      (PosPoly.add (PosPoly.const 1 one_pos) (PosPoly.mul (PosPoly.const (2 * ce_hi / cM0) (by positivity)) A2)))
    (PosPoly.mul PRk (PosPoly.mul (PosPoly.add (PosPoly.const 1 one_pos)
      (PosPoly.mul (PosPoly.const (2 * ce_hi) (by positivity)) A2))
      (PosPoly.const (cM0 ^ (-2 : ℝ)) (by positivity))))))
  let PX3d : PosPoly := PosPoly.mul (PosPoly.const (4 * cM0 ^ (-2 : ℝ)) (by positivity)) N_neg
  -- Combine ALL `β ^ (-ξ₀)` polynomials into ONE sum `P_all`, requiring `P_all.eval a * β ^ (-ξ₀) ≤ 1 / 16`!
  let P_all : PosPoly := PosPoly.add (PosPoly.add (PosPoly.add PY1 PY2) (PosPoly.add PY3 PY4a))
    (PosPoly.add (PosPoly.add (PosPoly.add PY4b PY4c) (PosPoly.add PY4d PX1))
      (PosPoly.add (PosPoly.add PX2 PX3a) (PosPoly.add (PosPoly.add PX3b PX3c) PX3d)))
  obtain ⟨β0a, hβ0a⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) (by norm_num : (0 : ℝ) < 1 / 2) M₀
  obtain ⟨β0b, hβ0b⟩ := eventually_poly_rpow_neg_le hν12 hν1 (by linarith only [hp1] : 0 < pExp ρ) one_pos P0b
  obtain ⟨βall, hβall⟩ := eventually_poly_rpow_neg_le hν12 hν1 hξ₀ (by norm_num : (0 : ℝ) < 1 / 16) P_all
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  refine ⟨max (max β0a β0b) (max βall βsc), fun β hβ => ?_⟩
  have h0a := hβ0a β ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ)
  have h0b := hβ0b β ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ)
  have hall := hβall β ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ)
  have hsc := hsc_all β ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ)
  set a := refA ν β
  have ha0 : 0 < a := by linarith only [hsc.1]
  have hβpos : 0 < β := by
    have := hsc.2.2.2.1
    by_contra hle; push Not at hle
    have h1 : Real.log β ≤ 0 := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · exfalso; have h2 := hsc.2.2.2.2.1; have h3 := hsc.2.2.2.2.2.2.1; nlinarith only [h2, h3, ha0, hlt]
    linarith only [this, h1]
  have hA1 : A1.eval a = 1 + a := by dsimp only [A1]; rw [PosPoly.eval_linear]; ring
  have hA2 : A2.eval a = (1 + a) ^ 2 := by dsimp only [A2]; rw [PosPoly.eval_pow, hA1]
  have hA3 : A3.eval a = (1 + a) ^ 3 := by dsimp only [A3]; rw [PosPoly.eval_pow, hA1]
  have hA4 : A4.eval a = (1 + a) ^ 4 := by dsimp only [A4]; rw [PosPoly.eval_pow, hA1]
  have hPfrak : sp.frakC a ≤ Pfrak.eval a := by
    unfold SharpTubeParams.frakC; dsimp only [Pfrak]
    simp only [PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; linarith only []
  have hrp_nn : 0 ≤ β ^ (-ξ₀) := Real.rpow_nonneg hβpos.le _
  have hle_of : ∀ P : PosPoly, P.eval a ≤ P_all.eval a → P.eval a * β ^ (-ξ₀) ≤ 1 / 16 := fun P hP =>
    (mul_le_mul_of_nonneg_right hP hrp_nn).trans hall
  -- Every summand of `P_all` is nonnegative, so `P.eval a ≤ P_all.eval a`
  have hnn : ∀ P : PosPoly, 0 ≤ P.eval a := fun P => P.eval_nonneg ha0.le
  have hPall_eq : P_all.eval a = PY1.eval a + PY2.eval a + PY3.eval a + PY4a.eval a +
      PY4b.eval a + PY4c.eval a + PY4d.eval a + PX1.eval a + PX2.eval a + PX3a.eval a +
      PX3b.eval a + PX3c.eval a + PX3d.eval a := by
    dsimp only [P_all]; simp only [PosPoly.eval_add]; ring
  have hbound : ∀ (P : PosPoly) (rhs : ℝ), P.eval a ≤ P_all.eval a → (1 / 16 : ℝ) ≤ rhs →
      P.eval a * β ^ (-ξ₀) ≤ rhs := fun P rhs hP hrhs => (hle_of P hP).trans hrhs
  refine ⟨h0a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [P0b] at h0b; rw [PosPoly.eval_mul, PosPoly.eval_const, hA1] at h0b; exact h0b
  · have h1 := hbound PY1 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY1, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA1] at h1; linarith only [h1]
  · have h1 := hbound PY2 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY2, PY2_in] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2, hA3, hA4] at h1; linarith only [h1]
  · have h1 := hbound PY3 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PY3] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA4] at h1; linarith only [h1]
  · have h1 := hbound PY4a (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4a, PpinA, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4b (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4b] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4c (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4c, PRk, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1; linarith only [h1]
  · have h1 := hbound PY4d (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PY4d] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const] at h1; linarith only [h1]
  · have h1 := hbound PX1 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    dsimp only [PX1, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const] at h1; linarith only [h1]
  · have h1 := hbound PX2 (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX3a, hnn PX3b, hnn PX3c, hnn PX3d]) (by norm_num)
    have hcoeff_nn : 0 ≤ 4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) := by have := Nsharp.eval_nonneg ha0.le; positivity
    have h2 : 4 * Nsharp.eval a * (1 + 1 + 2 * (ce_hi + 1024) * (1 + a) ^ 4 * (2 * (1 + a)) +
        1024 * (1 + a) ^ 3 + cM0 ^ (-2 : ℝ)) * sp.frakC a ≤ PX2.eval a := by
      have hm := mul_le_mul_of_nonneg_left hPfrak hcoeff_nn
      dsimp only [PX2, PX2_in]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA3, hA4]
      linarith only [hm]
    exact (mul_le_mul_of_nonneg_right h2 hrp_nn).trans h1
  · have h1 := hbound PX3a (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3b, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PX3a, PpinA, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3b (1 / 16) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3c, hnn PX3d]) le_rfl
    dsimp only [PX3b] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3c (1 / 8) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3d]) (by norm_num)
    dsimp only [PX3c, PRk, epsSum] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hA1, hA2] at h1
    exact (le_of_eq (by ring)).trans h1
  · have h1 := hbound PX3d (1 / 4) (by rw [hPall_eq]; linarith only [hnn PY1, hnn PY2, hnn PY3, hnn PY4a, hnn PY4b, hnn PY4c, hnn PY4d, hnn PX1, hnn PX2, hnn PX3a, hnn PX3b, hnn PX3c]) (by norm_num)
    dsimp only [PX3d] at h1; simp only [PosPoly.eval_mul, PosPoly.eval_const] at h1; linarith only [h1]

/-- Pure-`ℝ` initial-layer `Y` bound (Part A4 of `#58 uc8:ambient`): combines the 4 initial-layer
pieces (`frame 1+2`, `fast`, `filter pair`, `negligible`) without any `AugSpace`/`FiveModeData` terms. -/
lemma ambient_initial_Y
    {a₀ P₀ Ps β₀ Δ₀ Δs Js t e0 c_init c_neg c_comb ξ₀ ω0 pE H0 ce_hi cM0 C0 : ℝ}
    {α₁ α₂ αf κ₀ y_init y_o1 y_o2 y_of y_op y_oρ ϖ1 ϖ2 : ℝ}
    {nInit0 nInitS nNeg0 nfc0 nfcS npin0 np0_0 pf0 pfs eps1 eps2 frakCs : ℝ}
    (ha₀0 : 0 < a₀) (hP₀1 : 1 ≤ P₀) (hP₀0 : 0 < P₀) (hPs0 : 0 < Ps)
    (hβ01 : 1 ≤ β₀) (hβ₀_pos : 0 < β₀) (hΔ₀_pos : 0 < Δ₀) (hΔs_pos : 0 < Δs)
    (hJs_pos : 0 < Js) (he0nn : 0 ≤ e0) (he0_le1 : e0 ≤ 1)
    (hcM0 : 0 < cM0) (hce_hi : 0 < ce_hi) (hC0 : 0 < C0) (hpf_pos : 0 < pfs)
    (hpf0_le1 : pf0 ≤ 1) (hpf0_nn : 0 ≤ pf0)
    (heps1 : 0 < eps1) (heps2 : 0 < eps2) (hfrak1 : 1 ≤ frakCs)
    (hnInit0 : 0 ≤ nInit0) (hnInitS : 0 ≤ nInitS) (hnInit_m : nInit0 ≤ nInitS)
    (hnNeg0 : 0 ≤ nNeg0) (hnfc0 : 0 ≤ nfc0) (hnfcS : 0 ≤ nfcS) (hnfc_m : nfc0 ≤ nfcS)
    (hnpin0 : 0 ≤ npin0) (hnp0_0 : 0 ≤ np0_0) (hy_op_nn : 0 ≤ y_op)
    (hξ₀_pos : 0 < ξ₀) (h4ξ_ω0 : 4 * ξ₀ ≤ ω0) (hω0_le2 : ω0 ≤ 2) (h2ξ_half : 2 * ξ₀ ≤ 1 / 2) (hp1 : 1 < pE)
    (hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hβ0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → β₀ ^ (-r) ≤ 2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hP0_m7_Δ0 : P₀ ^ (-7 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀)
    (hP0_m8_Δ0 : P₀ ^ (-8 : ℝ) ≤ cM0⁻¹ * P₀ ^ (-7 : ℝ) * Δ₀)
    (hP0_mH0_8 : P₀ ^ (-H0) ≤ P₀ ^ (-8 : ℝ))
    (hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (he0_ub : e0 ≤ ce_hi * a₀ * β₀ ^ (-pE))
    (he0_P0 : e0 * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2)
    (habs_Δ : Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * Δs)
    (habs_lead : Js * (pf0 / pfs) * (Δ₀ / Δs) * Real.exp (-(Ps * t)) ≤ 1)
    (hinit_Y_tri : y_init ≤ |α₁| * y_o1 + |α₂| * y_o2 + |αf| * y_of + |κ₀| * y_op + y_oρ)
    (hϖ1 : ϖ1 ≤ np0_0 * P₀ ^ (ω0 / 2)) (hϖ2 : ϖ2 ≤ np0_0 * P₀ ^ (ω0 / 2))
    (ho1 : y_o1 ≤ nInit0 * ϖ1 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (ho2 : y_o2 ≤ nInit0 * ϖ2 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (hof : y_of ≤ nInit0 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)))
    (hop : y_op ≤ nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t))))
    (hoρ : y_oρ ≤ nNeg0 * P₀ ^ (-H0) * Real.exp (-(c_neg * a₀ * t)))
    (hα1_bd : |α₁| ≤ eps1 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hα2_bd : |α₂| ≤ eps2 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hαf_bd : |αf| ≤ pf0 * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ))
    (hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * |αf| + P₀ ^ (-H0))
    (hsm4a : 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
      ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4b : nInit0 * (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4c : (2 * nInit0 * nfc0 * ce_hi * (1 + a₀) * (2 * (1 + a₀)) +
      2 * nInit0 * (3 * (1 + a₀) * (eps1 + eps2) +
        (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm4d : nNeg0 * cM0⁻¹ * β₀ ^ (-ξ₀) ≤ 1 / 16) :
    Js * y_init ≤ 2 * nInitS * nfcS * pfs * Δs + (1 / 4) * Ps ^ (-ξ₀) * frakCs * Δs := by
  have hP_m8 : P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (-7 : ℝ) := by
    calc P₀ * P₀ ^ (-8 : ℝ) = P₀ ^ (1 : ℝ) * P₀ ^ (-8 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ (1 + (-8 : ℝ)) := (Real.rpow_add hP₀0 1 (-8)).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have h4a : Js * (|α₁| * y_o1 + |α₂| * y_o2) ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hbound_j : ∀ (ϖj y_oj : ℝ), ϖj ≤ np0_0 * P₀ ^ (ω0 / 2) →
        y_oj ≤ nInit0 * ϖj * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) →
        y_oj ≤ 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
          P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t)) := fun ϖj y_oj hϖle hoj => by
      calc y_oj
          ≤ nInit0 * (np0_0 * P₀ ^ (ω0 / 2)) * (e0 * P₀) * Real.exp (-(c_comb * a₀ * t)) :=
            hoj.trans (by
              have h1 : nInit0 * ϖj * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) =
                  nInit0 * ϖj * (e0 * P₀) * Real.exp (-(c_init * a₀ * t)) := by ring
              rw [h1]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖle hnInit0)
                (mul_nonneg he0nn hP₀0.le)) hexp_ci (Real.exp_pos _).le (by positivity))
        _ ≤ nInit0 * (np0_0 * P₀ ^ (ω0 / 2)) * (2 * ce_hi * (1 + a₀) ^ 2) * Real.exp (-(c_comb * a₀ * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0_P0 (by positivity)) (Real.exp_pos _).le
        _ = _ := by ring
    have h1 := hbound_j ϖ1 y_o1 hϖ1 ho1
    have h2 := hbound_j ϖ2 y_o2 hϖ2 ho2
    have hαsum : (|α₁| + |α₂|) * P₀ ^ (ω0 / 2) ≤
        ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
      have hp1' : P₀ ^ (-ω0) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show -ω0 + ω0 / 2 = -(ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h4ξ_ω0])
      have hp2' : P₀ ^ (-6 : ℝ) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show (-6 : ℝ) + ω0 / 2 = -(6 - ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h2ξ_half, hω0_le2])
      have h12 : |α₁| + |α₂| ≤ (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
          4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
        have ht := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
          (by positivity : 0 ≤ 4 * npin0 * np0_0)) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
        linarith only [hα1_bd, hα2_bd, ht]
      calc (|α₁| + |α₂|) * P₀ ^ (ω0 / 2)
          ≤ ((eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
              4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀)) * P₀ ^ (ω0 / 2) :=
            mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hP₀0.le _)
        _ = (eps1 + eps2) * (P₀ ^ (-ω0) * P₀ ^ (ω0 / 2)) * Δ₀ +
            4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹ * (P₀ ^ (-6 : ℝ) * P₀ ^ (ω0 / 2)) * Δ₀ := by ring
        _ ≤ (eps1 + eps2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ +
            4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by linarith only [heps1, heps2])) hΔ₀_pos.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2' (by positivity)) hΔ₀_pos.le)
        _ = _ := by ring
    calc Js * (|α₁| * y_o1 + |α₂| * y_o2)
        ≤ Js * ((|α₁| + |α₂|) * (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t)))) := by
          have ha : |α₁| * y_o1 + |α₂| * y_o2 ≤
              (|α₁| + |α₂|) * (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
                P₀ ^ (ω0 / 2) * Real.exp (-(c_comb * a₀ * t))) := by
            have h := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg α₁)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg α₂))
            exact h.trans (le_of_eq (by ring))
          exact mul_le_mul_of_nonneg_left ha hJs_pos.le
      _ = 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            ((|α₁| + |α₂|) * P₀ ^ (ω0 / 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0 *
            ((eps1 + eps2) + 4 * npin0 * np0_0 * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_left hαsum (by positivity : 0 ≤ 2 * ce_hi * (1 + a₀) ^ 2 * nInit0 * np0_0)
          have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm2 (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) :=
          mul_le_mul hsm4a habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have h4b : Js * (|αf| * y_of) ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hαf_eP : |αf| * (e0 * P₀) ≤
        (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
      have h1 : pf0 * Δ₀ / P₀ * (e0 * P₀) ≤
          ce_hi * (1 + a₀) * (2 * (1 + a₀)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have heq : pf0 * Δ₀ / P₀ * (e0 * P₀) = pf0 * e0 * Δ₀ := by field_simp [hP₀0.ne']
        rw [heq]
        have hβp := hβ0_2ξ (show 2 * ξ₀ ≤ pE by linarith only [h2ξ_half, hp1])
        calc pf0 * e0 * Δ₀
            ≤ 1 * (ce_hi * (1 + a₀) * (2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))) * Δ₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpf0_le1
                (he0_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) hβp (Real.rpow_nonneg hβ₀_pos.le _) (by positivity)))
                he0nn zero_le_one) hΔ₀_pos.le
          _ = _ := by ring
      have h2 : C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀) ≤
          C0 * ce_hi * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have heβ : e0 ≤ ce_hi * (1 + a₀) :=
          he0_ub.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) (Real.rpow_nonneg hβ₀_pos.le _)).trans
            (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hβ01 (by linarith only [hp1]))))
        have hp6 : P₀ ^ (-6 : ℝ) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := hP0_2ξ (by linarith only [h2ξ_half])
        calc C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀)
            = C0 * e0 * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
          _ ≤ C0 * (ce_hi * (1 + a₀)) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
              rw [hP_m8]; exact mul_le_mul (mul_le_mul_of_nonneg_left heβ hC0.le) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
          _ = C0 * ce_hi * (1 + a₀) * cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by ring
          _ ≤ C0 * ce_hi * (1 + a₀) * cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp6 (by positivity)) hΔ₀_pos.le
      have hm := mul_le_mul_of_nonneg_right hαf_bd (mul_nonneg he0nn hP₀0.le)
      linarith only [hm, h1, h2]
    calc Js * (|αf| * y_of)
        ≤ Js * (|αf| * (nInit0 * (e0 * P₀) * Real.exp (-(c_comb * a₀ * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hof.trans (by
              have heq : nInit0 * e0 * P₀ * Real.exp (-(c_init * a₀ * t)) =
                  nInit0 * (e0 * P₀) * Real.exp (-(c_init * a₀ * t)) := by ring
              rw [heq]; exact mul_le_mul_of_nonneg_left hexp_ci (by positivity)))
            (abs_nonneg _)) hJs_pos.le
      _ = nInit0 * (|αf| * (e0 * P₀)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (nInit0 * (ce_hi * (1 + a₀) * (2 * (1 + a₀)) + C0 * ce_hi * (1 + a₀) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_left hαf_eP hnInit0
          have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm2 (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul hsm4b habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have h4c : Js * (|κ₀| * y_op) ≤ 2 * nInitS * nfcS * pfs * Δs + (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    set R_κ : ℝ := 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)
    have hRκ_nn : 0 ≤ R_κ := by dsimp only [R_κ]; positivity
    have hκ_split : |κ₀| ≤ 2 * nfc0 * (pf0 * Δ₀ / P₀) + R_κ := by
      have h1 := mul_le_mul_of_nonneg_left hαf_bd (by positivity : (0 : ℝ) ≤ 2 * nfc0)
      dsimp only [R_κ]; linarith only [hκ₀_bd, h1]
    have hlead : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) * (nInit0 * P₀ * Real.exp (-(Ps * t))) ≤
        2 * nInitS * nfcS * pfs * Δs := by
      calc Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) * (nInit0 * P₀ * Real.exp (-(Ps * t)))
          = (2 * nInit0 * nfc0) *
              (Js * (pf0 / pfs) * (Δ₀ / Δs) * Real.exp (-(Ps * t))) *
              (pfs * Δs) := by field_simp [hP₀0.ne', hpf_pos.ne', hΔs_pos.ne']
        _ ≤ (2 * nInitS * nfcS) * 1 * (pfs * Δs) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnInit_m (by norm_num)) hnfc_m hnfc0 (by positivity))
                habs_lead (by positivity) (by positivity))
              (mul_nonneg hpf_pos.le hΔs_pos.le)
        _ = 2 * nInitS * nfcS * pfs * Δs := by ring
    have hrem1 : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
        (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (2 * nInit0 * nfc0 * ce_hi * (1 + a₀) * (2 * (1 + a₀)) * β₀ ^ (-ξ₀)) *
          (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
      have heq : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
          (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) =
          2 * nInit0 * nfc0 * (pf0 * e0) *
            (Js * Δ₀ * Real.exp (-(c_init * a₀ * t))) := by field_simp [hP₀0.ne']
      rw [heq]
      have hβp := hβ0_2ξ (show 2 * ξ₀ ≤ pE by linarith only [h2ξ_half, hp1])
      have h1 : pf0 * e0 ≤ ce_hi * (1 + a₀) * (2 * (1 + a₀) * β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) :=
        (mul_le_of_le_one_left he0nn hpf0_le1).trans
          (he0_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0]) hce_hi.le) hβp (Real.rpow_nonneg hβ₀_pos.le _) (by positivity)))
      have h2 : Js * Δ₀ * Real.exp (-(c_init * a₀ * t)) ≤ Js * Δ₀ * Real.exp (-(c_comb * a₀ * t)) :=
        mul_le_mul_of_nonneg_left hexp_ci (mul_nonneg hJs_pos.le hΔ₀_pos.le)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * nInit0 * nfc0))
        h2 (by positivity) (by positivity)
      linarith only [h3]
    have hrem2 : Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (2 * nInit0 * (3 * (1 + a₀) * (eps1 + eps2) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹) * β₀ ^ (-ξ₀)) *
          (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by
      have hexp2 : Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)) ≤
          2 * Real.exp (-(c_comb * a₀ * t)) := by
        have h1 : e0 * Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)) :=
          (mul_le_of_le_one_left (Real.exp_pos _).le he0_le1).trans hexp_ci
        linarith only [hexp_Ps_c, h1]
      have hPR : P₀ * R_κ ≤ (3 * (1 + a₀) * (eps1 + eps2) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹) *
          (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀ := by
        have hP_inv : P₀ * (3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|)) = 3 * a₀ * (|α₁| + |α₂|) := by field_simp [hP₀0.ne']
        have h12 : 3 * a₀ * (|α₁| + |α₂|) ≤ 3 * (1 + a₀) * (eps1 + eps2) * (P₀ ^ (-ω0) * Δ₀) +
            12 * (1 + a₀) ^ 2 * npin0 * np0_0 * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
          have hsum : |α₁| + |α₂| ≤ (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) +
              4 * npin0 * np0_0 * (1 + a₀) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
            have ht := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
              (by positivity : 0 ≤ 4 * npin0 * np0_0)) hP0_m7_Δ0 (Real.rpow_nonneg hP₀0.le _) (by positivity)
            linarith only [hα1_bd, hα2_bd, ht]
          have hm := mul_le_mul (show 3 * a₀ ≤ 3 * (1 + a₀) by linarith only [ha₀0]) hsum (by positivity) (by positivity)
          linarith only [hm]
        have h34 : P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)) ≤
            (2 * nfc0 * C0 + 1) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
          have hle : 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0) ≤ (2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ) := by
            linarith only [hP0_mH0_8]
          calc P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0))
              ≤ P₀ * ((2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ)) := mul_le_mul_of_nonneg_left hle hP₀0.le
            _ = (2 * nfc0 * C0 + 1) * (P₀ * P₀ ^ (-8 : ℝ)) := by ring
            _ ≤ (2 * nfc0 * C0 + 1) * (cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀) := by
                rw [hP_m8]; exact mul_le_mul_of_nonneg_left hP0_m7_Δ0 (by positivity)
        have hpω := hP0_2ξ (show 2 * ξ₀ ≤ ω0 by linarith only [h4ξ_ω0, hξ₀_pos])
        have hp6 := hP0_2ξ (show 2 * ξ₀ ≤ 6 by linarith only [h2ξ_half])
        have hPR1 : P₀ * R_κ ≤ 3 * (1 + a₀) * (eps1 + eps2) * (P₀ ^ (-ω0) * Δ₀) +
            (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹ * P₀ ^ (-6 : ℝ) * Δ₀ := by
          have hexp_R : P₀ * R_κ = P₀ * (3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|)) +
              P₀ * (2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) + P₀ ^ (-H0)) := by dsimp only [R_κ]; ring
          rw [hexp_R, hP_inv]; linarith only [h12, h34]
        have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpω hΔ₀_pos.le) (by positivity : 0 ≤ 3 * (1 + a₀) * (eps1 + eps2))
        have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp6
          (by positivity : 0 ≤ (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * cM0⁻¹)) hΔ₀_pos.le
        linarith only [hPR1, hA, hB]
      calc Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t))))
          ≤ Js * R_κ * (nInit0 * P₀ * (2 * Real.exp (-(c_comb * a₀ * t)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hnInit0 hP₀0.le)) (mul_nonneg hJs_pos.le hRκ_nn)
        _ = 2 * nInit0 * (P₀ * R_κ) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
        _ ≤ _ := by
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPR (by positivity : 0 ≤ 2 * nInit0))
              (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
            refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
    have hrem_tot : Js * (2 * nfc0 * (pf0 * Δ₀ / P₀)) *
          (nInit0 * P₀ * (e0 * Real.exp (-(c_init * a₀ * t)))) +
        Js * R_κ * (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) ≤
        (1 / 16) * Ps ^ (-ξ₀) * Δs := by
      have hsum := add_le_add hrem1 hrem2
      have hcomb := mul_le_mul hsm4c habs_Δ (by positivity) (by norm_num)
      linarith only [hsum, hcomb]
    have hstep1 : Js * (|κ₀| * y_op) ≤
        Js * (2 * nfc0 * (pf0 * Δ₀ / P₀) + R_κ) *
          (nInit0 * P₀ * (Real.exp (-(Ps * t)) + e0 * Real.exp (-(c_init * a₀ * t)))) := by
      have h1 := mul_le_mul hκ_split hop hy_op_nn (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 hJs_pos.le).trans_eq (by ring)
    linarith only [hstep1, hlead, hrem_tot]
  have h4d : Js * y_oρ ≤ (1 / 16) * Ps ^ (-ξ₀) * Δs := by
    have hp7 := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
    calc Js * y_oρ
        ≤ Js * (nNeg0 * (cM0⁻¹ * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * Δ₀) * Real.exp (-(c_comb * a₀ * t))) :=
          mul_le_mul_of_nonneg_left (hoρ.trans (mul_le_mul (mul_le_mul_of_nonneg_left
            ((hP0_mH0_8.trans hP0_m8_Δ0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp7 (inv_nonneg.mpr hcM0.le)) hΔ₀_pos.le))
            hnNeg0) hexp_cn (Real.exp_pos _).le (by positivity))) hJs_pos.le
      _ = (nNeg0 * cM0⁻¹ * β₀ ^ (-ξ₀)) * (Js * P₀ ^ (-ξ₀) * Δ₀ * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * Δs) := mul_le_mul hsm4d habs_Δ (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * Δs := by ring
  have htot := mul_le_mul_of_nonneg_left hinit_Y_tri hJs_pos.le
  have h4sum : (1 / 4 : ℝ) * Ps ^ (-ξ₀) * Δs ≤ (1 / 4) * Ps ^ (-ξ₀) * frakCs * Δs := by
    have := mul_le_mul_of_nonneg_left hfrak1 (show 0 ≤ (1 / 4) * Ps ^ (-ξ₀) * Δs by positivity)
    linarith only [this]
  linarith only [htot, h4a, h4b, h4c, h4d, h4sum]

/-- Pure-`ℝ` initial-layer `X²` bound (Part B3 of `#58 uc8:ambient`): combines the 4 initial-layer
`X²` pieces (`frame 1+2`, `fast`, `filter pair`, `negligible`) without any `AugSpace`/`FiveModeData` terms. -/
lemma ambient_initial_X
    {a₀ P₀ Ps β₀ Δ₀ S₀_sc calS Js t e0 c_init c_neg c_comb ξ₀ ω0 H0 ce_hi cM0 C0 : ℝ}
    {α₁ α₂ αf κ₀ x_init x_o1 x_o2 x_of x_op x_oρ ϖ1 ϖ2 : ℝ}
    {nInit0 nNeg0 nfc0 npin0 np0_0 pf0 eps1 eps2 : ℝ}
    (ha₀0 : 0 < a₀) (hP₀8 : 10 ^ 8 ≤ P₀) (hP₀1 : 1 ≤ P₀) (hP₀0 : 0 < P₀)
    (hβ₀_pos : 0 < β₀) (hΔ₀_pos : 0 < Δ₀) (hS0_pos : 0 < S₀_sc)
    (hJs_pos : 0 < Js) (he0nn : 0 ≤ e0)
    (hcM0 : 0 < cM0) (hce_hi : 0 < ce_hi) (hC0 : 0 < C0) (hpf0_le1 : pf0 ≤ 1)
    (heps1 : 0 < eps1) (heps2 : 0 < eps2)
    (hnInit0 : 0 ≤ nInit0) (hnNeg0 : 0 ≤ nNeg0) (hnfc0 : 0 ≤ nfc0)
    (hnpin0 : 0 ≤ npin0) (hnp0_0 : 0 ≤ np0_0)
    (hω0_pos : 0 < ω0) (h4ξ_ω0 : 4 * ξ₀ ≤ ω0) (hω0_le2 : ω0 ≤ 2) (h2ξ_half : 2 * ξ₀ ≤ 1 / 2)
    (hS0_lo : cM0 ^ 2 ≤ S₀_sc) (hΔS0 : Δ₀ ≤ S₀_sc) (hPΔ2_S0 : P₀ * Δ₀ ^ 2 ≤ S₀_sc)
    (hP0_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → P₀ ^ (-r) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀))
    (hP0_mH0_8 : P₀ ^ (-H0) ≤ P₀ ^ (-8 : ℝ))
    (hexp_ci : Real.exp (-(c_init * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_cn : Real.exp (-(c_neg * a₀ * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (hexp_Ps_c : Real.exp (-(Ps * t)) ≤ Real.exp (-(c_comb * a₀ * t)))
    (he0_P0 : e0 * P₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2)
    (he0_div_Δ0 : e0 / Δ₀ ≤ 2 * ce_hi * (1 + a₀) ^ 2 / cM0 * P₀ ^ (-1 : ℝ))
    (habs_S : Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t)) ≤ Ps ^ (-ξ₀) * calS)
    (hinit_X_tri : x_init ≤ |α₁| * x_o1 + |α₂| * x_o2 + |αf| * x_of + |κ₀| * x_op + x_oρ)
    (hϖ1 : ϖ1 ≤ np0_0 * P₀ ^ (ω0 / 2)) (hϖ2 : ϖ2 ≤ np0_0 * P₀ ^ (ω0 / 2))
    (ho1 : x_o1 ≤ nInit0 * ϖ1 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (ho2 : x_o2 ≤ nInit0 * ϖ2 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (hof : x_of ≤ nInit0 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)))
    (hop : x_op ≤ nInit0 * √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))))
    (hoρ : x_oρ ≤ nNeg0 * P₀ ^ (-H0) * Real.exp (-(c_neg * a₀ * t)))
    (hα1_bd : |α₁| ≤ eps1 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hα2_bd : |α₂| ≤ eps2 * (Δ₀ * P₀ ^ (-ω0)) + 2 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ))
    (hαf_bd : |αf| ≤ pf0 * Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ))
    (hκ₀_bd : |κ₀| ≤ 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) + 2 * nfc0 * |αf| + P₀ ^ (-H0))
    (hsm3a : 4 * nInit0 * np0_0 *
      ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
        4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm3b : 4 * nInit0 * (2 * ce_hi * (1 + a₀) ^ 2 / cM0 +
      2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 16)
    (hsm3c : 4 * nInit0 * ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) *
        (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
      (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
        (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀) ≤ 1 / 8)
    (hsm3d : 4 * nNeg0 * cM0 ^ (-2 : ℝ) * β₀ ^ (-ξ₀) ≤ 1 / 4) :
    4 * (Js * x_init) ≤ (1 / 2) * Ps ^ (-ξ₀) * calS := by
  have hP_m8 : P₀ ^ (-8 : ℝ) * P₀ = P₀ ^ (-7 : ℝ) := by
    calc P₀ ^ (-8 : ℝ) * P₀ = P₀ ^ (-8 : ℝ) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = P₀ ^ ((-8 : ℝ) + 1) := (Real.rpow_add hP₀0 (-8) 1).symm
      _ = P₀ ^ (-7 : ℝ) := by norm_num
  have hP0_1_S0 : (1 : ℝ) ≤ cM0 ^ (-2 : ℝ) * S₀_sc := by
    have h1 : (cM0 ^ 2)⁻¹ * cM0 ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hcM0).ne'
    have h2 : cM0 ^ (-2 : ℝ) = (cM0 ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hcM0.le, Real.rpow_natCast]
    rw [h2, ← h1]; exact mul_le_mul_of_nonneg_left hS0_lo (inv_nonneg.mpr (sq_nonneg _))
  have hP0_eP2_Δ0 : e0 * P₀ ^ 2 * Δ₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc := by
    have h2 : e0 * P₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * Δ₀ := by
      have heq : e0 / Δ₀ * P₀ = e0 * P₀ / Δ₀ := by ring
      have hm := mul_le_mul_of_nonneg_right he0_div_Δ0 hP₀0.le
      rw [heq, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hP₀0.ne', mul_one, div_le_iff₀ hΔ₀_pos] at hm
      exact hm
    calc e0 * P₀ ^ 2 * Δ₀ = (e0 * P₀) * (P₀ * Δ₀) := by ring
      _ ≤ ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * Δ₀) * (P₀ * Δ₀) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hP₀0.le hΔ₀_pos.le)
      _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (P₀ * Δ₀ ^ 2) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc := mul_le_mul_of_nonneg_left hPΔ2_S0 (by positivity)
  have he0_P0_Δ0 : e0 * P₀ * Δ₀ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := by
    have h2 : e0 ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * Δ₀ :=
      (div_le_iff₀ hΔ₀_pos).mp he0_div_Δ0
    calc e0 * P₀ * Δ₀ ≤ ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * Δ₀) * P₀ * Δ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hP₀0.le) hΔ₀_pos.le
      _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * (P₀ * Δ₀ ^ 2) := by ring
      _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := mul_le_mul_of_nonneg_left hPΔ2_S0 (by positivity)
  have hX3a : 4 * Js * (|α₁| * x_o1 + |α₂| * x_o2) ≤ (1 / 16) * Ps ^ (-ξ₀) * calS := by
    have hbd : ∀ x_oj ϖj : ℝ, ϖj ≤ np0_0 * P₀ ^ (ω0 / 2) →
        x_oj ≤ nInit0 * ϖj * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) →
        x_oj ≤ nInit0 * np0_0 * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := fun x_oj ϖj hϖle hoj => by
      have h1 : nInit0 * ϖj * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) =
          nInit0 * ϖj * (e0 * P₀ ^ 2) * Real.exp (-(c_init * a₀ * t)) := by ring
      rw [h1] at hoj
      exact hoj.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϖle hnInit0)
        (by positivity)) hexp_ci (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
    have h1 := hbd x_o1 ϖ1 hϖ1 ho1
    have h2 := hbd x_o2 ϖ2 hϖ2 ho2
    have hα_prod : (|α₁| + |α₂|) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
        ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
          4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) *
          (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hpω : P₀ ^ (-ω0) * P₀ ^ (ω0 / 2) ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        rw [← Real.rpow_add hP₀0, show -ω0 + ω0 / 2 = -(ω0 / 2) by ring]
        exact hP0_2ξ (by linarith only [h4ξ_ω0])
      have hp5 : P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ ≤ β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀) := by
        have heq : P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ = P₀ ^ (-(6 - ω0 / 2)) := by
          calc P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ = P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = P₀ ^ ((-7 : ℝ) + ω0 / 2 + 1) := by rw [← Real.rpow_add hP₀0, ← Real.rpow_add hP₀0]
            _ = P₀ ^ (-(6 - ω0 / 2)) := by congr 1; ring
        rw [heq]; exact hP0_2ξ (by linarith only [h2ξ_half, hω0_le2])
      have hA : (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
          (eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        calc (eps1 + eps2) * (Δ₀ * P₀ ^ (-ω0)) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2)
            = (eps1 + eps2) * (P₀ ^ (-ω0) * P₀ ^ (ω0 / 2)) * (e0 * P₀ ^ 2 * Δ₀) := by ring
          _ ≤ (eps1 + eps2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * S₀_sc) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpω (by linarith only [heps1, heps2])) hP0_eP2_Δ0 (by positivity) (by positivity)
          _ = _ := by ring
      have hB : 4 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) ≤
          4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have h1' : 4 * npin0 * np0_0 * a₀ * P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2) =
            4 * npin0 * np0_0 * a₀ * (e0 * P₀) * (P₀ ^ (-7 : ℝ) * P₀ ^ (ω0 / 2) * P₀) * 1 := by ring
        rw [h1']
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀) (by positivity : 0 ≤ 4 * npin0 * np0_0)) he0_P0 (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hp5 (by positivity) (by positivity)
        have hm3 := mul_le_mul hm2 hP0_1_S0 zero_le_one (by positivity)
        linarith only [hm3]
      have hsum := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add hα1_bd hα2_bd) (Real.rpow_nonneg hP₀0.le (ω0 / 2)))
        (by positivity : 0 ≤ e0 * P₀ ^ 2)
      linarith only [hsum, hA, hB]
    calc 4 * Js * (|α₁| * x_o1 + |α₂| * x_o2)
        ≤ 4 * Js * ((|α₁| + |α₂|) * (nInit0 * np0_0 * P₀ ^ (ω0 / 2) *
            (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)))) := by
          have ha : |α₁| * x_o1 + |α₂| * x_o2 ≤
              (|α₁| + |α₂|) * (nInit0 * np0_0 * P₀ ^ (ω0 / 2) *
                (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t))) := by
            have h := add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg α₁)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg α₂))
            exact h.trans (le_of_eq (by ring))
          exact mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 4 * nInit0 * np0_0 * ((|α₁| + |α₂|) * P₀ ^ (ω0 / 2) * (e0 * P₀ ^ 2)) *
            (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (4 * nInit0 * np0_0 * ((eps1 + eps2) * (2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
            4 * npin0 * np0_0 * (1 + a₀) * (2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_prod (by positivity : 0 ≤ 4 * nInit0 * np0_0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3a habs_S (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * calS := by ring
  have hX3b : 4 * Js * (|αf| * x_of) ≤ (1 / 16) * Ps ^ (-ξ₀) * calS := by
    have hαf_eP2 : |αf| * (e0 * P₀ ^ 2) ≤
        (2 * ce_hi * (1 + a₀) ^ 2 / cM0 + 2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hp1' := hP0_2ξ (show 2 * ξ₀ ≤ 1 by linarith only [h2ξ_half])
      have hp7' := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
      have h1 : pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) ≤
          (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have heq : pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) = pf0 * (e0 * P₀ * Δ₀) := by field_simp [hP₀0.ne']
        rw [heq]
        calc pf0 * (e0 * P₀ * Δ₀)
            ≤ 1 * ((2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc) :=
              mul_le_mul hpf0_le1 he0_P0_Δ0 (by positivity) zero_le_one
          _ = (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * P₀ ^ (-1 : ℝ) * S₀_sc := one_mul _
          _ ≤ (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by positivity)) hS0_pos.le
      have h2 : C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2) ≤
          2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        calc C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2)
            = (e0 * P₀) * C0 * (P₀ ^ (-8 : ℝ) * P₀) * 1 := by ring
          _ ≤ (2 * ce_hi * (1 + a₀) ^ 2) * C0 * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) := by
              rw [hP_m8]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right he0_P0 hC0.le) hp7' (Real.rpow_nonneg hP₀0.le _) (by positivity))
                hP0_1_S0 zero_le_one (by positivity)
          _ = _ := by ring
      have hm : |αf| * (e0 * P₀ ^ 2) ≤ pf0 * Δ₀ / P₀ * (e0 * P₀ ^ 2) + C0 * P₀ ^ (-8 : ℝ) * (e0 * P₀ ^ 2) :=
        (mul_le_mul_of_nonneg_right hαf_bd (by positivity)).trans (le_of_eq (by ring))
      linarith only [hm, h1, h2]
    calc 4 * Js * (|αf| * x_of)
        ≤ 4 * Js * (|αf| * (nInit0 * (e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hof.trans (by
            have heq : nInit0 * e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) =
                nInit0 * (e0 * P₀ ^ 2) * Real.exp (-(c_init * a₀ * t)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left hexp_ci (by positivity))) (abs_nonneg _)) (by positivity)
      _ = 4 * nInit0 * (|αf| * (e0 * P₀ ^ 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (4 * nInit0 * (2 * ce_hi * (1 + a₀) ^ 2 / cM0 + 2 * ce_hi * (1 + a₀) ^ 2 * C0 * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαf_eP2 (by positivity : 0 ≤ 4 * nInit0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 16) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3b habs_S (by positivity) (by norm_num)
      _ = (1 / 16) * Ps ^ (-ξ₀) * calS := by ring
  have hX3c : 4 * Js * (|κ₀| * x_op) ≤ (1 / 8) * Ps ^ (-ξ₀) * calS := by
    have hsqP32 : √P₀ * P₀ ^ (3 / 2 : ℝ) = P₀ ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP₀0]; norm_num
    have hκ_simple : |κ₀| ≤ (3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (Δ₀ / P₀) +
        (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) * P₀ ^ (-8 : ℝ) := by
      have hΔb0 : Δ₀ * P₀ ^ (-ω0) ≤ Δ₀ := mul_le_of_le_one_right hΔ₀_pos.le (Real.rpow_le_one_of_one_le_of_nonpos hP₀1 (by linarith only [hω0_pos]))
      have hP78 : P₀⁻¹ * P₀ ^ (-7 : ℝ) = P₀ ^ (-8 : ℝ) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hP₀0]; norm_num
      have h12 : 3 * a₀ * P₀⁻¹ * (|α₁| + |α₂|) ≤ 3 * (1 + a₀) * (eps1 + eps2) * (Δ₀ / P₀) +
          12 * (1 + a₀) ^ 2 * npin0 * np0_0 * P₀ ^ (-8 : ℝ) := by
        have hsum : |α₁| + |α₂| ≤ (eps1 + eps2) * Δ₀ + 4 * npin0 * np0_0 * (1 + a₀) * P₀ ^ (-7 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hΔb0 (by linarith only [heps1, heps2] : 0 ≤ eps1 + eps2)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [ha₀0] : a₀ ≤ 1 + a₀)
            (by positivity : 0 ≤ 4 * npin0 * np0_0)) (Real.rpow_nonneg hP₀0.le (-7 : ℝ))
          linarith only [hα1_bd, hα2_bd, h1, h2]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [ha₀0] : 3 * a₀ ≤ 3 * (1 + a₀)) (inv_nonneg.mpr hP₀0.le))
          hsum (by positivity) (by positivity)
        have heq : 3 * (1 + a₀) * P₀⁻¹ * ((eps1 + eps2) * Δ₀ + 4 * npin0 * np0_0 * (1 + a₀) * P₀ ^ (-7 : ℝ)) =
            3 * (1 + a₀) * (eps1 + eps2) * (Δ₀ / P₀) + 12 * (1 + a₀) ^ 2 * npin0 * np0_0 * (P₀⁻¹ * P₀ ^ (-7 : ℝ)) := by ring
        rw [heq, hP78] at hm; exact hm
      have hf1 : 2 * nfc0 * |αf| ≤ 2 * nfc0 * (Δ₀ / P₀) + 2 * nfc0 * C0 * P₀ ^ (-8 : ℝ) := by
        have h1 : |αf| ≤ Δ₀ / P₀ + C0 * P₀ ^ (-8 : ℝ) := by
          have := div_le_div_of_nonneg_right (mul_le_of_le_one_left hΔ₀_pos.le hpf0_le1) hP₀0.le
          linarith only [hαf_bd, this]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * nfc0)
        linarith only [this]
      linarith only [hκ₀_bd, h12, hf1, hP0_mH0_8]
    have hfac : |κ₀| * (√P₀ + e0 * P₀ ^ 2) ≤
        ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
          (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
            (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
      have hp_half := hP0_2ξ h2ξ_half
      have hp1' := hP0_2ξ (show 2 * ξ₀ ≤ 1 by linarith only [h2ξ_half])
      have hp7' := hP0_2ξ (show 2 * ξ₀ ≤ 7 by linarith only [h2ξ_half])
      have h1 : (Δ₀ / P₀) * (√P₀ + e0 * P₀ ^ 2) ≤
          (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have hA : (Δ₀ / P₀) * √P₀ ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
          have hr : √P₀ / P₀ = P₀ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP₀0]; norm_num
          calc (Δ₀ / P₀) * √P₀ = (√P₀ / P₀) * Δ₀ := by ring
            _ ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by rw [hr]; exact mul_le_mul hp_half hΔS0 hΔ₀_pos.le (by positivity)
        have hB : (Δ₀ / P₀) * (e0 * P₀ ^ 2) ≤
            (2 * ce_hi * (1 + a₀) ^ 2 / cM0) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
          have heq : (Δ₀ / P₀) * (e0 * P₀ ^ 2) = e0 * P₀ * Δ₀ := by field_simp [hP₀0.ne']
          rw [heq]; exact he0_P0_Δ0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1' (by positivity)) hS0_pos.le)
        linarith only [hA, hB, show (Δ₀ / P₀) * (√P₀ + e0 * P₀ ^ 2) = (Δ₀ / P₀) * √P₀ + (Δ₀ / P₀) * (e0 * P₀ ^ 2) by ring]
      have h2 : P₀ ^ (-8 : ℝ) * (√P₀ + e0 * P₀ ^ 2) ≤
          (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * S₀_sc := by
        have hsq : √P₀ ≤ P₀ := by have := Real.sqrt_le_sqrt (show P₀ ≤ P₀ ^ 2 by nlinarith only [hP₀8]); rwa [Real.sqrt_sq hP₀0.le] at this
        have hbr : √P₀ + e0 * P₀ ^ 2 ≤ (1 + 2 * ce_hi * (1 + a₀) ^ 2) * P₀ := by
          have hP2 : e0 * P₀ ^ 2 ≤ (2 * ce_hi * (1 + a₀) ^ 2) * P₀ := by
            have := mul_le_mul_of_nonneg_right he0_P0 hP₀0.le; linarith only [this]
          linarith only [hsq, hP2]
        calc P₀ ^ (-8 : ℝ) * (√P₀ + e0 * P₀ ^ 2)
            ≤ P₀ ^ (-8 : ℝ) * ((1 + 2 * ce_hi * (1 + a₀) ^ 2) * P₀) := mul_le_mul_of_nonneg_left hbr (Real.rpow_nonneg hP₀0.le _)
          _ = (1 + 2 * ce_hi * (1 + a₀) ^ 2) * (P₀ ^ (-8 : ℝ) * P₀) * 1 := by ring
          _ ≤ (1 + 2 * ce_hi * (1 + a₀) ^ 2) * (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) := by
              rw [hP_m8]; exact mul_le_mul (mul_le_mul_of_nonneg_left hp7' (by positivity)) hP0_1_S0 zero_le_one (by positivity)
          _ = _ := by ring
      have hm := mul_le_mul_of_nonneg_right hκ_simple (by positivity : 0 ≤ √P₀ + e0 * P₀ ^ 2)
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0)
      have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1)
      linarith only [hm, hm1, hm2]
    have hop' : x_op ≤ nInit0 * (√P₀ + e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := by
      have h1 : √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))) ≤
          (√P₀ + e0 * P₀ ^ 2) * Real.exp (-(c_comb * a₀ * t)) := by
        have hA := mul_le_mul_of_nonneg_left hexp_Ps_c (Real.sqrt_nonneg P₀)
        have hB := mul_le_mul_of_nonneg_left hexp_ci (by positivity : 0 ≤ e0 * P₀ ^ 2)
        have heq : √P₀ * (Real.exp (-(Ps * t)) + e0 * P₀ ^ (3 / 2 : ℝ) * Real.exp (-(c_init * a₀ * t))) =
            √P₀ * Real.exp (-(Ps * t)) + e0 * P₀ ^ 2 * Real.exp (-(c_init * a₀ * t)) := by
          calc _ = √P₀ * Real.exp (-(Ps * t)) + e0 * (√P₀ * P₀ ^ (3 / 2 : ℝ)) * Real.exp (-(c_init * a₀ * t)) := by ring
            _ = _ := by rw [hsqP32]
        rw [heq]; linarith only [hA, hB]
      have hm := mul_le_mul_of_nonneg_left h1 hnInit0
      exact hop.trans ((le_of_eq (by ring)).trans (hm.trans (le_of_eq (by ring))))
    calc 4 * Js * (|κ₀| * x_op)
        ≤ 4 * nInit0 * (|κ₀| * (√P₀ + e0 * P₀ ^ 2)) * (Js * Real.exp (-(c_comb * a₀ * t))) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop' (abs_nonneg _)) (by positivity)).trans_eq (by ring)
      _ ≤ (4 * nInit0 * ((3 * (1 + a₀) * (eps1 + eps2) + 2 * nfc0) * (1 + 2 * ce_hi * (1 + a₀) ^ 2 / cM0) +
            (12 * (1 + a₀) ^ 2 * npin0 * np0_0 + 2 * nfc0 * C0 + 1) *
              (1 + 2 * ce_hi * (1 + a₀) ^ 2) * cM0 ^ (-2 : ℝ)) * β₀ ^ (-ξ₀)) *
            (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 4 * nInit0))
            (mul_nonneg hJs_pos.le (Real.exp_pos (-(c_comb * a₀ * t))).le)
          refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_)) <;> ring
      _ ≤ (1 / 8) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3c habs_S (by positivity) (by norm_num)
      _ = (1 / 8) * Ps ^ (-ξ₀) * calS := by ring
  have hX3d : 4 * Js * x_oρ ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
    have hp8 := hP0_2ξ (show 2 * ξ₀ ≤ 8 by linarith only [h2ξ_half])
    calc 4 * Js * x_oρ
        ≤ 4 * Js * (nNeg0 * ((β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc)) * Real.exp (-(c_comb * a₀ * t))) := by
          have hP8 : P₀ ^ (-H0) ≤ (β₀ ^ (-ξ₀) * P₀ ^ (-ξ₀)) * (cM0 ^ (-2 : ℝ) * S₀_sc) :=
            (hP0_mH0_8.trans hp8).trans (le_mul_of_one_le_right (by positivity) hP0_1_S0)
          exact mul_le_mul_of_nonneg_left (hoρ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP8 hnNeg0)
            hexp_cn (Real.exp_pos _).le (by positivity))) (by positivity)
      _ = (4 * nNeg0 * cM0 ^ (-2 : ℝ) * β₀ ^ (-ξ₀)) * (Js * P₀ ^ (-ξ₀) * S₀_sc * Real.exp (-(c_comb * a₀ * t))) := by ring
      _ ≤ (1 / 4) * (Ps ^ (-ξ₀) * calS) := mul_le_mul hsm3d habs_S (by positivity) (by norm_num)
      _ = (1 / 4) * Ps ^ (-ξ₀) * calS := by ring
  have htot := mul_le_mul_of_nonneg_left hinit_X_tri (show 0 ≤ 4 * Js by positivity)
  linarith only [htot, hX3a, hX3b, hX3c, hX3d]


/-- Pure-`ℝ` interior-layer `Y` bound (Part A2 of `uc8:ambient`). -/
lemma ambient_interior_Y_bound {ν : ℝ} {ρ : ℕ} {M₀ Nθ : PosPoly} {H' : ℝ}
    {ys : ChartState} {tp : CoarseTubeParams} {sp : SharpTubeParams}
    {as Ps Bs es μs Δs ce_hi cM0 cBlo η ξ₀ rhs : ℝ}
    (ha_st : ys.a ν = as) (hP_st : ys.P ν = Ps)
    (has0 : 0 < as) (hPs1 : 1 ≤ Ps) (hPs0 : 0 < Ps) (hsqPs0 : 0 < √Ps)
    (hβs_pos : 0 < ys.β) (hβs1 : 1 ≤ ys.β) (hβsP : ys.β ≤ Ps) (hPs_ub : Ps ≤ 2 * ys.β * as)
    (hμs0 : 0 < μs) (hes_nn : 0 ≤ es) (hΔs_pos : 0 < Δs)
    (hce_hi : 0 < ce_hi) (hcM0 : 0 < cM0) (hcBlo : 0 < cBlo)
    (hp1 : 1 < pExp ρ) (hνinv_gt1 : 1 < ν⁻¹) (hH' : 2 ≤ H')
    (hη_pos : 0 < η) (hξ₀_def : ξ₀ = η / 2)
    (h2η_p1 : 2 * η ≤ pExp ρ - 1) (h2η_ν1 : 2 * η ≤ ν⁻¹ - 1) (h2η_half : 2 * η ≤ 1 / 2)
    (hβs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → ys.β ^ (-r) ≤ 2 * (1 + as) * ys.β ^ (-ξ₀) * Ps ^ (-ξ₀))
    (hΔs_lo1 : cM0 * ys.β ^ (1 - pExp ρ) ≤ Δs)
    (hes_ub : es ≤ ce_hi * as * ys.β ^ (-pExp ρ))
    (hμs_P1 : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹))
    (hμs_P2 : μs ≤ 1024 * as ^ 3 * ys.β ^ (-pExp ρ))
    (hBlo : cBlo * ys.β ^ pExp ρ ≤ Bs)
    (hBs_eq : ys.B ρ = Bs) (hes_eq : ys.speedE ν ρ = es) (hμs_eq : ys.mu ν = μs)
    (hΔs_eq : deltaScale M₀ ρ as ys.β = Δs)
    (htp_le_4sp : tp.frakC as ≤ 4 * sp.frakC as)
    (hfrakC_ge1 : 1 ≤ sp.frakC as)
    (hsmY2 : 4 * Nθ.eval as * (M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
      2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) *
      (2 * (1 + as) * ys.β ^ (-ξ₀)) ≤ 1 / 4)
    (hct : rhs ≤ interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs) :
    rhs ≤ (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by
  have hbr : interiorTheta ν ρ M₀ Nθ H' ys ≤
      Nθ.eval as * (M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
        2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) *
        (2 * (1 + as) * ys.β ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    unfold interiorTheta; dsimp only
    rw [ha_st, hP_st, hBs_eq, hes_eq, hμs_eq, hΔs_eq]
    have hβ2η : ys.β ^ (-2 * η) ≤ 2 * (1 + as) * ys.β ^ (-ξ₀) * Ps ^ (-ξ₀) := by
      have : -(2 * η) = -2 * η := by ring
      rw [← this]; exact hβs_2ξ (by rw [hξ₀_def]; linarith only [hη_pos])
    have ht1 : Δs ≤ M₀.eval as * ys.β ^ (-2 * η) := by
      rw [← hΔs_eq]; unfold deltaScale
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_p1])) (M₀.eval_nonneg has0.le)
    have ht2 : (es + μs) * √Ps / Δs ≤ 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * ys.β ^ (-2 * η) := by
      have heμ : es + μs ≤ (ce_hi + 1024) * (1 + as) ^ 3 * ys.β ^ (-pExp ρ) := by
        have ha13 : as ≤ (1 + as) ^ 3 := by
          have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
          nlinarith only [hsq, has0]
        have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num : (0 : ℝ) ≤ 1024)) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
        linarith only [hes_ub, hμs_P2, h1, h2]
      have hsq : √Ps ≤ 2 * (1 + as) * ys.β ^ (1 / 2 : ℝ) := by
        have h1 : Ps ≤ (2 * (1 + as) * ys.β ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (ys.β ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβs_pos.le]
          norm_num
          have h2a : 2 * as ≤ 4 * (1 + as) ^ 2 := by nlinarith only [has0]
          have hm := mul_le_mul_of_nonneg_right h2a hβs_pos.le
          linarith only [hPs_ub, hm]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
      have hβp : ys.β ^ (-pExp ρ) * ys.β ^ (1 / 2 : ℝ) = ys.β ^ (-1 / 2 : ℝ) * ys.β ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hβs_pos, ← Real.rpow_add hβs_pos]; congr 1; ring
      have hβhalf : ys.β ^ (-1 / 2 : ℝ) ≤ ys.β ^ (-2 * η) := Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half])
      rw [div_le_iff₀ hΔs_pos]
      calc (es + μs) * √Ps ≤ ((ce_hi + 1024) * (1 + as) ^ 3 * ys.β ^ (-pExp ρ)) * (2 * (1 + as) * ys.β ^ (1 / 2 : ℝ)) :=
            mul_le_mul heμ hsq hsqPs0.le (by positivity)
        _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (ys.β ^ (-pExp ρ) * ys.β ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (ys.β ^ (-1 / 2 : ℝ) * ys.β ^ (1 - pExp ρ)) := by rw [hβp]
        _ = 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * ys.β ^ (-1 / 2 : ℝ) * (cM0 * ys.β ^ (1 - pExp ρ)) := by
            field_simp [hcM0.ne']
        _ ≤ 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 * ys.β ^ (-2 * η) * Δs :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβhalf (by positivity)) hΔs_lo1 (by positivity) (by positivity)
    have ht3 : μs * √Ps ≤ 1024 * (1 + as) ^ 3 * ys.β ^ (-2 * η) := by
      have hsq : √Ps = Ps ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Ps
      have h1 : Ps ^ (-ν⁻¹) * Ps ^ (1 / 2 : ℝ) ≤ ys.β ^ (-2 * η) := by
        rw [← Real.rpow_add hPs0]
        exact (Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hνinv_gt1, h2η_half])).trans
          (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hη_pos]))
      calc μs * √Ps ≤ (1024 * as ^ 3 * Ps ^ (-ν⁻¹)) * Ps ^ (1 / 2 : ℝ) := by rw [hsq]; exact mul_le_mul_of_nonneg_right hμs_P1 (by positivity)
        _ = 1024 * as ^ 3 * (Ps ^ (-ν⁻¹) * Ps ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 1024 * (1 + as) ^ 3 * ys.β ^ (-2 * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (by positivity) (by positivity)
    have ht4 : es * Ps ≤ 2 * ce_hi * (1 + as) ^ 2 * ys.β ^ (-2 * η) := by
      have hp : ys.β ^ (-pExp ρ) * ys.β = ys.β ^ (1 - pExp ρ) := by
        calc ys.β ^ (-pExp ρ) * ys.β = ys.β ^ (-pExp ρ) * ys.β ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ys.β ^ (-pExp ρ + 1) := (Real.rpow_add hβs_pos (-pExp ρ) 1).symm
          _ = ys.β ^ (1 - pExp ρ) := by congr 1; ring
      calc es * Ps ≤ (ce_hi * as * ys.β ^ (-pExp ρ)) * (2 * ys.β * as) := mul_le_mul hes_ub hPs_ub hPs0.le (by positivity)
        _ = 2 * ce_hi * as ^ 2 * (ys.β ^ (-pExp ρ) * ys.β) := by ring
        _ ≤ 2 * ce_hi * (1 + as) ^ 2 * ys.β ^ (-2 * η) := by
            rw [hp]; exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 2) (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_p1])) (Real.rpow_nonneg hβs_pos.le _) (by positivity)
    have ht5 : Ps ^ (-pExp ρ) ≤ 1 * ys.β ^ (-2 * η) := by
      rw [one_mul]
      exact (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hp1])).trans
        (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half, hp1]))
    have ht6 : μs * Ps ^ (2 - pExp ρ) ≤ 1024 * (1 + as) ^ 3 * ys.β ^ (-2 * η) := by
      have h1 : Ps ^ (-ν⁻¹) * Ps ^ (2 - pExp ρ) ≤ ys.β ^ (-2 * η) := by
        rw [← Real.rpow_add hPs0]
        exact (Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [h2η_p1, h2η_ν1, hη_pos])).trans
          (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hη_pos]))
      calc μs * Ps ^ (2 - pExp ρ) ≤ (1024 * as ^ 3 * Ps ^ (-ν⁻¹)) * Ps ^ (2 - pExp ρ) :=
            mul_le_mul_of_nonneg_right hμs_P1 (Real.rpow_nonneg hPs0.le _)
        _ = 1024 * as ^ 3 * (Ps ^ (-ν⁻¹) * Ps ^ (2 - pExp ρ)) := by ring
        _ ≤ 1024 * (1 + as) ^ 3 * ys.β ^ (-2 * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (by positivity) (by positivity)
    have ht7 : (Bs * Δs)⁻¹ ≤ (cBlo * cM0)⁻¹ * ys.β ^ (-2 * η) := by
      have hprod : cBlo * cM0 * ys.β ≤ Bs * Δs := by
        have hp : ys.β ^ pExp ρ * ys.β ^ (1 - pExp ρ) = ys.β := by rw [← Real.rpow_add hβs_pos]; norm_num
        have hBs_nn : 0 ≤ Bs := le_trans (by positivity) hBlo
        calc cBlo * cM0 * ys.β = cBlo * cM0 * (ys.β ^ pExp ρ * ys.β ^ (1 - pExp ρ)) := by rw [hp]
          _ = (cBlo * ys.β ^ pExp ρ) * (cM0 * ys.β ^ (1 - pExp ρ)) := by ring
          _ ≤ Bs * Δs := mul_le_mul hBlo hΔs_lo1 (by positivity) hBs_nn
      have h1 : (Bs * Δs)⁻¹ ≤ (cBlo * cM0)⁻¹ * ys.β⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (by positivity) hprod
      have h2 : ys.β⁻¹ ≤ ys.β ^ (-2 * η) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [h2η_half])
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have ht8 : Ps ^ (-H') ≤ 1 * ys.β ^ (-2 * η) := by
      rw [one_mul]
      exact (Real.rpow_le_rpow_of_nonpos hβs_pos hβsP (by linarith only [hH'])).trans
        (Real.rpow_le_rpow_of_exponent_le hβs1 (by linarith only [hH', h2η_half]))
    have hsum_br : Δs + (es + μs) * √Ps / Δs + μs * √Ps + es * Ps + Ps ^ (-pExp ρ) +
        μs * Ps ^ (2 - pExp ρ) + (Bs * Δs)⁻¹ + Ps ^ (-H') ≤
        (M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
          2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) * ys.β ^ (-2 * η) := by
      linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
    calc Nθ.eval as * (Δs + (es + μs) * √Ps / Δs + μs * √Ps + es * Ps + Ps ^ (-pExp ρ) +
            μs * Ps ^ (2 - pExp ρ) + (Bs * Δs)⁻¹ + Ps ^ (-H'))
        ≤ Nθ.eval as * ((M₀.eval as + 2 * (ce_hi + 1024) / cM0 * (1 + as) ^ 4 + 1024 * (1 + as) ^ 3 +
            2 * ce_hi * (1 + as) ^ 2 + 1 + 1024 * (1 + as) ^ 3 + (cBlo * cM0)⁻¹ + 1) * ys.β ^ (-2 * η)) :=
          mul_le_mul_of_nonneg_left hsum_br (Nθ.eval_nonneg has0.le)
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hβ2η (by have := Nθ.eval_nonneg has0.le; have := M₀.eval_nonneg has0.le; positivity)
  have h4θ : 4 * interiorTheta ν ρ M₀ Nθ H' ys ≤ (1 / 4) * Ps ^ (-ξ₀) := by
    have h1 := mul_le_mul_of_nonneg_left hbr (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul_of_nonneg_right hsmY2 (Real.rpow_nonneg hPs0.le (-ξ₀))
    linarith only [h1, h2]
  have hθ_nn : 0 ≤ interiorTheta ν ρ M₀ Nθ H' ys := by
    unfold interiorTheta; dsimp only; rw [ha_st, hP_st, hBs_eq, hes_eq, hμs_eq, hΔs_eq]
    have := Nθ.eval_nonneg has0.le
    have hBs0 : 0 < Bs := lt_of_lt_of_le (by positivity) hBlo
    positivity
  calc rhs
      ≤ interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs := hct
    _ ≤ interiorTheta ν ρ M₀ Nθ H' ys * (4 * sp.frakC as) * Δs :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htp_le_4sp hθ_nn) hΔs_pos.le
    _ = (4 * interiorTheta ν ρ M₀ Nθ H' ys) * (sp.frakC as * Δs) := by ring
    _ ≤ ((1 / 4) * Ps ^ (-ξ₀)) * (sp.frakC as * Δs) :=
        mul_le_mul_of_nonneg_right h4θ (mul_nonneg (by linarith only [hfrakC_ge1]) hΔs_pos.le)
    _ = (1 / 4) * Ps ^ (-ξ₀) * sp.frakC as * Δs := by ring

/-- Pure-`ℝ` pair-atom `Y` bound (Part A3 of `uc8:ambient`). -/
lemma ambient_eps_Y_bound {ρ : ℕ} {as Ps βs es μs As Δs ks ce_hi frakC η ξ₀ : ℝ}
    (has0 : 0 < as) (hPs0 : 0 < Ps) (hβs_pos : 0 < βs) (hμs0 : 0 < μs) (hes_nn : 0 ≤ es)
    (hA0 : 0 ≤ As) (hA2 : As ≤ 2) (hce_hi : 0 < ce_hi)
    (hp1 : 1 < pExp ρ) (hξ₀_def : ξ₀ = η / 2) (h2η_half : 2 * η ≤ 1 / 2)
    (hes_ub : es ≤ ce_hi * as * βs ^ (-pExp ρ))
    (hμs_P2 : μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ))
    (hβs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → βs ^ (-r) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀))
    (hsmY3 : 4 * (ce_hi + 1024) * (1 + as) ^ 4 * βs ^ (-ξ₀) ≤ 1 / 4)
    (hk_le : |ks| ≤ frakC * Δs) :
    ‖(((es + As * μs) * ks : ℝ) : ℂ)‖ ≤ (1 / 4) * Ps ^ (-ξ₀) * frakC * Δs := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hε_nn : 0 ≤ es + As * μs := add_nonneg hes_nn (mul_nonneg hA0 hμs0.le)
  have hε_le : |es + As * μs| ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ) := by
    rw [abs_of_nonneg hε_nn]
    have ha13 : as ≤ (1 + as) ^ 3 := by
      have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
      nlinarith only [hsq, has0]
    have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
    have h1 : es ≤ ce_hi * (1 + as) ^ 3 * βs ^ (-pExp ρ) :=
      hes_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le _))
    have h2 : μs ≤ 1024 * (1 + as) ^ 3 * βs ^ (-pExp ρ) :=
      hμs_P2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num)) (Real.rpow_nonneg hβs_pos.le _))
    nlinarith only [hA2, h1, h2, hes_nn, hμs0]
  have hε_P : |es + As * μs| ≤ (1 / 4) * Ps ^ (-ξ₀) := by
    have hβp := hβs_2ξ (show 2 * ξ₀ ≤ pExp ρ by rw [hξ₀_def]; linarith only [h2η_half, hp1])
    calc |es + As * μs| ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 3 * (2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀)) :=
          hε_le.trans (mul_le_mul_of_nonneg_left hβp (by positivity))
      _ = (4 * (ce_hi + 1024) * (1 + as) ^ 4 * βs ^ (-ξ₀)) * Ps ^ (-ξ₀) := by ring
      _ ≤ (1 / 4) * Ps ^ (-ξ₀) := mul_le_mul_of_nonneg_right hsmY3 (Real.rpow_nonneg hPs0.le _)
  exact (mul_le_mul hε_P hk_le (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Pure-`ℝ` helper `√Ps * Δs ≤ cM0⁻¹ * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * calS`. -/
lemma ambient_sqP_delta_bound {ρ : ℕ} {Ps βs Δs cM0 η ξ₀ : ℝ}
    (hPs0 : 0 < Ps) (hsqPs0 : 0 < √Ps) (hβs_pos : 0 < βs) (hΔs_pos : 0 < Δs) (hcM0 : 0 < cM0)
    (hη_pos : 0 < η) (hξ₀_def : ξ₀ = η / 2) (h2η_32 : 2 * η ≤ 3 / 2 - pExp ρ)
    (hΔs_lo2 : cM0 * Ps ^ (1 - pExp ρ) ≤ Δs)
    (hPs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → Ps ^ (-r) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀)) :
    √Ps * Δs ≤ cM0⁻¹ * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) * ambientS Ps Δs := by
  have h1 : √Ps * Δs = (√Ps * Δs)⁻¹ * (Ps * Δs ^ 2) := by
    rw [mul_inv, ← mul_assoc, mul_comm (√Ps)⁻¹ Δs⁻¹]; field_simp [hsqPs0.ne', hΔs_pos.ne']
    exact Real.sq_sqrt hPs0.le
  have h2 : (√Ps * Δs)⁻¹ ≤ cM0⁻¹ * Ps ^ (pExp ρ - 3 / 2) := by
    have hlo : cM0 * Ps ^ (3 / 2 - pExp ρ) ≤ √Ps * Δs := by
      have hp : Ps ^ (1 / 2 : ℝ) * Ps ^ (1 - pExp ρ) = Ps ^ (3 / 2 - pExp ρ) := by
        rw [← Real.rpow_add hPs0]; congr 1; ring
      calc cM0 * Ps ^ (3 / 2 - pExp ρ) = √Ps * (cM0 * Ps ^ (1 - pExp ρ)) := by rw [Real.sqrt_eq_rpow, ← hp]; ring
        _ ≤ √Ps * Δs := mul_le_mul_of_nonneg_left hΔs_lo2 hsqPs0.le
    calc (√Ps * Δs)⁻¹ ≤ (cM0 * Ps ^ (3 / 2 - pExp ρ))⁻¹ := inv_anti₀ (by positivity) hlo
      _ = cM0⁻¹ * (Ps ^ (3 / 2 - pExp ρ))⁻¹ := mul_inv _ _
      _ = cM0⁻¹ * Ps ^ (pExp ρ - 3 / 2) := by rw [← Real.rpow_neg hPs0.le]; congr 2; ring
  have h3 : Ps ^ (pExp ρ - 3 / 2) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
    rw [show pExp ρ - 3 / 2 = -(3 / 2 - pExp ρ) by ring]
    exact hPs_2ξ (by rw [hξ₀_def]; linarith only [h2η_32, hη_pos])
  have hPΔ2 : Ps * Δs ^ 2 ≤ ambientS Ps Δs := by unfold ambientS; linarith only [hΔs_pos]
  rw [h1]
  exact mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hcM0.le))) hPΔ2 (by positivity) (by positivity)

/-- Pure-`ℝ` sharp `X²` interior bound (Part B2 of `uc8:ambient`). -/
lemma ambient_sharpX_B2_bound {ν : ℝ} {ρ : ℕ} {as Ps βs es μs calS ce_hi cM0 H' nSharp frakC η ξ₀ lhs : ℝ}
    (has0 : 0 < as) (hPs0 : 0 < Ps) (hsqPs0 : 0 < √Ps) (hβs_pos : 0 < βs) (hcalS_pos : 0 < calS)
    (hce_hi : 0 < ce_hi) (hcM0 : 0 < cM0) (hnSharp : 0 ≤ nSharp) (hfrakC_ge1 : 1 ≤ frakC)
    (hp1 : 1 < pExp ρ) (hνinv_gt1 : 1 < ν⁻¹) (hH' : 2 ≤ H')
    (hη_pos : 0 < η) (hξ₀_def : ξ₀ = η / 2) (h2η_32 : 2 * η ≤ 3 / 2 - pExp ρ) (h2η_half : 2 * η ≤ 1 / 2)
    (hPs_ub : Ps ≤ 2 * βs * as)
    (hes_ub : es ≤ ce_hi * as * βs ^ (-pExp ρ))
    (hμs_P1 : μs ≤ 1024 * as ^ 3 * Ps ^ (-ν⁻¹))
    (hμs_P2 : μs ≤ 1024 * as ^ 3 * βs ^ (-pExp ρ))
    (hcalS_lo : cM0 ^ 2 ≤ calS)
    (hPs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → Ps ^ (-r) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀))
    (hβs_2ξ : ∀ {r : ℝ}, 2 * ξ₀ ≤ r → βs ^ (-r) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀))
    (hsmX2 : 4 * nSharp * (1 + 1 + 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) +
      1024 * (1 + as) ^ 3 + cM0 ^ (-2 : ℝ)) * frakC * βs ^ (-ξ₀) ≤ 1 / 4)
    (hsharp_intOut : lhs ≤ nSharp * (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs +
      Ps ^ (-H') / calS) * frakC * calS) :
    4 * lhs ≤ (1 / 4) * Ps ^ (-ξ₀) * calS := by
  have ht1 : Ps ^ (-(1 / 2 : ℝ)) ≤ 1 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    rw [one_mul]; exact hPs_2ξ (by rw [hξ₀_def]; linarith only [h2η_half])
  have ht2 : Ps ^ (pExp ρ - 2) ≤ 1 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    rw [one_mul, show pExp ρ - 2 = -(2 - pExp ρ) by ring]
    exact hPs_2ξ (by rw [hξ₀_def]; linarith only [h2η_32, hη_pos])
  have ht3 : (es + μs) * √Ps ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    have heμ : es + μs ≤ (ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ) := by
      have ha13 : as ≤ (1 + as) ^ 3 := by
        have hsq : 1 ≤ (1 + as) ^ 2 := by nlinarith only [has0]
        nlinarith only [hsq, has0]
      have ha33 : as ^ 3 ≤ (1 + as) ^ 3 := pow_le_pow_left₀ has0.le (by linarith only [has0]) 3
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha13 hce_hi.le) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha33 (by norm_num : (0 : ℝ) ≤ 1024)) (Real.rpow_nonneg hβs_pos.le (-pExp ρ))
      linarith only [hes_ub, hμs_P2, h1, h2]
    have hsq : √Ps ≤ 2 * (1 + as) * βs ^ (1 / 2 : ℝ) := by
      have h1 : Ps ≤ (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (βs ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hβs_pos.le]
        norm_num
        have h2a : 2 * as ≤ 4 * (1 + as) ^ 2 := by nlinarith only [has0]
        have hm := mul_le_mul_of_nonneg_right h2a hβs_pos.le
        linarith only [hPs_ub, hm]
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hp : βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ) ≤ 2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀) := by
      rw [← Real.rpow_add hβs_pos, show -pExp ρ + 1 / 2 = -(pExp ρ - 1 / 2) by ring]
      exact hβs_2ξ (by rw [hξ₀_def]; linarith only [hp1, h2η_half])
    calc (es + μs) * √Ps ≤ ((ce_hi + 1024) * (1 + as) ^ 3 * βs ^ (-pExp ρ)) * (2 * (1 + as) * βs ^ (1 / 2 : ℝ)) :=
          mul_le_mul heμ hsq hsqPs0.le (by positivity)
      _ = 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (βs ^ (-pExp ρ) * βs ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as) * βs ^ (-ξ₀) * Ps ^ (-ξ₀)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have ht4 : μs ≤ 1024 * (1 + as) ^ 3 * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    have h1 : Ps ^ (-ν⁻¹) ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := hPs_2ξ (by rw [hξ₀_def]; linarith only [hνinv_gt1, h2η_half])
    exact hμs_P1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ has0.le (by linarith only [has0]) 3) (by norm_num)) h1 (Real.rpow_nonneg hPs0.le _) (by positivity))
  have ht5 : Ps ^ (-H') / calS ≤ cM0 ^ (-2 : ℝ) * (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by
    have h1 : Ps ^ (-H') ≤ βs ^ (-ξ₀) * Ps ^ (-ξ₀) := hPs_2ξ (by rw [hξ₀_def]; linarith only [hH', h2η_half])
    have h2 : (calS)⁻¹ ≤ cM0 ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hcM0.le, Real.rpow_natCast]
      exact inv_anti₀ (sq_pos_of_pos hcM0) hcalS_lo
    rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul h2 h1 (Real.rpow_nonneg hPs0.le _) (Real.rpow_nonneg hcM0.le _)
  have hbr : Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs + Ps ^ (-H') / calS ≤
      (1 + 1 + 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) + 1024 * (1 + as) ^ 3 + cM0 ^ (-2 : ℝ)) *
        (βs ^ (-ξ₀) * Ps ^ (-ξ₀)) := by linarith only [ht1, ht2, ht3, ht4, ht5]
  calc 4 * lhs
      ≤ 4 * (nSharp * (Ps ^ (-(1 / 2 : ℝ)) + Ps ^ (pExp ρ - 2) + (es + μs) * √Ps + μs + Ps ^ (-H') / calS) *
          frakC * calS) := mul_le_mul_of_nonneg_left hsharp_intOut (by norm_num)
    _ ≤ (4 * nSharp * (1 + 1 + 2 * (ce_hi + 1024) * (1 + as) ^ 4 * (2 * (1 + as)) +
          1024 * (1 + as) ^ 3 + cM0 ^ (-2 : ℝ)) * frakC * βs ^ (-ξ₀)) * (Ps ^ (-ξ₀) * calS) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hnSharp))
          (by linarith only [hfrakC_ge1])) hcalS_pos.le
        linarith only [hm]
    _ ≤ (1 / 4) * (Ps ^ (-ξ₀) * calS) := mul_le_mul_of_nonneg_right hsmX2 (by positivity)
    _ = (1 / 4) * Ps ^ (-ξ₀) * calS := by ring

/-- Part C of `uc8:ambient`: density transfer from `Ioo s₀ s₁` to `Icc s₀ s₁` and `(uc8:closeX)`. -/
lemma ambient_partC_density {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    {M₀ Nf : PosPoly} {sp : SharpTubeParams} {ξ₀ : ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ s₁ : ℝ}
    (hξ₀_pos : 0 < ξ₀)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁)
    (hβ_min_all : ∀ s ∈ Icc s₀ s₁, βmin ≤ y.β s)
    (hH3 : ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁)
    (hsc_on : ∀ s ∈ Icc s₀ s₁,
      50000 ≤ refA ν (y.β s) ∧ 10 ^ 8 ≤ refP ν (y.β s) ∧
      (∃ a', HasDerivAt (refA ν) a' (y.β s)) ∧ (∃ P', HasDerivAt (refP ν) P' (y.β s)))
    (hcont_y0 : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
        ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁))
    (hcont_x2W : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ)
        ((y.state s).filtWv PF ρ χ F T hβ) else 0) (Icc s₀ s₁))
    (hcont_x2R : ContinuousOn (fun s => if hβ : βmin ≤ y.β s then
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ)
        ((y.state s).remRv PF ρ χ F T hβ) else 0) (Icc s₀ s₁))
    (hcont_dk : ContinuousOn (fun s => derivWithin y.k (Icc s₀ s₁) s) (Icc s₀ s₁))
    (hIoo_all : ∀ s ∈ Ioo s₀ s₁, ∀ hβs : βmin ≤ y.β s,
      y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
          ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
        |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval ((y.state s).a ν) * sp.Pf.recip ((y.state s).a ν) +
          (refP ν (y.β s)) ^ (-ξ₀) * sp.frakC ((y.state s).a ν)) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
      x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
        x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs) ≤
        (PosPoly.const 1 one_pos).eval ((y.state s).a ν) * ((y.state s).P ν) ^ (-ξ₀) *
          ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) :
    ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s); let calS := ambientS P Δ
      let Wu := ys.filtWu PF ρ χ F T hβ; let Wv := ys.filtWv PF ρ χ F T hβ
      let Ru := ys.remRu PF ρ χ F T hβ; let Rv := ys.remRv PF ρ χ F T hβ
      y0FnNorm a P C.M (profEvalE ν (y.β s)) Wu Wv + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
        (Nf.eval a * sp.Pf.recip a + (refP ν (y.β s)) ^ (-ξ₀) * sp.frakC a) * Δ ∧
      x2Norm a Wu Wv + x2Norm a Ru Rv ≤
        ((PosPoly.const 1 one_pos).eval a * sp.frakC0 a + (refP ν (y.β s)) ^ (-ξ₀) * sp.frakC a) * calS ∧
      x2Norm a Wu Wv + x2Norm a Ru Rv ≤ (PosPoly.const 1 one_pos).eval a * P ^ (-ξ₀) * calS := by
  let ϑo : ℝ → ℝ := fun β => (refP ν β) ^ (-ξ₀)
  let Ntube : PosPoly := PosPoly.const 1 one_pos
  let NX : PosPoly := PosPoly.const 1 one_pos
  have hcont_β : ContinuousOn y.β (Icc s₀ s₁) := fun s hs => (hCtx.deriv_β s hs).continuousWithinAt
  have hcont_a : ContinuousOn (fun s => refA ν (y.β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨a', ha'⟩ := (hsc_on s hs).2.2.1
    exact ha'.continuousAt.comp_continuousWithinAt (hcont_β s hs)
  have hcont_P : ContinuousOn (fun s => refP ν (y.β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨P', hP'⟩ := (hsc_on s hs).2.2.2
    exact hP'.continuousAt.comp_continuousWithinAt (hcont_β s hs)
  have hcont_poly : ∀ (p : PosPoly), ContinuousOn (fun s => p.eval (refA ν (y.β s))) (Icc s₀ s₁) := fun p => by
    unfold PosPoly.eval
    induction Finset.range (p.deg + 1) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert k S hk ih =>
        simp only [Finset.sum_insert hk]
        exact (continuousOn_const.mul (hcont_a.pow k)).add ih
  have hcont_Δ : ContinuousOn (fun s => deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) (Icc s₀ s₁) := by
    unfold deltaScale
    exact (hcont_poly M₀).mul (hcont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hCtx.β_gt_one s hs)).ne')
  have hcont_S : ContinuousOn (fun s => ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))) (Icc s₀ s₁) := by
    unfold ambientS; exact hcont_Δ.add (hcont_P.mul (hcont_Δ.pow 2))
  have hcont_ϑ : ContinuousOn (fun s => ϑo (y.β s)) (Icc s₀ s₁) := by
    dsimp only [ϑo]
    exact hcont_P.rpow_const fun s hs => Or.inl (by have := (hsc_on s hs).2.1; linarith only [this])
  have hcont_frakC : ContinuousOn (fun s => sp.frakC (refA ν (y.β s))) (Icc s₀ s₁) := by
    unfold SharpTubeParams.frakC
    exact (((((continuousOn_const.add (hcont_poly sp.CP)).add (hcont_poly sp.CG)).add (hcont_poly sp.K1)).add
      (hcont_poly sp.Xstar)).add (((((continuousOn_const.add (hcont_poly sp.CD)).add (hcont_poly sp.CZ)).add
      (hcont_poly sp.K)).add continuousOn_const).pow 2))
  have hcont_Pf_recip : ContinuousOn (fun s => sp.Pf.recip (refA ν (y.β s))) (Icc s₀ s₁) := by
    unfold PosPoly.recip
    exact (hcont_poly sp.Pf).inv₀ fun s hs => (sp.Pf.eval_pos (by have := (hsc_on s hs).1; linarith only [this])).ne'
  have hcont_k : ContinuousOn y.k (Icc s₀ s₁) := fun s hs => (hH3.2.2.1 s hs (hβ_min_all s hs)).continuousWithinAt
  have hY_Icc := continuousOn_closure_Ioo_le hCtx.s₀_lt_s₁
    ((hcont_y0.add hcont_k.abs).add hcont_dk.abs)
    ((((hcont_poly Nf).mul hcont_Pf_recip).add (hcont_ϑ.mul hcont_frakC)).mul hcont_Δ)
    (fun s hs => by
      have hβs := hβ_min_all s (Ioo_subset_Icc_self hs)
      change (if hβ : βmin ≤ y.β s then
          y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
            ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
        else 0) + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤ _
      rw [dite_eq_left_of_eq_true (eq_true hβs)]
      exact (hIoo_all s hs hβs).1)
  have hX_Icc := continuousOn_closure_Ioo_le hCtx.s₀_lt_s₁
    (hcont_x2W.add hcont_x2R)
    (((hcont_poly Ntube).mul hcont_ϑ).mul hcont_S)
    (fun s hs => by
      have hβs := hβ_min_all s (Ioo_subset_Icc_self hs)
      change (if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
        else 0) + (if hβ : βmin ≤ y.β s then
          x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)
        else 0) ≤ _
      rw [dite_eq_left_of_eq_true (eq_true hβs), dite_eq_left_of_eq_true (eq_true hβs)]
      exact (hIoo_all s hs hβs).2)
  intro s hs hβs
  have hY_s : y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
        ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤
      (Nf.eval ((y.state s).a ν) * sp.Pf.recip ((y.state s).a ν) + ϑo (y.β s) * sp.frakC ((y.state s).a ν)) *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    have h := hY_Icc s hs
    change (if hβ : βmin ≤ y.β s then
        y0FnNorm ((y.state s).a ν) ((y.state s).P ν) C.M (profEvalE ν (y.β s))
          ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
      else 0) + |y.k s| + |derivWithin y.k (Icc s₀ s₁) s| ≤ _ at h
    rw [dite_eq_left_of_eq_true (eq_true hβs)] at h
    exact h
  have hX_s : x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs) ≤
      Ntube.eval ((y.state s).a ν) * ((y.state s).P ν) ^ (-ξ₀) *
        ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
    have h := hX_Icc s hs
    change (if hβ : βmin ≤ y.β s then
        x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
      else 0) + (if hβ : βmin ≤ y.β s then
        x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ)
      else 0) ≤ _ at h
    rw [dite_eq_left_of_eq_true (eq_true hβs), dite_eq_left_of_eq_true (eq_true hβs)] at h
    exact h
  have ha0 : 0 < refA ν (y.β s) := by have := (hsc_on s hs).1; linarith only [this]
  have hP1 : 1 ≤ refP ν (y.β s) := by have := (hsc_on s hs).2.1; linarith only [this]
  have hP0 : 0 < refP ν (y.β s) := by have := (hsc_on s hs).2.1; linarith only [this]
  have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s hs)
  have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hSpos : 0 < ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
    unfold ambientS; positivity
  have hcloseX : x2Norm ((y.state s).a ν) ((y.state s).filtWu PF ρ χ F T hβs) ((y.state s).filtWv PF ρ χ F T hβs) +
      x2Norm ((y.state s).a ν) ((y.state s).remRu PF ρ χ F T hβs) ((y.state s).remRv PF ρ χ F T hβs) ≤
      (NX.eval ((y.state s).a ν) * sp.frakC0 ((y.state s).a ν) + ϑo (y.β s) * sp.frakC ((y.state s).a ν)) *
        ambientS ((y.state s).P ν) (deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by
    have hC0_ge1 : 1 ≤ sp.frakC0 (refA ν (y.β s)) := by
      unfold SharpTubeParams.frakC0
      have h1 := sp.CZ.eval_nonneg ha0.le; have h2 := sp.K.eval_nonneg ha0.le
      have h3 := sp.CD.eval_nonneg ha0.le; have h4 := sp.K1.eval_nonneg ha0.le
      nlinarith only [h1, h2, h3, h4]
    have hfrak_nn : 0 ≤ sp.frakC (refA ν (y.β s)) := by
      unfold SharpTubeParams.frakC
      have h1 := sp.CP.eval_nonneg ha0.le; have h2 := sp.CG.eval_nonneg ha0.le
      have h3 := sp.K1.eval_nonneg ha0.le; have h4 := sp.Xstar.eval_nonneg ha0.le
      positivity
    have hϑ_le1 : ϑo (y.β s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hξ₀_pos])
    have hϑ_nn : 0 ≤ ϑo (y.β s) := Real.rpow_nonneg hP0.le _
    have hle : Ntube.eval (refA ν (y.β s)) * ϑo (y.β s) ≤
        NX.eval (refA ν (y.β s)) * sp.frakC0 (refA ν (y.β s)) + ϑo (y.β s) * sp.frakC (refA ν (y.β s)) := by
      dsimp only [Ntube, NX]; simp only [PosPoly.eval_const, one_mul]
      have hmul := mul_nonneg hϑ_nn hfrak_nn; linarith only [hϑ_le1, hC0_ge1, hmul]
    exact hX_s.trans (mul_le_mul_of_nonneg_right hle hSpos.le)
  exact ⟨hY_s, hcloseX, hX_s⟩

end ThermoBlowup.Dyn.Final.B.AmbHelpers
