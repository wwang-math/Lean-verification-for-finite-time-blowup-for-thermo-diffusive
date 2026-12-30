import ThermoBlowup.CentralAmp
import ThermoBlowup.FastColumnThm
import ThermoBlowup.ExactPplus
import ThermoBlowup.DynStmtR6
import ThermoBlowup.DynColdDepth

/-!
# The remainder columns of a named profile family: `rc9:amp`, `rc9:frames`, `rc9:fastloc`, `rc9:fast`, `rc9:relfour`

The family theorems of `CentralAmp.lean`, `FrameRemainder.lean`, `FastColumnThm.lean`, `FastRemainder.lean` are stated for
eigenvectors of the realized operator with complex representatives. Here they are transferred to the real columns
`φ_i`, `χ_i = φ_i − c_iF_a` of a profile family with the named eigenvalues, in the form of the statements
`rc9_amp_statement'`, `rc9_frames_statement'`, `rc9_fastloc_statement'`, `rc9_fast_statement'`, `rc9_relfour_statement'`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-! ### Real columns and complex representatives -/

lemma le_scale {t θ θ' y : ℝ} (h0 : 0 ≤ t) (h : t ≤ θ * y) (hθ : 0 < θ) (hle : θ ≤ θ') : t ≤ θ' * y := by
  have hy : 0 ≤ y := by
    by_contra hc
    push Not at hc
    linarith [mul_neg_of_pos_of_neg hθ hc]
  exact h.trans (mul_le_mul_of_nonneg_right hle hy)

lemma deriv_even_zero {g : ℝ → ℝ} (h : ∀ x, g (-x) = g x) : deriv g 0 = 0 := by
  have h1 : (fun x => g (-x)) = g := funext h
  have h2 := deriv_comp_neg g 0
  rw [h1, neg_zero] at h2
  linarith

/-- The derivative of an even real function represented by a complex one on `[0, ∞)`. -/
lemma deriv_le_of_rep {g : ℝ → ℝ} {G G' : ℝ → ℂ} (he : ∀ x, g (-x) = g x) (hr : ∀ x, 0 ≤ x → G x = (g x : ℂ))
    (hd : ∀ x, 0 < x → HasDerivAt G (G' x) x) {x : ℝ} (hx : 0 ≤ x) : |deriv g x| ≤ ‖G' x‖ := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, deriv_even_zero he, abs_zero]; exact norm_nonneg _
  · have h1 : HasDerivAt g (G' x).re x := by
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x h0)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h0] with t ht
      show g t = Complex.reCLM (G t)
      rw [hr t ht.le]; rfl
    rw [h1.deriv]
    exact Complex.abs_re_le_norm _

section Rep

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma refFa_even (ν β x : ℝ) : refFaU ν β (-x) = refFaU ν β x ∧ refFaV ν β (-x) = refFaV ν β x := by
  unfold refFaU refFaV profF' profW'
  rcases lt_trichotomy x 0 with h | h | h
  · rw [ite_eq_left (by linarith : 0 ≤ -x), ite_eq_left (by linarith : 0 ≤ -x),
      ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h)]
    constructor <;> ring
  · subst h; rw [neg_zero]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by linarith : ¬ 0 ≤ -x), ite_eq_right (by linarith : ¬ 0 ≤ -x),
      ite_eq_left h.le, ite_eq_left h.le, neg_neg]
    constructor <;> ring

variable (S : FiveModeData ν β a ω D) (i : ModeIdx)

lemma phi_even (x : ℝ) : S.phiU i (-x) = S.phiU i x ∧ S.phiV i (-x) = S.phiV i x := by
  unfold FiveModeData.phiU FiveModeData.phiV
  rw [abs_neg]; exact ⟨rfl, rfl⟩

lemma chi_even (x : ℝ) : S.chiU i (-x) = S.chiU i x ∧ S.chiV i (-x) = S.chiV i x := by
  unfold FiveModeData.chiU FiveModeData.chiV
  rw [(phi_even S i x).1, (phi_even S i x).2, (refFa_even ν β x).1, (refFa_even ν β x).2]
  exact ⟨rfl, rfl⟩

/-- The complex remainder `φ_i − cF_a`, `c = ℓφ_i`, is the real remainder `χ_i` on `[0, ∞)`. -/
lemma chi_rep {x : ℝ} (hx : 0 ≤ x) :
    ouRep D.ha (S.phi i : H2Space a).1 x - R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a) *
        (refFaU ν β x : ℂ) = (S.chiU i x : ℂ) ∧
      ouRep D.ha (S.phi i : H2Space a).2 x - R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a) *
        (refFaV ν β x : ℂ) = (S.chiV i x : ℂ) := by
  obtain ⟨h1, h2⟩ := ouRep_phi S i hx
  rw [h1, h2, pinCoeff_eq S i]
  unfold FiveModeData.chiU FiveModeData.chiV
  push_cast
  exact ⟨rfl, rfl⟩

lemma phi_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (ouRep D.ha (S.phi i : H2Space a).1) (ouRepD D.ha (S.phi i : H2Space a).1 x) x ∧
      HasDerivAt (ouRep D.ha (S.phi i : H2Space a).2) (ouRepD D.ha (S.phi i : H2Space a).2 x) x := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  exact ⟨(ouRep_domain D.ha ⟨_, p1⟩).2.2.1 x hx, (ouRep_domain D.ha ⟨_, p2⟩).2.2.1 x hx⟩

end Rep

/-! ### The five statements for named families -/

section Named

lemma rep_facts {g : ℝ → ℝ} {G G' : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (he : ∀ x, g (-x) = g x)
    (h : ∀ x, 0 ≤ x → (r : ℂ) * G x = (g x : ℂ)) (hd : ∀ x, 0 < x → HasDerivAt G (G' x) x) :
    ∀ x, 0 ≤ x → |g x| = r * ‖G x‖ ∧ |deriv g x| ≤ r * ‖G' x‖ := by
  intro x hx
  constructor
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h x hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  · have h1 := deriv_le_of_rep (G := fun x => (r : ℂ) * G x) (G' := fun x => (r : ℂ) * G' x) he h
      (fun x hx => (hd x hx).const_mul (r : ℂ)) hx
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h1

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma phi_ne_zero' (S : FiveModeData ν β a ω D) (i : ModeIdx) : (S.phi i : H2Space a) ≠ 0 := by
  intro h0
  have h1 := S.hbiorth i i
  rw [h0, map_zero, ite_eq_left rfl] at h1
  exact zero_ne_one h1

lemma one_le_cutPoint {K P : ℝ} (hK : |innerC0| ≤ K) (hP : 3 ≤ P) : 1 ≤ cutPoint K P := by
  have hP0 : 0 < P := by linarith
  have hL : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; linarith [Real.exp_one_lt_d9]
  have h1 : |innerC0| ≤ K * Real.log P :=
    hK.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hK) hL)
  have h2 := le_abs_self innerC0
  unfold cutPoint
  have : 0 ≤ (K * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
  linarith

lemma gwNu_nonneg (a ν x : ℝ) : 0 ≤ gwNu a ν x := (Real.exp_pos _).le

lemma gw_nonneg' (a x : ℝ) : 0 ≤ gw a x := (gw_pos a x).le

lemma sub_smul_rep {b : ℝ} (hb : 0 < b) {U V χ : H2Space b} (hU : U ∈ (ouDomain hb).prod (ouDomain hb))
    (hV : V ∈ (ouDomain hb).prod (ouDomain hb)) {c : ℂ} (hχ : χ = U - c • V) :
    (χ.1 ∈ ouDomain hb ∧ χ.2 ∈ ouDomain hb) ∧ ∀ x, 0 ≤ x →
      ouRep hb χ.1 x = ouRep hb U.1 x - c * ouRep hb V.1 x ∧
        ouRep hb χ.2 x = ouRep hb U.2 x - c * ouRep hb V.2 x := by
  subst hχ
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp hU
  obtain ⟨q1, q2⟩ := Submodule.mem_prod.mp hV
  have o1 : (U - c • V).1 ∈ ouDomain hb := Submodule.sub_mem _ p1 (Submodule.smul_mem _ c q1)
  have o2 : (U - c • V).2 ∈ ouDomain hb := Submodule.sub_mem _ p2 (Submodule.smul_mem _ c q2)
  have f1 : U.1 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, p1⟩
  have f2 : U.2 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, p2⟩
  have f3 : V.1 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, q1⟩
  have f4 : V.2 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, q2⟩
  have f5 : U.1 - c • V.1 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, o1⟩
  have f6 : U.2 - c • V.2 ∈ formDomain hb := mem_formDomain_of_ouDomain hb ⟨_, o2⟩
  refine ⟨⟨o1, o2⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Prod.fst_sub, Prod.smul_fst, ouRep_sub_of_mem' hb f1 (smul_mem_formDomain hb c f3) f5 hx,
      ouRep_smul_of_mem hb c f3 (smul_mem_formDomain hb c f3) hx]
  · rw [Prod.snd_sub, Prod.smul_snd, ouRep_sub_of_mem' hb f2 (smul_mem_formDomain hb c f4) f6 hx,
      ouRep_smul_of_mem hb c f4 (smul_mem_formDomain hb c f4) hx]

/-- Half of the fast column: `‖φ_u‖² + ‖φ_v‖² ≤ 1`, eigenvector of the same eigenvalue. -/
lemma half_fast (S : FiveModeData ν β a ω D) {l : ℝ} (he : S.eig .fast = l) (hP : 0 < Dyn.refP ν β) :
    ∃ φ : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp φ = (l : ℂ) • (φ : H2Space a) ∧
      ‖(φ : H2Space a).1‖ ^ 2 + ‖(φ : H2Space a).2‖ ^ 2 ≤ 1 ∧
      (∀ x, 0 ≤ x → ((2 : ℝ) : ℂ) * ouRep D.ha (φ : H2Space a).1 x = (S.phiU .fast x : ℂ) ∧
        ((2 : ℝ) : ℂ) * ouRep D.ha (φ : H2Space a).2 x = (S.phiV .fast x : ℂ)) ∧
      ((2 : ℝ) : ℂ) * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space a) = (S.pinCoeff .fast : ℂ) := by
  refine ⟨((2 : ℂ)⁻¹) • S.phi .fast, ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [map_smul, S.hphi_eig, he, Submodule.coe_smul, smul_comm]
  · have hn := S.hnorm_fast
    have h1 : ‖(S.phi .fast : H2Space a).1‖ ≤ 1 := (norm_fst_le _).trans hn.le
    have h2 : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := (norm_snd_le _).trans hn.le
    rw [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, norm_inv, Complex.norm_two]
    have h3 := pow_le_one₀ (n := 2) (norm_nonneg _) h1
    have h4 := pow_le_one₀ (n := 2) (norm_nonneg _) h2
    rw [mul_pow, mul_pow]
    norm_num
    linarith
  · obtain ⟨q1, q2⟩ := ouRep_smul_dom D.ha ((2 : ℂ)⁻¹) (S.phi .fast) hx
    obtain ⟨q3, q4⟩ := ouRep_phi S .fast hx
    rw [Submodule.coe_smul]
    rw [q1, q2, q3, q4]
    constructor <;> push_cast <;> ring
  · obtain ⟨-, p2⟩ := Submodule.mem_prod.mp (S.phi .fast).2
    have f2 := mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩
    rw [Submodule.coe_smul, R10.pinX_smul hP S.hwPin.1.continuous S.hwPin.2.1 _ f2, pinCoeff_eq S .fast]
    push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Proposition `rc9:amp`** for every profile family with the named eigenvalues. -/
theorem rc9_amp_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      ∃ K₀ : ℝ, ∀ C : CutsData, K₀ ≤ C.K → rc9_amp_statement PF C := by
  obtain ⟨ε, hε, h1⟩ := rc9_amp_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h => ?_⟩
  obtain ⟨lamS, lamA, hcen, h2⟩ := h1 hL1 hL2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨K₀, hK₀, h3⟩ := h2 hω 0 le_rfl
  refine ⟨K₀, fun C hC => ?_⟩
  obtain ⟨Cc, n, hCc, β₁, h4⟩ := h3 C.K hC
  obtain ⟨β₂, h5⟩ := h.named.eq_central hcen
  obtain ⟨β₃, h6⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₄, h7⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨N, hN⟩ := exists_posPoly_ge Cc n
  refine ⟨N, max βmin (max (max β₁ β₂) (max β₃ β₄)), le_max_left _ _, fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hb
  have F0 := h7 β b4 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨hdom, hrep, -⟩ := h6 β b3 ν hνI (PF.coupled β hβ).ha
  have he : (PF.five β hβ).eig .amp = lamA β := (h.eig_eq β hβ .amp).trans (h5 β b2).2
  have hφ := (PF.five β hβ).hphi_eig .amp
  rw [he] at hφ
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
    ((PF.five β hβ).phi .amp : H2Space (refA ν β)) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = ((PF.five β hβ).phi .amp : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) :=
    ⟨_, rfl⟩
  obtain ⟨-, k1, k2, k3⟩ := h4 β b1 (PF.coupled β hβ) ((PF.five β hβ).phi .amp) hφ (h.centralPair β hβ).normA
    _ _ c χ _ _ _ _ rfl rfl hc hχ rfl rfl rfl rfl
  have hθ : 0 < Cc * refA ν β ^ n / Dyn.refP ν β := by positivity
  have hθN : Cc * refA ν β ^ n / Dyn.refP ν β ≤ N.eval (refA ν β) / Dyn.refP ν β :=
    div_le_div_of_nonneg_right (hN _ (by linarith)) hP0.le
  obtain ⟨⟨o1, o2⟩, hχr⟩ := sub_smul_rep (PF.coupled β hβ).ha ((PF.five β hβ).phi .amp).2 hdom hχ
  have hrepU : ∀ x, 0 ≤ x → ((1 : ℝ) : ℂ) * ouRep (PF.coupled β hβ).ha χ.1 x =
      ((PF.five β hβ).chiU .amp x : ℂ) := fun x hx => by
    rw [Complex.ofReal_one, one_mul, (hχr x hx).1, (hrep x hx).1, hc]
    exact (chi_rep (PF.five β hβ) .amp hx).1
  have hrepV : ∀ x, 0 ≤ x → ((1 : ℝ) : ℂ) * ouRep (PF.coupled β hβ).ha χ.2 x =
      ((PF.five β hβ).chiV .amp x : ℂ) := fun x hx => by
    rw [Complex.ofReal_one, one_mul, (hχr x hx).2, (hrep x hx).2, hc]
    exact (chi_rep (PF.five β hβ) .amp hx).2
  have RU := rep_facts zero_le_one (fun x => (chi_even (PF.five β hβ) .amp x).1) hrepU
    (ouRep_domain (PF.coupled β hβ).ha ⟨_, o1⟩).2.2.1
  have RV := rep_facts zero_le_one (fun x => (chi_even (PF.five β hβ) .amp x).2) hrepV
    (ouRep_domain (PF.coupled β hβ).ha ⟨_, o2⟩).2.2.1
  simp only [one_mul] at RU RV
  have hxZ : 0 ≤ cutPoint C.K (Dyn.refP ν β) := by
    have h8 : |innerC0| ≤ C.K := by
      have := C.hK_ge_M; have := C.hM_pos; have := abs_nonneg innerC0; linarith
    exact zero_le_one.trans (one_le_cutPoint h8 (by linarith))
  dsimp only
  refine ⟨fun x hx => ?_, fun x hx hη => ?_, fun x hx => ?_⟩
  · obtain ⟨t1, t2, t3, t4⟩ := k1 x hx
    obtain ⟨u1, u2⟩ := RU x hx.1
    obtain ⟨v1, v2⟩ := RV x hx.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [u1]; exact le_scale (norm_nonneg _) t1 hθ hθN
    · rw [v1]; exact le_scale (norm_nonneg _) t2 hθ hθN
    · refine (mul_le_mul_of_nonneg_left u2 (gwNu_nonneg _ _ _)).trans ?_
      rw [mul_assoc] at t3 ⊢
      exact le_scale (mul_nonneg (gwNu_nonneg _ _ _) (norm_nonneg _)) t3 hθ hθN
    · exact (mul_le_mul_of_nonneg_left v2 (gw_nonneg' _ _)).trans (t4.trans hθN)
  · have t := k2 x hη
    obtain ⟨u1, u2⟩ := RU x hx
    obtain ⟨v1, v2⟩ := RV x hx
    rw [u1, v1]
    refine le_trans ?_ (t.trans hθN)
    have := mul_le_mul_of_nonneg_left (add_le_add u2 v2) (inv_nonneg.mpr hP0.le)
    linarith
  · obtain ⟨t1, t2, -⟩ := k3 x hx
    have hx0 : 0 ≤ x := hxZ.trans hx
    obtain ⟨v1, v2⟩ := RV x hx0
    refine ⟨?_, ?_⟩
    · rw [v1]; exact le_scale (norm_nonneg _) t1 hθ hθN
    · exact v2.trans (le_scale (norm_nonneg _) t2 hθ hθN)

/-- The remainder of an eigen-column with its complex derivative. -/
lemma remainder_facts (S : FiveModeData ν β a ω D) (i : ModeIdx) {c : ℂ}
    (hc : c = R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a)) {χu' χv' : ℝ → ℂ}
    (hd : ∀ x, 0 < x → HasDerivAt (fun x => ouRep D.ha (S.phi i : H2Space a).1 x - c * (refFaU ν β x : ℂ))
        (χu' x) x ∧
      HasDerivAt (fun x => ouRep D.ha (S.phi i : H2Space a).2 x - c * (refFaV ν β x : ℂ)) (χv' x) x) :
    ‖c‖ = |S.pinCoeff i| ∧ ∀ x, 0 ≤ x →
      (|S.chiU i x| = ‖ouRep D.ha (S.phi i : H2Space a).1 x - c * (refFaU ν β x : ℂ)‖ ∧
        |deriv (S.chiU i) x| ≤ ‖χu' x‖) ∧
      (|S.chiV i x| = ‖ouRep D.ha (S.phi i : H2Space a).2 x - c * (refFaV ν β x : ℂ)‖ ∧
        |deriv (S.chiV i) x| ≤ ‖χv' x‖) := by
  subst hc
  have RU := rep_facts zero_le_one (fun x => (chi_even S i x).1)
    (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact (chi_rep S i hx).1) fun x hx => (hd x hx).1
  have RV := rep_facts zero_le_one (fun x => (chi_even S i x).2)
    (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact (chi_rep S i hx).2) fun x hx => (hd x hx).2
  simp only [one_mul] at RU RV
  refine ⟨?_, fun x hx => ⟨RU x hx, RV x hx⟩⟩
  rw [pinCoeff_eq, Complex.norm_real, Real.norm_eq_abs]

lemma frame_index {i : ModeIdx} (hi : i ∈ frameModes) {l : ℕ → ℝ → ℝ} {lam : ModeIdx → ℝ → ℝ} {β : ℝ}
    (h : lam .frame1 β = l 1 β ∧ lam .frame2 β = l 2 β) : ∃ k ∈ ({1, 2} : Finset ℕ), lam i β = l k β := by
  unfold frameModes at hi
  rcases Finset.mem_insert.mp hi with h1 | h1
  · subst h1; exact ⟨1, by simp, h.1⟩
  · rw [Finset.mem_singleton] at h1
    subst h1; exact ⟨2, by simp, h.2⟩

lemma pinCoeff_frame (S : FiveModeData ν β a ω D) {i : ModeIdx} (hi : i ∈ frameModes) : S.pinCoeff i = 1 := by
  unfold frameModes at hi
  rcases Finset.mem_insert.mp hi with h1 | h1
  · subst h1; exact S.2.2.2.hnorm_frame1
  · rw [Finset.mem_singleton] at h1
    subst h1; exact S.2.2.2.hnorm_frame2

set_option maxHeartbeats 1000000 in
/-- **Proposition `rc9:frames`** for every profile family with the named eigenvalues. -/
theorem rc9_frames_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      rc9_frames_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := rc9_frames_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ Np ch Cf cf ηh Ht _ _ _ hHt => ?_⟩
  obtain ⟨l, hl, h2⟩ := h1 hL1 hL2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨K₀, hK₀, h3⟩ := h2 hω Np Ht hHt
  refine ⟨max K₀ |innerC0|, lt_max_of_lt_left hK₀, fun C Kcut _ hK _ => ?_⟩
  obtain ⟨hK1, hK2⟩ := max_le_iff.mp hK
  obtain ⟨Cc, n, hCc, β₁, h4⟩ := h3 Kcut hK1
  obtain ⟨β₂, h5⟩ := h.named.eq_frame hl
  obtain ⟨β₃, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h7⟩ := one_le_frameVarpi hνI Np
  obtain ⟨N, hN⟩ := exists_posPoly_ge Cc n
  refine ⟨N, max βmin (max (max β₁ β₂) (max β₃ β₄)), le_max_left _ _, fun β hβ hb _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hb
  have F0 := h6 β b3 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  dsimp only
  intro j hj
  obtain ⟨k, hk, hk'⟩ := frame_index hj (h5 β b2)
  have he : (PF.five β hβ).eig j = l k β := (h.eig_eq β hβ j).trans hk'
  have hφ := (PF.five β hβ).hphi_eig j
  rw [he] at hφ
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
    ((PF.five β hβ).phi j : H2Space (refA ν β)) := ⟨_, rfl⟩
  obtain ⟨χu', χv', d1, -, -, -, -, k1, k2, k3⟩ := h4 β b1 (PF.coupled β hβ) k hk ((PF.five β hβ).phi j) hφ
    (phi_ne_zero' _ j) _ _ c _ _ rfl hc rfl rfl rfl
  obtain ⟨hcn, R⟩ := remainder_facts (PF.five β hβ) j hc d1
  rw [he]
  rw [hcn] at k1 k2 k3
  have hϖ := h7 β b4 (l k β)
  have hle : Cc * refA ν β ^ n * frameVarpi ν β (l k β) Np * |(PF.five β hβ).pinCoeff j| ≤
      N.eval (refA ν β) * frameVarpi ν β (l k β) Np * |(PF.five β hβ).pinCoeff j| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN _ (by linarith)) (by linarith)) (abs_nonneg _)
  have hθ : 0 < Cc * refA ν β ^ n * frameVarpi ν β (l k β) Np * |(PF.five β hβ).pinCoeff j| := by
    rw [pinCoeff_frame _ hj, abs_one, mul_one]
    have : 0 < frameVarpi ν β (l k β) Np := by linarith
    positivity
  have up : ∀ {t y : ℝ}, 0 ≤ y → t ≤ Cc * refA ν β ^ n * frameVarpi ν β (l k β) Np * |(PF.five β hβ).pinCoeff j| * y →
      t ≤ N.eval (refA ν β) * frameVarpi ν β (l k β) Np * |(PF.five β hβ).pinCoeff j| * y := fun hy ht =>
    ht.trans (mul_le_mul_of_nonneg_right hle hy)
  have hxZ : 0 ≤ cutPoint Kcut (Dyn.refP ν β) := zero_le_one.trans (one_le_cutPoint hK2 (by linarith))
  refine ⟨fun x hx => ?_, fun x hx hη => ?_, fun x hx => ?_⟩
  · have hx0 : 0 ≤ x := hxZ.trans hx
    obtain ⟨⟨u1, u2⟩, v1, v2⟩ := R x hx0
    obtain ⟨t1, t2⟩ := k1 x hx
    rw [u1, v1]
    exact ⟨up (by linarith) ((add_le_add_right v2 _).trans t1), (add_le_add_right u2 _).trans t2⟩
  · obtain ⟨⟨u1, u2⟩, v1, v2⟩ := R x hx
    rw [u1, v1]
    refine le_trans ?_ ((k2 x hη).trans hle)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add u2 v2) (inv_nonneg.mpr hP0.le)) _
  · obtain ⟨⟨u1, u2⟩, v1, v2⟩ := R x hx.1
    obtain ⟨t1, t2, t3, t4⟩ := k3 x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [u1]; exact le_scale (norm_nonneg _) t1 hθ hle
    · rw [v1]; exact le_scale (norm_nonneg _) t2 hθ hle
    · refine (mul_le_mul_of_nonneg_left u2 (gwNu_nonneg _ _ _)).trans ?_
      rw [mul_assoc _ (refMu ν β) _] at t3 ⊢
      exact le_scale (mul_nonneg (gwNu_nonneg _ _ _) (norm_nonneg _)) t3 hθ hle
    · exact (mul_le_mul_of_nonneg_left v2 (gw_nonneg' _ _)).trans (t4.trans hle)

/-- `2P^{−(H+1)} ≤ P^{−H}` for `P ≥ 2`. -/
lemma two_rpow_le {P H : ℝ} (hP : 2 ≤ P) : 2 * P ^ (-(H + 1)) ≤ P ^ (-H) := by
  have hP0 : 0 < P := by linarith
  have e : P ^ (-H) = P * P ^ (-(H + 1)) := by
    have h1 := Real.rpow_add hP0 1 (-(H + 1))
    rw [Real.rpow_one] at h1
    rw [← h1]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hP0.le _)

set_option maxHeartbeats 1000000 in
/-- **Lemma `rc9:fastloc`** for every profile family with the named eigenvalues. -/
theorem rc9_fastloc_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      rc9_fastloc_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := rc9_fastloc_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ => ?_⟩
  obtain ⟨Ω₁, lamF, hF, c₂, Cc, hc₂, hCc, h2⟩ := h1 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨c₂, hc₂, fun Np ch Cf cf ηh Ht _ _ _ hHt => ?_⟩
  obtain ⟨K₀, hK₀, h3⟩ := h2 (Ht + 1) (by linarith)
  refine ⟨max K₀ |innerC0|, lt_max_of_lt_left hK₀, fun C Kcut _ hK _ => ?_⟩
  obtain ⟨hK1, hK2⟩ := max_le_iff.mp hK
  obtain ⟨β₁, h4⟩ := h3 Kcut hK1
  obtain ⟨β₂, h5⟩ := h.named.eq_fast hF
  obtain ⟨β₃, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨PosPoly.const (2 * Cc) (by linarith), max βmin (max β₁ (max β₂ β₃)), le_max_left _ _,
    fun β hβ hb _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, b1, b2, b3⟩ := hb
  have F0 := h6 β b3 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have he : (PF.five β hβ).eig .fast = lamF β := (h.eig_eq β hβ .fast).trans (h5 β b2)
  obtain ⟨φ, hφ, hn, hrep, -⟩ := half_fast (PF.five β hβ) he hP0
  obtain ⟨k1, k2⟩ := h4 β b1 (PF.coupled β hβ) φ hφ hn _ _ _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨o1, o2⟩ := Submodule.mem_prod.mp φ.2
  have RU := rep_facts zero_le_two (fun x => (phi_even (PF.five β hβ) .fast x).1) (fun x hx => (hrep x hx).1)
    (ouRep_domain (PF.coupled β hβ).ha ⟨_, o1⟩).2.2.1
  have RV := rep_facts zero_le_two (fun x => (phi_even (PF.five β hβ) .fast x).2) (fun x hx => (hrep x hx).2)
    (ouRep_domain (PF.coupled β hβ).ha ⟨_, o2⟩).2.2.1
  have h2P := two_rpow_le (H := Ht) (by linarith : (2 : ℝ) ≤ Dyn.refP ν β)
  have hxZ : 0 ≤ cutPoint Kcut (Dyn.refP ν β) := zero_le_one.trans (one_le_cutPoint hK2 (by linarith))
  dsimp only
  rw [PosPoly.eval_const]
  have main : ∀ {x R : ℝ}, 0 ≤ x → ‖ouRep (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).1 x‖ +
      ‖ouRep (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).2 x‖ + (Dyn.refP ν β)⁻¹ *
        (‖ouRepD (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).1 x‖ +
          ‖ouRepD (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).2 x‖) ≤ R →
      |(PF.five β hβ).phiU .fast x| + |(PF.five β hβ).phiV .fast x| + (Dyn.refP ν β)⁻¹ *
        (|deriv ((PF.five β hβ).phiU .fast) x| + |deriv ((PF.five β hβ).phiV .fast) x|) ≤ 2 * R := by
    intro x R hx hR
    obtain ⟨u1, u2⟩ := RU x hx
    obtain ⟨v1, v2⟩ := RV x hx
    rw [u1, v1]
    have := mul_le_mul_of_nonneg_left (add_le_add u2 v2) (inv_nonneg.mpr hP0.le)
    linarith
  refine ⟨fun x hx => (main hx.1 (k1 x hx)).trans ?_, fun x hx => (main (hxZ.trans hx) (k2 x hx)).trans ?_⟩
  · linarith
  · have hx0 : 0 ≤ 1 + x := by linarith [hxZ.trans hx]
    have := mul_le_mul_of_nonneg_right h2P hx0
    linarith

set_option maxHeartbeats 1000000 in
/-- **Corollary `rc9:fast`** for every profile family with the named eigenvalues. -/
theorem rc9_fast_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      rc9_fast_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := rc9_fast_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ => ?_⟩
  obtain ⟨Ω₁, lamF, hF, h2⟩ := h1 hL1 hL2
  obtain ⟨c₂, Cc, hc₂, hCc, h2⟩ := h2 PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨c₂, hc₂, fun Np ch Cf cf ηh Ht _ _ _ hHt => ?_⟩
  obtain ⟨K₀, hK₀, h3⟩ := h2 (Ht + 1) (by linarith)
  refine ⟨max K₀ |innerC0|, lt_max_of_lt_left hK₀, fun C Kcut _ hK _ => ?_⟩
  obtain ⟨hK1, hK2⟩ := max_le_iff.mp hK
  obtain ⟨β₁, h4⟩ := h3 Kcut hK1
  obtain ⟨β₂, h5⟩ := h.named.eq_fast hF
  obtain ⟨β₃, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨N, hN⟩ := exists_posPoly_ge (2 * Cc) 2
  refine ⟨N, max βmin (max β₁ (max β₂ β₃)), le_max_left _ _, fun β hβ hb _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, b1, b2, b3⟩ := hb
  have F0 := h6 β b3 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hNa := hN (refA ν β) (by linarith)
  have he : (PF.five β hβ).eig .fast = lamF β := (h.eig_eq β hβ .fast).trans (h5 β b2)
  obtain ⟨φ, hφ, hn, hrep, hpin⟩ := half_fast (PF.five β hβ) he hP0
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) :=
    ⟨_, rfl⟩
  rw [← hc] at hpin
  obtain ⟨χu', χv', d1, -, -, -, -, k1, k2, k3⟩ := h4 β b1 (PF.coupled β hβ) φ hφ hn _ _ _ c _ _ rfl rfl rfl hc
    rfl rfl
  have RU := rep_facts zero_le_two (fun x => (chi_even (PF.five β hβ) .fast x).1) (fun x hx => by
    show ((2 : ℝ) : ℂ) * (ouRep (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) = _
    rw [mul_sub, (hrep x hx).1, ← mul_assoc, hpin]
    unfold FiveModeData.chiU; push_cast; ring) fun x hx => (d1 x hx).1
  have RV := rep_facts zero_le_two (fun x => (chi_even (PF.five β hβ) .fast x).2) (fun x hx => by
    show ((2 : ℝ) : ℂ) * (ouRep (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ)) = _
    rw [mul_sub, (hrep x hx).2, ← mul_assoc, hpin]
    unfold FiveModeData.chiV; push_cast; ring) fun x hx => (d1 x hx).2
  have h2P := two_rpow_le (H := Ht) (by linarith : (2 : ℝ) ≤ Dyn.refP ν β)
  have hxZ : 0 ≤ cutPoint Kcut (Dyn.refP ν β) := zero_le_one.trans (one_le_cutPoint hK2 (by linarith))
  have hμ0 : 0 ≤ refMu ν β := F0.hmu.le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Cc * refA ν β ^ 2 * Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hθ] at k1 k2 k3
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθN : 2 * θ ≤ N.eval (refA ν β) * Dyn.refP ν β := by
    have := mul_le_mul_of_nonneg_right hNa hP0.le
    rw [hθ]; linarith
  dsimp only
  refine ⟨fun x hx => ?_, fun x hx hη => ?_, fun x hx => ?_⟩
  · obtain ⟨f1, t1, t2, t3, t4⟩ := k1 x hx
    obtain ⟨u1, u2⟩ := RU x hx.1
    obtain ⟨v1, v2⟩ := RV x hx.1
    have hNP : 0 ≤ N.eval (refA ν β) * Dyn.refP ν β := by linarith
    refine ⟨by rw [u1]; linarith, ?_, by rw [v1]; linarith, ?_, ?_⟩
    · rw [u1]
      have h8 : N.eval (refA ν β) * Dyn.refP ν β * 1 ≤ N.eval (refA ν β) * Dyn.refP ν β * profF ν β x :=
        mul_le_mul_of_nonneg_left f1 hNP
      linarith
    · have h8 := mul_le_mul_of_nonneg_left u2 (gwNu_nonneg (refA ν β) ν x)
      have h9 := mul_le_mul_of_nonneg_right hθN (mul_nonneg hμ0 hP0.le)
      linarith
    · have h8 := mul_le_mul_of_nonneg_left v2 (gw_nonneg' (refA ν β) x)
      linarith
  · have t := k2 x hη
    obtain ⟨u1, u2⟩ := RU x hx
    obtain ⟨v1, v2⟩ := RV x hx
    rw [u1, v1]
    have := mul_le_mul_of_nonneg_left (add_le_add u2 v2) (inv_nonneg.mpr hP0.le)
    linarith
  · have hx0 : 0 ≤ x := hxZ.trans hx
    obtain ⟨t1, t2, t3⟩ := k3 x hx
    obtain ⟨u1, u2⟩ := RU x hx0
    obtain ⟨v1, v2⟩ := RV x hx0
    have hx1 : 0 ≤ 1 + x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [v1]
      have := mul_le_mul_of_nonneg_right hθN hx1
      linarith
    · have h8 := mul_le_mul_of_nonneg_right hθN
        (mul_nonneg hP0.le (Real.exp_pos (-(c₂ * Dyn.refP ν β * (x - cutPoint Kcut (Dyn.refP ν β))))).le)
      have h9 := mul_le_mul_of_nonneg_right hNa hx1
      linarith
    · rw [u1]
      have h8 := mul_le_mul_of_nonneg_right h2P (pow_nonneg hx1 3)
      linarith

set_option maxHeartbeats 2000000 in
/-- **Corollary `rc9:relfour`** for every profile family with the named eigenvalues. -/
theorem rc9_relfour_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      rc9_relfour_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := rc9_relfour_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ Np ch Cf cf ηh Ke _ _ _ hKe => ?_⟩
  obtain ⟨l, Ω₁, lamF, lamS, lamA, hl, hF, hA, η₀, hη₀, h2⟩ := h1 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨1, one_pos, fun C _ => ?_⟩
  obtain ⟨Cc, n, hCc, β₁, h3⟩ := h2 PF.hwPin Np Ke hKe
  obtain ⟨β₂, e1⟩ := h.named.eq_frame hl
  obtain ⟨β₃, e2⟩ := h.named.eq_fast hF
  obtain ⟨β₄, e3⟩ := h.named.eq_central hA
  obtain ⟨β₅, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, h7⟩ := one_le_frameVarpi hνI Np
  obtain ⟨N, hN⟩ := exists_posPoly_ge (2 * Cc) n
  refine ⟨η₀, N, max βmin (max (max β₁ (max β₂ β₃)) (max β₄ (max β₅ β₆))), hη₀, le_max_left _ _,
    fun β hβ hb _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2, b3⟩, b4, b5, b6⟩ := hb
  have F0 := h6 β b5 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPb : 10 ^ 8 ≤ Dyn.refP ν β := F0.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hNa := hN (refA ν β) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = Cc * refA ν β ^ n := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMN : 2 * M ≤ N.eval (refA ν β) := by rw [hM]; linarith
  -- a scale `θ > 0` with `rθ ≤ θ'`
  have fin : ∀ {i : ModeIdx} {G : ℝ → ℂ} {r θ θ' : ℝ}, 0 ≤ r → 0 < θ → r * θ ≤ θ' →
      (∀ x, 0 ≤ x → (r : ℂ) * G x = ((PF.five β hβ).chiU i x : ℂ)) →
      ((∀ x, 0 ≤ x → η₀ ≤ etaCoord (Dyn.refP ν β) x → etaCoord (Dyn.refP ν β) x ≤ Ke * Real.log (Dyn.refP ν β) →
          ‖G x‖ ≤ θ * (1 + etaCoord (Dyn.refP ν β) x) * profF ν β x) ∧
        ∀ x, 0 ≤ x → etaCoord (Dyn.refP ν β) x ≤ η₀ → ‖G x‖ ≤ θ * profF ν β x) →
      (∀ x ≥ 0, η₀ ≤ etaCoord (Dyn.refP ν β) x → etaCoord (Dyn.refP ν β) x ≤ Ke * Real.log (Dyn.refP ν β) →
          |(PF.five β hβ).chiU i x| ≤ θ' * (1 + etaCoord (Dyn.refP ν β) x) * profF ν β x) ∧
        ∀ x ≥ 0, etaCoord (Dyn.refP ν β) x ≤ η₀ → |(PF.five β hβ).chiU i x| ≤ θ' * profF ν β x := by
    intro i G r θ θ' hr hθ hle hG ⟨k1, k2⟩
    have hv : ∀ x, 0 ≤ x → |(PF.five β hβ).chiU i x| = r * ‖G x‖ := fun x hx => by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hG x hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr]
    have hs : ∀ {t y : ℝ}, 0 ≤ t → t ≤ θ * y → r * t ≤ θ' * y := by
      intro t y h0 ht
      have hy : 0 ≤ y := by
        by_contra hc
        push Not at hc
        linarith [mul_neg_of_pos_of_neg hθ hc]
      have h8 := mul_le_mul_of_nonneg_left ht hr
      have h9 := mul_le_mul_of_nonneg_right hle hy
      linarith
    refine ⟨fun x hx q1 q2 => ?_, fun x hx q => ?_⟩
    · rw [hv x hx]
      have := k1 x hx q1 q2
      rw [mul_assoc] at this ⊢
      exact hs (norm_nonneg _) this
    · rw [hv x hx]; exact hs (norm_nonneg _) (k2 x hx q)
  dsimp only
  intro i hi
  have hcase : i = .frame1 ∨ i = .frame2 ∨ i = .fast ∨ i = .amp := by
    unfold selectedModes at hi
    simpa using hi
  have one_rep : ∀ (i : ModeIdx) (c : ℂ), c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
      ((PF.five β hβ).phi i : H2Space (refA ν β)) → ∀ x, 0 ≤ x → ((1 : ℝ) : ℂ) *
        (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) =
          ((PF.five β hβ).chiU i x : ℂ) := fun i c hc x hx => by
    rw [Complex.ofReal_one, one_mul, hc]; exact (chi_rep (PF.five β hβ) i hx).1
  have eig : ∀ i, (PF.coupled β hβ).linOp ((PF.five β hβ).phi i) =
      (lam i β : ℂ) • ((PF.five β hβ).phi i : H2Space (refA ν β)) := fun i => by
    rw [← h.eig_eq β hβ i]; exact (PF.five β hβ).hphi_eig i
  rcases hcase with rfl | rfl | rfl | rfl
  · -- the first frame column
    have hϖ := h7 β b6 (l 1 β)
    have hc1 := pinCoeff_frame (PF.five β hβ) (i := .frame1) (by unfold frameModes; simp)
    have hE := eig .frame1
    rw [(e1 β b2).1] at hE
    have he : (PF.five β hβ).eig .frame1 = l 1 β := (h.eig_eq β hβ .frame1).trans (e1 β b2).1
    refine fin (θ := M * frameVarpi ν β (l 1 β) Np * |(PF.five β hβ).pinCoeff .frame1|) zero_le_one ?_ ?_
      (one_rep .frame1 _ rfl) (h3 β b1 (PF.coupled β hβ) _ _ hE _ _ _ _ _ rfl rfl rfl rfl
        (Or.inl ⟨rfl, phi_ne_zero' _ _, ?_⟩))
    · rw [hc1, abs_one, mul_one]
      have : 0 < frameVarpi ν β (l 1 β) Np := by linarith
      positivity
    · unfold colScale
      show 1 * (M * frameVarpi ν β (l 1 β) Np * |(PF.five β hβ).pinCoeff .frame1|) ≤
        N.eval (refA ν β) * frameVarpi ν β ((PF.five β hβ).eig .frame1) Np * |(PF.five β hβ).pinCoeff .frame1|
      rw [one_mul, he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (abs_nonneg _)
    · rw [pinCoeff_eq, Complex.norm_real, Real.norm_eq_abs, hM]
  · -- the second frame column
    have hc1 := pinCoeff_frame (PF.five β hβ) (i := .frame2) (by unfold frameModes; simp)
    have hE := eig .frame2
    rw [(e1 β b2).2] at hE
    refine fin (θ := M * |(PF.five β hβ).pinCoeff .frame2|) zero_le_one ?_ ?_
      (one_rep .frame2 _ rfl) (h3 β b1 (PF.coupled β hβ) _ _ hE _ _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inl ⟨rfl, phi_ne_zero' _ _, ?_⟩)))
    · rw [hc1, abs_one, mul_one]; exact hM0
    · unfold colScale
      show 1 * (M * |(PF.five β hβ).pinCoeff .frame2|) ≤ N.eval (refA ν β) * |(PF.five β hβ).pinCoeff .frame2|
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [pinCoeff_eq, Complex.norm_real, Real.norm_eq_abs, hM]
  · -- the fast column
    have he : (PF.five β hβ).eig .fast = lamF β := (h.eig_eq β hβ .fast).trans (e2 β b3)
    obtain ⟨φ, hφ, hn, hrep, hpin⟩ := half_fast (PF.five β hβ) he hP0
    refine fin (r := 2) (θ := M * Dyn.refP ν β) zero_le_two (by positivity) ?_ (fun x hx => ?_)
      (h3 β b1 (PF.coupled β hβ) _ _ hφ _ _ _ _ _ rfl rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, hn, ?_⟩))))
    · unfold colScale
      show 2 * (M * Dyn.refP ν β) ≤ N.eval (refA ν β) * Dyn.refP ν β
      have := mul_le_mul_of_nonneg_right hMN hP0.le
      linarith
    · show ((2 : ℝ) : ℂ) * (ouRep (PF.coupled β hβ).ha (φ : H2Space (refA ν β)).1 x - _ * (refFaU ν β x : ℂ)) = _
      rw [mul_sub, (hrep x hx).1, ← mul_assoc, hpin]
      unfold FiveModeData.chiU; push_cast; ring
    · rw [hM]
  · -- the amplitude column
    have hE := eig .amp
    rw [(e3 β b4).2] at hE
    refine fin (θ := M / Dyn.refP ν β) zero_le_one (by positivity) ?_
      (one_rep .amp _ rfl) (h3 β b1 (PF.coupled β hβ) _ _ hE _ _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr ⟨rfl, (h.centralPair β hβ).normA, ?_⟩))))
    · unfold colScale
      show 1 * (M / Dyn.refP ν β) ≤ N.eval (refA ν β) / Dyn.refP ν β
      rw [one_mul]
      exact div_le_div_of_nonneg_right (by linarith) hP0.le
    · rw [hM]

end Named

end ThermoBlowup.Dyn.Final
