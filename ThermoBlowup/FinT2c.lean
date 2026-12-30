/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 2c): Nearby Regime for Frame Columns `(frame)`

Proves:
1. `prepFnNorm_fst_le`: dropping the second component `(u, v) ↦ (u, 0)` preserves `IsPrepFinite`
   and does not increase `prepFnNorm`.
2. `ct17_transfer_near_frame`: nearby regime (`as - a₀ ≤ 1`) for column `(frame)` (`j ∈ frameModes`),
   with threshold `K_frame := max 4000 (190 * Htarget + 2900)` depending ONLY on `Htarget`.
-/
import ThermoBlowup.FinT2b

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final
open ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.CentralCol ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.Reg

namespace ThermoBlowup.Dyn.Final.T

/-- Dropping the second component `(u, v) ↦ (u, 0)` preserves `IsPrepFinite` and does not
increase `prepFnNorm`. -/
lemma prepFnNorm_fst_le {a P H J Kc : ℝ} (_hP : 0 ≤ P)
    {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a))
    (hf : IsPrepFinite P J Kc u v) :
    IsPrepFinite P J Kc u (fun _ => 0) ∧
    prepFnNorm a P H J Kc u (fun _ => 0) ≤ prepFnNorm a P H J Kc u v := by
  have hbdd1 : ∃ M₁ : ℝ, ∀ x ∈ Icc (0 : ℝ) 3, |u x| + |(fun _ : ℝ => (0 : ℝ)) x| ≤ M₁ := by
    obtain ⟨B, hB⟩ := hf.1
    refine ⟨B, fun x hx => ?_⟩
    dsimp only; rw [abs_zero]
    linarith only [hB x hx, abs_nonneg (v x)]
  refine ⟨⟨hbdd1, hf.2⟩, ?_⟩
  unfold prepFnNorm prepNorm
  dsimp only
  have hzero : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
    simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a))
  have hX : √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + (0 : ℝ) ^ 2) * gw a x) ≤
      √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) := by
    rw [sqrt_int_sq_add_eq hmu hzero, sqrt_int_sq_add_eq hmu hmv]
    have hz : R10.toLpOU a (fun _ : ℝ => ((0 : ℝ) : ℂ)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [R10.toLpOU_coeFn_of_memLp hzero, Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x q1 q2
      rw [q1, q2]; rfl
    rw [hz, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hS : sSup ((fun x : ℝ => |u x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) ≤
      sSup ((fun x : ℝ => |u x| + |v x|) '' Icc (0 : ℝ) 3) := by
    have hbddV : BddAbove ((fun x : ℝ => |u x| + |v x|) '' Icc (0 : ℝ) 3) := by
      obtain ⟨B, hB⟩ := hf.1; exact ⟨B, fun y ⟨x, hx, hy⟩ => hy ▸ hB x hx⟩
    refine csSup_le (Nonempty.image _ ⟨0, left_mem_Icc.mpr (by norm_num)⟩) fun y hy => ?_
    rcases hy with ⟨x, hx, rfl⟩
    have h1 : |u x| + |(0 : ℝ)| ≤ |u x| + |v x| := by rw [abs_zero]; linarith only [abs_nonneg (v x)]
    exact h1.trans (le_csSup hbddV ⟨x, hx, rfl⟩)
  have h1 := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg P)
  exact add_le_add (add_le_add h1 hS) le_rfl

set_option maxHeartbeats 2800000 in
/-- **Nearby regime (`as - a₀ ≤ 1`) for column `(frame)`** (`j ∈ frameModes`) of
`ct17_transfer_diff`: with threshold `K_frame := max 4000 (190 * Htarget + 2900)` depending ONLY
on `Htarget` (and no dependence on `Np, ch, Cf, cf, ηh` — the factor `ϖj ≥ 1` is added in `FinT3`). -/
theorem ct17_transfer_near_frame {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (Htarget : ℝ) (hHt : 0 ≤ Htarget) :
    ∃ K_frame : ℝ, 4000 ≤ K_frame ∧
      ∀ C : CutsData, C.H ≤ Htarget → 2 * K_frame + 2 ≤ C.Kout →
        ∃ (Ntr : PosPoly) (βtr : ℝ), Φ.β₁ ≤ βtr ∧
          ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), βtr ≤ β₀ → β₀ ≤ β →
            refA ν β - refA ν β₀ ≤ 1 →
            ∀ j ∈ frameModes,
              let a₀ := refA ν β₀
              let P₀ := refP ν β₀
              let as := refA ν β
              let Ps := refP ν β
              let S₀ := Φ.PF.five β₀ hβ₀
              let Ds := Φ.PF.coupled β hβ
              let Ss := Φ.PF.five β hβ
              let δ := Real.log (β / β₀)
              let Fs : H2Space as := refColAt ν β as
              let F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
              let phi0 : H2Space as := toX2 as (S₀.phiU j) (S₀.phiV j)
              let kj := S₀.kMode j
              let ρX : H2Space as := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
              ∃ hdom : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
                ∃ (gP : H2Space as) (gPu gPv : ℝ → ℝ) (hB : HSpace as) (θ : ModeIdx → ℂ),
                  (S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom⟩ =
                    gP + R10.burnSource ν Ds.prof hB +
                      ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) ∧
                  Measurable gPu ∧ Measurable gPv ∧
                  IsPrepFinite Ps C.Jsp C.Kout gPu gPv ∧
                  (gP.1 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPu x : ℂ)) ∧
                  (gP.2 : ℝ → ℂ) =ᵐ[ouMeasure as] (fun x => (gPv x : ℂ)) ∧
                  prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤
                    Ntr.eval a₀ * δ * P₀ ^ 2 * |S₀.pinCoeff j| ∧
                  ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * |S₀.pinCoeff j| *
                    Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) ∧
                  (∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀ * |S₀.pinCoeff j|) ∧
                  ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
                    Ntr.eval a₀ * δ * a₀ * P₀ * |S₀.pinCoeff j| := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  let K_frame : ℝ := max 4000 (190 * Htarget + 2900)
  have hKf_4000 : 4000 ≤ K_frame := le_max_left _ _
  have hKf_2900 : 190 * Htarget + 2900 ≤ K_frame := le_max_right _ _
  have hKf_2500 : 190 * Htarget + 2500 ≤ K_frame := by linarith only [hKf_2900]
  refine ⟨K_frame, hKf_4000, fun C hCH hKout_ge => ?_⟩
  obtain ⟨_, _, N_fc, _, _, _, hNfc1, _, β_fc, hFc⟩ := FrameCol.frame_core_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 hHt hKf_2500
  obtain ⟨N_fn, hNfn1, β_fn, hFn⟩ := FrameCol.frame_norms_family
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (H := Htarget) (J := 1) (Mo := 0) (K := K_frame)
    hHt le_rfl hKf_2900 (by linarith only [hKf_4000])
  obtain ⟨NtrF, βtrF, _, hNearF⟩ := ct17_transfer_near_F Φ C
  obtain ⟨C_Fa, βFaP, hC_Fa1, _, hFaP⟩ := Fa_and_F0_prep_near hνI C
  obtain ⟨C_R, βR, hC_R0, _, hRB⟩ := hReact_bound_of_near
  obtain ⟨N_ct, βct, _, hCent⟩ := central_proj_transfer_family Φ
  obtain ⟨C_pin, βpin, hCpin0, _, hPinDiff⟩ := pin_diff_transfer_family Φ.hwPin
  obtain ⟨βsc, _, hsc⟩ := scale_monotone_and_near
  obtain ⟨βmem, _, hMemAll⟩ := ct17_memLp_domain_final Φ
  obtain ⟨βcl, hclCol⟩ := Φ.isNamed.columns_classical
  obtain ⟨_, _, hHC⟩ := highv4_coefficients_family canonColdFamily
    Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2 (M := 1) one_pos
  obtain ⟨βhc, hhc⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨_, βscC1, -, _, hJcU, hJcV, _⟩ := scaling_column_C1 hνI
  -- Frame eigenvalue bounds `(9/10) a₀ ≤ S₀.eig j ≤ 3 a₀` for `j ∈ frameModes`
  have hev1 : ∀ᶠ β in atTop, Φ.lam .frame1 β / refA ν β ∈ Ioo (9 / 10 : ℝ) 3 := by
    have h1 := Φ.isNamed.named.frame.asymp 1 (by simp)
    have hmem : Ioo (9 / 10 : ℝ) 3 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    exact (h1.eventually hmem).mono fun β h => by
      dsimp only [Modes.frameLam] at h; simp only [↓reduceIte] at h; exact h
  have hev2 : ∀ᶠ β in atTop, Φ.lam .frame2 β / refA ν β ∈ Ioo (9 / 10 : ℝ) 3 := by
    have h2 := Φ.isNamed.named.frame.asymp 2 (by simp)
    have hmem : Ioo (9 / 10 : ℝ) 3 ∈ 𝓝 (2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have h21 : ¬ ((2 : ℕ) = 1) := by decide
    exact (h2.eventually hmem).mono fun β h => by
      dsimp only [Modes.frameLam] at h; simp only [h21, ↓reduceIte] at h; exact h
  obtain ⟨β_eig, hEig_bnd⟩ := eventually_atTop.mp (hev1.and hev2)
  have hKout_nn : 0 ≤ C.Kout := by
    have h1 := C.hKin_gt_prof; have h2 := C.hKout_eq; have h3 := C.hH; have h4 := abs_nonneg innerC0
    linarith only [h1, h2, h3, h4]
  let C4H : ℝ := (4 : ℝ) ^ C.H
  have hC4H1 : 1 ≤ C4H := Real.one_le_rpow (by norm_num) (by linarith only [C.hH])
  let C_gw : ℝ := √(2 * polyGwConst 1 ^ 2)
  have hCgw0 : 0 ≤ C_gw := Real.sqrt_nonneg _
  let K_tot : ℝ := 500 * C4H * N_fn + 100 * C_Fa +
      100 * C_R * (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw + 1) +
      100 * C_pin * (N_fc + 8) + 100
  have hKtot : 0 < K_tot := by dsimp only [K_tot]; positivity
  let A1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let N_base : PosPoly := (PosPoly.const K_tot hKtot).mul (A1.pow 16)
  let N_cen_part : PosPoly := (PosPoly.const N_fn (by linarith only [hNfn1])).mul (N_ct.mul (A1.pow 10))
  let Ntr : PosPoly := (N_base.add NtrF).add N_cen_part
  let B1 : ℝ := max (max (max β_fc β_fn) (max βtrF βFaP)) (max (max βR βct) (max βpin βsc))
  let B2 : ℝ := max (max (max βmem βcl) (max βhc (βscC1 + 1))) β_eig
  let βtr : ℝ := max (max B1 B2) Φ.β₁
  refine ⟨Ntr, βtr, le_max_right _ _, fun β₀ β hβ₀ hβ hβ₀_ge hβ0s hnear j hj => ?_⟩
  have hB1 : B1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have hB2 : B2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀_ge
  have b_fc : β_fc ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_fn : β_fn ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1
  have b_trF : βtrF ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have b_FaP : βFaP ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1
  have b_R : βR ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have b_ct : βct ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1
  have b_pin : βpin ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have b_sc : βsc ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1
  have b_mem : βmem ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have b_cl : βcl ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2
  have b_hc : βhc ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
  have b_scC1 : βscC1 < β₀ := by
    have := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2
    linarith only [this]
  have b_eig : β_eig ≤ β₀ := (le_max_right _ _).trans hB2
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set as := refA ν β
  set Ps := refP ν β
  set μs := refMu ν β
  set D₀ := Φ.PF.coupled β₀ hβ₀
  set S₀ := Φ.PF.five β₀ hβ₀
  set Ds := Φ.PF.coupled β hβ
  set Ss := Φ.PF.five β hβ
  set δ := Real.log (β / β₀)
  set Fs : H2Space as := refColAt ν β as
  set F0 : H2Space as := toX2 as (refFaU ν β₀) (refFaV ν β₀)
  set phi0 : H2Space as := toX2 as (S₀.phiU j) (S₀.phiV j)
  set kj := S₀.kMode j
  set cj := S₀.pinCoeff j
  set ρX : H2Space as := (phi0 - (kj : ℂ) • F0) + (kj : ℂ) • Fs
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl <;> simp
  have hsc0s := hsc ν hνI β₀ β b_sc hβ0s
  have ha0_le_as : a₀ ≤ as := hsc0s.2.1.2.1
  have hP0_le_Ps : P₀ ≤ Ps := hsc0s.2.1.2.2.1
  have hPs_le_2P0 : Ps ≤ 2 * P₀ := (hsc0s.2.2 hnear).2.1
  have hPs_le_4P0 : Ps ≤ 4 * P₀ := by linarith only [hPs_le_2P0, hsc0s.1.2.1]
  have hda : as - a₀ ≤ 11 / 5 * δ := hsc0s.2.1.2.2.2.1
  have hδ0 : 0 ≤ δ := hsc0s.2.1.1
  have hda_abs : |as - a₀| ≤ 3 * δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha0_le_as)]; linarith only [hda, hδ0]
  have hμ_sub : |μs - μ₀| ≤ 5 * δ := hsc0s.2.1.2.2.2.2.1
  have ha₀5 : 50000 ≤ a₀ := hsc0s.1.1
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀5]
  have ha₀0 : 0 < a₀ := by linarith only [ha₀5]
  have has5 : 50000 ≤ as := hsc0s.1.2.2.2.2.1
  have has0 : 0 < as := by linarith only [has5]
  have has_le_2a0 : as ≤ 2 * a₀ := by linarith only [hnear, ha₀5]
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc0s.1.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPs8 : 10 ^ 8 ≤ Ps := hsc0s.1.2.2.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hcut_f0 : 0 ≤ cutPoint K_frame P₀ := (cutPoint_pos_of_large (by linarith only [hKf_4000]) hP₀8).le
  have hcut_le : cutPoint K_frame P₀ ≤ cutPoint C.Kout Ps :=
    cutPoint_mono_of_near hP₀8 hP0_le_Ps hPs_le_2P0 (by linarith only [hKf_4000]) hKout_ge
  have hcut_s : -1 ≤ cutPoint C.Kout Ps := by
    have := cutPoint_pos_of_large hKout_nn hPs8; linarith only [this]
  -- `Ntr` dominance helpers
  have hNbase_ge : ∀ k : ℕ, k ≤ 16 → K_tot * a₀ ^ k ≤ N_base.eval a₀ := fun k hk => by
    have h1 : a₀ ^ k ≤ (1 + a₀) ^ 16 :=
      (pow_le_pow_right₀ ha₀1 hk).trans (pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀1]) 16)
    dsimp only [N_base, A1]
    rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
    exact (mul_le_mul_of_nonneg_left h1 hKtot.le).trans_eq (by ring)
  have hNtr_eq : Ntr.eval a₀ = N_base.eval a₀ + NtrF.eval a₀ + N_cen_part.eval a₀ := by
    dsimp only [Ntr]; rw [PosPoly.eval_add, PosPoly.eval_add]
  have hNbase_le_Ntr : N_base.eval a₀ ≤ Ntr.eval a₀ := by
    rw [hNtr_eq]; linarith only [NtrF.eval_nonneg ha₀0.le, N_cen_part.eval_nonneg ha₀0.le]
  have hNcen_eq : N_cen_part.eval a₀ = N_fn * N_ct.eval a₀ * (1 + a₀) ^ 10 := by
    dsimp only [N_cen_part, A1]
    rw [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_linear]
    ring
  -- Frame eigenvalue bounds `(9/10) a₀ ≤ S₀.eig j ≤ 3 a₀`
  have hlam_lo : 9 / 10 * a₀ ≤ S₀.eig j := by
    have h1 := hEig_bnd β₀ b_eig
    have heq := Φ.isNamed.eig_eq β₀ hβ₀ j
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [heq]; exact ((lt_div_iff₀ ha₀0).mp h1.1.1).le
    · rw [heq]; exact ((lt_div_iff₀ ha₀0).mp h1.2.1).le
  have hlam_hi : S₀.eig j ≤ 3 * a₀ := by
    have h1 := hEig_bnd β₀ b_eig
    have heq := Φ.isNamed.eig_eq β₀ hβ₀ j
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [heq]; exact ((div_lt_iff₀ ha₀0).mp h1.1.2).le
    · rw [heq]; exact ((div_lt_iff₀ ha₀0).mp h1.2.2).le
  have hlam_pos : 0 < S₀.eig j := by linarith only [hlam_lo, ha₀0]
  have hphi_ne : (S₀.phi j : H2Space a₀) ≠ 0 := by
    intro h0
    have h1 := S₀.hbiorth j j
    simp only [↓reduceIte, h0, map_zero] at h1
    exact zero_ne_one h1
  -- Bounds on `kj` and `cj - kj`
  have hkj_le : |kj| ≤ |cj| := by
    have hden : 0 < S₀.eig j + P₀ := add_pos hlam_pos hP₀0
    have hrat : P₀ / (S₀.eig j + P₀) ≤ 1 := (div_le_one hden).mpr (by linarith only [hlam_pos])
    have heq : kj = P₀ / (S₀.eig j + P₀) * cj := by
      dsimp only [kj, cj, P₀]; unfold FiveModeData.kMode; ring
    rw [heq, abs_mul, abs_of_pos (div_pos hP₀0 hden)]
    exact mul_le_of_le_one_left (abs_nonneg cj) hrat
  have hcj_sub_kj : |cj - kj| ≤ 3 * a₀ / P₀ * |cj| := by
    have hden : 0 < S₀.eig j + P₀ := add_pos hlam_pos hP₀0
    have heq : cj - kj = S₀.eig j / (S₀.eig j + P₀) * cj := by
      dsimp only [kj, cj, P₀] at hden ⊢; unfold FiveModeData.kMode; field_simp [hden.ne']; ring
    rw [heq, abs_mul, abs_of_pos (div_pos hlam_pos hden)]
    have hrat : S₀.eig j / (S₀.eig j + P₀) ≤ 3 * a₀ / P₀ :=
      (div_le_div_of_nonneg_left hlam_pos.le hP₀0 (by linarith only [hlam_pos])).trans
        (div_le_div_of_nonneg_right hlam_hi hP₀0.le)
    exact mul_le_mul_of_nonneg_right hrat (abs_nonneg cj)
  have hlam_sub_as : |S₀.eig j - as| ≤ 5 * a₀ := by
    have h1 := abs_sub (S₀.eig j) as
    rw [abs_of_pos hlam_pos, abs_of_pos has0] at h1
    linarith only [h1, hlam_hi, has_le_2a0]
  -- Extract `FrameBounds` (`frame_core_family`) and `frame_norms_family`
  obtain ⟨xc, s_f, xh, Z_f, FD, hFB_all⟩ := hFc β₀ b_fc ν Φ.hν1 Φ.hν2
  have hFB := hFB_all D₀ (S₀.phi j) (S₀.eig j) (S₀.hphi_eig j) hphi_ne hlam_lo hlam_hi
  have hpx_eq : R10.pinX D₀.ha wPin P₀ (profW' ν β₀) (S₀.phi j : H2Space a₀) = (cj : ℂ) :=
    (pinX_and_ellCLM_phi_eq S₀ j).1
  rw [hpx_eq] at hFB
  obtain ⟨hFa_y0, hFn_all⟩ := hFn β₀ b_fn ν Φ.hν1 Φ.hν2 D₀
  let Du : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi j : H2Space a₀).1 x)
  let Dv : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D₀.ha (S₀.phi j : H2Space a₀).2 x)
  obtain ⟨_, ⟨hphi1_n, hphi2_n⟩, _, ⟨hm_Du, hm_Dv⟩, _, hdiff_y0, hPL_phi, hPL_D⟩ :=
    hFn_all (S₀.phi j) (S₀.eig j) (S₀.hphi_eig j) hphi_ne hlam_lo hlam_hi
      P₀ |cj| (cj : ℂ) Du Dv rfl hpx_eq.symm (by rw [Complex.norm_real, Real.norm_eq_abs]) rfl rfl
  -- MemLp, domain membership, classical Neumann, and prepared bounds for `phi0` and `D phi0`
  obtain ⟨hm_F0u, hm_F0v, hdom_F0, hMemUnst⟩ := hMemAll β₀ β hβ₀ hβ b_mem
  obtain ⟨hm_ju, hm_jv, hdom_j⟩ := hMemUnst j hj_unst
  have hm_ju0 : MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure a₀) :=
    (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 j hj_unst |>.1
  have hm_jv0 : MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure a₀) :=
    (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.2.2 j hj_unst |>.2.1
  have hm_Fsu : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure as) :=
    (hMemAll β β hβ hβ (b_mem.trans hβ0s)).1
  have hm_Fsv : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure as) :=
    (hMemAll β β hβ hβ (b_mem.trans hβ0s)).2.1
  have hdom_Fs : Fs ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := Ss.hFa_dom
  have hdom_ρX : ρX ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) :=
    Submodule.add_mem _ (Submodule.sub_mem _ hdom_j (Submodule.smul_mem _ _ hdom_F0))
      (Submodule.smul_mem _ _ hdom_Fs)
  obtain ⟨hcnU, hcnV⟩ := hclCol β₀ hβ₀ b_cl j
  obtain ⟨hdil_eq, hcdilU, hcdilV⟩ := dilOp_phi_eq_ouRepD S₀ j
  have hm_dilU0 : MemLp (fun x => (dilOp (S₀.phiU j) x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_congr_ae ?_).mpr hm_Du
    filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).1
  have hm_dilV0 : MemLp (fun x => (dilOp (S₀.phiV j) x : ℂ)) 2 (ouMeasure a₀) := by
    refine (memLp_congr_ae ?_).mpr hm_Dv
    filter_upwards [CentralCol.ae_pos_ouMeasure a₀] with x hx; exact (hdil_eq x hx.le).2
  have htoX2_D : toX2 a₀ (dilOp (S₀.phiU j)) (dilOp (S₀.phiV j)) =
      (R10.toLpOU a₀ Du, R10.toLpOU a₀ Dv) := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · dsimp only [toX2]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilU0, R10.toLpOU_coeFn_of_memLp hm_Du,
        CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx
      rw [q1, q2, (hdil_eq x hx.le).1]
    · dsimp only [toX2]
      filter_upwards [R10.toLpOU_coeFn_of_memLp hm_dilV0, R10.toLpOU_coeFn_of_memLp hm_Dv,
        CentralCol.ae_pos_ouMeasure a₀] with x q1 q2 hx
      rw [q1, q2, (hdil_eq x hx.le).2]
  rw [← htoX2_D] at hPL_D
  rw [phi_eq_toX2 S₀ j] at hPL_phi
  have hprep_Dj := isPrepFinite_and_prepFnNorm_of_preparedLow (H := C.H) (J := C.Jsp)
    ha₀0 ha0_le_as hP₀1 hP0_le_Ps hPs_le_4P0
    (by linarith only [C.hH]) hCH (by linarith only [C.hJsp]) hcut_f0 hcut_le hcdilU hcdilV
    hm_dilU0 hm_dilV0 hPL_D
  have hprep_j_full := isPrepFinite_and_prepFnNorm_of_preparedLow (H := C.H) (J := C.Jsp)
    ha₀0 ha0_le_as hP₀1 hP0_le_Ps hPs_le_4P0
    (by linarith only [C.hH]) hCH (by linarith only [C.hJsp]) hcut_f0 hcut_le
    (continuousOn_phi S₀ j).1 (continuousOn_phi S₀ j).2 hm_ju0 hm_jv0 hPL_phi
  have hprep_E11 := prepFnNorm_fst_le (H := C.H) hPs0.le hm_ju hm_jv hprep_j_full.1
  -- Extract `(F)` nearby transfer and `Fs - F0` prepared bound
  obtain ⟨hdom_Fdiff, gPF, gPFu, gPFv, hBF, θF, hgF_eq, hPFu_m, hPFv_m, hf_gPF,
    hae_PFu, hae_PFv, hp_gPF, hhBF_bd, hθF_bd, _⟩ := hNearF β₀ β hβ₀ hβ b_trF hβ0s hnear
  obtain ⟨_, _, _, _, _, _, hf_Fad, hp_Fad⟩ := hFaP β₀ β b_FaP hβ0s hnear
  -- Assemble `gPu, gPv`
  let gP1u : ℝ → ℝ := fun x => -(as - a₀) * dilOp (S₀.phiU j) x + (-(μs - μ₀)) * S₀.phiU j x
  let gP1v : ℝ → ℝ := fun x => -(as - a₀) * dilOp (S₀.phiV j) x + (-(μs - μ₀)) * (0 : ℝ)
  let gP2u : ℝ → ℝ := fun x => kj * gPFu x
  let gP2v : ℝ → ℝ := fun x => kj * gPFv x
  let gP3u : ℝ → ℝ := fun x => (kj * (S₀.eig j - as)) * (refFaU ν β x - refFaU ν β₀ x)
  let gP3v : ℝ → ℝ := fun x => (kj * (S₀.eig j - as)) * (refFaV ν β x - refFaV ν β₀ x)
  let gPu : ℝ → ℝ := fun x => (gP1u x + gP2u x) + gP3u x
  let gPv : ℝ → ℝ := fun x => (gP1v x + gP2v x) + gP3v x
  have hm_ju_meas := (measurable_phi S₀ j).1
  have hm_jv_meas := (measurable_phi S₀ j).2
  have hmeas_even : ∀ {f : ℝ → ℝ}, (∀ x, f x = f |x|) → ContinuousOn f (Ici 0) → Measurable f :=
    fun {f} hev hc => by
      have e : f = fun x => f |x| := funext hev
      rw [e]; exact measurable_abs_comp_of_continuousOn hc
  have hm_F0u_meas : Measurable (refFaU ν β₀) :=
    hmeas_even (fun x => by
      unfold refFaU Dyn.profF'; by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx; have hp : 0 ≤ -x := neg_nonneg.mpr hxn.le; simp [hx, abs_of_neg hxn, hp])
      (JointC1.slices hJcU b_scC1).1
  have hm_F0v_meas : Measurable (refFaV ν β₀) :=
    hmeas_even (fun x => by
      unfold refFaV Dyn.profW'; by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx; have hp : 0 ≤ -x := neg_nonneg.mpr hxn.le; simp [hx, abs_of_neg hxn, hp])
      (JointC1.slices hJcV b_scC1).1
  have hm_Fsu_meas : Measurable (refFaU ν β) :=
    hmeas_even (fun x => by
      unfold refFaU Dyn.profF'; by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx; have hp : 0 ≤ -x := neg_nonneg.mpr hxn.le; simp [hx, abs_of_neg hxn, hp])
      (JointC1.slices hJcU (lt_of_lt_of_le b_scC1 hβ0s)).1
  have hm_Fsv_meas : Measurable (refFaV ν β) :=
    hmeas_even (fun x => by
      unfold refFaV Dyn.profW'; by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · have hxn : x < 0 := lt_of_not_ge hx; have hp : 0 ≤ -x := neg_nonneg.mpr hxn.le; simp [hx, abs_of_neg hxn, hp])
      (JointC1.slices hJcV (lt_of_lt_of_le b_scC1 hβ0s)).1
  have hgPu_meas : Measurable gPu :=
    (((measurable_const.mul (measurable_dilOp _)).add (measurable_const.mul hm_ju_meas)).add
      (measurable_const.mul hPFu_m)).add (measurable_const.mul (hm_Fsu_meas.sub hm_F0u_meas))
  have hgPv_meas : Measurable gPv :=
    (((measurable_const.mul (measurable_dilOp _)).add measurable_const).add
      (measurable_const.mul hPFv_m)).add (measurable_const.mul (hm_Fsv_meas.sub hm_F0v_meas))
  -- `MemLp` and `prepFnNorm` of `gPu, gPv`
  have hm_dilUs : MemLp (fun x => (dilOp (S₀.phiU j) x : ℂ)) 2 (ouMeasure as) :=
    (norm_toLpOU_mono ha₀0 ha0_le_as hm_dilU0).1
  have hm_dilVs : MemLp (fun x => (dilOp (S₀.phiV j) x : ℂ)) 2 (ouMeasure as) :=
    (norm_toLpOU_mono ha₀0 ha0_le_as hm_dilV0).1
  have hm_gPFu : MemLp (fun x => (gPFu x : ℂ)) 2 (ouMeasure as) :=
    (memLp_congr_ae hae_PFu).mp (Lp.memLp gPF.1)
  have hm_gPFv : MemLp (fun x => (gPFv x : ℂ)) 2 (ouMeasure as) :=
    (memLp_congr_ae hae_PFv).mp (Lp.memLp gPF.2)
  have hm_Fadu : MemLp (fun x => ((refFaU ν β x - refFaU ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fsu.sub hm_F0u using 1; ext x; simp
  have hm_Fadv : MemLp (fun x => ((refFaV ν β x - refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fsv.sub hm_F0v using 1; ext x; simp
  have hm_1au : MemLp (fun x => ((-(as - a₀) * dilOp (S₀.phiU j) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_dilUs.const_smul ((-(as - a₀) : ℝ) : ℂ) using 1; ext x; simp
  have hm_1av : MemLp (fun x => ((-(as - a₀) * dilOp (S₀.phiV j) x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_dilVs.const_smul ((-(as - a₀) : ℝ) : ℂ) using 1; ext x; simp
  have hm_1bu : MemLp (fun x => ((-(μs - μ₀) * S₀.phiU j x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_ju.const_smul ((-(μs - μ₀) : ℝ) : ℂ) using 1
    ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
  have hm_1bv : MemLp (fun _ : ℝ => ((-(μs - μ₀) * (0 : ℝ) : ℝ) : ℂ)) 2 (ouMeasure as) := by
    simpa only [mul_zero, Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
  have hm_gP1u : MemLp (fun x => (gP1u x : ℂ)) 2 (ouMeasure as) := by
    convert hm_1au.add hm_1bu using 1; ext x; simp [gP1u]
  have hm_gP1v : MemLp (fun x => (gP1v x : ℂ)) 2 (ouMeasure as) := by
    convert hm_1av.add hm_1bv using 1; ext x; simp [gP1v]
  have hm_gP2u : MemLp (fun x => (gP2u x : ℂ)) 2 (ouMeasure as) := by
    convert hm_gPFu.const_smul (kj : ℂ) using 1; ext x; simp [gP2u]
  have hm_gP2v : MemLp (fun x => (gP2v x : ℂ)) 2 (ouMeasure as) := by
    convert hm_gPFv.const_smul (kj : ℂ) using 1; ext x; simp [gP2v]
  have hm_12u : MemLp (fun x => ((gP1u x + gP2u x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_gP1u.add hm_gP2u using 1; ext x; simp
  have hm_12v : MemLp (fun x => ((gP1v x + gP2v x : ℝ) : ℂ)) 2 (ouMeasure as) := by
    convert hm_gP1v.add hm_gP2v using 1; ext x; simp
  have hm_gP3u : MemLp (fun x => (gP3u x : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fadu.const_smul ((kj * (S₀.eig j - as) : ℝ) : ℂ) using 1; ext x; simp [gP3u]
  have hm_gP3v : MemLp (fun x => (gP3v x : ℂ)) 2 (ouMeasure as) := by
    convert hm_Fadv.const_smul ((kj * (S₀.eig j - as) : ℝ) : ℂ) using 1; ext x; simp [gP3v]
  have hm_gPu : MemLp (fun x => (gPu x : ℂ)) 2 (ouMeasure as) := by
    convert hm_12u.add hm_gP3u using 1; ext x; simp [gPu]
  have hm_gPv : MemLp (fun x => (gPv x : ℂ)) 2 (ouMeasure as) := by
    convert hm_12v.add hm_gP3v using 1; ext x; simp [gPv]
  have hs1a := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s (-(as - a₀)) hprep_Dj.1
  have hs1b := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s (-(μs - μ₀)) hprep_E11.1
  have hs1 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm_1au hm_1av hm_1bu hm_1bv hs1a.1 hs1b.1
  have hs2 := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s kj hf_gPF
  have hs12 := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm_gP1u hm_gP1v hm_gP2u hm_gP2v hs1.1 hs2.1
  have hs3 := prepFnNorm_smul_le (a := as) (H := C.H) hPs0.le hcut_s (kj * (S₀.eig j - as)) hf_Fad
  have hsAll := prepFnNorm_add_le (a := as) (H := C.H) hPs0.le hcut_s hm_12u hm_12v hm_gP3u hm_gP3v hs12.1 hs3.1
  have hgP_bd : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ Ntr.eval a₀ * δ * P₀ ^ 2 * |cj| := by
    have hp1a : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => -(as - a₀) * dilOp (S₀.phiU j) x)
        (fun x => -(as - a₀) * dilOp (S₀.phiV j) x) ≤
        30 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| := by
      refine hs1a.2.trans ?_; rw [abs_neg]
      calc |as - a₀| * prepFnNorm as Ps C.H C.Jsp C.Kout (dilOp (S₀.phiU j)) (dilOp (S₀.phiV j))
          ≤ (3 * δ) * (10 * C4H * (N_fn * a₀ ^ 10 * P₀ ^ 2 * |cj|)) :=
            mul_le_mul hda_abs hprep_Dj.2 (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (by positivity)
        _ = 30 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| := by ring
    have hp1b : prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => -(μs - μ₀) * S₀.phiU j x)
        (fun x => -(μs - μ₀) * (0 : ℝ)) ≤ 50 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| := by
      refine hs1b.2.trans ?_; rw [abs_neg]
      have hle : prepFnNorm as Ps C.H C.Jsp C.Kout (S₀.phiU j) (fun _ => 0) ≤
          10 * C4H * (N_fn * a₀ ^ 10 * P₀ ^ 2 * |cj|) := by
        refine (hprep_E11.2.trans hprep_j_full.2).trans ?_
        have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
        have hfac : 0 ≤ 10 * C4H * N_fn * a₀ ^ 10 * |cj| := by positivity
        nlinarith only [hPP2, hfac]
      calc |μs - μ₀| * prepFnNorm as Ps C.H C.Jsp C.Kout (S₀.phiU j) (fun _ => 0)
          ≤ (5 * δ) * (10 * C4H * (N_fn * a₀ ^ 10 * P₀ ^ 2 * |cj|)) :=
            mul_le_mul hμ_sub hle (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (by positivity)
        _ = 50 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| := by ring
    have hp2 : prepFnNorm as Ps C.H C.Jsp C.Kout gP2u gP2v ≤ NtrF.eval a₀ * δ * P₀ ^ 2 * |cj| := by
      refine hs2.2.trans ?_
      calc |kj| * prepFnNorm as Ps C.H C.Jsp C.Kout gPFu gPFv
          ≤ |cj| * (NtrF.eval a₀ * δ * P₀ ^ 2) :=
            mul_le_mul hkj_le hp_gPF (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (abs_nonneg cj)
        _ = NtrF.eval a₀ * δ * P₀ ^ 2 * |cj| := by ring
    have hp3 : prepFnNorm as Ps C.H C.Jsp C.Kout gP3u gP3v ≤
        5 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 * |cj| := by
      refine hs3.2.trans ?_; rw [abs_mul]
      have hkm : |kj| * |S₀.eig j - as| ≤ 5 * a₀ * |cj| := by
        calc |kj| * |S₀.eig j - as| ≤ |cj| * (5 * a₀) :=
              mul_le_mul hkj_le hlam_sub_as (abs_nonneg _) (abs_nonneg cj)
          _ = 5 * a₀ * |cj| := by ring
      calc |kj| * |S₀.eig j - as| * prepFnNorm as Ps C.H C.Jsp C.Kout
              (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x)
          ≤ (5 * a₀ * |cj|) * (C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) :=
            mul_le_mul hkm hp_Fad (ThermoBlowup.Dyn.VIIB.prepFnNorm_nonneg hPs0.le hcut_s _ _) (by positivity)
        _ = 5 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 * |cj| := by ring
    have hsAll2 : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤ _ := hsAll.2
    have hsum : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤
        (80 * C4H * N_fn * a₀ ^ 10 + 5 * C_Fa * a₀ ^ 8 + NtrF.eval a₀) * (δ * P₀ ^ 2 * |cj|) := by
      have hlin : prepFnNorm as Ps C.H C.Jsp C.Kout gPu gPv ≤
          30 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| +
          50 * C4H * N_fn * a₀ ^ 10 * δ * P₀ ^ 2 * |cj| +
          NtrF.eval a₀ * δ * P₀ ^ 2 * |cj| +
          5 * C_Fa * a₀ ^ 8 * δ * P₀ ^ 2 * |cj| := by
        linarith only [hsAll2, hs12.2, hs1.2, hp1a, hp1b, hp2, hp3]
      linarith only [hlin]
    refine hsum.trans ?_
    have ha810 : a₀ ^ 8 ≤ a₀ ^ 10 := pow_le_pow_right₀ ha₀1 (by norm_num)
    have hK_ge : 80 * C4H * N_fn + 5 * C_Fa ≤ K_tot := by
      dsimp only [K_tot]
      have hc1 : 0 ≤ C_R * (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw + 1) := by positivity
      have hc2 : 0 ≤ C_pin * (N_fc + 8) := by positivity
      have h4N : 0 ≤ C4H * N_fn := by positivity
      linarith only [h4N, hC_Fa1, hc1, hc2]
    have hbase : 80 * C4H * N_fn * a₀ ^ 10 + 5 * C_Fa * a₀ ^ 8 ≤ N_base.eval a₀ := by
      calc 80 * C4H * N_fn * a₀ ^ 10 + 5 * C_Fa * a₀ ^ 8
          ≤ (80 * C4H * N_fn + 5 * C_Fa) * a₀ ^ 10 := by
            have h1 : 5 * C_Fa * a₀ ^ 8 ≤ 5 * C_Fa * a₀ ^ 10 :=
              mul_le_mul_of_nonneg_left ha810 (by linarith only [hC_Fa1])
            linarith only [h1]
        _ ≤ K_tot * a₀ ^ 10 := mul_le_mul_of_nonneg_right hK_ge (pow_nonneg ha₀0.le 10)
        _ ≤ N_base.eval a₀ := hNbase_ge 10 (by norm_num)
    have hN_dom : 80 * C4H * N_fn * a₀ ^ 10 + 5 * C_Fa * a₀ ^ 8 + NtrF.eval a₀ ≤ Ntr.eval a₀ := by
      rw [hNtr_eq]; linarith only [hbase, N_cen_part.eval_nonneg ha₀0.le]
    calc _ ≤ Ntr.eval a₀ * (δ * P₀ ^ 2 * |cj|) :=
          mul_le_mul_of_nonneg_right hN_dom (by positivity)
      _ = Ntr.eval a₀ * δ * P₀ ^ 2 * |cj| := by ring
  -- Reaction term `hB = hB_phi + kj • hBF`
  have hphi_pt_all : ∀ x ≥ (0 : ℝ),
      |S₀.phiU j x| ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) ^ 1 ∧
      |S₀.phiV j x| ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) ^ 1 := by
    intro x hx
    rw [pow_one]
    have ha9 : 1 ≤ a₀ ^ 9 := one_le_pow₀ ha₀1
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have hN11 : 11 ≤ (11 + N_fc) * a₀ ^ 9 := by nlinarith only [hNfc1, ha9]
    by_cases hxc : x ≤ xc
    · have hc := (hFB.cold x ⟨hx, hxc⟩).1
      simp only [(ouRep_phi S₀ j hx).1, (ouRep_phi S₀ j hx).2, Complex.norm_real, Real.norm_eq_abs] at hc
      have hM : 11 * P₀ * |cj| ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by
        have h1 : 11 * (P₀ * |cj|) ≤ ((11 + N_fc) * a₀ ^ 9) * (P₀ * |cj|) :=
          mul_le_mul_of_nonneg_right hN11 (by positivity)
        have h2 : ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) * 1 ≤ ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) * (1 + x) :=
          mul_le_mul_of_nonneg_left h1x (by positivity)
        linarith only [h1, h2]
      exact ⟨hc.1.trans hM, hc.2.trans hM⟩
    · by_cases hxh : x ≤ xh
      · have hs := hFB.strip x ⟨le_of_not_ge hxc, hxh⟩
        simp only [(ouRep_phi S₀ j hx).1, (ouRep_phi S₀ j hx).2, Complex.norm_real, Real.norm_eq_abs] at hs
        have hM : 3 * P₀ * |cj| ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by
          have h1 : 3 * (P₀ * |cj|) ≤ ((11 + N_fc) * a₀ ^ 9) * (P₀ * |cj|) :=
            mul_le_mul_of_nonneg_right (by linarith only [hN11]) (by positivity)
          have h2 : ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) * 1 ≤ ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) * (1 + x) :=
            mul_le_mul_of_nonneg_left h1x (by positivity)
          linarith only [h1, h2]
        have hsU : |S₀.phiU j x| ≤ 3 * P₀ * |cj| := by linarith only [hs, abs_nonneg (S₀.phiV j x)]
        have hsV : |S₀.phiV j x| ≤ 3 * P₀ * |cj| := by linarith only [hs, abs_nonneg (S₀.phiU j x)]
        exact ⟨hsU.trans hM, hsV.trans hM⟩
      · have hhot := hFB.hot x (FD.hxhK.trans (le_of_not_ge hxh))
        simp only [(ouRep_phi S₀ j hx).1, (ouRep_phi S₀ j hx).2, Complex.norm_real, Real.norm_eq_abs] at hhot
        have hu1 : P₀ ^ (-Htarget) / P₀ ^ 6 ≤ 1 := by
          have h1 : P₀ ^ (-Htarget) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP₀1 (by linarith only [hHt])
          have h2 : 1 ≤ P₀ ^ 6 := one_le_pow₀ hP₀1
          exact (div_le_one (pow_pos hP₀0 6)).mpr (h1.trans h2)
        have huM : P₀ ^ (-Htarget) / P₀ ^ 6 * |cj| * (1 + x) ≤
            (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by
          have h1 : P₀ ^ (-Htarget) / P₀ ^ 6 ≤ (11 + N_fc) * a₀ ^ 9 * P₀ := by
            have hP_ge : (11 + N_fc) * a₀ ^ 9 ≤ (11 + N_fc) * a₀ ^ 9 * P₀ :=
              le_mul_of_one_le_right (by positivity) hP₀1
            linarith only [hu1, hN11, hP_ge]
          have hfac : 0 ≤ |cj| * (1 + x) := by positivity
          calc P₀ ^ (-Htarget) / P₀ ^ 6 * |cj| * (1 + x) = P₀ ^ (-Htarget) / P₀ ^ 6 * (|cj| * (1 + x)) := by ring
            _ ≤ ((11 + N_fc) * a₀ ^ 9 * P₀) * (|cj| * (1 + x)) := mul_le_mul_of_nonneg_right h1 hfac
            _ = (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by ring
        have hvM : N_fc * a₀ ^ 9 * |cj| * (1 + x) ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by
          have h1 : N_fc * a₀ ^ 9 ≤ (11 + N_fc) * a₀ ^ 9 * P₀ := by
            have h2 : N_fc * a₀ ^ 9 ≤ (11 + N_fc) * a₀ ^ 9 := by nlinarith only [ha9]
            exact h2.trans (le_mul_of_one_le_right (by positivity) hP₀1)
          have hfac : 0 ≤ |cj| * (1 + x) := by positivity
          calc N_fc * a₀ ^ 9 * |cj| * (1 + x) = (N_fc * a₀ ^ 9) * (|cj| * (1 + x)) := by ring
            _ ≤ ((11 + N_fc) * a₀ ^ 9 * P₀) * (|cj| * (1 + x)) := mul_le_mul_of_nonneg_right h1 hfac
            _ = (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := by ring
        exact ⟨hhot.1.trans huM, hhot.2.2.1.trans hvM⟩
  have hIu_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := (11 + N_fc) * a₀ ^ 9 * P₀ * |cj|)
    (by linarith only [ha₀5]) (by positivity) hm_ju_meas.aestronglyMeasurable (fun x hx => (hphi_pt_all x hx.le).1)
  have hIv_half := integrableOn_gw_half_of_poly (a := a₀) (k := 1) (A := (11 + N_fc) * a₀ ^ 9 * P₀ * |cj|)
    (by linarith only [ha₀5]) (by positivity) hm_jv_meas.aestronglyMeasurable (fun x hx => (hphi_pt_all x hx.le).2)
  have hSv : ∀ x ∈ Icc (0 : ℝ) 2, |S₀.phiV j x| ≤ 3 * (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| := fun x hx => by
    have h1 := (hphi_pt_all x hx.1).2; rw [pow_one] at h1
    have hfac : 0 ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| := by positivity
    calc |S₀.phiV j x| ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * (1 + x) := h1
      _ ≤ (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * 3 := mul_le_mul_of_nonneg_left (by linarith only [hx.2]) hfac
      _ = 3 * (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| := by ring
  obtain ⟨hm_hBp, hhBp_bd⟩ := hRB ν hνI β₀ β b_R hβ0s hnear (S₀.phiU j) (S₀.phiV j)
    hm_ju_meas hm_jv_meas hIu_half.1 hIv_half.1 (3 * (11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) (by positivity) hSv
  let hB_phi : HSpace as := R10.toLpOU as (fun x => (hReactFn ν β₀ β (S₀.phiU j) (S₀.phiV j) x : ℂ))
  have hSE_phi_bd : √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
      S₀.phiU j x ^ 2 * gw a₀ x) ≤ 2 * N_fn * a₀ ^ 12 * P₀ * |cj| := by
    rw [← norm_SE_op_eq_sqrt_int D₀ hm_ju0]
    have h1 : R10.toLpOU a₀ (fun x => (S₀.phiU j x : ℂ)) = (S₀.phi j : H2Space a₀).1 :=
      (congrArg Prod.fst (phi_eq_toX2 S₀ j)).symm
    rw [h1]
    have hdecomp : (S₀.phi j : H2Space a₀).1 =
        ((S₀.phi j : H2Space a₀) - (cj : ℂ) • refColAt ν β₀ a₀).1 + (cj : ℂ) • (refColAt ν β₀ a₀).1 :=
      (sub_add_cancel _ _).symm
    rw [hdecomp, map_add, map_smul]
    have htri := norm_add_le (D₀.prof.SE.op ((S₀.phi j : H2Space a₀) - (cj : ℂ) • refColAt ν β₀ a₀).1)
      ((cj : ℂ) • D₀.prof.SE.op (refColAt ν β₀ a₀).1)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
    have hSE_of_y0 : ∀ (U : H2Space a₀) (B : ℝ), 0 ≤ B → R10.y0Norm D₀.ha D₀.prof P₀ 0 U ≤ B →
        ‖D₀.prof.SE.op U.1‖ ≤ a₀ * B := fun U B hB0 hy0 => by
      have hst0 := R10.stripSup_nonneg D₀.ha P₀ 0 U
      have hle : a₀ ^ (-(1 / 4 : ℝ)) * ‖D₀.prof.SE.op U.1‖ ≤ B := by unfold R10.y0Norm at hy0; linarith only [hy0, hst0]
      have ha14 : 0 < a₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha₀0 _
      have hmul := mul_le_mul_of_nonneg_left hle ha14.le
      have hcan : a₀ ^ (1 / 4 : ℝ) * (a₀ ^ (-(1 / 4 : ℝ)) * ‖D₀.prof.SE.op U.1‖) = ‖D₀.prof.SE.op U.1‖ := by
        rw [← mul_assoc, ← Real.rpow_add ha₀0, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcan] at hmul
      have ha14_le : a₀ ^ (1 / 4 : ℝ) ≤ a₀ :=
        (Real.rpow_le_rpow_of_exponent_le ha₀1 (by norm_num)).trans_eq (Real.rpow_one a₀)
      exact hmul.trans (mul_le_mul_of_nonneg_right ha14_le hB0)
    have hA := hSE_of_y0 _ (N_fn * a₀ ^ 11 * |cj|) (by positivity) hdiff_y0
    have hB := hSE_of_y0 _ (N_fn * a₀ ^ 11 * P₀) (by positivity) hFa_y0
    have hA' : a₀ * (N_fn * a₀ ^ 11 * |cj|) ≤ N_fn * a₀ ^ 12 * P₀ * |cj| := by
      calc a₀ * (N_fn * a₀ ^ 11 * |cj|) = (N_fn * a₀ ^ 12 * |cj|) * 1 := by ring
        _ ≤ (N_fn * a₀ ^ 12 * |cj|) * P₀ := mul_le_mul_of_nonneg_left hP₀1 (by positivity)
        _ = N_fn * a₀ ^ 12 * P₀ * |cj| := by ring
    have hB' : |cj| * (a₀ * (N_fn * a₀ ^ 11 * P₀)) = N_fn * a₀ ^ 12 * P₀ * |cj| := by ring
    have hBmul := mul_le_mul_of_nonneg_left hB (abs_nonneg cj)
    linarith only [htri, hA, hA', hBmul, hB']
  have hhBp_norm : ‖hB_phi‖ ≤ N_base.eval a₀ * δ * P₀ * |cj| *
      Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by
    refine hhBp_bd.trans ?_; rw [PosPoly.eval_const]
    have hres_le : P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), S₀.phiU j x ^ 2 * gw (a₀ / 2) x) +
        ∫ x in Ioi (0 : ℝ), S₀.phiV j x ^ 2 * gw (a₀ / 2) x) ≤
        (11 + N_fc) * a₀ ^ 9 * C_gw * |cj| := by
      have hsum : (∫ x in Ioi (0 : ℝ), S₀.phiU j x ^ 2 * gw (a₀ / 2) x) +
          (∫ x in Ioi (0 : ℝ), S₀.phiV j x ^ 2 * gw (a₀ / 2) x) ≤
          ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) ^ 2 * (2 * polyGwConst 1 ^ 2) := by
        have h1 := add_le_add hIu_half.2 hIv_half.2
        have heq : (polyGwConst 1 * ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|)) ^ 2 +
            (polyGwConst 1 * ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|)) ^ 2 =
            ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) ^ 2 * (2 * polyGwConst 1 ^ 2) := by ring
        linarith only [h1, heq]
      have hsq : √((∫ x in Ioi (0 : ℝ), S₀.phiU j x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), S₀.phiV j x ^ 2 * gw (a₀ / 2) x) ≤
          (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * C_gw := by
        calc _ ≤ √(((11 + N_fc) * a₀ ^ 9 * P₀ * |cj|) ^ 2 * (2 * polyGwConst 1 ^ 2)) := Real.sqrt_le_sqrt hsum
          _ = (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * C_gw := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc P₀⁻¹ * _ ≤ P₀⁻¹ * ((11 + N_fc) * a₀ ^ 9 * P₀ * |cj| * C_gw) :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hP₀0.le)
        _ = (11 + N_fc) * a₀ ^ 9 * C_gw * |cj| := by field_simp [hP₀0.ne']
    have ha912 : a₀ ^ 9 ≤ a₀ ^ 12 := pow_le_pow_right₀ ha₀1 (by norm_num)
    have hinner : 3 * (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| +
        √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
          S₀.phiU j x ^ 2 * gw a₀ x) +
        P₀⁻¹ * √((∫ x in Ioi (0 : ℝ), S₀.phiU j x ^ 2 * gw (a₀ / 2) x) +
          ∫ x in Ioi (0 : ℝ), S₀.phiV j x ^ 2 * gw (a₀ / 2) x) ≤
        (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12 * P₀ * |cj| := by
      have h1 : 3 * (11 + N_fc) * a₀ ^ 9 * P₀ * |cj| ≤ 3 * (11 + N_fc) * a₀ ^ 12 * P₀ * |cj| := by
        have hfac : 0 ≤ 3 * (11 + N_fc) * P₀ * |cj| := by positivity
        calc _ = (3 * (11 + N_fc) * P₀ * |cj|) * a₀ ^ 9 := by ring
          _ ≤ (3 * (11 + N_fc) * P₀ * |cj|) * a₀ ^ 12 := mul_le_mul_of_nonneg_left ha912 hfac
          _ = _ := by ring
      have h2 : (11 + N_fc) * a₀ ^ 9 * C_gw * |cj| ≤ (11 + N_fc) * C_gw * a₀ ^ 12 * P₀ * |cj| := by
        have haP : a₀ ^ 9 ≤ a₀ ^ 12 * P₀ := ha912.trans (le_mul_of_one_le_right (pow_nonneg ha₀0.le 12) hP₀1)
        have hfac : 0 ≤ (11 + N_fc) * C_gw * |cj| := by positivity
        calc _ = ((11 + N_fc) * C_gw * |cj|) * a₀ ^ 9 := by ring
          _ ≤ ((11 + N_fc) * C_gw * |cj|) * (a₀ ^ 12 * P₀) := mul_le_mul_of_nonneg_left haP hfac
          _ = _ := by ring
      linarith only [h1, hSE_phi_bd, hres_le, h2]
    have has3 : as ^ 3 ≤ 8 * a₀ ^ 3 := by
      calc as ^ 3 ≤ (2 * a₀) ^ 3 := pow_le_pow_left₀ has0.le has_le_2a0 3
        _ = 8 * a₀ ^ 3 := by ring
    have hcoef : C_R * as ^ 3 * ((3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12) ≤
        N_base.eval a₀ := by
      have h1 : 8 * C_R * (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) ≤ K_tot := by
        dsimp only [K_tot]
        have hX0 : 0 ≤ 3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw := by positivity
        have hc1 : 0 ≤ C4H * N_fn := by positivity
        have hc2 : 0 ≤ C_pin * (N_fc + 8) := by positivity
        nlinarith only [hC_R0, hX0, hc1, hC_Fa1, hc2]
      calc C_R * as ^ 3 * ((3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12)
          ≤ C_R * (8 * a₀ ^ 3) * ((3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has3 hC_R0) (by positivity)
        _ = (8 * C_R * (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw)) * a₀ ^ 15 := by ring
        _ ≤ K_tot * a₀ ^ 15 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha₀0.le 15)
        _ ≤ N_base.eval a₀ := hNbase_ge 15 (by norm_num)
    calc C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) * _
        ≤ C_R * as ^ 3 * δ * Real.exp (2000 * Ps * δ) *
            ((3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12 * P₀ * |cj|) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (C_R * as ^ 3 * ((3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw) * a₀ ^ 12)) *
            (δ * P₀ * |cj| * Real.exp (2000 * Ps * δ)) := by ring
      _ ≤ N_base.eval a₀ * (δ * P₀ * |cj| * Real.exp (2000 * Ps * δ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = N_base.eval a₀ * δ * P₀ * |cj| * Real.exp (2000 * Ps * δ) := by ring
  let hB : HSpace as := hB_phi + (kj : ℂ) • hBF
  have hhB_norm : ‖hB‖ ≤ Ntr.eval a₀ * δ * P₀ * |cj| *
      Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by
    have htri := norm_add_le hB_phi ((kj : ℂ) • hBF)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at htri
    have h2 : |kj| * ‖hBF‖ ≤ NtrF.eval a₀ * δ * P₀ * |cj| *
        Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by
      calc |kj| * ‖hBF‖ ≤ |cj| * (NtrF.eval a₀ * δ * P₀ *
              Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ)) :=
            mul_le_mul hkj_le hhBF_bd (norm_nonneg _) (abs_nonneg cj)
        _ = NtrF.eval a₀ * δ * P₀ * |cj| *
              Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by ring
    have hfac : 0 ≤ δ * P₀ * |cj| * Real.exp ((PosPoly.const 2000 (by norm_num)).eval a₀ * Ps * δ) := by positivity
    have hsum : N_base.eval a₀ + NtrF.eval a₀ ≤ Ntr.eval a₀ := by
      rw [hNtr_eq]; linarith only [N_cen_part.eval_nonneg ha₀0.le]
    have hm := mul_le_mul_of_nonneg_right hsum hfac
    linarith only [htri, hhBp_norm, h2, hm]
  -- Operator equation for `S₀.eig j • ρX - Ss.artOp ρX`
  let gP : H2Space as := toX2 as gPu gPv
  let θ : ModeIdx → ℂ := fun i => Ss.psi i phi0 + (kj : ℂ) * θF i
  have hlin_j_tr :
      MemLp (fun x => (linOpPtU ν β₀ (S₀.phiU j) (S₀.phiV j) x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (linOpPtV ν β₀ (S₀.phiU j) (S₀.phiV j) x : ℂ)) 2 (ouMeasure as) ∧
      toX2 as (linOpPtU ν β₀ (S₀.phiU j) (S₀.phiV j)) (linOpPtV ν β₀ (S₀.phiU j) (S₀.phiV j)) =
        (S₀.eig j : ℂ) • phi0 := by
    have hdom0 : toX2 a₀ (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [← phi_eq_toX2 S₀ j]; exact (S₀.phi j).2
    have hm_wu0 : MemLp (fun x => ((S₀.eig j * S₀.phiU j x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_ju0.const_smul (S₀.eig j : ℂ) using 1; ext x; simp
    have hm_wv0 : MemLp (fun x => ((S₀.eig j * S₀.phiV j x : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      convert hm_jv0.const_smul (S₀.eig j : ℂ) using 1; ext x; simp
    have hzero0 : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a₀) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a₀))
    have heq0 : D₀.linOp ⟨toX2 a₀ (S₀.phiU j) (S₀.phiV j), hdom0⟩ =
        toX2 a₀ (fun x => S₀.eig j * S₀.phiU j x) (fun x => S₀.eig j * S₀.phiV j x) := by
      have hsub : (⟨toX2 a₀ (S₀.phiU j) (S₀.phiV j), hdom0⟩ :
          (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = S₀.phi j := Subtype.ext (phi_eq_toX2 S₀ j).symm
      rw [hsub, S₀.hphi_eig j, phi_eq_toX2 S₀ j]
      have h1 := toX2_add_smul (a := a₀) (S₀.eig j) 0 hm_ju0 hm_jv0 hzero0 hzero0
      have e1 : (fun x => S₀.eig j * S₀.phiU j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiU j x :=
        funext fun _ => by ring
      have e2 : (fun x => S₀.eig j * S₀.phiV j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiV j x :=
        funext fun _ => by ring
      rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h1; exact h1.symm
    obtain ⟨m1, m2, htr⟩ := linOpPt_toX2_eq_of_linOp (D₀ := D₀) ha0_le_as hcnU hcnV hm_wu0 hm_wv0 hdom0 heq0
    refine ⟨m1, m2, htr.trans ?_⟩
    have hzeros : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    have h2 := toX2_add_smul (a := as) (S₀.eig j) 0 hm_ju hm_jv hzeros hzeros
    have e1 : (fun x => S₀.eig j * S₀.phiU j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiU j x :=
      funext fun _ => by ring
    have e2 : (fun x => S₀.eig j * S₀.phiV j x + 0 * (0 : ℝ)) = fun x => S₀.eig j * S₀.phiV j x :=
      funext fun _ => by ring
    rw [e1, e2, Complex.ofReal_zero, zero_smul, add_zero] at h2; exact h2
  obtain ⟨hdom_j', hdiff_j, _, _⟩ := linOp_diff_classical Ds hcnU hcnV hlin_j_tr.1 hlin_j_tr.2.1
    hm_dilUs hm_dilVs hm_hBp
  rw [hlin_j_tr.2.2] at hdiff_j
  have hphi_op_eq : (S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩ =
      toX2 as gP1u gP1v + R10.burnSource ν Ds.prof hB_phi +
        ∑ i ∈ centralModes, Ss.psi i phi0 • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
    rw [artOp_eq_linOp_sub_central Ss ⟨phi0, hdom_j'⟩, sub_sub_eq_add_sub, add_sub_right_comm]
    have heq_g1 : toX2 as (fun x => -(as - a₀) * dilOp (S₀.phiU j) x - (μs - μ₀) * S₀.phiU j x)
        (fun x => -(as - a₀) * dilOp (S₀.phiV j) x) = toX2 as gP1u gP1v := by
      have e1 : (fun x => -(as - a₀) * dilOp (S₀.phiU j) x - (μs - μ₀) * S₀.phiU j x) = gP1u :=
        funext fun _ => by dsimp only [gP1u]; ring
      have e2 : (fun x => -(as - a₀) * dilOp (S₀.phiV j) x) = gP1v :=
        funext fun _ => by dsimp only [gP1v]; ring
      rw [e1, e2]
    rw [hdiff_j, heq_g1]
  have hgP_split : gP = toX2 as gP1u gP1v + (kj : ℂ) • gPF + ((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0) := by
    have hgPF_eq : gPF = toX2 as gPFu gPFv :=
      Prod.ext (Lp.ext (hae_PFu.trans (R10.toLpOU_coeFn_of_memLp hm_gPFu).symm))
        (Lp.ext (hae_PFv.trans (R10.toLpOU_coeFn_of_memLp hm_gPFv).symm))
    have hFad_eq : Fs - F0 = toX2 as (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) := by
      have hrc : toX2 as (refFaU ν β) (refFaV ν β) = Fs := by
        refine Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
          (congrArg (R10.toLpOU as) (funext fun x => ?_))
        · unfold refFaU; push_cast; ring
        · unfold refFaV; push_cast; ring
      have h := toX2_add_smul (a := as) 1 (-1) hm_Fsu hm_Fsv hm_F0u hm_F0v
      have e1 : (fun x => 1 * refFaU ν β x + -1 * refFaU ν β₀ x) = fun x => refFaU ν β x - refFaU ν β₀ x :=
        funext fun _ => by ring
      have e2 : (fun x => 1 * refFaV ν β x + -1 * refFaV ν β₀ x) = fun x => refFaV ν β x - refFaV ν β₀ x :=
        funext fun _ => by ring
      rw [e1, e2, hrc] at h; dsimp only [F0]; rw [h]; simp [sub_eq_add_neg]
    have h12 := toX2_add_smul (a := as) 1 kj hm_gP1u hm_gP1v hm_gPFu hm_gPFv
    have h12u : (fun x => 1 * gP1u x + kj * gPFu x) = fun x => gP1u x + gP2u x := funext fun _ => by dsimp only [gP2u]; ring
    have h12v : (fun x => 1 * gP1v x + kj * gPFv x) = fun x => gP1v x + gP2v x := funext fun _ => by dsimp only [gP2v]; ring
    rw [h12u, h12v, Complex.ofReal_one, one_smul, ← hgPF_eq] at h12
    have h123 := toX2_add_smul (a := as) 1 (kj * (S₀.eig j - as)) hm_12u hm_12v hm_Fadu hm_Fadv
    have h123u : (fun x => 1 * (gP1u x + gP2u x) + kj * (S₀.eig j - as) * (refFaU ν β x - refFaU ν β₀ x)) = gPu :=
      funext fun _ => by dsimp only [gPu, gP3u]; ring
    have h123v : (fun x => 1 * (gP1v x + gP2v x) + kj * (S₀.eig j - as) * (refFaV ν β x - refFaV ν β₀ x)) = gPv :=
      funext fun _ => by dsimp only [gPv, gP3v]; ring
    rw [h123u, h123v, Complex.ofReal_one, one_smul, ← hFad_eq, h12] at h123
    exact h123
  have hframe_op_eq : (S₀.eig j : ℂ) • ρX - Ss.artOp ⟨ρX, hdom_ρX⟩ =
      gP + R10.burnSource ν Ds.prof hB +
        ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) := by
    have hρ_split : ρX = phi0 + (kj : ℂ) • (Fs - F0) := by
      dsimp only [ρX]; rw [smul_sub]; abel
    have hsub_eq : (⟨ρX, hdom_ρX⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
        ⟨phi0, hdom_j'⟩ + (kj : ℂ) • ⟨Fs - F0, hdom_Fdiff⟩ := Subtype.ext hρ_split
    have hart_lin : Ss.artOp ⟨ρX, hdom_ρX⟩ =
        Ss.artOp ⟨phi0, hdom_j'⟩ + (kj : ℂ) • Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩ := by
      rw [hsub_eq, map_add, map_smul]
    rw [hart_lin, hρ_split, smul_add]
    have hrew : (S₀.eig j : ℂ) • phi0 + (S₀.eig j : ℂ) • ((kj : ℂ) • (Fs - F0)) -
        (Ss.artOp ⟨phi0, hdom_j'⟩ + (kj : ℂ) • Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩) =
        ((S₀.eig j : ℂ) • phi0 - Ss.artOp ⟨phi0, hdom_j'⟩) +
        (kj : ℂ) • ((as : ℂ) • (Fs - F0) - Ss.artOp ⟨Fs - F0, hdom_Fdiff⟩) +
        ((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0) := by
      have h1 : (S₀.eig j : ℂ) • ((kj : ℂ) • (Fs - F0)) =
          (kj : ℂ) • ((as : ℂ) • (Fs - F0)) + ((kj * (S₀.eig j - as) : ℝ) : ℂ) • (Fs - F0) := by
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      rw [h1, smul_sub (kj : ℂ) ((as : ℂ) • (Fs - F0))]; abel
    rw [hrew, hphi_op_eq, hgF_eq, hgP_split]
    have hburn : R10.burnSource ν Ds.prof hB =
        R10.burnSource ν Ds.prof hB_phi + (kj : ℂ) • R10.burnSource ν Ds.prof hBF := by
      dsimp only [hB]; rw [map_add, map_smul]
    have hsum_θ : ∑ i ∈ centralModes, θ i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as)) =
        (∑ i ∈ centralModes, Ss.psi i phi0 • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))) +
        (kj : ℂ) • (∑ i ∈ centralModes, θF i • (((Ss.eig i + as : ℝ) : ℂ) • (Ss.phi i : H2Space as))) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [θ]; rw [add_smul, mul_smul]
    rw [hburn, hsum_θ, smul_add, smul_add]; abel
  -- Central projection bound `‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀ * |cj|`
  have hθ_bd : ∀ i ∈ centralModes, ‖θ i‖ ≤ Ntr.eval a₀ * δ * P₀ * |cj| := fun i hi => by
    have htri := norm_add_le (Ss.psi i phi0) ((kj : ℂ) * θF i)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have hphi_norm : ‖(S₀.phi j : H2Space a₀)‖ ≤ N_fn * a₀ ^ 10 * P₀ * |cj| := by
      have hsqP : √P₀ ≤ P₀ := by rw [Real.sqrt_le_left hP₀0.le]; nlinarith only [hP₀1]
      have hfac : 0 ≤ N_fn * a₀ ^ 10 * |cj| := by positivity
      have h1 : N_fn * a₀ ^ 10 * √P₀ * |cj| ≤ N_fn * a₀ ^ 10 * P₀ * |cj| := by
        calc _ = (N_fn * a₀ ^ 10 * |cj|) * √P₀ := by ring
          _ ≤ (N_fn * a₀ ^ 10 * |cj|) * P₀ := mul_le_mul_of_nonneg_left hsqP hfac
          _ = _ := by ring
      rw [Prod.norm_def]; exact max_le (hphi1_n.trans h1) (hphi2_n.trans h1)
    have hct := hCent β₀ β hβ₀ hβ b_ct hβ0s hnear j hj_unst i hi
    have h1 : ‖Ss.psi i phi0‖ ≤ N_cen_part.eval a₀ * δ * P₀ * |cj| := by
      refine hct.trans ?_
      have hNct0 : 0 ≤ N_ct.eval a₀ := N_ct.eval_nonneg ha₀0.le
      have ha10 : a₀ ^ 10 ≤ (1 + a₀) ^ 10 := pow_le_pow_left₀ ha₀0.le (by linarith only [ha₀1]) 10
      calc N_ct.eval a₀ * δ * ‖(S₀.phi j : H2Space a₀)‖
          ≤ N_ct.eval a₀ * δ * (N_fn * a₀ ^ 10 * P₀ * |cj|) :=
            mul_le_mul_of_nonneg_left hphi_norm (by positivity)
        _ = (N_fn * N_ct.eval a₀ * a₀ ^ 10) * (δ * P₀ * |cj|) := by ring
        _ ≤ (N_fn * N_ct.eval a₀ * (1 + a₀) ^ 10) * (δ * P₀ * |cj|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha10 (by positivity)) (by positivity)
        _ = N_cen_part.eval a₀ * δ * P₀ * |cj| := by rw [hNcen_eq]; ring
    have h2 : |kj| * ‖θF i‖ ≤ NtrF.eval a₀ * δ * P₀ * |cj| := by
      calc |kj| * ‖θF i‖ ≤ |cj| * (NtrF.eval a₀ * δ * P₀) :=
            mul_le_mul hkj_le (hθF_bd i hi) (norm_nonneg _) (abs_nonneg cj)
        _ = NtrF.eval a₀ * δ * P₀ * |cj| := by ring
    have hsum : N_cen_part.eval a₀ + NtrF.eval a₀ ≤ Ntr.eval a₀ := by
      rw [hNtr_eq]; linarith only [N_base.eval_nonneg ha₀0.le]
    have hm := mul_le_mul_of_nonneg_right hsum (show 0 ≤ δ * P₀ * |cj| by positivity)
    linarith only [htri, h1, h2, hm]
  -- Pin bound `‖S₀.eig j * kj - Ps * Ss.ellCLM (phi0 - kj • F0)‖ ≤ Ntr.eval a₀ * δ * a₀ * P₀ * |cj|`
  have hpin_bd : ‖(S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0)‖ ≤
      Ntr.eval a₀ * δ * a₀ * P₀ * |cj| := by
    have hden0_ne : R10.pinNormDenom wPin P₀ (profW' ν β₀) ≠ 0 := by
      have h1 := (hhc β₀ b_hc ν hνI).2.2.2.2.1
      have e : R10.pinNormDenom wPin P₀ (profW' ν β₀) =
          R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β₀ ν).2.2.2.1)
            (asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν)) := by
        unfold R10.pinNormDenom pinRaw; congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        show wPin (innerC0 + P₀ * (x - 1)) * (-(x * profW' ν β₀ x) - 2) = _
        unfold profW'; simp only [hx0, ↓reduceIte]; rfl
      rw [e]; unfold R10.pinNormDenom; linarith only [(abs_le.mp h1).1]
    let wu : ℝ → ℝ := fun x => S₀.phiU j x - kj * refFaU ν β₀ x
    let wv : ℝ → ℝ := fun x => S₀.phiV j x - kj * refFaV ν β₀ x
    have hm_wv : MemLp (fun x => (wv x : ℂ)) 2 (ouMeasure as) := by
      convert hm_jv.sub (hm_F0v.const_smul (kj : ℂ)) using 1
      ext x; dsimp only [wv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have hw_eq : phi0 - (kj : ℂ) • F0 = toX2 as wu wv := by
      have h := toX2_add_smul (a := as) 1 (-kj) hm_ju hm_jv hm_F0u hm_F0v
      have e1 : (fun x => 1 * S₀.phiU j x + -kj * refFaU ν β₀ x) = wu := funext fun _ => by dsimp only [wu]; ring
      have e2 : (fun x => 1 * S₀.phiV j x + -kj * refFaV ν β₀ x) = wv := funext fun _ => by dsimp only [wv]; ring
      rw [e1, e2] at h; dsimp only [phi0, F0]; rw [h]
      simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]; rfl
    have hell_s : Ss.ellCLM (phi0 - (kj : ℂ) • F0) = (pinFnAt wPin ν β wu wv : ℂ) := by
      rw [hw_eq]; exact ellCLM_toX2_eq_pinFnAt Ss hm_wv
    have hpin0_w : pinFnAt wPin ν β₀ wu wv = cj - kj := by
      have hm_F0u0 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
        (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).1
      have hm_F0v0 : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
        (hMemAll β₀ β₀ hβ₀ hβ₀ b_mem).2.1
      have hm_wv0 : MemLp (fun x => (wv x : ℂ)) 2 (ouMeasure a₀) := by
        convert hm_jv0.sub (hm_F0v0.const_smul (kj : ℂ)) using 1; ext x; simp [wv]
      have hw0_eq : toX2 a₀ wu wv = (S₀.phi j : H2Space a₀) - (kj : ℂ) • toX2 a₀ (refFaU ν β₀) (refFaV ν β₀) := by
        have h := toX2_add_smul (a := a₀) 1 (-kj) hm_ju0 hm_jv0 hm_F0u0 hm_F0v0
        have e1 : (fun x => 1 * S₀.phiU j x + -kj * refFaU ν β₀ x) = wu := funext fun _ => by dsimp only [wu]; ring
        have e2 : (fun x => 1 * S₀.phiV j x + -kj * refFaV ν β₀ x) = wv := funext fun _ => by dsimp only [wv]; ring
        rw [e1, e2, ← phi_eq_toX2 S₀ j] at h; rw [h]; simp [sub_eq_add_neg]
      have h1 : (pinFnAt wPin ν β₀ wu wv : ℂ) = ((cj - kj : ℝ) : ℂ) := by
        rw [← ellCLM_toX2_eq_pinFnAt S₀ hm_wv0, hw0_eq, map_sub, map_smul,
          (pinX_and_ellCLM_phi_eq S₀ j).2.1, ellCLM_toX2_eq_pinFnAt S₀ hm_F0v0,
          pinFnAt_refFa_eq_one_of_ne_zero hden0_ne]
        push_cast; ring
      exact Complex.ofReal_injective h1
    have hlamk : S₀.eig j * kj = P₀ * (cj - kj) := by
      have hden : S₀.eig j + P₀ ≠ 0 := (add_pos hlam_pos hP₀0).ne'
      dsimp only [kj, cj, P₀] at hden ⊢; unfold FiveModeData.kMode; field_simp [hden]; ring
    have hrew : (S₀.eig j : ℂ) * (kj : ℂ) - (Ps : ℂ) * Ss.ellCLM (phi0 - (kj : ℂ) • F0) =
        ((P₀ * pinFnAt wPin ν β₀ wu wv - Ps * pinFnAt wPin ν β wu wv : ℝ) : ℂ) := by
      rw [hell_s, hpin0_w]; exact_mod_cast (by linarith only [hlamk] :
        S₀.eig j * kj - Ps * pinFnAt wPin ν β wu wv = P₀ * (cj - kj) - Ps * pinFnAt wPin ν β wu wv)
    rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hcwv : ContinuousOn wv (Ici 0) :=
      (continuousOn_phi S₀ j).2.sub (continuousOn_const.mul (JointC1.slices hJcV b_scC1).1)
    have hpin_wv : ∀ r ∈ Icc β₀ β, ∀ x, |innerC0 + refP ν r * (x - 1)| ≤ 1 →
        |wv x| ≤ (N_fc + 8) * a₀ ^ 9 * |cj| := by
      intro r hr x hx
      have hPr_ge : P₀ ≤ refP ν r := (hsc0s.2.1.2.2.2.2.2.2 r hr).2.2.1
      have hpt := (pin_point_near_bounds hP₀8 hPr_ge hx).2
      have hlog_ge : 4 ≤ Real.log P₀ := by
        rw [Real.le_log_iff_exp_le hP₀0]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have : Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
        linarith only [this, hP₀8]
      have hx_in_K : x ∈ Icc (cutPoint (-K_frame) P₀) (cutPoint K_frame P₀) := by
        have h4K : 4 ≤ K_frame * Real.log P₀ := by nlinarith only [hKf_4000, hlog_ge]
        have hlo : -K_frame * Real.log P₀ ≤ innerC0 + P₀ * (x - 1) := by linarith only [(abs_le.mp hpt).1, h4K]
        have hhi : innerC0 + P₀ * (x - 1) ≤ K_frame * Real.log P₀ := by linarith only [(abs_le.mp hpt).2, h4K]
        unfold cutPoint
        constructor
        · have : (-K_frame * Real.log P₀ - innerC0) / P₀ ≤ x - 1 := (div_le_iff₀ hP₀0).mpr (by linarith only [hlo])
          linarith only [this]
        · have : x - 1 ≤ (K_frame * Real.log P₀ - innerC0) / P₀ := (le_div_iff₀ hP₀0).mpr (by linarith only [hhi])
          linarith only [this]
      have hx_in : x ∈ Icc xc xh := ⟨FD.hxcK.trans hx_in_K.1, hx_in_K.2.trans FD.hxhK⟩
      have hx_nn : 0 ≤ x := by linarith only [FD.hxc1, hx_in.1]
      have hchi := (hFB.chi x hx_in).2
      rw [(ouRep_phi S₀ j hx_nn).2] at hchi
      have hchi' : |S₀.phiV j x - cj * refFaV ν β₀ x| ≤ N_fc * a₀ ^ 9 * |cj| := by
        have e : ((S₀.phiV j x : ℂ) - (cj : ℂ) * (refFaV ν β₀ x : ℂ)) =
            ((S₀.phiV j x - cj * refFaV ν β₀ x : ℝ) : ℂ) := by push_cast; ring
        simp only [e, Complex.norm_real, Real.norm_eq_abs] at hchi; exact hchi
      have hFa_strip : |refFaV ν β₀ x| ≤ 5 / 2 * P₀ := by
        have hs := FD.hstrip x hx_in
        have e : |refFaV ν β₀ x| = |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| := by
          unfold refFaV Dyn.profW'; simp only [hx_nn, ↓reduceIte]
          rw [show -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 =
            -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) by ring, abs_neg]
        rw [e]; linarith only [hs, abs_nonneg (x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x)]
      have hrem : |(cj - kj) * refFaV ν β₀ x| ≤ 8 * a₀ ^ 9 * |cj| := by
        rw [abs_mul]
        have ha19 : a₀ ≤ a₀ ^ 9 := le_self_pow₀ ha₀1 (by norm_num)
        calc |cj - kj| * |refFaV ν β₀ x| ≤ (3 * a₀ / P₀ * |cj|) * (5 / 2 * P₀) :=
              mul_le_mul hcj_sub_kj hFa_strip (abs_nonneg _) (by positivity)
          _ = 15 / 2 * a₀ * |cj| := by field_simp [hP₀0.ne']; ring
          _ ≤ 8 * a₀ ^ 9 * |cj| := by
              have hfac : 0 ≤ |cj| := abs_nonneg cj
              nlinarith only [ha19, ha₀0, hfac]
      have hsplit : wv x = (S₀.phiV j x - cj * refFaV ν β₀ x) + (cj - kj) * refFaV ν β₀ x := by
        dsimp only [wv]; ring
      rw [hsplit]
      have htri := abs_add_le (S₀.phiV j x - cj * refFaV ν β₀ x) ((cj - kj) * refFaV ν β₀ x)
      linarith only [htri, hchi', hrem]
    have hdiff := hPinDiff ν hνI β₀ β b_pin hβ0s wu wv (hcwv.mono fun _ hx => hx.1)
      ((N_fc + 8) * a₀ ^ 9 * |cj|) (by positivity) hpin_wv
    refine hdiff.trans ?_
    have hK : C_pin * (N_fc + 8) ≤ K_tot := by
      dsimp only [K_tot]
      have hc1 : 0 ≤ C4H * N_fn := by positivity
      have hc2 : 0 ≤ C_R * (3 * (11 + N_fc) + 2 * N_fn + (11 + N_fc) * C_gw + 1) := by positivity
      have hc3 : 0 ≤ C_pin * (N_fc + 8) := by positivity
      linarith only [hc1, hC_Fa1, hc2, hc3]
    have hN : C_pin * (N_fc + 8) * a₀ ^ 9 ≤ Ntr.eval a₀ :=
      ((mul_le_mul_of_nonneg_right hK (pow_nonneg ha₀0.le 9)).trans (hNbase_ge 9 (by norm_num))).trans hNbase_le_Ntr
    have hNtr0 : 0 ≤ Ntr.eval a₀ := Ntr.eval_nonneg ha₀0.le
    have haP : 1 ≤ a₀ * P₀ := one_le_mul_of_one_le_of_one_le ha₀1 hP₀1
    calc C_pin * δ * ((N_fc + 8) * a₀ ^ 9 * |cj|)
        = (C_pin * (N_fc + 8) * a₀ ^ 9) * (δ * |cj|) := by ring
      _ ≤ Ntr.eval a₀ * (δ * |cj|) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ Ntr.eval a₀ * (δ * |cj|) * (a₀ * P₀) := le_mul_of_one_le_right (by positivity) haP
      _ = Ntr.eval a₀ * δ * a₀ * P₀ * |cj| := by ring
  refine ⟨hdom_ρX, gP, gPu, gPv, hB, θ, hframe_op_eq, hgPu_meas, hgPv_meas, hsAll.1,
    R10.toLpOU_coeFn_of_memLp hm_gPu, R10.toLpOU_coeFn_of_memLp hm_gPv,
    hgP_bd, hhB_norm, hθ_bd, hpin_bd⟩

end ThermoBlowup.Dyn.Final.T
