/-
# Lemma `ct17:transfer` for the constructed family

> **Lemma `ct17:transfer` (Transfer of a fixed input).** Fix `H ≥ 6`, `J ≥ 3`, `K_in > 0`,
> `K > 0`, `M, m ≥ 0`, and put `K_out = 8(K_in + |c₀| + 1)`, `K' = 4K + 3|c₀| + 1`. There are
> `C_*` and a polynomial `N` such that for all sufficiently large nearby profiles `r, s` and all
> measurable functions with `|G| + |h| + |Y| ≤ A₀P_r^M(1 + x)^m`:
> (a) `‖G‖_{𝒢_s^{H,J,K_out}} ≤ C_*‖G‖_{𝒢_r^{H,J,K_in}} + N(a_s)A₀P_s^{−H}` and
> `‖(1 + x)^qG‖_{X_s²} ≤ C_{*,q}‖G‖_{X_r²} + N_q(a_s)A₀P_s^{−H}`;
> (b) `C_rh = C_sh̃`, `h̃ = √(E_r/E_s)h`, `‖h̃‖_{X_s} ≤ e^{N(a_s)P_s|b_r − b_s|}[C_*‖h‖_{X_r} + N(a_s)A₀P_s^{−H}]`;
> (c) `‖Y‖_{Y_{0,s}^K} ≤ e^{N(a_s)P_s|b_r − b_s|}[C_*‖Y‖_{Y_{0,r}^{K'}} + N(a_s)A₀P_s^{−H}]`.

Here the profiles are those of the constructed family at the matching zero, at parameters
`β_r, β_s` with `|b_r − b_s| ≤ 1/10` (`b = log β`), `P_j = P_*(a_j)` the differentiable scale,
`E_j = e^{w_j}` (`profE`), `X_j = L²(e^{−a_jx²/2})`, `|g| = |g_u| + |g_v|` in the suprema and
`√(g_u² + g_v²)` in the envelopes. The prepared norm is `prepNorm`; the observation norm is
`‖Y‖_{Y_0^K} = sup_{I_K}|Y| + a^{−1/4}‖√EY_u‖_X`, `I_K = {x ≥ 0 : |c₀ + P(x − 1)| ≤ K log P}`.
The `r`-side norms enter through explicit bounds `A, S, T, W` on their pieces (so no finiteness
convention for suprema is involved).

The proof is the paper's: `gauss_transfer_lin` is the Gaussian part (compact weight ratio and
the physical tail of `gaussian_transfer_tail_vec`, with the scale relation `P_* ≤ 4(1 + a)²e^{a/2}`),
`cut_inclusion` and `strip_inclusion` are the ordered cuts, and `nearby_profiles` supplies the
scale relations and `√(E_r/E_s) ≤ e^{450(1 + P_s)|b_r − b_s|}`.
-/
import ThermoBlowup.GaussianTransferPoly
import ThermoBlowup.NearbyProfiles
import ThermoBlowup.PreparedFamily
import ThermoBlowup.UC8Pairings
import ThermoBlowup.CentralAdj

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The linear Gaussian transfer -/

set_option maxHeartbeats 4000000 in
/-- **The Gaussian part of Lemma `ct17:transfer`**: for fixed `R ≥ 1`, `M, m, q, H ≥ 0`,
`c_P > 0`, `k ≥ 0` there are `C₀, C₁, k₁ ≥ 0` such that for all pairs with `a_s ≥ 1`,
`|a_s − a_r| ≤ 1`, `1 ≤ P_s ≤ c_P(1 + a_s)^ke^{a_s/2}`, `P_r/P_s ≤ R`, and all measurable
`g = (g_u, g_v) ∈ X_r²` with `|g| ≤ A₀P_r^M(1 + x)^m`:
`‖(1 + x)^qg‖_{X_s²} ≤ C₀‖g‖_{X_r²} + C₁(1 + a_s)^{k₁}A₀P_s^{−H}`. -/
theorem gauss_transfer_lin {R M m q H cP k : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hH : 0 ≤ H) (hcP : 0 < cP) (hk : 0 ≤ k) :
    ∃ C₀ C₁ k₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧
      ∀ {as ar Ps Pr A₀ : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ as → |as - ar| ≤ 1 → 1 ≤ Ps → 0 < Pr →
        Pr / Ps ≤ R → Ps ≤ cP * (1 + as) ^ k * exp (as / 2) → 0 < A₀ →
        Measurable gu → Measurable gv →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ A₀ * Pr ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw ar x) (Ioi 0) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
          C₀ * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw ar x) +
            C₁ * (1 + as) ^ k₁ * A₀ * Ps ^ (-H) := by
  obtain ⟨Ct, mt, hCt, hmt, htail⟩ := gaussian_transfer_tail_vec (R := R) (B := M) (q₀ := m)
    (q := q) (A := H) (cP := cP) (K₀ := 1) (m₀ := 0) (k := k) hR hM hm hq hH hcP zero_le_one
    le_rfl hk
  have hR₀3 : 3 ≤ transferRadius M H := three_le_transferRadius M H
  set R₀ := transferRadius M H with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  set Cc := (1 + R₀) ^ (2 * q) * exp (R₀ ^ 2 / 2) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨√Cc, √Ct, mt / 2, Real.sqrt_nonneg _, Real.sqrt_nonneg _, by positivity, ?_⟩
  intro as ar Ps Pr A₀ gu gv has hdiff hPs hPr hn hscale hA₀ hu hv henv hI
  have hPs0 : 0 < Ps := by linarith
  have h1as : 0 < 1 + as := by linarith
  have har1 : ar - 1 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  -- the scaled functions
  set su : ℝ → ℝ := fun x => gu x / A₀ with hsu
  set sv : ℝ → ℝ := fun x => gv x / A₀ with hsv
  have hsum : ∀ x, su x ^ 2 + sv x ^ 2 = (gu x ^ 2 + gv x ^ 2) / A₀ ^ 2 := by
    intro x; simp only [hsu, hsv]; field_simp
  have hsum' : ∀ x, gu x ^ 2 + gv x ^ 2 = A₀ ^ 2 * (su x ^ 2 + sv x ^ 2) := by
    intro x; rw [hsum]; field_simp
  have henv' : ∀ x, 0 ≤ x → √(su x ^ 2 + sv x ^ 2) ≤
      1 * (1 + ar) ^ (0 : ℝ) * Pr ^ M * (1 + x) ^ m := by
    intro x hx
    rw [hsum, Real.sqrt_div' _ (sq_nonneg A₀), Real.sqrt_sq hA₀.le, rpow_zero, one_mul, one_mul,
      div_le_iff₀ hA₀]
    have := henv x hx
    linarith
  obtain ⟨hIt, hInt⟩ := htail has hdiff hPs hPr hn hscale (hu.div_const A₀) (hv.div_const A₀)
    henv'
  -- the tail of the original functions
  have hIt' : IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
      (Ioi R₀) := by
    have h1 : IntegrableOn (fun x => A₀ ^ 2 * ((1 + x) ^ (2 * q) * (su x ^ 2 + sv x ^ 2) *
        gw as x)) (Ioi R₀) := hIt.const_mul (A₀ ^ 2)
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show A₀ ^ 2 * ((1 + x) ^ (2 * q) * (su x ^ 2 + sv x ^ 2) * gw as x) =
      (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x
    rw [hsum' x]; ring
  have hInt' : ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      A₀ ^ 2 * (Ct * (1 + as) ^ mt * Ps ^ (-(2 * H))) := by
    have e : ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x =
        A₀ ^ 2 * ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * (su x ^ 2 + sv x ^ 2) * gw as x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      show (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x =
        A₀ ^ 2 * ((1 + x) ^ (2 * q) * (su x ^ 2 + sv x ^ 2) * gw as x)
      rw [hsum' x]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hInt (sq_nonneg _)
  -- the compact part
  have hcpt : ∀ x ∈ Ioc (0 : ℝ) R₀, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      Cc * ((gu x ^ 2 + gv x ^ 2) * gw ar x) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1 : (1 + x) ^ (2 * q) ≤ (1 + R₀) ^ (2 * q) :=
      rpow_le_rpow h1x.le (by linarith [hx.2]) (by linarith)
    have h2 : gw as x ≤ exp (R₀ ^ 2 / 2) * gw ar x :=
      gw_ratio_le har1 (by rw [abs_of_pos hx.1]; exact hx.2)
    have hg0 : 0 ≤ gu x ^ 2 + gv x ^ 2 := by positivity
    calc (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x
        ≤ (1 + R₀) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * (exp (R₀ ^ 2 / 2) * gw ar x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hg0) h2 (gw_pos _ _).le
            (mul_nonneg (rpow_nonneg (by linarith) _) hg0)
      _ = _ := by rw [hCc]; ring
  have hgm : Measurable (gw as) := (continuous_gw as).measurable
  have hfm : Measurable fun x : ℝ => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x := by
    fun_prop
  have hdomc : IntegrableOn (fun x : ℝ => Cc * ((gu x ^ 2 + gv x ^ 2) * gw ar x)) (Ioc 0 R₀) :=
    Integrable.const_mul (hI.mono_set Ioc_subset_Ioi_self) _
  have hIc : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
      (Ioc 0 R₀) := by
    refine Integrable.mono' hdomc hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1x.le _) (by positivity))
      (gw_pos as x).le)]
    exact hcpt x hx
  have hsplit : Ioc (0 : ℝ) R₀ ∪ Ioi R₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR₀0.le
  have hIall : IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
      (Ioi 0) := by rw [← hsplit]; exact hIc.union hIt'
  refine ⟨hIall, ?_⟩
  set Ir := ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw ar x with hIr
  have hIr0 : 0 ≤ Ir := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (by positivity) (gw_pos _ _).le
  have hcomp : ∫ x in Ioc 0 R₀, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤ Cc * Ir := by
    have h1 := setIntegral_mono_on hIc hdomc measurableSet_Ioc hcpt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc 0 R₀, (gu x ^ 2 + gv x ^ 2) * gw ar x ≤ Ir :=
      setIntegral_mono_set hI (ae_of_all _ fun x => mul_nonneg (by positivity) (gw_pos _ _).le)
        (ae_of_all _ Ioc_subset_Ioi_self)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCc0)
  have htot : ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      Cc * Ir + A₀ ^ 2 * (Ct * (1 + as) ^ mt * Ps ^ (-(2 * H))) := by
    rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIc hIt']
    exact add_le_add hcomp hInt'
  -- square roots
  set y := √Ct * (1 + as) ^ (mt / 2) * A₀ * Ps ^ (-H) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = A₀ ^ 2 * (Ct * (1 + as) ^ mt * Ps ^ (-(2 * H))) := by
    rw [hy, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCt, rpow_sq_eq h1as.le, rpow_sq_eq hPs0.le,
      show 2 * (mt / 2) = mt by ring, show 2 * -H = -(2 * H) by ring]
    ring
  have hx2 : (√Cc * √Ir) ^ 2 = Cc * Ir := by
    rw [mul_pow, Real.sq_sqrt hCc0, Real.sq_sqrt hIr0]
  have hx0 : 0 ≤ √Cc * √Ir := by positivity
  have hfin : ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      (√Cc * √Ir + y) ^ 2 := by
    have : (√Cc * √Ir + y) ^ 2 = (√Cc * √Ir) ^ 2 + y ^ 2 + 2 * (√Cc * √Ir) * y := by ring
    rw [this, hx2, hy2]
    have : 0 ≤ 2 * (√Cc * √Ir) * y := by positivity
    linarith
  calc √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
      ≤ √((√Cc * √Ir + y) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = √Cc * √Ir + y := Real.sqrt_sq (by positivity)
    _ = √Cc * √Ir + √Ct * (1 + as) ^ (mt / 2) * A₀ * Ps ^ (-H) := by rw [hy]

/-! ### The facts of nearby profiles of the constructed family -/

/-- The data of a nearby pair `(s, r)` used in Lemma `ct17:transfer`. -/
structure Ct17Pair (as ar Ps Pr δ : ℝ) (Es Er : ℝ → ℝ) : Prop where
  as2 : 2 ≤ as
  ar2 : 2 ≤ ar
  Ps1 : 1 ≤ Ps
  Pr1 : 1 ≤ Pr
  ls1 : 1 ≤ log Ps
  lr1 : 1 ≤ log Pr
  Ps_scale : Ps ≤ 4 * (1 + as) ^ (2 : ℝ) * exp (as / 2)
  hPrs : Pr ≤ 2 * Ps
  hPsr : Ps ≤ 2 * Pr
  had : |as - ar| ≤ 1
  hlrs : log Pr ≤ 2 * log Ps
  hlsr : log Ps ≤ 2 * log Pr
  Esc : Continuous Es
  Erc : Continuous Er
  Es0 : ∀ x, 0 < Es x
  Er0 : ∀ x, 0 < Er x
  Erb : ∀ x, 0 ≤ x → Er x ≤ (120 * ar ^ 2 * Pr) ^ 2
  δ0 : 0 ≤ δ
  rs : ∀ x, 0 ≤ x → √(Er x / Es x) ≤ exp (450 * (1 + Ps) * δ)
  sr : ∀ x, 0 ≤ x → √(Es x / Er x) ≤ exp (900 * (1 + Ps) * δ)

variable {K K' : ℝ → ℝ → ℝ}

/-- The facts at one large profile: `a ≥ 2`, `1 ≤ P_*`, `log P_* ≥ 1`, the scale relation,
the continuity and positivity of `E = profE`, `E = e^w` on `[0, ∞)` and `E ≤ (120a²P_*)²`. -/
lemma ct17_profile (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ β, β₁ ≤ β →
      2 ≤ famA K K' ν β ∧ 1 ≤ Pstar (famA K K' ν β) ∧ 1 ≤ log (Pstar (famA K K' ν β)) ∧
      Pstar (famA K K' ν β) ≤ 4 * (1 + famA K K' ν β) ^ (2 : ℝ) * exp (famA K K' ν β / 2) ∧
      Continuous (profE K K' β ν (mZero K K' β ν)) ∧
      (∀ x, 0 < profE K K' β ν (mZero K K' β ν) x) ∧
      (∀ x, 0 ≤ x → profE K K' β ν (mZero K K' β ν) x = exp (asmW K K' β ν (mZero K K' β ν) x)) ∧
      (∀ x, 0 ≤ x → profE K K' β ν (mZero K K' β ν) x ≤
        (120 * famA K K' ν β ^ 2 * Pstar (famA K K' ν β)) ^ 2) := by
  obtain ⟨Cq, -, β₀, hD⟩ := directHyp_family hF
  refine ⟨β₀, fun ν hν1 hν2 β hβ => ?_⟩
  obtain ⟨P, H⟩ := hD β hβ ν hν1 hν2
  have hfamA : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  rw [hfamA]
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have ha : 400 ≤ a := H.ha
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨hPs1, hPsc⟩ := Pstar_le_poly ha1
  obtain ⟨hPd, -, -, -⟩ := H.scale_facts
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlog : 1 ≤ log (Pstar a) := by
    obtain ⟨h1, -⟩ := Pstar_bounds ha1
    have hs1 : 1 ≤ √a := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have h2 : exp 1 ≤ exp (a / 2) := exp_le_exp.mpr (by linarith)
    have h4 := mul_le_mul_of_nonneg_right hs1 (exp_pos (a / 2)).le
    have h3 : exp 1 ≤ Pstar a := by linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (exp_pos 1) h3
  have hEeq : ∀ x, 0 ≤ x → profE K K' β ν (mZero K K' β ν) x =
      exp (asmW K K' β ν (mZero K K' β ν) x) := by
    intro x hx; unfold profE; rw [max_eq_left hx]
  have hcont : Continuous (profE K K' β ν (mZero K K' β ν)) := by
    have hc : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    have h1 : Continuous ((profE K K' β ν (mZero K K' β ν)) ∘ fun x : ℝ => max x 0) :=
      H.hEc.comp_continuous hc (fun x => le_max_right x 0)
    refine h1.congr fun x => ?_
    simp only [Function.comp]
    unfold profE
    rw [max_eq_left (le_max_right x 0)]
  refine ⟨by linarith, hPs1, hlog, hPsc, hcont, fun x => exp_pos _, hEeq, fun x hx => ?_⟩
  have hE := (H.hE x hx).2
  have hν0 : 0 < ν := by linarith
  have h1 : ν * P ^ 2 / 2 ≤ P ^ 2 := by nlinarith [sq_nonneg P]
  have h2 : P ^ 2 ≤ (120 * a ^ 2 * Pstar a) ^ 2 := pow_le_pow_left₀ hP0.le hPd 2
  linarith

/-- **The nearby pairs of the constructed family**: for all large `β_s, β_r` with
`|log β_r − log β_s| ≤ 1/10` and `ν ∈ [1/2, 1)`, the data `Ct17Pair` hold with `a_j = a(β_j)`,
`P_j = P_*(a_j)`, `E_j = profE` and `δ = |log β_r − log β_s|`. -/
lemma ct17_pair (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr →
      |log βr - log βs| ≤ 1 / 10 →
      Ct17Pair (famA K K' ν βs) (famA K K' ν βr) (Pstar (famA K K' ν βs))
        (Pstar (famA K K' ν βr)) |log βr - log βs| (profE K K' βs ν (mZero K K' βs ν))
        (profE K K' βr ν (mZero K K' βr ν)) := by
  obtain ⟨β₀, hP⟩ := ct17_profile hF
  obtain ⟨βN, -, hN⟩ := nearby_profiles hF
  refine ⟨max β₀ βN, fun ν hν1 hν2 βs βr hs hr hb => ?_⟩
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨as2, Ps1, ls1, Psc, Esc, Es0, Eseq, -⟩ := hP ν hν1 hν2 βs (le_of_max_le_left hs)
  obtain ⟨ar2, Pr1, lr1, -, Erc, Er0, Ereq, Erb⟩ := hP ν hν1 hν2 βr (le_of_max_le_left hr)
  obtain ⟨hPrs, hadr, hlrs, hw⟩ := hN ν hν βs βr (le_of_max_le_right hs) (le_of_max_le_right hr) hb
  have hb' : |log βs - log βr| ≤ 1 / 10 := by rw [abs_sub_comm]; exact hb
  obtain ⟨hPsr, -, hlsr, hw'⟩ := hN ν hν βr βs (le_of_max_le_right hr) (le_of_max_le_right hs) hb'
  have hfamA : ∀ β, famA K K' ν β = (mZero K K' β ν).2.2.2.1 := fun β => rfl
  simp only [hfamA] at *
  have hδ : |log βs - log βr| = |log βr - log βs| := abs_sub_comm _ _
  refine ⟨as2, ar2, Ps1, Pr1, ls1, lr1, Psc, hPrs, hPsr, by rw [abs_sub_comm]; exact hadr, hlrs,
    hlsr, Esc, Erc, Es0, Er0, Erb, abs_nonneg _, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Ereq x hx, Eseq x hx]; exact (hw x hx).2
  · rw [Ereq x hx, Eseq x hx]
    refine ((hw' x hx).2).trans (exp_le_exp.mpr ?_)
    rw [hδ]
    have h0 : 0 ≤ |log βr - log βs| := abs_nonneg _
    nlinarith

/-! ### Lemma `ct17:transfer` for the constructed family -/

/-- **Lemma `ct17:transfer` (a), the Gaussian assertion, for the constructed family**:
`‖(1 + x)^qG‖_{X_s²} ≤ C₀‖G‖_{X_r²} + C₁(1 + a_s)^{k₁}A₀P_s^{−H}` for nearby profiles and every
measurable `G ∈ X_r²` with `|G| ≤ A₀P_r^M(1 + x)^m`. -/
theorem ct17_gauss_family (hF : ColdFamily K K') {M m q H : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hH : 0 ≤ H) :
    ∃ C₀ C₁ k₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧ ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr → |log βr - log βs| ≤ 1 / 10 →
      ∀ {A₀ : ℝ} {gu gv : ℝ → ℝ}, 0 < A₀ → Measurable gu → Measurable gv →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ A₀ * Pstar (famA K K' ν βr) ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βr) x) (Ioi 0) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) *
          gw (famA K K' ν βs) x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βs) x) ≤
          C₀ * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βr) x) +
            C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H) := by
  obtain ⟨C₀, C₁, k₁, h0, h1, hk, T⟩ := gauss_transfer_lin (R := 2) (cP := 4) (k := 2)
    (by norm_num) hM hm hq hH (by norm_num) (by norm_num)
  obtain ⟨β₁, hP⟩ := ct17_pair hF
  refine ⟨C₀, C₁, k₁, h0, h1, hk, β₁, fun ν hν1 hν2 βs βr hs hr hb A₀ gu gv hA hu hv henv hI => ?_⟩
  have D := hP ν hν1 hν2 βs βr hs hr hb
  have hPs0 : 0 < Pstar (famA K K' ν βs) := by linarith [D.Ps1]
  exact T (by linarith [D.as2]) D.had D.Ps1 (by linarith [D.Pr1])
    (by rw [div_le_iff₀ hPs0]; linarith [D.hPrs]) D.Ps_scale hA hu hv henv hI

/-- `√P · P^{−(H + 1/2)} = P^{−H}`. -/
lemma sqrt_mul_rpow_neg_half {P H : ℝ} (hP : 0 < P) : √P * P ^ (-(H + 1 / 2)) = P ^ (-H) := by
  rw [Real.sqrt_eq_rpow, ← rpow_add hP]; congr 1; ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `ct17:transfer` (a), the prepared class, for the constructed family**: with
`K_out = 8(K_in + |c₀| + 1)`, if `‖G‖_{X_r²} ≤ A`, `sup_{[0,3]}|G| ≤ S` and
`sup_{x ≥ x_r(K_in)}(1 + x)^{−J}|G_u| ≤ T` (the three pieces of `‖G‖_{𝒢_r^{H,J,K_in}}`), then
`‖G‖_{𝒢_s^{H,J,K_out}} ≤ C_*(√P_rA + S + P_r^HT) + C₁(1 + a_s)^{k₁}A₀P_s^{−H}`. -/
theorem ct17_prepared_family (hF : ColdFamily K K') {M m H J Kin : ℝ} (hM : 0 ≤ M)
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hKin : 0 ≤ Kin) :
    ∃ Cs C₁ k₁ : ℝ, 0 ≤ Cs ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧ ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr → |log βr - log βs| ≤ 1 / 10 →
      ∀ {A₀ A S T : ℝ} {gu gv : ℝ → ℝ}, 0 < A₀ → Measurable gu → Measurable gv →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ A₀ * Pstar (famA K K' ν βr) ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βr) x) (Ioi 0) →
        √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw (famA K K' ν βr) x) ≤ A →
        (∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ S) →
        (∀ x ≥ 1 + (Kin * log (Pstar (famA K K' ν βr)) - innerC0) / Pstar (famA K K' ν βr),
          (1 + x) ^ (-J) * |gu x| ≤ T) →
        prepNorm (famA K K' ν βs) (Pstar (famA K K' ν βs)) H J (8 * (Kin + |innerC0| + 1))
            gu gv ≤
          Cs * (√(Pstar (famA K K' ν βr)) * A + S + Pstar (famA K K' ν βr) ^ H * T) +
            C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H) := by
  obtain ⟨C₀, C₁, k₁, h0, h1, hk, Tr⟩ := gauss_transfer_lin (R := 2) (M := M) (m := m) (q := 0)
    (H := H + 1 / 2) (cP := 4) (k := 2) (by norm_num) hM hm le_rfl (by linarith) (by norm_num)
    (by norm_num)
  obtain ⟨β₁, hP⟩ := ct17_pair hF
  refine ⟨√2 * C₀ + 1 + 2 ^ H, C₁, k₁, by positivity, h1, hk, β₁,
    fun ν hν1 hν2 βs βr hs hr hb A₀ A S T gu gv hA hu hv henv hI hAr hS hT => ?_⟩
  have D := hP ν hν1 hν2 βs βr hs hr hb
  set as := famA K K' ν βs with has
  set ar := famA K K' ν βr with har
  set Ps := Pstar as with hPsd
  set Pr := Pstar ar with hPrd
  have hPs0 : 0 < Ps := by linarith [D.Ps1]
  have hPr0 : 0 < Pr := by linarith [D.Pr1]
  obtain ⟨-, hX⟩ := Tr (by linarith [D.as2]) D.had D.Ps1 hPr0
    (by rw [div_le_iff₀ hPs0]; linarith [D.hPrs]) D.Ps_scale hA hu hv henv hI
  simp only [mul_zero, rpow_zero, one_mul] at hX
  set Is := √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x) with hIs
  set Ir := √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw ar x) with hIr
  have hA0 : 0 ≤ A := le_trans (Real.sqrt_nonneg _) hAr
  have hS0 : 0 ≤ S := le_trans (by positivity) (hS 0 ⟨le_rfl, by norm_num⟩)
  have hc := innerC0_bounds
  have hxr0 : 0 ≤ 1 + (1 + (Kin * log Pr - innerC0) / Pr) := by
    have h1 : 0 ≤ Kin * log Pr := mul_nonneg hKin (by linarith [D.lr1])
    have h2 : -1 ≤ (Kin * log Pr - innerC0) / Pr := by
      rw [le_div_iff₀ hPr0]; linarith [hc.2, D.Pr1]
    linarith
  have hT0 : 0 ≤ T := le_trans (mul_nonneg (rpow_nonneg hxr0 _) (abs_nonneg _)) (hT _ le_rfl)
  -- the ordered cuts
  have hcut : ∀ x ≥ 1 + (8 * (Kin + |innerC0| + 1) * log Ps - innerC0) / Ps,
      (1 + x) ^ (-J) * |gu x| ≤ T := by
    intro x hx
    apply hT
    have hρ0 : 0 ≤ Ps / Pr := by positivity
    have hρ2 : Ps / Pr ≤ 2 := by rw [div_le_iff₀ hPr0]; linarith [D.hPsr]
    have hci := cut_inclusion (c0 := innerC0) hKin hρ0 hρ2 (by linarith [D.lr1]) D.hlrs D.ls1
    have e : (Kin * log Pr - innerC0) / Pr = Ps / Pr * (Kin * log Pr - innerC0) / Ps := by
      field_simp
    have h3 : (Kin * log Pr - innerC0) / Pr ≤
        (8 * (Kin + |innerC0| + 1) * log Ps - innerC0) / Ps := by
      rw [e]; exact div_le_div_of_nonneg_right hci hPs0.le
    show 1 + (Kin * log Pr - innerC0) / Pr ≤ x
    linarith [show 1 + (8 * (Kin + |innerC0| + 1) * log Ps - innerC0) / Ps ≤ x from hx]
  have hbase := prepNorm_le (a := as) (H := H) (J := J) (A := Is) hPs0.le le_rfl hS hcut
  -- the Gaussian term
  have hsq : √Ps ≤ √2 * √Pr := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith [D.hPsr])
  have hG : √Ps * Is ≤ √2 * C₀ * (√Pr * A) + C₁ * (1 + as) ^ k₁ * A₀ * Ps ^ (-H) := by
    have h1 : √Ps * Is ≤ √Ps * (C₀ * Ir + C₁ * (1 + as) ^ k₁ * A₀ * Ps ^ (-(H + 1 / 2))) :=
      mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
    have h2 : √Ps * (C₀ * Ir + C₁ * (1 + as) ^ k₁ * A₀ * Ps ^ (-(H + 1 / 2))) =
        C₀ * (√Ps * Ir) + C₁ * (1 + as) ^ k₁ * A₀ * (√Ps * Ps ^ (-(H + 1 / 2))) := by ring
    rw [sqrt_mul_rpow_neg_half hPs0] at h2
    have h3 : C₀ * (√Ps * Ir) ≤ √2 * C₀ * (√Pr * A) := by
      have h4 : √Ps * Ir ≤ (√2 * √Pr) * A :=
        mul_le_mul hsq hAr (Real.sqrt_nonneg _) (by positivity)
      calc C₀ * (√Ps * Ir) ≤ C₀ * ((√2 * √Pr) * A) := mul_le_mul_of_nonneg_left h4 h0
        _ = √2 * C₀ * (√Pr * A) := by ring
    linarith
  -- the hot term
  have hH' : Ps ^ H * T ≤ 2 ^ H * (Pr ^ H * T) := by
    have h1 : Ps ^ H ≤ (2 * Pr) ^ H := rpow_le_rpow hPs0.le D.hPsr hH
    rw [mul_rpow (by norm_num) hPr0.le] at h1
    calc Ps ^ H * T ≤ 2 ^ H * Pr ^ H * T := mul_le_mul_of_nonneg_right h1 hT0
      _ = 2 ^ H * (Pr ^ H * T) := by ring
  have hX1 : 0 ≤ √Pr * A := by positivity
  have hX3 : 0 ≤ Pr ^ H * T := by positivity
  have h2H : 0 ≤ (2 : ℝ) ^ H := by positivity
  have hfin : √2 * C₀ * (√Pr * A) + S + 2 ^ H * (Pr ^ H * T) ≤
      (√2 * C₀ + 1 + 2 ^ H) * (√Pr * A + S + Pr ^ H * T) := by
    have e : (√2 * C₀ + 1 + 2 ^ H) * (√Pr * A + S + Pr ^ H * T) =
        √2 * C₀ * (√Pr * A) + S + 2 ^ H * (Pr ^ H * T) +
          (√2 * C₀ * (S + Pr ^ H * T) + (√Pr * A + Pr ^ H * T) + 2 ^ H * (√Pr * A + S)) := by
      ring
    rw [e]
    have : 0 ≤ √2 * C₀ * (S + Pr ^ H * T) + (√Pr * A + Pr ^ H * T) + 2 ^ H * (√Pr * A + S) := by
      positivity
    linarith
  linarith

/-- **Lemma `ct17:transfer` (b), the burning class, for the constructed family**:
`C_rh = C_sh̃` with `h̃ = √(E_r/E_s)h` (pointwise `√E_s h̃ = √E_r h`), and
`‖h̃‖_{X_s} ≤ e^{450(1 + P_s)|b_r − b_s|}[C₀‖h‖_{X_r} + C₁(1 + a_s)^{k₁}A₀P_s^{−H}]`. -/
theorem ct17_burning_family (hF : ColdFamily K K') {M m H : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hH : 0 ≤ H) :
    ∃ C₀ C₁ k₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧ ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr → |log βr - log βs| ≤ 1 / 10 →
      ∀ {A₀ : ℝ} {h : ℝ → ℝ}, 0 < A₀ → Measurable h →
        (∀ x, 0 ≤ x → |h x| ≤ A₀ * Pstar (famA K K' ν βr) ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => h x ^ 2 * gw (famA K K' ν βr) x) (Ioi 0) →
        (∀ x, √(profE K K' βs ν (mZero K K' βs ν) x) *
            (√(profE K K' βr ν (mZero K K' βr ν) x / profE K K' βs ν (mZero K K' βs ν) x) *
              h x) = √(profE K K' βr ν (mZero K K' βr ν) x) * h x) ∧
        IntegrableOn (fun x => (√(profE K K' βr ν (mZero K K' βr ν) x /
          profE K K' βs ν (mZero K K' βs ν) x) * h x) ^ 2 * gw (famA K K' ν βs) x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (√(profE K K' βr ν (mZero K K' βr ν) x /
          profE K K' βs ν (mZero K K' βs ν) x) * h x) ^ 2 * gw (famA K K' ν βs) x) ≤
          exp (450 * (1 + Pstar (famA K K' ν βs)) * |log βr - log βs|) *
            (C₀ * √(∫ x in Ioi 0, h x ^ 2 * gw (famA K K' ν βr) x) +
              C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H)) := by
  obtain ⟨C₀, C₁, k₁, h0, h1, hk, Tr⟩ := gauss_transfer_lin (R := 2) (M := M) (m := m) (q := 0)
    (H := H) (cP := 4) (k := 2) (by norm_num) hM hm le_rfl hH (by norm_num) (by norm_num)
  obtain ⟨β₁, hP⟩ := ct17_pair hF
  refine ⟨C₀, C₁, k₁, h0, h1, hk, β₁, fun ν hν1 hν2 βs βr hs hr hb A₀ h hA hh henv hI => ?_⟩
  have D := hP ν hν1 hν2 βs βr hs hr hb
  set as := famA K K' ν βs with has
  set ar := famA K K' ν βr with har
  set Ps := Pstar as with hPsd
  set Pr := Pstar ar with hPrd
  set Es := profE K K' βs ν (mZero K K' βs ν) with hEs
  set Er := profE K K' βr ν (mZero K K' βr ν) with hEr
  set c := 450 * (1 + Ps) * |log βr - log βs| with hc
  have hPs0 : 0 < Ps := by linarith [D.Ps1]
  have hPr0 : 0 < Pr := by linarith [D.Pr1]
  have hzero : ∀ x : ℝ, h x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2 = h x ^ 2 := fun x => by simp
  obtain ⟨hIs, hX⟩ := Tr (gu := h) (gv := fun _ => 0) (by linarith [D.as2]) D.had D.Ps1 hPr0
    (by rw [div_le_iff₀ hPs0]; linarith [D.hPrs]) D.Ps_scale hA hh measurable_const
    (fun x hx => by rw [hzero, Real.sqrt_sq_eq_abs]; exact henv x hx)
    (by simpa only [hzero] using hI)
  simp only [mul_zero, rpow_zero, one_mul, hzero] at hIs hX
  have hratio : ∀ x, 0 ≤ x → (√(Er x / Es x) * h x) ^ 2 ≤ exp c ^ 2 * h x ^ 2 := by
    intro x hx
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (D.rs x hx) 2)
      (sq_nonneg _)
  have hmeas : Measurable fun x => (√(Er x / Es x) * h x) ^ 2 * gw as x := by
    have h1 : Measurable Er := D.Erc.measurable
    have h2 : Measurable Es := D.Esc.measurable
    have h3 : Measurable (gw as) := (continuous_gw as).measurable
    fun_prop
  have hdom : IntegrableOn (fun x => exp c ^ 2 * (h x ^ 2 * gw as x)) (Ioi 0) :=
    hIs.const_mul _
  have hint : IntegrableOn (fun x => (√(Er x / Es x) * h x) ^ 2 * gw as x) (Ioi 0) := by
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    have := mul_le_mul_of_nonneg_right (hratio x (le_of_lt hx)) (gw_pos as x).le
    linarith
  refine ⟨fun x => ?_, hint, ?_⟩
  · have hs0 := D.Es0 x
    rw [← mul_assoc, ← Real.sqrt_mul hs0.le, mul_div_cancel₀ _ hs0.ne']
  · have hle : ∫ x in Ioi 0, (√(Er x / Es x) * h x) ^ 2 * gw as x ≤
        exp c ^ 2 * ∫ x in Ioi 0, h x ^ 2 * gw as x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint hdom measurableSet_Ioi fun x hx => ?_
      have := mul_le_mul_of_nonneg_right (hratio x (le_of_lt hx)) (gw_pos as x).le
      linarith
    calc √(∫ x in Ioi 0, (√(Er x / Es x) * h x) ^ 2 * gw as x)
        ≤ √(exp c ^ 2 * ∫ x in Ioi 0, h x ^ 2 * gw as x) := Real.sqrt_le_sqrt hle
      _ = exp c * √(∫ x in Ioi 0, h x ^ 2 * gw as x) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
      _ ≤ exp c * (C₀ * √(∫ x in Ioi 0, h x ^ 2 * gw ar x) +
            C₁ * (1 + as) ^ k₁ * A₀ * Ps ^ (-H)) :=
          mul_le_mul_of_nonneg_left hX (exp_pos _).le

/-- The observation strip `I_K = {x ≥ 0 : |c₀ + P(x − 1)| ≤ K log P}`. -/
def obsStrip (P Ko : ℝ) : Set ℝ := {x | 0 ≤ x ∧ |innerC0 + P * (x - 1)| ≤ Ko * log P}

set_option maxHeartbeats 4000000 in
/-- **Lemma `ct17:transfer` (c), the observation, for the constructed family**: with
`K' = 4K + 3|c₀| + 1`, `I_{K,s} ⊂ I_{K',r}` (so the strip supremum transfers), and if
`‖√E_rY_u‖_{X_r} ≤ W` then
`a_s^{−1/4}‖√E_sY_u‖_{X_s} ≤ e^{900(1 + P_s)|b_r − b_s|}[C₀a_r^{−1/4}W + C₁(1 + a_s)^{k₁}A₀P_s^{−H}]`;
hence `‖Y‖_{Y_{0,s}^K} ≤ e^{900(1 + P_s)|b_r − b_s|}[C_*(S + a_r^{−1/4}W) + C₁(1 + a_s)^{k₁}A₀P_s^{−H}]`
whenever `S` bounds the strip supremum over `I_{K',r}` (`C_* = max(C₀, 1)`). -/
theorem ct17_obs_family (hF : ColdFamily K K') {M m H Ko : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hH : 0 ≤ H) (hKo : 0 ≤ Ko) :
    ∃ C₀ C₁ k₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧ ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr → |log βr - log βs| ≤ 1 / 10 →
      ∀ {A₀ S W : ℝ} {yu yv : ℝ → ℝ}, 0 < A₀ → Measurable yu →
        (∀ x, 0 ≤ x → |yu x| ≤ A₀ * Pstar (famA K K' ν βr) ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => profE K K' βr ν (mZero K K' βr ν) x * yu x ^ 2 *
          gw (famA K K' ν βr) x) (Ioi 0) →
        √(∫ x in Ioi 0, profE K K' βr ν (mZero K K' βr ν) x * yu x ^ 2 *
          gw (famA K K' ν βr) x) ≤ W →
        (∀ x ∈ obsStrip (Pstar (famA K K' ν βr)) (4 * Ko + 3 * |innerC0| + 1),
          |yu x| + |yv x| ≤ S) →
        (∀ x ∈ obsStrip (Pstar (famA K K' ν βs)) Ko, |yu x| + |yv x| ≤ S) ∧
        IntegrableOn (fun x => profE K K' βs ν (mZero K K' βs ν) x * yu x ^ 2 *
          gw (famA K K' ν βs) x) (Ioi 0) ∧
        famA K K' ν βs ^ (-(1 : ℝ) / 4) *
            √(∫ x in Ioi 0, profE K K' βs ν (mZero K K' βs ν) x * yu x ^ 2 *
              gw (famA K K' ν βs) x) ≤
          exp (900 * (1 + Pstar (famA K K' ν βs)) * |log βr - log βs|) *
            (C₀ * (famA K K' ν βr ^ (-(1 : ℝ) / 4) * W) +
              C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H)) := by
  obtain ⟨C₀, C₁, k₁, h0, h1, hk, Tr⟩ := gauss_transfer_lin (R := 2) (M := M + 1) (m := m)
    (q := 0) (H := H) (cP := 4) (k := 2) (by norm_num) (by linarith) hm le_rfl hH (by norm_num)
    (by norm_num)
  obtain ⟨β₁, hP⟩ := ct17_pair hF
  refine ⟨2 * C₀, 120 * C₁, k₁ + 2, by positivity, by positivity, by linarith, β₁,
    fun ν hν1 hν2 βs βr hs hr hb A₀ S W yu yv hA hyu henv hI hW hS => ?_⟩
  have D := hP ν hν1 hν2 βs βr hs hr hb
  set as := famA K K' ν βs with has
  set ar := famA K K' ν βr with har
  set Ps := Pstar as with hPsd
  set Pr := Pstar ar with hPrd
  set Es := profE K K' βs ν (mZero K K' βs ν) with hEs
  set Er := profE K K' βr ν (mZero K K' βr ν) with hEr
  set c := 900 * (1 + Ps) * |log βr - log βs| with hc
  have hPs0 : 0 < Ps := by linarith [D.Ps1]
  have hPr0 : 0 < Pr := by linarith [D.Pr1]
  have has0 : 0 < as := by linarith [D.as2]
  have har0 : 0 < ar := by linarith [D.ar2]
  refine ⟨?_, ?_⟩
  · -- the strip inclusion
    rintro x ⟨hx0, hx⟩
    apply hS
    refine ⟨hx0, ?_⟩
    have hρ0 : 0 ≤ Pr / Ps := by positivity
    have hρ2 : Pr / Ps ≤ 2 := by rw [div_le_iff₀ hPs0]; linarith [D.hPrs]
    have hsi := strip_inclusion (c0 := innerC0) hρ0 hρ2 hKo hx D.hlsr D.lr1
    have e : innerC0 + Pr * (x - 1) = innerC0 + Pr / Ps * (innerC0 + Ps * (x - 1) - innerC0) := by
      field_simp; ring
    rw [e]; exact hsi
  -- the transfer of `√E_r y_u`
  set gu : ℝ → ℝ := fun x => √(Er x) * yu x with hgu
  have hgu2 : ∀ x, gu x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2 = Er x * yu x ^ 2 := by
    intro x; simp only [hgu]; rw [mul_pow, Real.sq_sqrt (D.Er0 x).le]; ring
  have hguM : Measurable gu := (D.Erc.measurable.sqrt).mul hyu
  have hA' : 0 < 120 * ar ^ 2 * A₀ := by positivity
  have henv' : ∀ x, 0 ≤ x → √(gu x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) ≤
      120 * ar ^ 2 * A₀ * Pr ^ (M + 1) * (1 + x) ^ m := by
    intro x hx
    rw [hgu2, Real.sqrt_mul (D.Er0 x).le, Real.sqrt_sq_eq_abs]
    have h1 : √(Er x) ≤ 120 * ar ^ 2 * Pr := by
      rw [show 120 * ar ^ 2 * Pr = √((120 * ar ^ 2 * Pr) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (D.Erb x hx)
    have h2 := henv x hx
    have e : Pr ^ (M + 1) = Pr ^ M * Pr := by rw [rpow_add hPr0, rpow_one]
    rw [e]
    calc √(Er x) * |yu x| ≤ (120 * ar ^ 2 * Pr) * (A₀ * Pr ^ M * (1 + x) ^ m) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 120 * ar ^ 2 * A₀ * (Pr ^ M * Pr) * (1 + x) ^ m := by ring
  have hI' : IntegrableOn (fun x => (gu x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw ar x)
      (Ioi 0) := by
    refine hI.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only; rw [hgu2]
  obtain ⟨hIs, hX⟩ := Tr (gu := gu) (gv := fun _ => 0) (by linarith [D.as2]) D.had D.Ps1 hPr0
    (by rw [div_le_iff₀ hPs0]; linarith [D.hPrs]) D.Ps_scale hA' hguM measurable_const henv' hI'
  simp only [mul_zero, rpow_zero, one_mul] at hIs hX
  have hIs' : IntegrableOn (fun x => Er x * yu x ^ 2 * gw as x) (Ioi 0) := by
    refine hIs.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only; rw [hgu2]
  have hXr : ∫ x in Ioi 0, (gu x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw ar x =
      ∫ x in Ioi 0, Er x * yu x ^ 2 * gw ar x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only; rw [hgu2]
  have hXs : ∫ x in Ioi 0, (gu x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw as x =
      ∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only; rw [hgu2]
  rw [hXr, hXs] at hX
  -- the weight `E_s ≤ e^{2c}E_r`
  have hEsr : ∀ x, 0 ≤ x → Es x ≤ exp c ^ 2 * Er x := by
    intro x hx
    have h1 := D.sr x hx
    have h2 : Es x / Er x ≤ exp c ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (div_nonneg (D.Es0 x).le (D.Er0 x).le)] at h3
    rwa [div_le_iff₀ (D.Er0 x)] at h2
  have hmeas : Measurable fun x => Es x * yu x ^ 2 * gw as x := by
    have h1 : Measurable Es := D.Esc.measurable
    have h3 : Measurable (gw as) := (continuous_gw as).measurable
    fun_prop
  have hdom : IntegrableOn (fun x => exp c ^ 2 * (Er x * yu x ^ 2 * gw as x)) (Ioi 0) :=
    hIs'.const_mul _
  have hpt : ∀ x, 0 ≤ x → Es x * yu x ^ 2 * gw as x ≤ exp c ^ 2 * (Er x * yu x ^ 2 * gw as x) := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (hEsr x hx) (sq_nonneg (yu x))
    have h2 := mul_le_mul_of_nonneg_right h1 (gw_pos as x).le
    linarith
  have hint : IntegrableOn (fun x => Es x * yu x ^ 2 * gw as x) (Ioi 0) := by
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (D.Es0 x).le (sq_nonneg _))
      (gw_pos _ _).le)]
    exact hpt x (le_of_lt hx)
  refine ⟨hint, ?_⟩
  have hle : ∫ x in Ioi 0, Es x * yu x ^ 2 * gw as x ≤
      exp c ^ 2 * ∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint hdom measurableSet_Ioi fun x hx => hpt x (le_of_lt hx)
  have hroot : √(∫ x in Ioi 0, Es x * yu x ^ 2 * gw as x) ≤
      exp c * √(∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x) := by
    calc √(∫ x in Ioi 0, Es x * yu x ^ 2 * gw as x)
        ≤ √(exp c ^ 2 * ∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x) := Real.sqrt_le_sqrt hle
      _ = exp c * √(∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
  -- the quarter powers
  have hq1 : as ^ (-(1 : ℝ) / 4) ≤ 2 * ar ^ (-(1 : ℝ) / 4) :=
    quarter_power_ratio has0 har0 (by have := (abs_le.mp D.had).1; linarith [D.as2])
  have hq2 : as ^ (-(1 : ℝ) / 4) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [D.as2]) (by norm_num)
  have hq0 : 0 ≤ as ^ (-(1 : ℝ) / 4) := rpow_nonneg has0.le _
  have hW0 : 0 ≤ W := le_trans (Real.sqrt_nonneg _) hW
  -- `a_r² ≤ (1 + a_s)²`
  have har2 : ar ^ 2 ≤ (1 + as) ^ 2 := by
    have := (abs_le.mp D.had).1
    exact pow_le_pow_left₀ har0.le (by linarith) 2
  have hpow : (1 + as) ^ k₁ * ar ^ 2 ≤ (1 + as) ^ (k₁ + 2) := by
    rw [rpow_add (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    exact mul_le_mul_of_nonneg_left har2 (by positivity)
  set R1 := C₁ * (1 + as) ^ k₁ * (120 * ar ^ 2 * A₀) * Ps ^ (-H) with hR1
  have hR1le : R1 ≤ 120 * C₁ * (1 + as) ^ (k₁ + 2) * A₀ * Ps ^ (-H) := by
    have hPH : 0 ≤ Ps ^ (-H) := by positivity
    calc R1 = 120 * C₁ * ((1 + as) ^ k₁ * ar ^ 2) * A₀ * Ps ^ (-H) := by rw [hR1]; ring
      _ ≤ 120 * C₁ * (1 + as) ^ (k₁ + 2) * A₀ * Ps ^ (-H) := by
          apply mul_le_mul_of_nonneg_right _ hPH
          apply mul_le_mul_of_nonneg_right _ hA.le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hR10 : 0 ≤ R1 := by positivity
  have hXW : √(∫ x in Ioi 0, Er x * yu x ^ 2 * gw as x) ≤ C₀ * W + R1 := by
    refine hX.trans ?_
    have := mul_le_mul_of_nonneg_left hW h0
    linarith
  have hc0 : 0 ≤ exp c := (exp_pos c).le
  calc as ^ (-(1 : ℝ) / 4) * √(∫ x in Ioi 0, Es x * yu x ^ 2 * gw as x)
      ≤ as ^ (-(1 : ℝ) / 4) * (exp c * (C₀ * W + R1)) :=
        mul_le_mul_of_nonneg_left (hroot.trans (mul_le_mul_of_nonneg_left hXW hc0)) hq0
    _ = exp c * (as ^ (-(1 : ℝ) / 4) * (C₀ * W) + as ^ (-(1 : ℝ) / 4) * R1) := by ring
    _ ≤ exp c * (2 * C₀ * (ar ^ (-(1 : ℝ) / 4) * W) +
          120 * C₁ * (1 + as) ^ (k₁ + 2) * A₀ * Ps ^ (-H)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        apply add_le_add
        · calc as ^ (-(1 : ℝ) / 4) * (C₀ * W) ≤ (2 * ar ^ (-(1 : ℝ) / 4)) * (C₀ * W) :=
                mul_le_mul_of_nonneg_right hq1 (by positivity)
            _ = 2 * C₀ * (ar ^ (-(1 : ℝ) / 4) * W) := by ring
        · calc as ^ (-(1 : ℝ) / 4) * R1 ≤ 1 * R1 := mul_le_mul_of_nonneg_right hq2 hR10
            _ ≤ _ := by linarith

/-- **Lemma `ct17:transfer` (c), in norm form**: with `‖Y‖_{Y_0^K} = sup_{I_K}|Y| + a^{−1/4}‖√EY_u‖_X`
bounded on the `r` side by `S + a_r^{−1/4}W` (`S` bounding `|Y|` on `I_{K',r}`, `W` bounding
`‖√E_rY_u‖_{X_r}`), the `s`-side strip bound is `S` and
`S + a_s^{−1/4}‖√E_sY_u‖_{X_s} ≤ e^{900(1 + P_s)|b_r − b_s|}[C_*(S + a_r^{−1/4}W) + C₁(1 + a_s)^{k₁}A₀P_s^{−H}]`. -/
theorem ct17_obs_norm_family (hF : ColdFamily K K') {M m H Ko : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hH : 0 ≤ H) (hKo : 0 ≤ Ko) :
    ∃ Cs C₁ k₁ : ℝ, 0 ≤ Cs ∧ 0 ≤ C₁ ∧ 0 ≤ k₁ ∧ ∃ β₁ : ℝ, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ βs βr, β₁ ≤ βs → β₁ ≤ βr → |log βr - log βs| ≤ 1 / 10 →
      ∀ {A₀ S W : ℝ} {yu yv : ℝ → ℝ}, 0 < A₀ → Measurable yu →
        (∀ x, 0 ≤ x → |yu x| ≤ A₀ * Pstar (famA K K' ν βr) ^ M * (1 + x) ^ m) →
        IntegrableOn (fun x => profE K K' βr ν (mZero K K' βr ν) x * yu x ^ 2 *
          gw (famA K K' ν βr) x) (Ioi 0) →
        √(∫ x in Ioi 0, profE K K' βr ν (mZero K K' βr ν) x * yu x ^ 2 *
          gw (famA K K' ν βr) x) ≤ W →
        (∀ x ∈ obsStrip (Pstar (famA K K' ν βr)) (4 * Ko + 3 * |innerC0| + 1),
          |yu x| + |yv x| ≤ S) →
        0 ≤ S →
        (∀ x ∈ obsStrip (Pstar (famA K K' ν βs)) Ko, |yu x| + |yv x| ≤ S) ∧
        S + famA K K' ν βs ^ (-(1 : ℝ) / 4) *
            √(∫ x in Ioi 0, profE K K' βs ν (mZero K K' βs ν) x * yu x ^ 2 *
              gw (famA K K' ν βs) x) ≤
          exp (900 * (1 + Pstar (famA K K' ν βs)) * |log βr - log βs|) *
            (Cs * (S + famA K K' ν βr ^ (-(1 : ℝ) / 4) * W) +
              C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H)) := by
  obtain ⟨C₀, C₁, k₁, h0, h1, hk, β₁, T⟩ := ct17_obs_family hF hM hm hH hKo
  obtain ⟨β₂, hP⟩ := ct17_pair hF
  refine ⟨C₀ + 1, C₁, k₁, by positivity, h1, hk, max β₁ β₂,
    fun ν hν1 hν2 βs βr hs hr hb A₀ S W yu yv hA hyu henv hI hW hS hS0 => ?_⟩
  have D := hP ν hν1 hν2 βs βr (le_of_max_le_right hs) (le_of_max_le_right hr) hb
  obtain ⟨hstrip, -, hb'⟩ := T ν hν1 hν2 βs βr (le_of_max_le_left hs) (le_of_max_le_left hr) hb
    hA hyu henv hI hW hS
  refine ⟨hstrip, ?_⟩
  have hPs0 : 0 ≤ Pstar (famA K K' ν βs) := by linarith [D.Ps1]
  have hc1 : 1 ≤ exp (900 * (1 + Pstar (famA K K' ν βs)) * |log βr - log βs|) :=
    one_le_exp (by positivity)
  set E := exp (900 * (1 + Pstar (famA K K' ν βs)) * |log βr - log βs|) with hE
  set q := famA K K' ν βr ^ (-(1 : ℝ) / 4) * W with hq
  set R := C₁ * (1 + famA K K' ν βs) ^ k₁ * A₀ * Pstar (famA K K' ν βs) ^ (-H) with hR
  have hW0 : 0 ≤ W := le_trans (Real.sqrt_nonneg _) hW
  have har0 : 0 ≤ famA K K' ν βr := by linarith [D.ar2]
  have has0 : 0 ≤ 1 + famA K K' ν βs := by linarith [D.as2]
  have hq0 : 0 ≤ q := mul_nonneg (rpow_nonneg har0 _) hW0
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Pstar (famA K K' ν βs) ^ (-H) := rpow_nonneg hPs0 _
    have : 0 ≤ (1 + famA K K' ν βs) ^ k₁ := rpow_nonneg has0 _
    positivity
  have hE0 : 0 ≤ E := by linarith
  have h2 : S ≤ E * S := le_mul_of_one_le_left hS0 hc1
  have h3 : S + C₀ * q + R ≤ (C₀ + 1) * (S + q) + R := by nlinarith
  calc S + famA K K' ν βs ^ (-(1 : ℝ) / 4) *
        √(∫ x in Ioi 0, profE K K' βs ν (mZero K K' βs ν) x * yu x ^ 2 * gw (famA K K' ν βs) x)
      ≤ E * S + E * (C₀ * q + R) := add_le_add h2 hb'
    _ = E * (S + C₀ * q + R) := by ring
    _ ≤ E * ((C₀ + 1) * (S + q) + R) := mul_le_mul_of_nonneg_left h3 hE0

end ThermoBlowup
