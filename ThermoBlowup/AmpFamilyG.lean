/-
Copyright (c) 2026. All rights reserved.

# Lemma `ampv4:family` for the constructed family: `𝓛F_a = 2aF_a + 2μF₀`, `𝓛Ṡ = -ȧF_a - μ̇F₀`

* `steady_profile_family`: for all large `β`, the profile `(f, w)` at the matching zero is a
  classical steady profile (`SteadyProfile`): the steady equations on `[0, ∞)`, `f'(0) = w'(0) = 0`,
  and polynomial growth of `f, f', w, w', e^w`.
* `ampv4_family_column`: for all large `β₀` and every coupled profile realizing `(e^w, e^wf, μ)`,
  the derivative `Ṡ = ∂_β(f, w)` lies in `D(𝓛)` and `𝓛Ṡ = -a'F_a - μ'F₀`, `𝓛F_a = 2aF_a + 2μF₀`;
  hence `G = β₀Ṡ + (β₀a'/(2a))F_a` satisfies `𝓛G = γF₀` with `γ = β₀(μa'/a - μ')`,
  `|γ| ≤ 6μ` (the bounds `9/5 ≤ βa' ≤ 11/5`, `|βμ'| ≤ 5μ` of `cutv3:global-C1`).
-/
import ThermoBlowup.AmpDeriv
import ThermoBlowup.FluxFamily
import ThermoBlowup.FaFamily
import ThermoBlowup.FuelResidue

open MeasureTheory Set Filter Topology Metric Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- A function with a polynomially bounded derivative on `[0, ∞)` is polynomially bounded. -/
lemma polyBdd_of_deriv {g g' : ℝ → ℝ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hd : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t) (hb : ∀ t, 0 ≤ t → |g' t| ≤ C * (1 + t) ^ k) :
    PolyBdd g := by
  refine ⟨|g 0| + C, k + 1, fun x hx => ?_⟩
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (a := 0) (b := x)
    (C := C * (1 + x) ^ k) (fun t ht => (hd t ht.1).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hb t ht.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) k) hC)) x
      ⟨hx.le, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero] at hmv
  have h1 : (1 : ℝ) ≤ (1 + x) ^ (k + 1) := one_le_pow₀ (by linarith)
  have h2 : C * (1 + x) ^ k * x ≤ C * (1 + x) ^ (k + 1) := by
    rw [pow_succ]
    have : x ≤ 1 + x := by linarith
    have hp : 0 ≤ C * (1 + x) ^ k := by positivity
    nlinarith
  have h3 : |g x| ≤ |g 0| + C * (1 + x) ^ k * x := by
    have := abs_sub_abs_le_abs_sub (g x) (g 0)
    linarith
  have h4 : |g 0| ≤ |g 0| * (1 + x) ^ (k + 1) := le_mul_of_one_le_right (abs_nonneg _) h1
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The constructed profile is a classical steady profile** for all large `β`. -/
theorem steady_profile_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν (asmF K K' β ν (mZero K K' β ν))
        (asmF' K K' β ν (mZero K K' β ν)) (asmW K K' β ν (mZero K K' β ν))
        (asmW' K K' β ν (mZero K K' β ν)) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  obtain ⟨βU, hU⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨CF, -, βF, hFa⟩ := Fa_family hF
  refine ⟨max (max βZ βA) (max βN (max βU βF)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβZ, hβA⟩, hβN, hβU, hβF⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hA β hβA ν hν _ hy hy0
  obtain ⟨hfp0, hwp0⟩ := hN β hβN ν hν
  obtain ⟨-, -, KE, hEK, hcn, -⟩ := hU β hβU ν hν
  obtain ⟨hpt, -, -⟩ := hFa β hβF ν hν
  have hode := Fa.ode
  -- the polynomial bounds of `f`, `f'`
  obtain ⟨Cg, kg, hg⟩ := hcn.growth
  have pf : PolyBdd (asmF K K' β ν (mZero K K' β ν)) := ⟨Cg, kg, fun x hx => (hg x hx).1⟩
  have pf' : PolyBdd (asmF' K K' β ν (mZero K K' β ν)) := ⟨Cg, kg, fun x hx => (hg x hx).2.1⟩
  have pE : PolyBdd (fun x => Real.exp (asmW K K' β ν (mZero K K' β ν) x)) := by
    refine ⟨|KE|, 0, fun x hx => ?_⟩
    have h := hEK x
    unfold profE at h
    rw [max_eq_left hx.le] at h
    rw [abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
    exact h.trans (le_abs_self _)
  -- the derivative `w'`
  have hw'c : ContinuousOn (asmW' K K' β ν (mZero K K' β ν)) (Icc 0 1) := fun x hx =>
    (hode x hx.1).2.2.2.continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hw'c
  set P := Pstar (mZero K K' β ν).2.2.2.1 with hPdef
  have hP0 : 0 ≤ P := (Pstar_pos (by linarith [Fa.ha])).le
  have hw'b : ∀ t, 0 ≤ t → |asmW' K K' β ν (mZero K K' β ν) t| ≤
      (|B₁| + 30 * P + 2) * (1 + t) ^ 1 := by
    intro t ht
    rw [pow_one]
    rcases le_or_gt t 1 with h1 | h1
    · have := hB₁ t ⟨ht, h1⟩
      rw [Real.norm_eq_abs] at this
      have : |B₁| ≤ (|B₁| + 30 * P + 2) * (1 + t) := by nlinarith [abs_nonneg B₁]
      linarith [le_abs_self B₁]
    · have h2 := (hpt t ht).2
      have ht0 : 0 < t := by linarith
      have h3 : t * |asmW' K K' β ν (mZero K K' β ν) t| ≤ 30 * P * (1 + t) + 2 := by
        have e1 : t * |asmW' K K' β ν (mZero K K' β ν) t| =
            |t * asmW' K K' β ν (mZero K K' β ν) t| := by rw [abs_mul, abs_of_pos ht0]
        have e2 : |t * asmW' K K' β ν (mZero K K' β ν) t| ≤
            |t * asmW' K K' β ν (mZero K K' β ν) t + 2| + 2 := by
          calc |t * asmW' K K' β ν (mZero K K' β ν) t| =
              |(t * asmW' K K' β ν (mZero K K' β ν) t + 2) - 2| := by congr 1; ring
            _ ≤ |t * asmW' K K' β ν (mZero K K' β ν) t + 2| + |(2 : ℝ)| := abs_sub _ _
            _ = |t * asmW' K K' β ν (mZero K K' β ν) t + 2| + 2 := by norm_num
        rw [e1]
        linarith
      have h4 : |asmW' K K' β ν (mZero K K' β ν) t| ≤ t * |asmW' K K' β ν (mZero K K' β ν) t| :=
        le_mul_of_one_le_left (abs_nonneg _) h1.le
      nlinarith [abs_nonneg B₁]
  have pw' : PolyBdd (asmW' K K' β ν (mZero K K' β ν)) :=
    ⟨|B₁| + 30 * P + 2, 1, fun x hx => hw'b x hx.le⟩
  have pw : PolyBdd (asmW K K' β ν (mZero K K' β ν)) :=
    polyBdd_of_deriv (by positivity) (fun t ht => (hode t ht).2.2.1) hw'b
  exact ⟨hode, hfp0, hwp0, pf, pf', pw, pw', pE⟩

end ThermoBlowup

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `4ae^a` is monotone on `[0, ∞)`. -/
lemma four_a_exp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    4 * a * Real.exp a ≤ 4 * b * Real.exp b :=
  mul_le_mul (by linarith) (Real.exp_le_exp.mpr hab) (Real.exp_pos _).le (by linarith)

/-- From `|bd| ≤ K` and `b ≥ β₀/2 > 0`: `|d| ≤ 2K/β₀`. -/
lemma abs_le_of_mul_le' {b β₀ d K : ℝ} (hβ₀ : 0 < β₀) (hb : β₀ / 2 ≤ b) (h : |b * d| ≤ K) :
    |d| ≤ 2 * K / β₀ := by
  have hb0 : 0 < b := by linarith
  rw [abs_mul, abs_of_pos hb0] at h
  rw [le_div_iff₀ hβ₀]
  nlinarith [abs_nonneg d]

set_option maxHeartbeats 16000000 in
/-- **Lemma `ampv4:family` for the constructed family**: for all large `β₀`, the parameter
derivative `Ṡ = ∂_β(f, w)(β₀)` lies in the domain of the coupled operator of every coupled profile
realizing `(e^w, e^wf, μ)` at `β₀`, with `𝓛Ṡ = -a'F_a - μ'F₀` and `𝓛F_a = 2aF_a + 2μF₀`;
`9/5 ≤ β₀a' ≤ 11/5` and `|β₀μ'| ≤ 5μ`. -/
theorem ampv4_family_column (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁,
      ∃ (ha : 0 < famA K K' ν β₀)
        (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν))),
        3 ≤ famA K K' ν β₀ ∧ 0 < famMu K K' ν β₀ ∧
        9 / 5 ≤ β₀ * deriv (famA K K' ν) β₀ ∧ β₀ * deriv (famA K K' ν) β₀ ≤ 11 / 5 ∧
        |β₀ * deriv (famMu K K' ν) β₀| ≤ 5 * famMu K K' ν β₀ ∧
        ∀ P : CoupledProfile, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
          (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
          P.μ = famMu K K' ν β₀ →
          ∃ (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (hD : (hfd.toLp _, hwd.toLp _) ∈ (ouDomain ha).prod (ouDomain ha)),
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) ⟨_, hD⟩ =
              -(((deriv (famA K K' ν) β₀ : ℝ) : ℂ) • (hS.cnFaU.toH ha, hS.cnFaV.toH ha)) -
                ((deriv (famMu K K' ν) β₀ : ℝ) : ℂ) • (hS.cnF.toH ha, 0) ∧
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
                  Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩ =
              (2 * famA K K' ν β₀ : ℂ) • (hS.cnFaU.toH ha, hS.cnFaV.toH ha) +
                (2 * famMu K K' ν β₀ : ℂ) • (hS.cnF.toH ha, 0) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βS, hSt⟩ := steady_profile_family hF
  obtain ⟨βP, hβP0, hP⟩ := fam_point hF
  obtain ⟨βW, hW⟩ := param_functions hF
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  obtain ⟨βw, -, hw'd⟩ := flux_w_param_deriv hF
  obtain ⟨CF, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βU, hU⟩ := fuelcommonv4_family_uniform hF
  set βs := max (max (max βS βP) (max βW βf)) (max (max βw βF) βU) with hβs
  refine ⟨2 * βs + 2, fun β₀ hβ₀ => ?_⟩
  have hβs0 : βP ≤ βs := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβ₀0 : 0 < β₀ := by linarith
  have hball : ∀ b ∈ ball β₀ (β₀ / 2), βs ≤ b ∧ β₀ / 2 ≤ b ∧ b ≤ 2 * β₀ := by
    intro b hb
    rw [mem_ball, Real.dist_eq, abs_lt] at hb
    refine ⟨by linarith, by linarith, by linarith⟩
  have hge : ∀ b, βs ≤ b → βS ≤ b ∧ βP ≤ b ∧ βW ≤ b ∧ βF ≤ b ∧ βU ≤ b := by
    intro b hb
    simp only [hβs, max_le_iff] at hb
    exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2.1, hb.2.1.2, hb.2.2⟩
  have hβ₀s : βs ≤ β₀ := by linarith
  obtain ⟨hgS, hgP, hgW, hgF, hgU⟩ := hge β₀ hβ₀s
  have hS₀ := hSt β₀ hgS ν hνI
  obtain ⟨ha5, ha3, hAd₀, hAl, hAu, hMd₀, hMb, hM0, hM6, hR, hFd, hFb, hRb, hPs0, hPs, -, -,
    -, -⟩ := hP β₀ hgP ν hνI
  have ha0 : 0 < famA K K' ν β₀ := by linarith
  refine ⟨ha0, hS₀, by linarith, hM0, hAl, hAu, hMb, fun P hPE hPF hPμ => ?_⟩
  have hPE' : ∀ x, 0 < x → P.E x = Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) := by
    intro x hx; rw [hPE]; unfold profE; rw [max_eq_left hx.le]
  have hPF' : ∀ x, 0 < x → P.F x = Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) *
      asmF K K' β₀ ν (mZero K K' β₀ ν) x := by
    intro x hx; rw [hPF]; unfold profE; rw [max_eq_left hx.le]
  -- the envelope constants
  set Amax := 3 * Real.log (2 * β₀) with hAmax
  set Pmax := 4 * Amax * Real.exp Amax with hPmax
  set Q := 9 / 4 + Pmax with hQ
  obtain ⟨-, -, KE, hEK, -⟩ := hU β₀ hgU ν hνI
  have hAm0 : 0 ≤ Amax := by
    have : 1 ≤ 2 * β₀ := by linarith
    have := Real.log_nonneg this
    rw [hAmax]; positivity
  have hPm0 : 0 ≤ Pmax := by rw [hPmax]; positivity
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hC0 := innerC0_bounds
  set C := (Pmax + 4) + 30 * Pmax + (30 * Pmax + 2) + 20000 * Q * (Pmax + 4) / β₀ +
    400 * Q / β₀ + ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ + |KE| +
    22 / (5 * β₀) + 10 ^ 6 * Amax ^ 6 / β₀ with hCdef
  have t1 : 0 ≤ 20000 * Q * (Pmax + 4) / β₀ := by positivity
  have t2 : 0 ≤ 400 * Q / β₀ := by positivity
  have t3 : 0 ≤ ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ := by positivity
  have t4 : 0 ≤ 22 / (5 * β₀) := by positivity
  have t5 : 0 ≤ 10 ^ 6 * Amax ^ 6 / β₀ := by positivity
  have t6 := abs_nonneg KE
  have hCnn : 0 ≤ C := by rw [hCdef]; positivity
  -- uniform facts on the ball
  have hfacts : ∀ b ∈ ball β₀ (β₀ / 2), ∀ x, 0 < x →
      famA K K' ν b ≤ Amax ∧ 0 ≤ famA K K' ν b ∧ Pstar (famA K K' ν b) ≤ Pmax ∧
      1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)| ≤ Q * (1 + x) := by
    intro b hb x hx
    obtain ⟨hbs, hb2, hb2'⟩ := hball b hb
    obtain ⟨-, hgPb, -, -, -⟩ := hge b hbs
    obtain ⟨ha5b, ha3b, -, -, -, -, -, -, -, -, -, -, -, hPs0b, hPsb, -, -, -, -⟩ :=
      hP b hgPb ν hνI
    have hb0 : 0 < b := by linarith
    have hlog : Real.log b ≤ Real.log (2 * β₀) := Real.log_le_log hb0 hb2'
    have hA : famA K K' ν b ≤ Amax := by rw [hAmax]; linarith
    have hA0 : 0 ≤ famA K K' ν b := by linarith
    have hPb : Pstar (famA K K' ν b) ≤ Pmax := hPsb.trans (four_a_exp_mono hA0 hA)
    refine ⟨hA, hA0, hPb, ?_⟩
    have h1 : |innerC0 + Pstar (famA K K' ν b) * (x - 1)| ≤ 5 / 4 + Pmax * (1 + x) := by
      have hx1 : |x - 1| ≤ 1 + x := by rw [abs_le]; constructor <;> linarith
      have hc : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [hC0.1, hC0.2]
      calc |innerC0 + Pstar (famA K K' ν b) * (x - 1)| ≤
            |innerC0| + |Pstar (famA K K' ν b) * (x - 1)| := abs_add_le _ _
        _ ≤ 5 / 4 + Pmax * (1 + x) := by
            rw [abs_mul, abs_of_pos hPs0b]
            exact add_le_add hc (mul_le_mul hPb hx1 (abs_nonneg _) hPm0)
    rw [hQ]; nlinarith
  -- the remaining thresholds at `β₀`
  have hβf : βf ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hβ₀s
  have hβw : βw ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hβ₀s
  have hδ : 0 < β₀ / 2 := by positivity
  have hb₀ : β₀ ∈ ball β₀ (β₀ / 2) := mem_ball_self hδ
  -- the envelope
  have henv : ∀ x, 0 < x → ∀ b ∈ ball β₀ (β₀ / 2),
      |asmF K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |x * asmF' K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |x * asmW' K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b| ≤ C * (1 + x) ^ 2 ∧
      |deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) b| ≤ C * (1 + x) ^ 2 ∧
      |ν * deriv (fun β => profR K K' ν β x) b| ≤ C * (1 + x) ^ 2 := by
    intro x hx b hb
    obtain ⟨hbs, hb2, -⟩ := hball b hb
    obtain ⟨-, hgPb, hgWb, hgFb, -⟩ := hge b hbs
    obtain ⟨hA, hA0, hPb, hζ⟩ := hfacts b hb x hx
    obtain ⟨-, -, -, -, -, -, -, -, -, hRb, hFdb, hFbb, hRbb, hPs0b, hPsb, -, -, -, -⟩ :=
      hP b hgPb ν hνI
    obtain ⟨hpt, -, -⟩ := hFa b hgFb ν hνI
    obtain ⟨wd', fd', rd', hwd', -, -, hbw, -, -⟩ := hW b hgWb ν hνI x hx.le
    have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
    have hx2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
    have h4e : 4 * famA K K' ν b * Real.exp (famA K K' ν b) ≤ Pmax :=
      four_a_exp_mono hA0 hA
    obtain ⟨hf0, hfle⟩ := hFbb x hx.le
    have hfle' : profF K K' ν b x ≤ (Pmax + 4) * (1 + x) := by nlinarith
    obtain ⟨hr0, hrle⟩ := hRbb x hx.le
    have hrle' : profR K K' ν b x ≤ Real.exp (2 * Amax) * ((Pmax + 4) * (1 + x)) := by
      refine hrle.trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by nlinarith)
        (by positivity) (by positivity))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the fuel
      show |profF K K' ν b x| ≤ C * (1 + x) ^ 2
      rw [abs_of_pos hf0]
      calc profF K K' ν b x ≤ (Pmax + 4) * (1 + x) ^ 2 :=
            hfle'.trans (mul_le_mul_of_nonneg_left hx2 (by positivity))
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
    · -- `xf'`
      calc |x * asmF' K K' b ν (mZero K K' b ν) x| ≤ 30 * Pstar (famA K K' ν b) * (1 + x) :=
            (hpt x hx.le).1
        _ ≤ 30 * Pmax * (1 + x) ^ 2 := by gcongr
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
    · -- `xw'`
      have h1 : |x * asmW' K K' b ν (mZero K K' b ν) x + 2| ≤
          30 * Pstar (famA K K' ν b) * (1 + x) := (hpt x hx.le).2
      have h2 : |x * asmW' K K' b ν (mZero K K' b ν) x| ≤
          |x * asmW' K K' b ν (mZero K K' b ν) x + 2| + 2 := by
        calc |x * asmW' K K' b ν (mZero K K' b ν) x| =
            |(x * asmW' K K' b ν (mZero K K' b ν) x + 2) - 2| := by congr 1; ring
          _ ≤ |x * asmW' K K' b ν (mZero K K' b ν) x + 2| + |(2 : ℝ)| := abs_sub _ _
          _ = _ := by norm_num
      calc |x * asmW' K K' b ν (mZero K K' b ν) x| ≤ 30 * Pstar (famA K K' ν b) * (1 + x) + 2 :=
            by linarith
        _ ≤ (30 * Pmax + 2) * (1 + x) ^ 2 := by
            have : 30 * Pstar (famA K K' ν b) * (1 + x) ≤ 30 * Pmax * (1 + x) ^ 2 := by gcongr
            nlinarith
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
    · -- `∂_βf`
      have h1 := abs_le_of_mul_le' hβ₀0 hb2 (hFdb x hx.le).2
      calc |deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b| ≤
            2 * (10000 * (1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)|) *
              profF K K' ν b x) / β₀ := h1
        _ ≤ 2 * (10000 * (Q * (1 + x)) * ((Pmax + 4) * (1 + x))) / β₀ := by gcongr
        _ = 20000 * Q * (Pmax + 4) / β₀ * (1 + x) ^ 2 := by ring
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
    · -- `∂_βw`
      have hdw : deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) b = wd' := hwd'.deriv
      rw [hdw]
      have hbw2 : |b * wd'| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (famA K K' ν b) * (x - 1)))) :=
        hbw
      have hbw' : |b * wd'| ≤ 200 * (Q * (1 + x)) := by
        refine hbw2.trans ?_
        have : 1 + max 0 (-(innerC0 + Pstar (famA K K' ν b) * (x - 1))) ≤
            1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)| := by
          have := neg_abs_le (innerC0 + Pstar (famA K K' ν b) * (x - 1))
          have h0 := abs_nonneg (innerC0 + Pstar (famA K K' ν b) * (x - 1))
          have : max 0 (-(innerC0 + Pstar (famA K K' ν b) * (x - 1))) ≤
              |innerC0 + Pstar (famA K K' ν b) * (x - 1)| := max_le h0 (by linarith)
          linarith
        nlinarith
      have h1 := abs_le_of_mul_le' hβ₀0 hb2 hbw'
      calc |wd'| ≤ 2 * (200 * (Q * (1 + x))) / β₀ := h1
        _ ≤ 400 * Q / β₀ * (1 + x) ^ 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ₀0]
            nlinarith
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
    · -- `∂_β(e^wf)`
      have h1 := abs_le_of_mul_le' hβ₀0 hb2 (hRb x hx.le).2
      rw [abs_mul, abs_of_pos hν0]
      calc ν * |deriv (fun β => profR K K' ν β x) b| ≤
            ν * (2 * (10200 * (1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)|) *
              profR K K' ν b x) / β₀) := mul_le_mul_of_nonneg_left h1 hν0.le
        _ ≤ ν * (2 * (10200 * (Q * (1 + x)) * (Real.exp (2 * Amax) * ((Pmax + 4) * (1 + x)))) /
            β₀) := by gcongr
        _ = ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ * (1 + x) ^ 2 := by ring
        _ ≤ C * (1 + x) ^ 2 := by gcongr; rw [hCdef]; linarith
  -- the parameter derivative
  obtain ⟨hfd, hwd, hD, heq⟩ := coupled_param_deriv hν1 hν2.le hν0 (A := famA K K' ν)
    (M := famMu K K' ν) (f := fun β => asmF K K' β ν (mZero K K' β ν))
    (f' := fun β => asmF' K K' β ν (mZero K K' β ν)) (w := fun β => asmW K K' β ν (mZero K K' β ν))
    (w' := fun β => asmW' K K' β ν (mZero K K' β ν)) hδ ha0
    (fun b hb => hSt b (hge b (hball b hb).1).1 ν hνI) P hPμ hPE' hPF'
    (Ad := deriv (famA K K' ν)) (Md := deriv (famMu K K' ν))
    (fd := fun b x => deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b)
    (wd := fun b x => deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) b)
    (fun b hb => (hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.1)
    (fun b hb => (hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.1)
    (fun x hx b hb => ((hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.2.2.2.2.2.1 x hx.le).1)
    (fun x hx b hb => by
      obtain ⟨wd', -, -, hwd', -⟩ := hW b (hge b (hball b hb).1).2.2.1 ν hνI x hx.le
      exact hwd'.differentiableAt.hasDerivAt)
    (fun x hx => (hf'd β₀ hβf ν hνI x hx.le).continuousAt)
    (fun x hx => (hw'd β₀ hβw ν hνI x hx.le).continuousAt)
    (rd := fun b x => ν * deriv (fun β => profR K K' ν β x) b)
    (fun x hx b hb => by
      have hR' := ((hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.2.2.2.2.1 x hx.le).1
      refine (hR'.const_mul ν).congr_of_eventuallyEq (Eventually.of_forall fun β => ?_)
      show Real.exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x =
        ν * (1 / ν * Real.exp (asmW K K' β ν (mZero K K' β ν) x) *
          asmF K K' β ν (mZero K K' β ν) x)
      field_simp)
    (C := C) (k := 2) hCnn
    (fun b hb => by
      obtain ⟨-, -, -, hl, hu, -⟩ := hP b (hge b (hball b hb).1).2.1 ν hνI
      obtain ⟨-, hb2, -⟩ := hball b hb
      have hb0 : 0 < b := by linarith
      have hd0 : 0 < deriv (famA K K' ν) b := by
        by_contra h; push_neg at h; nlinarith
      rw [abs_of_pos hd0]
      have h1 : deriv (famA K K' ν) b ≤ 22 / (5 * β₀) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      rw [hCdef]; linarith)
    (fun b hb => by
      obtain ⟨-, ha3b, -, -, -, -, hMbb, hM0b, hM6b, -⟩ := hP b (hge b (hball b hb).1).2.1 ν hνI
      obtain ⟨-, hb2, -⟩ := hball b hb
      obtain ⟨hA, hA0, -, -⟩ := hfacts b hb 1 one_pos
      have h1 := abs_le_of_mul_le' hβ₀0 hb2 hMbb
      have h2 : famMu K K' ν b ≤ 10 ^ 5 * Amax ^ 6 :=
        hM6b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 6) (by norm_num))
      have h3 : 2 * (5 * famMu K K' ν b) / β₀ ≤ 10 ^ 6 * Amax ^ 6 / β₀ := by
        rw [div_le_div_iff_of_pos_right hβ₀0]; nlinarith
      rw [hCdef]; linarith)
    (fun x hx => by
      have h := hEK x
      unfold profE at h
      rw [max_eq_left hx.le] at h
      have hx2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      have : |KE| ≤ C := by rw [hCdef]; linarith
      calc Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) ≤ |KE| := h.trans (le_abs_self _)
        _ ≤ C := this
        _ ≤ C * (1 + x) ^ 2 := le_mul_of_one_le_right hCnn hx2)
    henv
  exact ⟨hfd, hwd, hD, heq, coupledOp_Fa ha0 hν1 hν2.le hν0 hS₀ P hPμ hPE' hPF'⟩


set_option maxHeartbeats 4000000 in
/-- **The family column `G` of Lemma `ampv4:family`** for the constructed family: with the dot
`β d/dβ`, `G = Ṡ + (ȧ/(2a))F_a = β₀∂_β(f, w) + (β₀a'/(2a))F_a` lies in `D(𝓛)` and
`𝓛G = γF₀`, `γ = β₀(μa'/a - μ') = μȧ/a - μ̇`, with `|γ| ≤ 6μ`. -/
theorem ampv4_family_G (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁,
      ∃ (ha : 0 < famA K K' ν β₀)
        (hS : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν))),
        3 ≤ famA K K' ν β₀ ∧ 0 < famMu K K' ν β₀ ∧
        |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
          deriv (famMu K K' ν) β₀)| ≤ 6 * famMu K K' ν β₀ ∧
        ∀ P : CoupledProfile, P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
          (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
            asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
          P.μ = famMu K K' ν β₀ →
          ∃ (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
              ℂ)) 2 (ouMeasure (famA K K' ν β₀)))
            (G : (ouDomain ha).prod (ouDomain ha)),
            (G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀))) =
              (β₀ : ℂ) • (hfd.toLp _, hwd.toLp _) +
                ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) •
                  (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
            coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                (P.Rm (ν := ν) (by linarith)) G =
              ((β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
                deriv (famMu K K' ν) β₀) : ℝ) : ℂ) • (hS.cnF.toH ha, 0) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, h⟩ := ampv4_family_column hF hν1 hν2
  refine ⟨max β₁ 1, fun β₀ hβ₀ => ?_⟩
  have hβ₁ : β₁ ≤ β₀ := le_trans (le_max_left _ _) hβ₀
  have hβ0 : 0 < β₀ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hβ₀)
  obtain ⟨ha, hS, ha3, hM0, hAl, hAu, hMb, hcol⟩ := h β₀ hβ₁
  refine ⟨ha, hS, ha3, hM0, ?_, fun P hPE hPF hPμ => ?_⟩
  · -- `|γ| ≤ 6μ`
    set A := famA K K' ν β₀
    set M := famMu K K' ν β₀
    have hA0 : 0 < A := by linarith
    have e : β₀ * (M * deriv (famA K K' ν) β₀ / A - deriv (famMu K K' ν) β₀) =
        M * (β₀ * deriv (famA K K' ν) β₀) / A - β₀ * deriv (famMu K K' ν) β₀ := by
      field_simp
    rw [e]
    have h1 : M * (β₀ * deriv (famA K K' ν) β₀) / A ≤ M := by
      rw [div_le_iff₀ hA0]; nlinarith
    have h2 : 0 ≤ M * (β₀ * deriv (famA K K' ν) β₀) / A := by
      apply div_nonneg _ hA0.le; nlinarith
    have h3 := abs_sub (M * (β₀ * deriv (famA K K' ν) β₀) / A) (β₀ * deriv (famMu K K' ν) β₀)
    rw [abs_of_nonneg h2] at h3
    linarith
  obtain ⟨hfd, hwd, hD, hS1, hF1⟩ := hcol P hPE hPF hPμ
  set L := coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
    (P.Rm (ν := ν) (by linarith)) with hL
  set Sd : (ouDomain ha).prod (ouDomain ha) := ⟨_, hD⟩ with hSd
  set Fa : (ouDomain ha).prod (ouDomain ha) := ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
    Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩ with hFa
  have hA0 : (famA K K' ν β₀ : ℂ) ≠ 0 := by
    exact_mod_cast (show famA K K' ν β₀ ≠ 0 by linarith)
  have hid := family_G_identity L (Sd := Sd) (Fa := Fa) (F0 := (hS.cnF.toH ha, 0))
    (A := (famA K K' ν β₀ : ℂ)) (M := (famMu K K' ν β₀ : ℂ))
    (Ad := ((deriv (famA K K' ν) β₀ : ℝ) : ℂ)) (Md := ((deriv (famMu K K' ν) β₀ : ℝ) : ℂ))
    (β₀ := (β₀ : ℂ)) (c := ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ))
    (by push_cast; field_simp) hS1 hF1
  refine ⟨hfd, hwd, (β₀ : ℂ) • Sd + ((β₀ * deriv (famA K K' ν) β₀ /
    (2 * famA K K' ν β₀) : ℝ) : ℂ) • Fa, rfl, ?_⟩
  show L _ = _
  rw [hid]
  congr 1
  push_cast
  field_simp
  try ring

end ThermoBlowup
