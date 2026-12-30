/-
Copyright (c) 2026. All rights reserved.

# Proposition `rc9:amp` and Corollary `rc9:relfour` for the constructed family

* **`rc9_amp_family`**: Proposition `rc9:amp` (Amplitude remainder, paper lines 29478–29513);
* `relative_fuel_pb`: Proposition `rc9:rel` for complex remainders in the coordinate of `P_b`;
* `relative_column_family`: the relative fuel bound of a pinned eigen-column from its strip and cold
  bounds;
* `varpi_two_le`: `ϖ_2 ≤ e⁸`;
* **`rc9_relfour_family`**: Corollary `rc9:relfour` (The four remainders, paper lines 29604–29630) for the
  frame, the fast and the amplitude columns with the scales `(rc9:scales)`.
-/
import ThermoBlowup.CentralNorms
import ThermoBlowup.RiccatiFamily

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### Proposition `rc9:amp` -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Proposition `rc9:amp` (Amplitude remainder) for the constructed family.** For every fixed `ν`
with `1 < ν⁻¹ < 1 + ε_*`, every pin weight `ω`, every `H ≥ 0` and every cut `K ≥ K₀(H)` there are
`C, n` such that for all large `β` and every realization of `𝓛_β`: for the eigenvector `φ_amp`,
`φ_{amp,u}(0) = 1`, the remainder `χ_amp = φ_amp − c_ampF_a`, `c_amp = ℓφ_amp`, satisfies
`|c_amp| ≤ θ_amp` and, with `θ_amp = Ca^n/P`, `x_c = x(−K)`, `x_Z = x(K)`, `P = P_b`:

* on `[0, x_c]`: `|χ_u| ≤ θ_amp f`, `|χ_v| ≤ θ_amp(1 + d)`, `m_ν|χ_u'| ≤ θ_amp μP`, `m|χ_v'| ≤ θ_amp`;
* on the strip `|η| ≤ K log P`: `|χ| + |∂_ηχ| ≤ θ_amp`, `∂_η = P⁻¹∂_x`;
* for `x ≥ x_Z`: `|χ_v| ≤ θ_amp(1 + x)³`, `|χ_v'| ≤ θ_amp(1 + x)²`, and (summary of the section)
  `|χ_u| + |χ_u'| + |(Dχ)_u| ≤ θ_ampP^{−H}(1 + x)³`. -/
theorem rc9_amp_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lamS lamA : ℝ → ℝ, CentralEigenvalues ν lamS lamA ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ H : ℝ, 0 ≤ H →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β), ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamA β : ℂ) • (φ : H2Space (refA ν β)) →
          ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 →
          ∀ (P θ : ℝ) (c : ℂ) (χ : H2Space (refA ν β)) (χu χu' χv χv' : ℝ → ℂ),
            P = Dyn.refP ν β → θ = C * refA ν β ^ n / P →
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
            χu = ouRep D.ha χ.1 → χu' = ouRepD D.ha χ.1 →
            χv = ouRep D.ha χ.2 → χv' = ouRepD D.ha χ.2 →
            ‖c‖ ≤ θ ∧
            (∀ x ∈ Icc 0 (cutPoint (-K) P),
              ‖χu x‖ ≤ θ * Dyn.profF ν β x ∧ ‖χv x‖ ≤ θ * (1 + refDepth ν β x) ∧
              gwNu (refA ν β) ν x * ‖χu' x‖ ≤ θ * refMu ν β * P ∧
              gw (refA ν β) x * ‖χv' x‖ ≤ θ) ∧
            (∀ x, |Dyn.etaCoord P x| ≤ K * Real.log P →
              ‖χu x‖ + ‖χv x‖ + P⁻¹ * (‖χu' x‖ + ‖χv' x‖) ≤ θ) ∧
            (∀ x, cutPoint K P ≤ x → ‖χv x‖ ≤ θ * (1 + x) ^ 3 ∧ ‖χv' x‖ ≤ θ * (1 + x) ^ 2 ∧
              ‖χu x‖ + ‖χu' x‖ + ‖(x : ℂ) * χu' x‖ ≤ θ * P ^ (-H) * (1 + x) ^ 3) := by
  obtain ⟨ε_star, hε, hF⟩ := central_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lamS, lamA, hlam⟩ := hF hL1 hL2
  refine ⟨lamS, lamA, hlam, fun {ω} hω H hH => ?_⟩
  have hν1 := hν.1
  have hν2 := hν.2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K₀, hK₀, hcore⟩ := central_pinned_core hν1 hν2 hlam hω.1.continuous hω.2.1 hω.2.2 hH
  refine ⟨K₀, by linarith, fun K hK => ?_⟩
  obtain ⟨KZ, Cr, C, n, hKZ, hCr, hC, β₁, h1⟩ := hcore K hK
  obtain ⟨β₂, h2⟩ := faRegional_at (H := H) (K := K) hH (by linarith)
  obtain ⟨β₃, -, h3⟩ := EdgeFam.rc9_layer_family (K := K) (by linarith)
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨30000000 * C, n + 12, by linarith, max (max β₁ β₂) (max β₃ β₄),
    fun β hβ D φ hφ hφ0 P θ c χ χu χu' χv χv' hP hθ hc hχ hχu hχu' hχv hχv' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h1 β b1
  have FR := h2 β b2 ν hν1 hν2
  have F0 := h4 β b4 ν hνI
  rw [← hP] at F FR hcol
  obtain ⟨hχd, B⟩ := hcol D (lamA β) φ hφ (Or.inr ⟨rfl, hφ0⟩) c χ hc hχ
  rw [← hχu, ← hχu', ← hχv, ← hχv'] at B
  have ha := F.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < P := by linarith [F.hP12]
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  obtain ⟨T, hT⟩ : ∃ T, T = C * refA ν β ^ n := ⟨_, rfl⟩
  rw [← hT] at B
  have hT0 : 0 < T := by rw [hT]; positivity
  have hμ0 := F.hμ0
  -- the scale
  obtain ⟨NL, hNL⟩ : ∃ NL, NL = EdgeFam.layerN.eval (refA ν β) := ⟨_, rfl⟩
  have hNL0 : 0 < NL := by rw [hNL]; exact EdgeFam.layerN.eval_pos ha0.le
  have hNL1 : NL ≤ 1500000 * refA ν β ^ 12 := by rw [hNL]; exact layerN_le ha1
  have ha12 : 1 ≤ refA ν β ^ 12 := one_le_pow₀ ha1
  have hθe : θ = 30000000 * (refA ν β ^ 12 * T) / P := by rw [hθ, hT, pow_add]; ring
  have hTa : T ≤ refA ν β ^ 12 * T := le_mul_of_one_le_left hT0.le ha12
  have hTP0 : 0 ≤ refA ν β ^ 12 * T / P := by positivity
  have hθT : 14 * (T / P) ≤ θ := by
    rw [hθe, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  have hθN : 14 * (T * NL / P) ≤ θ := by
    rw [hθe, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hP0.le
    have := mul_le_mul_of_nonneg_left hNL1 hT0.le
    have h5 : 0 ≤ refA ν β ^ 12 * T := by positivity
    linarith
  have hTP : 0 ≤ T / P := by positivity
  have hθ0 : 0 ≤ θ := by linarith
  -- the geometry
  have hxcK := F.hxcK
  have hC1 := F.hK1
  have hxc0 := F.hxc1
  have hZ1 : 1 ≤ cutPoint K P := F.hs1.trans F.hsK
  have hZh := F.hxhK
  have hgν : ∀ x, gwNu (refA ν β) ν x = ouW (refA ν β / ν) x := fun x => by
    unfold gwNu ouW; congr 1; ring
  have hg1 : ∀ x, gw (refA ν β) x = ouW (refA ν β) x := fun x => (ouW_eq_gw _ x).symm
  obtain ⟨o1, o2⟩ := Submodule.mem_prod.mp hχd
  have dχ : ∀ x, 0 < x → HasDerivAt χu (χu' x) x ∧ HasDerivAt χv (χv' x) x := by
    intro x hx
    rw [hχu, hχu', hχv, hχv']
    exact ⟨(ouRep_domain D.ha ⟨_, o1⟩).2.2.1 x hx, (ouRep_domain D.ha ⟨_, o2⟩).2.2.1 x hx⟩
  refine ⟨B.hc.trans (by linarith), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- the cold side
    obtain ⟨xe, hxe⟩ : ∃ xe, xe = cutPoint (-K) P - 4 * (refA ν β * ν⁻¹)⁻¹ *
      Real.log (EdgeFam.layerN2.eval (refA ν β)) := ⟨_, rfl⟩
    obtain ⟨⟨x1, x2, -⟩, -, -, -, -, g1, g2, g3, g4, g5, -⟩ := h3 β b3 ν hν1 hν2 (refA ν β) P
      (refMu ν β) (cutPoint (-K) P) xe rfl hP rfl rfl hxe
    rw [← hNL] at g1 g3 g4 g5
    have hd0 : ∀ x, 0 ≤ refDepth ν β x := fun x => by
      rw [DynCold.refDepth_eq]; exact F0.hd0 x
    have hCs : cutPoint (-K) P ∈ Icc xc xh := ⟨hxcK, by linarith⟩
    -- a value in the layer
    have hlayer : ∀ {y y' : ℝ → ℂ} {x g : ℝ}, (∀ t, 0 < t → HasDerivAt y (y' t) t) →
        (∀ t ∈ Icc 0 (cutPoint (-K) P), ‖y' t‖ ≤ T) → ‖y (cutPoint (-K) P)‖ ≤ T / P →
        x ∈ Icc xe (cutPoint (-K) P) → 1 + (cutPoint (-K) P - x) * P / NL ≤ 14 * g →
        ‖y x‖ ≤ θ * g := by
      intro y y' x g hy hy' hyc hx hg
      have m1 := value_of_deriv (r₁ := x) (r₂ := cutPoint (-K) P) (D := T)
        (fun t ht => hy t (by linarith [ht.1, hx.1])) (fun t ht => hy' t ⟨by linarith [ht.1, hx.1],
          ht.2⟩) (⟨le_rfl, hx.2⟩ : x ∈ Icc x (cutPoint (-K) P))
        (⟨hx.2, le_rfl⟩ : cutPoint (-K) P ∈ Icc x (cutPoint (-K) P))
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at m1
      obtain ⟨z, hz⟩ : ∃ z, z = (cutPoint (-K) P - x) * P / NL := ⟨_, rfl⟩
      rw [← hz] at hg
      have hz0 : 0 ≤ z := by
        rw [hz]; exact div_nonneg (mul_nonneg (by linarith [hx.2]) hP0.le) hNL0.le
      have e : T * (cutPoint (-K) P - x) = T * NL / P * z := by rw [hz]; field_simp
      rw [e] at m1
      have q1 := mul_le_mul_of_nonneg_right hθN hz0
      have q2 := mul_le_mul_of_nonneg_left hg hθ0
      linarith
    have hfar : ∀ {y : ℝ → ℂ} {x g : ℝ}, 0 ≤ x → x ≤ 1 → ‖y x‖ ≤ T * (1 + x) ^ (1 / 2 : ℝ) →
        P / NL ≤ g → ‖y x‖ ≤ θ * g := by
      intro y x g hx0 hx1 hy hg
      have hr : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 + x := Real.rpow_one _
          _ ≤ 2 := by linarith
      rw [div_le_iff₀ hNL0] at hg
      have hg0 : 0 ≤ g := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.mp hneg) hNL0
        linarith
      have q1 : ‖y x‖ ≤ T * 2 := hy.trans (mul_le_mul_of_nonneg_left hr hT0.le)
      have q2 := mul_le_mul_of_nonneg_right hθN hg0
      have q3 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ T / P)
      have e : T / P * P = T := by field_simp
      have e2 : T / P * (g * NL) = T * NL / P * g := by ring
      rw [e, e2] at q3
      have q4 : 0 ≤ T * NL / P * g := by positivity
      linarith
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans hC1
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := B.cold x hx
    obtain ⟨⟨v1, v2⟩, -⟩ := B.strip _ hCs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_total xe x with h | h
      · refine hlayer (fun t ht => (dχ t ht).1) (fun t ht => (B.cold t ht).2.1) v1 ⟨h, hx.2⟩ ?_
        have := (g1 x ⟨h, hx.2⟩).2
        have h5 : 0 ≤ (cutPoint (-K) P - x) * P / NL :=
          div_nonneg (mul_nonneg (by linarith [hx.2]) hP0.le) hNL0.le
        linarith
      · exact hfar hx.1 hx1 (B.chiV x hx.1).1 (g3 x ⟨hx.1, h⟩)
    · rcases le_total xe x with h | h
      · refine hlayer (fun t ht => (dχ t ht).2) (fun t ht => (B.cold t ht).2.2) v2 ⟨h, hx.2⟩ ?_
        have := g4 x ⟨h, hx.2⟩
        have h5 := hd0 x
        linarith
      · exact hfar hx.1 hx1 (B.chiV x hx.1).2 (by linarith [g5 x ⟨hx.1, h⟩])
    · rw [hgν]
      refine k1.trans ?_
      have h5 := mul_le_mul_of_nonneg_right (by linarith : T / P ≤ θ)
        (by positivity : 0 ≤ refMu ν β * P)
      have e : T / P * (refMu ν β * P) = T * refMu ν β := by field_simp
      linarith
    · rw [hg1]; linarith
  · -- the strip
    have hxs : x ∈ Icc xc xh := by
      obtain ⟨q1, q2⟩ := abs_le.mp hx
      unfold Dyn.etaCoord at q1 q2
      constructor
      · refine hxcK.trans ?_
        unfold cutPoint
        have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
          rw [div_le_iff₀ hP0]; linarith
        linarith
      · refine le_trans ?_ hZh
        unfold cutPoint
        have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
          rw [le_div_iff₀ hP0]; linarith
        linarith
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := B.strip x hxs
    have q1 : P⁻¹ * (‖χu' x‖ + ‖χv' x‖) ≤ 2 * (T / P) := by
      rw [inv_mul_le_iff₀ hP0]
      have e : P * (2 * (T / P)) = 2 * T := by field_simp
      rw [e]; linarith
    linarith
  · -- the hot side
    have hx0 : 0 ≤ x := by linarith
    have h1x : 1 ≤ 1 + x := by linarith
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := B.hot x hx
    have hθT' : T / P ≤ θ := by linarith
    have e1 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ h1x (by norm_num)
    have e2 : (1 : ℝ) ≤ (1 + x) ^ 2 := one_le_pow₀ h1x
    refine ⟨k3.trans (mul_le_mul hθT' e1 (by linarith) hθ0), ?_, ?_⟩
    · exact k4.trans (hθT'.trans (le_mul_of_one_le_right hθ0 e2))
    · have hp : P ^ (-(H + 2)) ≤ P ^ (-H) / P := by
        rw [le_div_iff₀ hP0]
        have h5 : P ^ (-(H + 2)) * P = P ^ (-(H + 1)) := by
          nth_rewrite 2 [← Real.rpow_one P]
          rw [← Real.rpow_add hP0]; congr 1; ring
        rw [h5]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hq0 : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP0.le _
      have hTp : T * P ^ (-(H + 2)) ≤ T / P * P ^ (-H) := by
        have := mul_le_mul_of_nonneg_left hp hT0.le
        refine this.trans (le_of_eq ?_); ring
      have hTq0 : 0 ≤ T / P * P ^ (-H) := by positivity
      have r1 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 3 := by
        rw [show (1 + x) ^ 3 = (1 + x) ^ (3 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have q1 := k1.trans (mul_le_mul hTp r1 (Real.rpow_nonneg (by linarith) _) hTq0)
      have q2 := k2.trans (mul_le_mul_of_nonneg_right hTp (by positivity))
      have q3 : ‖(x : ℂ) * χu' x‖ ≤ T / P * P ^ (-H) * (1 + x) ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        have h5 := mul_le_mul (by linarith : x ≤ 1 + x) q2 (norm_nonneg _) (by linarith)
        have e : (1 + x) * (T / P * P ^ (-H) * (1 + x) ^ 2) =
            T / P * P ^ (-H) * (1 + x) ^ 3 := by ring
        linarith
      have q4 : T / P * P ^ (-H) * (1 + x) ^ 2 ≤ T / P * P ^ (-H) * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (by norm_num)) hTq0
      have q5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθT hq0)
        (by positivity : 0 ≤ (1 + x) ^ 3)
      have q6 : 0 ≤ T / P * P ^ (-H) * (1 + x) ^ 3 := by positivity
      linarith

/-! ### The relative fuel bound in the coordinate of `P_b` -/

set_option maxHeartbeats 2000000 in
/-- **Proposition `rc9:rel` for complex remainders in the coordinate `η = c₀ + P_b(x − 1)`**: if
`χ = (χ_u, χ_v)` solves `(rc9:chiu)` with `λ ≥ 0`, `|χ| ≤ M` on `|η| ≤ (4K_e + 5) log P`,
`|c||2a − λ| ≤ MP`, `|c| ≤ MP²`, then `|χ_u| ≤ CM(1 + η)f` for `η₀ + 1 ≤ η ≤ K_e log P`. -/
theorem relative_fuel_pb {Ke η₀ : ℝ} (hKe : 0 < Ke) (hη₀ : 20 ≤ η₀)
    (hq₀ : ∀ η ≥ η₀, 23 / 50 ≤ innerQ η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ (P l M : ℝ) (c : ℂ) (χu χu' χv : ℝ → ℂ), P = Dyn.refP ν β → 0 ≤ l →
        ‖c‖ * |2 * refA ν β - l| ≤ M * P → ‖c‖ ≤ M * P ^ 2 →
        (∀ x : ℝ, 0 < x → HasDerivAt χu (χu' x) x ∧ HasDerivAt χu' ((ν⁻¹ : ℂ) *
          ((refA ν β : ℂ) * x * χu' x + ((l - refMu ν β +
            Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) : ℝ) : ℂ) * χu x +
            ((Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) x : ℝ) : ℂ) * χv x -
            (((2 * refA ν β - l) * (-(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)) +
              2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x : ℝ) : ℂ) * c)) x) →
        (∀ x, |Dyn.etaCoord P x| ≤ (4 * Ke + 5) * Real.log P → ‖χu x‖ ≤ M ∧ ‖χv x‖ ≤ M) →
        ∀ x, 0 ≤ x → η₀ + 1 ≤ Dyn.etaCoord P x → Dyn.etaCoord P x ≤ Ke * Real.log P →
          ‖χu x‖ ≤ C * M * (1 + Dyn.etaCoord P x) * Dyn.profF ν β x := by
  obtain ⟨β₁, h1⟩ := relative_fuel_family canonColdFamily (K₁ := Ke + 1) hη₀ hq₀
  obtain ⟨β₂, h2⟩ := riccati_family_c canonColdFamily (K₁ := 0) hη₀ hq₀
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (100 * (Ke + η₀ + 3)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεK : ε * (Ke + η₀ + 3) = 1 / 100 := by rw [hε]; field_simp
  obtain ⟨β₃, h3⟩ := maxScale_near hε0
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₅, h5⟩ := mZero_spec canonColdFamily
  have hϑ := innerTheta_pos η₀
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 / innerTheta η₀ + 25 := ⟨_, rfl⟩
  have hΛ0 : 25 ≤ Λ := by
    have : 0 < 2 / innerTheta η₀ := by positivity
    rw [hΛ]; linarith
  obtain ⟨β₆, h6⟩ := family_a_mu_large canonColdFamily 0 one_pos
  obtain ⟨β₇, h7'⟩ := F0_pointwise_bounds canonColdFamily
  refine ⟨4 * Λ, by linarith, max (max β₁ β₂) (max (max β₃ β₄) (max (max β₅ (max β₆ β₇))
    (Real.exp (100 * (Ke + η₀ + 10))))),
    fun β hβ ν hν1 hν2 P l M c χu χu' χv hP hl hcl hc hode hM x hx0 hx1 hx2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6, b6'⟩, b7⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := h4 β b4 ν hνI
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hP0 : 0 < P := by linarith
  obtain ⟨-, hμ0, hμ1⟩ := h6 β b6 ν hνI
  have hμ0' : 0 < refMu ν β := hμ0
  have hμ1' : refMu ν β ≤ 1 := hμ1
  obtain ⟨hy, hy0⟩ := h5 β b5 ν hνI
  obtain ⟨ξm, hξm, hmax, hrel⟩ := h1 β b1 ν hνI _ hy hy0
  obtain ⟨ξm', hξm', hmax', -, hf₀, -⟩ := h2 β b2 ν hνI _ hy hy0
  rw [asmP_max_eq hξm' hξm hmax' hmax] at hf₀
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := ⟨_, rfl⟩
  rw [← hQ] at hrel hf₀
  have hQP := h3 β b3 ν hνI
  have hPm : ThermoBlowup.refP canonK canonK' ν β = Q := by
    rw [hQ]; unfold ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
  rw [hPm, ← hP] at hQP
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Q / P - 1 := ⟨_, rfl⟩
  rw [← hδ] at hQP
  obtain ⟨d1, d2⟩ := abs_le.mp hQP
  have hQe : Q = (1 + δ) * P := by rw [hδ]; field_simp; ring
  have hη0ε : ε * η₀ ≤ 1 / 100 := by
    have h7 : 0 ≤ ε * (Ke + 3) := by positivity
    linarith
  have hεs : ε ≤ 1 / 300 := by
    have h7 : 0 ≤ ε * (Ke + η₀) := by positivity
    linarith
  have hεKe : ε * Ke ≤ 1 / 100 := by
    have h7 : 0 ≤ ε * (η₀ + 3) := by positivity
    linarith
  have hQ1 : 99 / 100 * P ≤ Q := by
    rw [hQe]; exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have hQ2 : Q ≤ 101 / 100 * P := by
    rw [hQe]; exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have hQ0 : 0 < Q := by linarith
  -- logarithms
  have hL : 100 * (Ke + η₀ + 10) ≤ Real.log P := by
    have h7 := Real.log_le_log (Real.exp_pos _) (b7.trans hPβ)
    rwa [Real.log_exp] at h7
  obtain ⟨L, hLe⟩ : ∃ L, L = Real.log P := ⟨_, rfl⟩
  rw [← hLe] at hL hM hx2
  have hLQ1 : L - 1 ≤ Real.log Q := by
    have h7 := Real.log_le_log hP0 (by linarith : P ≤ 2 * Q)
    rw [Real.log_mul two_ne_zero hQ0.ne', ← hLe] at h7
    linarith [Real.log_two_lt_d9]
  have hLQ2 : Real.log Q ≤ L + 1 := by
    have h7 := Real.log_le_log hQ0 (by linarith : Q ≤ 2 * P)
    rw [Real.log_mul two_ne_zero hP0.ne', ← hLe] at h7
    linarith [Real.log_two_lt_d9]
  obtain ⟨c1, c2⟩ := innerC0_bounds
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log Q := ⟨_, rfl⟩
  rw [← hℓ] at hLQ1 hLQ2 hrel
  have hKeL : Ke * L = Ke * L := rfl
  -- the coordinates
  obtain ⟨ηb, hηb⟩ : ∃ ηb, ηb = Dyn.etaCoord P x := ⟨_, rfl⟩
  rw [← hηb] at hx1 hx2 ⊢
  have hηb' : ηb = innerC0 + P * (x - 1) := by rw [hηb]; rfl
  obtain ⟨ηm, hηm⟩ : ∃ ηm, ηm = innerC0 + Q * (x - 1) := ⟨_, rfl⟩
  have hηmb : ηm = ηb + δ * (ηb - innerC0) := by rw [hηm, hηb', hQe]; ring
  have hxm : rcX Q ηm = x := by rw [hηm]; unfold rcX; field_simp; ring
  have hs0 : 0 ≤ ηb - innerC0 := by linarith
  have hδs : |δ * (ηb - innerC0)| ≤ ε * (ηb - innerC0) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_right hQP hs0
  obtain ⟨s1, s2⟩ := abs_le.mp hδs
  have hεb : ε * ηb ≤ 1 / 100 * ηb := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hεb2 : ε * ηb ≤ 1 / 100 * L := by
    have h7 := mul_le_mul_of_nonneg_left hx2 hε0.le
    have h8 := mul_le_mul_of_nonneg_right hεKe (by linarith : 0 ≤ L)
    linarith
  have hεc : -ε * innerC0 ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_left (by linarith : -innerC0 ≤ 2) hε0.le
    linarith
  have hεc' : ε * innerC0 ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_left (by linarith : innerC0 ≤ 2) hε0.le
    linarith
  have m1 : η₀ ≤ ηm := by
    have h7 : (1 - ε) * (η₀ + 1) ≤ (1 - ε) * ηb := mul_le_mul_of_nonneg_left hx1 (by linarith)
    linarith
  have m2 : ηm ≤ (Ke + 1) * ℓ := by
    have h7 : (Ke + 1) * (L - 1) ≤ (Ke + 1) * ℓ := mul_le_mul_of_nonneg_left hLQ1 (by linarith)
    linarith
  have m3 : 1 + ηm ≤ 2 * (1 + ηb) := by linarith
  -- the interval of the comparison
  have hint : ∀ t ∈ Icc (rcX Q η₀) (rcX Q (η₀ + 4 * ((Ke + 1) * ℓ - η₀))),
      0 < t ∧ |Dyn.etaCoord P t| ≤ (4 * Ke + 5) * L := by
    intro t ht
    unfold rcX at ht
    have g1 : η₀ - innerC0 ≤ Q * (t - 1) := by
      have h7 : (η₀ - innerC0) / Q ≤ t - 1 := by linarith [ht.1]
      rw [div_le_iff₀ hQ0] at h7; linarith
    have g2 : Q * (t - 1) ≤ η₀ + 4 * ((Ke + 1) * ℓ - η₀) - innerC0 := by
      have h7 : t - 1 ≤ (η₀ + 4 * ((Ke + 1) * ℓ - η₀) - innerC0) / Q := by linarith [ht.2]
      rw [le_div_iff₀ hQ0] at h7; linarith
    have g3 : 0 < Q * (t - 1) := by linarith
    have g4 : 0 < t - 1 := pos_of_mul_pos_right g3 hQ0.le
    have g5 : P * (t - 1) ≤ Q * (t - 1) + 2 * ε * (Q * (t - 1)) := by
      have h7 : P ≤ (1 + 2 * ε) * Q := by
        have h8 : (1 + 2 * ε) * ((1 - ε) * P) ≤ (1 + 2 * ε) * Q := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [hQe]; exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
        have h9 : 1 * P ≤ (1 + 2 * ε) * (1 - ε) * P := by
          refine mul_le_mul_of_nonneg_right ?_ hP0.le
          have : ε * ε ≤ ε * (1 / 300) := mul_le_mul_of_nonneg_left hεs hε0.le
          linarith
        linarith
      have := mul_le_mul_of_nonneg_right h7 g4.le
      linarith
    have g6 : 0 < P * (t - 1) := mul_pos hP0 g4
    have g7 : (Ke + 1) * ℓ ≤ (Ke + 1) * (L + 1) := mul_le_mul_of_nonneg_left hLQ2 (by linarith)
    refine ⟨by linarith, ?_⟩
    unfold Dyn.etaCoord
    have g8 : Q * (t - 1) ≤ 4 * ((Ke + 1) * (L + 1)) := by linarith
    have g9 : 2 * ε * (Q * (t - 1)) ≤ 11 / 100 * (L + 1) := by
      have h7 := mul_le_mul_of_nonneg_left g8 (by linarith : 0 ≤ 2 * ε)
      have h8 : 8 * (ε * Ke + ε) * (L + 1) ≤ 11 / 100 * (L + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have g10 : 0 ≤ Ke * L := mul_nonneg hKe.le (by linarith)
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (rcX Q η₀) (hint _ ⟨le_rfl, by
    unfold rcX
    have h7 : (η₀ - innerC0) / Q ≤ (η₀ + 4 * ((Ke + 1) * ℓ - η₀) - innerC0) / Q :=
      div_le_div_of_nonneg_right (by linarith) hQ0.le
    linarith⟩).2).1
  have hf0 : 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    ((h7' β b6' ν hνI).2 x hx0).1
  have hprof : Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF; rw [abs_of_nonneg hx0]
  rw [hprof]
  rcases eq_or_ne (χu x) 0 with hz | hz
  · rw [hz, norm_zero]
    have : 0 ≤ 1 + ηb := by linarith
    positivity
  obtain ⟨Lf, hLr, hLb, hLw⟩ := exists_aligned hz
  have hsec : ∀ t : ℝ, Lf ((ν⁻¹ : ℂ) * ((refA ν β : ℂ) * t * χu' t + ((l - refMu ν β +
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) : ℝ) : ℂ) * χu t +
        ((Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) t : ℝ) : ℂ) * χv t -
        (((2 * refA ν β - l) * (-(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t)) +
          2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) t : ℝ) : ℂ) * c)) =
      ν⁻¹ * (refA ν β * t * Lf (χu' t) + (l - refMu ν β +
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t)) * Lf (χu t) +
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) t * Lf (χv t) -
        ((2 * refA ν β - l) * (-(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t)) +
          2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) t) * Lf c) := by
    intro t
    rw [← Complex.ofReal_inv, hLr, map_sub, map_add, map_add, hLr, hLr, hLr,
      ← Complex.ofReal_mul, hLr]
  have hkey := hrel ((Ke + 1) * ℓ) l (Lf c) M M (fun t => Lf (χu t)) (fun t => Lf (χu' t))
    (fun t => Lf ((ν⁻¹ : ℂ) * ((refA ν β : ℂ) * t * χu' t + ((l - refMu ν β +
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) : ℝ) : ℂ) * χu t +
        ((Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) t : ℝ) : ℂ) * χv t -
        (((2 * refA ν β - l) * (-(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t)) +
          2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) t : ℝ) : ℂ) * c)))
    (fun t => Lf (χv t)) (Ioi 0)
    (by
      have : 1 * (99 * (η₀ + 10)) ≤ (Ke + 1) * ℓ :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith) le_rfl hl isOpen_Ioi (fun t ht => (hint t ht).1)
    (fun t ht => Lf.hasFDerivAt.comp_hasDerivAt t (hode t ht).1)
    (fun t ht => Lf.hasFDerivAt.comp_hasDerivAt t (hode t ht).2)
    (fun t ht => by
      rw [hsec t]
      have e1 : (mZero canonK canonK' β ν).2.2.2.1 = refA ν β := rfl
      have e2 : mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 =
        refMu ν β := rfl
      rw [e2, e1]
      field_simp
      ring)
    (fun t ht => (hLb _).trans (hM t (hint t ht).2).1)
    (fun t ht => (hLb _).trans (hM t (hint t ht).2).2) ηm ⟨m1, m2⟩
  have hmF : momF canonK canonK' β ν (mZero canonK canonK' β ν) Q ηm =
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold momF
    have : 1 + (ηm - innerC0) / Q = x := hxm
    rw [this]
  rw [hxm, hmF, hLw, abs_of_nonneg (norm_nonneg _)] at hkey
  refine hkey.trans ?_
  -- the constant
  have hν2i : (1 / 2 : ℝ) * (99 / 100 * P) ≤ ν * Q :=
    mul_le_mul hν1 hQ1 (by positivity) hν0.le
  have hcL := hLb c
  have k1 : M / momF canonK canonK' β ν (mZero canonK canonK' β ν) Q η₀ ≤ Λ * M := by
    have h7 : M / momF canonK canonK' β ν (mZero canonK canonK' β ν) Q η₀ ≤
        M / (innerTheta η₀ / 2) := div_le_div_of_nonneg_left hM0 (by positivity) hf₀
    have h8 : M / (innerTheta η₀ / 2) = 2 / innerTheta η₀ * M := by field_simp
    have h9 : 2 / innerTheta η₀ * M ≤ Λ * M := mul_le_mul_of_nonneg_right (by rw [hΛ]; linarith) hM0
    linarith
  have k2 : 2 * |Lf c| * |2 * refA ν β - l| / (ν * Q) ≤ 5 * M := by
    rw [div_le_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_right hcL (abs_nonneg (2 * refA ν β - l))
    have h8 := mul_le_mul_of_nonneg_left hν2i (by linarith : 0 ≤ 5 * M)
    have h9 : 0 ≤ M * P := by positivity
    linarith
  have k3 : 2 * |Lf c| * refMu ν β / (ν * Q ^ 2) ≤ 5 * M := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : |Lf c| * refMu ν β ≤ M * P ^ 2 :=
      (mul_le_of_le_one_right (abs_nonneg _) hμ1').trans (hcL.trans hc)
    have h8 : (1 / 2 : ℝ) * (99 / 100 * P) * (99 / 100 * P) ≤ ν * Q * Q :=
      mul_le_mul hν2i hQ1 (by positivity) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 5 * M)
    have h10 : 0 ≤ M * P ^ 2 := by positivity
    have e : 5 * M * (ν * Q ^ 2) = 5 * M * (ν * Q * Q) := by ring
    rw [e]; linarith
  have k4 : max (M / momF canonK canonK' β ν (mZero canonK canonK' β ν) Q η₀)
      (M + 2 * |Lf c| * |2 * refA ν β - l| / (ν * Q) + 2 * |Lf c| * refMu ν β / (ν * Q ^ 2)) ≤
      Λ * M := by
    refine max_le k1 ?_
    have := mul_le_mul_of_nonneg_right hΛ0 hM0
    linarith
  have k5 : 0 ≤ Λ * M := by positivity
  have k6 : 1 + ηm - η₀ ≤ 2 * (1 + ηb) := by linarith
  have k7 := mul_le_mul (mul_le_mul_of_nonneg_left k4 (by norm_num : (0 : ℝ) ≤ 2)) k6
    (by linarith) (by positivity)
  have k8 := mul_le_mul_of_nonneg_right k7 hf0.le
  refine k8.trans (le_of_eq ?_)
  ring

/-- `f ≥ ½ϑ(2η₀)` for `−K log P ≤ η ≤ η₀`. -/
lemma FrameData.fuel_lower {H K KZ Cr : ℝ} {ω : ℝ → ℝ} {ν β P Ps μ xc s xh Z η₀ : ℝ}
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (hη₀ : 20 ≤ η₀)
    (hηK : η₀ ≤ K * Real.log P) {x : ℝ} (hx0 : 0 ≤ x) (h1 : -K * Real.log P ≤ Dyn.etaCoord P x)
    (h2 : Dyn.etaCoord P x ≤ η₀) :
    innerTheta (2 * η₀) / 2 ≤ Dyn.profF ν β x := by
  have hP0 : 0 < P := by linarith [F.hP12]
  have hPs0 : 0 < Ps := by linarith [F.hPs12]
  obtain ⟨c1, c2⟩ := innerC0_bounds
  unfold Dyn.etaCoord at h1 h2
  have hxl : xc ≤ x := by
    refine F.hxcK.trans ?_
    unfold cutPoint
    have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
      rw [div_le_iff₀ hP0]; linarith
    linarith
  have hxr : x ≤ xh := by
    refine le_trans ?_ F.hxhK
    unfold cutPoint
    have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = innerC0 + Ps * (x - 1) := ⟨_, rfl⟩
  have hxη : 1 + (η - innerC0) / Ps = x := by rw [hη]; field_simp; ring
  have hη1 : -Z ≤ η := by
    have h3 := F.hxc
    unfold xof at h3
    have h4 : (-Z - innerC0) / Ps ≤ x - 1 := by linarith
    rw [div_le_iff₀ hPs0] at h4
    rw [hη]; linarith
  have hη2 : η ≤ Z := by
    have h3 := F.hxh
    unfold xof at h3
    have h4 : x - 1 ≤ (Z - innerC0) / Ps := by linarith
    rw [le_div_iff₀ hPs0] at h4
    rw [hη]; linarith
  have hη3 : η ≤ 2 * η₀ := by
    rcases le_total x 1 with h | h
    · have : Ps * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPs0.le (by linarith)
      rw [hη]; linarith
    · have h3 := mul_le_mul_of_nonneg_right F.hPs2 (by linarith : 0 ≤ x - 1)
      rw [hη]; linarith
  have h3 := (F.hrel η ⟨by linarith, by linarith⟩).1
  have h4 : |momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerTheta η - 1| ≤
      1 / 100 := by
    have h5 := F.hsmall
    have h6 := (fundY1_bounds 0).1
    have a1 := abs_nonneg (momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerQ η - 1)
    have a2 := abs_nonneg (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
      (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1)
    linarith
  have hϑ := innerTheta_pos η
  have h5 : 1 / 2 ≤ momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerTheta η := by
    linarith [(abs_le.mp h4).1]
  rw [le_div_iff₀ hϑ] at h5
  have h6 : innerTheta (2 * η₀) ≤ innerTheta η := innerTheta_strictAnti.antitone hη3
  have h7 : Dyn.profF ν β x = momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η := by
    unfold Dyn.profF momF; rw [abs_of_nonneg hx0, hxη]
  rw [h7]; linarith

set_option maxHeartbeats 2000000 in
/-- **The relative fuel bound of a pinned eigen-column.** There is `η₀ ≥ 0` such that for every
`K_e > 0`, every pin weight and every cut `K ≥ max(4K_e + 5, 3000)` there is `C` such that for all large
`β`, uniformly in `½ ≤ ν < 1`: if `𝓛_βφ = λφ`, `λ ≥ 0`, `χ = φ − cF_a`, `|χ| ≤ M` on `|η| ≤ K log P`,
`|χ_u| ≤ Mf` on `[0, x(−K)]`, `|c||2a − λ| ≤ MP`, `|c| ≤ MP²`, then `|χ_u| ≤ CM(1 + η)f` for
`η₀ ≤ η ≤ K_e log P` and `|χ_u| ≤ CMf` on `[0, x(η₀)]`. -/
theorem relative_column_family :
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ {Ke : ℝ}, 0 < Ke → ∀ {ω : ℝ → ℝ}, IsPinWeight ω →
      ∀ K : ℝ, 4 * Ke + 5 ≤ K → 3000 ≤ K →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
        ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
          D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) → 0 ≤ l →
          ∀ (P M : ℝ) (c : ℂ) (χu χv : ℝ → ℂ), P = Dyn.refP ν β →
            χu = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) →
            χv = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ)) →
            ‖c‖ * |2 * refA ν β - l| ≤ M * P → ‖c‖ ≤ M * P ^ 2 →
            (∀ x, |Dyn.etaCoord P x| ≤ K * Real.log P → ‖χu x‖ ≤ M ∧ ‖χv x‖ ≤ M) →
            (∀ x ∈ Icc 0 (cutPoint (-K) P), ‖χu x‖ ≤ M * Dyn.profF ν β x) →
            (∀ x, 0 ≤ x → η₀ ≤ Dyn.etaCoord P x → Dyn.etaCoord P x ≤ Ke * Real.log P →
              ‖χu x‖ ≤ C * M * (1 + Dyn.etaCoord P x) * Dyn.profF ν β x) ∧
            (∀ x, 0 ≤ x → Dyn.etaCoord P x ≤ η₀ → ‖χu x‖ ≤ C * M * Dyn.profF ν β x) := by
  obtain ⟨η₁, hη₁, hq₁⟩ := exists_eta0
  refine ⟨η₁ + 1, by linarith, fun {Ke} hKe {ω} hω K hK hK3 => ?_⟩
  obtain ⟨C₁, hC₁, β₁, h1⟩ := relative_fuel_pb hKe hη₁ hq₁
  obtain ⟨KZ, Cr, -, -, β₂, h2⟩ := frameData_family hω.1.continuous hω.2.1 hω.2.2 (H := 0) (K := K)
    le_rfl (by linarith)
  obtain ⟨β₃, h3⟩ := faRegional_at (H := 0) (K := K) le_rfl (by linarith)
  obtain ⟨β₄, h4⟩ := fuelHyp_family
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, h6⟩ := F0_pointwise_bounds canonColdFamily
  have hϑ := innerTheta_pos (2 * (η₁ + 1))
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 / innerTheta (2 * (η₁ + 1)) := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  refine ⟨C₁ + C₂, by linarith, max (max β₁ β₂) (max (max β₃ β₄) (max (max β₅ β₆) (Real.exp (η₁ + 1)))),
    fun β hβ ν hν1 hν2 D l φ hφ hl P M c χu χv hP hχu hχv hcl hc hM hcold => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b5'⟩, b6⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨xc, s, xh, Z, F⟩ := h2 β b2 ν hν1 hν2
  have FR := h3 β b3 ν hν1 hν2
  obtain ⟨hEc, hFc, -⟩ := h4 β b4 ν hνI D
  have hPβ : β ≤ P := by rw [hP]; exact (h5 β b5 ν hνI).hPβ
  rw [← hP] at F FR
  have hP0 : 0 < P := by linarith [F.hP12]
  have hL : η₁ + 1 ≤ Real.log P := by
    have h7 := Real.log_le_log (Real.exp_pos _) (b6.trans hPβ)
    rwa [Real.log_exp] at h7
  have hKL : η₁ + 1 ≤ K * Real.log P := by
    have := mul_le_mul (by linarith : 1 ≤ K) hL (by linarith) (by linarith)
    linarith
  obtain ⟨dF, -, -, -, -⟩ := refFa_deriv FR
  -- the classical equations
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  rw [← hu] at hχu
  rw [← hv] at hχv
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (l : ℂ) • (φ : H2Space (refA ν β)) := hφ
  have hU0 : (l : ℂ) • (φ : H2Space (refA ν β)) -
      coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ = 0 := by
    rw [hU, sub_self]
  have hM0 : 0 ≤ M := by
    have h7 := (hM (1 - innerC0 / P) (by
      unfold Dyn.etaCoord
      have : innerC0 + P * (1 - innerC0 / P - 1) = 0 := by field_simp; ring
      rw [this, abs_zero]; linarith)).1
    exact (norm_nonneg _).trans h7
  have hrel := h1 β b1 ν hν1 hν2 P l M c χu (fun x => u' x - c * (refFaU1 ν β x : ℂ)) χv hP hl hcl hc
    (fun x hx => by
      have k1 := coupled_res_classical D.prof D.ha hν1 hν2 hν0 hEc hFc φ hU0
        (gu := fun _ => 0) (gv := fun _ => 0) continuousOn_const continuousOn_const
        (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)
      dsimp only at k1
      rw [← hu, ← hu', ← hv] at k1
      obtain ⟨d1, -, d3, -⟩ := k1
      have hEe : D.prof.E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
        rw [D.hE_eq]; unfold profE; rw [max_eq_left hx.le]
      have hGe : D.prof.F x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        rw [D.hF_eq]; beta_reduce; unfold profE; rw [max_eq_left hx.le]
      obtain ⟨g1, -⟩ := Fa_second hν0.ne' (FR.ode x hx.le)
      constructor
      · rw [hχu]
        exact (d1 x hx).sub (((dF x hx).1.ofReal_comp).const_mul c)
      · refine ((d3 x hx).sub ((g1.ofReal_comp).const_mul c)).congr_deriv ?_
        rw [hχu, hχv, hEe, hGe, D.hμ_eq]
        beta_reduce
        rw [refFaU_eq hx.le, refFaV_eq hx.le]
        unfold refFaU1
        push_cast
        ring)
    (fun x hx => hM x (hx.trans (mul_le_mul_of_nonneg_right hK (by linarith))))
  have hf1 : ∀ x ∈ Icc 0 (cutPoint (-K) P), 1 ≤ Dyn.profF ν β x := by
    intro x hx
    unfold Dyn.profF; rw [abs_of_nonneg hx.1]; exact (FR.cold x hx).1
  constructor
  · intro x hx0 hx1 hx2
    refine (hrel x hx0 hx1 hx2).trans ?_
    have hfl : 0 ≤ Dyn.profF ν β x := by
      unfold Dyn.profF; rw [abs_of_nonneg hx0]
      exact ((h6 β b5' ν hνI).2 x hx0).1.le
    have h7 : C₁ * M ≤ (C₁ + C₂) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (by linarith)) hfl
  · intro x hx0 hx1
    rcases le_total x (cutPoint (-K) P) with h | h
    · have h7 := hcold x ⟨hx0, h⟩
      have h8 := hf1 x ⟨hx0, h⟩
      refine h7.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      exact le_mul_of_one_le_left hM0 (by linarith)
    · have hlow : -K * Real.log P ≤ Dyn.etaCoord P x := by
        unfold cutPoint at h
        unfold Dyn.etaCoord
        have h9 : (-K * Real.log P - innerC0) / P ≤ x - 1 := by linarith
        rw [div_le_iff₀ hP0] at h9; linarith
      have h7 := (hM x (abs_le.mpr ⟨by linarith, by linarith⟩)).1
      have h8 := FrameData.fuel_lower F (by linarith : 20 ≤ η₁ + 1) hKL hx0 hlow hx1
      have h9 : 1 ≤ C₂ * Dyn.profF ν β x := by
        have := mul_le_mul_of_nonneg_left h8 hC₂0.le
        have e : C₂ * (innerTheta (2 * (η₁ + 1)) / 2) = 1 := by rw [hC₂]; field_simp
        linarith
      have h10 := mul_le_mul_of_nonneg_left h9 hM0
      have h11 : 0 ≤ C₁ * M * Dyn.profF ν β x := by
        have : 0 ≤ Dyn.profF ν β x := by linarith
        positivity
      linarith

/-! ### Corollary `rc9:relfour` -/

/-- The representatives of `φ − cF_a` on `[0, ∞)`. -/
lemma pinned_rep {ν β : ℝ} (ha : 0 < refA ν β) (hdom : refColAt ν β (refA ν β) ∈
      (ouDomain ha).prod (ouDomain ha))
    (hrep : ∀ x, 0 ≤ x → ouRep ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
      ouRep ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ))
    (φ : (ouDomain ha).prod (ouDomain ha)) (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1 x =
        ouRep ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ) ∧
      ouRep ha ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).2 x =
        ouRep ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ) := by
  have hform : R10.pairFormDomain ha (φ : H2Space (refA ν β)) := R10.pairFormDomain.of_ouDomain φ.2
  have hFform : R10.pairFormDomain ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hdom
  have hcF := hFform.smul c
  have hcF1 : c • (refColAt ν β (refA ν β)).1 ∈ formDomain ha := hcF.1
  have hcF2 : c • (refColAt ν β (refA ν β)).2 ∈ formDomain ha := hcF.2
  constructor
  · rw [Prod.fst_sub, Prod.smul_fst, ouRep_sub_of_mem' ha hform.1 hcF1
      (sub_mem_formDomain' ha hform.1 hcF1) hx, ouRep_smul_of_mem ha c hFform.1 hcF1 hx,
      (hrep x hx).1]
  · rw [Prod.snd_sub, Prod.smul_snd, ouRep_sub_of_mem' ha hform.2 hcF2
      (sub_mem_formDomain' ha hform.2 hcF2) hx, ouRep_smul_of_mem ha c hFform.2 hcF2 hx,
      (hrep x hx).2]

/-- `ϖ_2` is bounded: `λ_2 ≥ a + μ` for large `β`, so `δ_2 = 2/log P` and `ϖ_2 ≤ e⁸`. -/
lemma varpi_two_le {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {lam : ℕ → ℝ → ℝ}
    (h : FrameEigenvalues ν lam) (N₀ : PosPoly) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, frameVarpi ν β (lam 2 β) N₀ ≤ Real.exp 8 := by
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨β₁, h1⟩ := eventually_atTop.mp ((tendsto_order.1 (h.asymp 2 (by simp))).1 (3 / 2)
    (by norm_num))
  have hN : Tendsto (fun β => N₀.eval (refA ν β) / Dyn.refP ν β) atTop (𝓝 0) := by
    have h2 : Tendsto (fun β => ∑ k ∈ Finset.range (N₀.deg + 1),
        N₀.coeff k * (refA ν β ^ k / Dyn.refP ν β)) atTop
        (𝓝 (∑ k ∈ Finset.range (N₀.deg + 1), N₀.coeff k * 0)) :=
      tendsto_finsetSum _ fun k _ => (pow_div_scale hν k).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at h2
    refine h2.congr fun β => ?_
    unfold PosPoly.eval
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨β₂, h2⟩ := eventually_atTop.mp ((tendsto_order.1 hN).2 1 one_pos)
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h4⟩ := family_a_mu_large canonColdFamily 0 one_pos
  obtain ⟨β₅, h5⟩ := one_le_frameVarpi hν N₀
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have F0 := h3 β b3 ν hν
  have ha : 50000 ≤ refA ν β := F0.ha
  have ha0 : 0 < refA ν β := by linarith
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hlogβ : 10 ^ 6 ≤ Real.log β := F0.hlogβ
  obtain ⟨-, hμ0, hμ1⟩ := h4 β b4 ν hν
  have hμ1' : refMu ν β ≤ 1 := hμ1
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hP] at hPβ
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hL : 4 ≤ Real.log P := by
    have := Real.log_le_log (by linarith : 0 < β) hPβ
    norm_num at hlogβ; linarith
  have hL0 : 0 < Real.log P := by linarith
  have hl : 3 / 2 * refA ν β < lam 2 β := by
    have := h1 β b1
    rwa [lt_div_iff₀ ha0] at this
  have hδ : frameDelta ν β (lam 2 β) = 2 / Real.log P := by
    unfold frameDelta
    rw [max_eq_left, zero_add, hP]
    have : 1 ≤ (lam 2 β - refMu ν β) / refA ν β := by
      rw [le_div_iff₀ ha0]; linarith
    linarith
  have hNP : N₀.eval (refA ν β) ≤ P := by
    have := h2 β b2
    rw [← hP, div_lt_one hP0] at this
    exact this.le
  have hN0 := N₀.eval_pos ha0.le
  unfold frameVarpi
  rw [hδ, ← hP]
  have hb : N₀.eval (refA ν β) * P ≤ P ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := mul_le_mul_of_nonneg_right hNP hP0.le
    have e : P ^ 2 = P * P := by ring
    linarith
  have he0 : 0 ≤ ν⁻¹ * (2 / Real.log P) := by positivity
  have hLi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [hν.1]
  refine (Real.rpow_le_rpow (by positivity) hb he0).trans ?_
  rw [← Real.rpow_mul hP0.le, Real.rpow_def_of_pos hP0]
  refine Real.exp_le_exp.mpr ?_
  have e : Real.log P * (2 * (ν⁻¹ * (2 / Real.log P))) = 4 * ν⁻¹ := by field_simp; ring
  rw [e]; linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **Corollary `rc9:relfour` (The four remainders) for the constructed family.** For every fixed
`ν` with `1 < ν⁻¹ < 1 + ε_*` let `λ_1, λ_2`, `λ_f`, `λ_amp` be the frame, the fast and the amplitude
eigenvalue. There is `η₀` such that for every pin weight `ω`, every polynomial `N₀` in
`ϖ_1 = (N₀(a)P)^{Lδ_1}` and every `K_e > 0` there are `C, n` such that for all large `β`, every
realization of `𝓛_β`, and `χ_i = φ_i − c_iF_a`, `c_i = ℓφ_i`, with `N = Ca^n`, `P = P_b` and the scales
`(rc9:scales)`: `θ_1 = Nϖ_1|c_1|`, `θ_2 = N|c_2|` (for all eigenvectors `φ_1, φ_2 ≠ 0`), `θ_f = NP` (for
`‖φ_f‖_{X²} ≤ 1`), `θ_amp = N/P` (for `φ_{amp,u}(0) = 1`):
`|χ_{i,u}(η)| ≤ θ_i(1 + η)f_β(η)` for `η₀ ≤ η ≤ K_e log P`, and `|χ_{i,u}| ≤ θ_if` on `[0, x(η₀)]`. -/
theorem rc9_relfour_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ (lam : ℕ → ℝ → ℝ) (Ω₁ : ℝ) (lamF lamS lamA : ℝ → ℝ),
        FrameEigenvalues ν lam ∧ FastEigenvalue ν Ω₁ lamF ∧ CentralEigenvalues ν lamS lamA ∧
        ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ (N₀ : PosPoly) (Ke : ℝ), 0 < Ke →
        ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β),
        ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
          D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
          ∀ (P N θ : ℝ) (c : ℂ) (χu : ℝ → ℂ), P = Dyn.refP ν β → N = C * refA ν β ^ n →
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            χu = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) →
            ((l = lam 1 β ∧ (φ : H2Space (refA ν β)) ≠ 0 ∧
                θ = N * frameVarpi ν β (lam 1 β) N₀ * ‖c‖) ∨
              (l = lam 2 β ∧ (φ : H2Space (refA ν β)) ≠ 0 ∧ θ = N * ‖c‖) ∨
              (l = lamF β ∧
                ‖(φ : H2Space (refA ν β)).1‖ ^ 2 + ‖(φ : H2Space (refA ν β)).2‖ ^ 2 ≤ 1 ∧
                θ = N * P) ∨
              (l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 ∧ θ = N / P)) →
            (∀ x, 0 ≤ x → η₀ ≤ Dyn.etaCoord P x → Dyn.etaCoord P x ≤ Ke * Real.log P →
              ‖χu x‖ ≤ θ * (1 + Dyn.etaCoord P x) * Dyn.profF ν β x) ∧
            (∀ x, 0 ≤ x → Dyn.etaCoord P x ≤ η₀ → ‖χu x‖ ≤ θ * Dyn.profF ν β x) := by
  obtain ⟨ε₁, hε₁, hFr⟩ := rc9_frames_family
  obtain ⟨ε₂, hε₂, hFa⟩ := rc9_fast_family
  obtain ⟨ε₃, hε₃, hAm⟩ := rc9_amp_family
  obtain ⟨η₀, hη₀, hrel⟩ := relative_column_family
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun {ν} hL1 hL2 => ?_⟩
  have hL21 : ν⁻¹ < 1 + ε₁ := lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ (min ε₂ ε₃)])
  have hL22 : ν⁻¹ < 1 + ε₂ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_left ε₂ ε₃)])
  have hL23 : ν⁻¹ < 1 + ε₃ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right ε₂ ε₃)])
  obtain ⟨lam, hlam, hFr'⟩ := hFr hL1 hL21
  obtain ⟨Ω₁, lamF, hfast, hFa'⟩ := hFa hL1 hL22
  obtain ⟨lamS, lamA, hcen, hAm'⟩ := hAm hL1 hL23
  refine ⟨lam, Ω₁, lamF, lamS, lamA, hlam, hfast, hcen, η₀, hη₀, fun {ω} hω N₀ Ke hKe => ?_⟩
  have hν : ν ∈ Ico (1 / 2 : ℝ) 1 := by
    have h1 : 0 < ν⁻¹ := by linarith
    have hν0 : 0 < ν := inv_pos.mp h1
    obtain ⟨Cx, nx, β₁, -, hE⟩ := hcen.eig
    obtain ⟨⟨D⟩, -⟩ := hE β₁ le_rfl
    exact ⟨D.hν1, (one_lt_inv₀ hν0).mp hL1⟩
  have hν1 := hν.1
  have hν2 := hν.2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- the cuts
  obtain ⟨K₁, hK₁, h1⟩ := hFr' hω N₀ 0 le_rfl
  obtain ⟨c₂, C₂, -, hC₂, h2⟩ := hFa' hω
  obtain ⟨K₂, hK₂, h2⟩ := h2 0 le_rfl
  obtain ⟨K₃, hK₃, h3⟩ := hAm' hω 0 le_rfl
  obtain ⟨hcL0, βb, hbd⟩ := hfast.bounds hνI
  obtain ⟨Cc, hCc, h4⟩ := fastcol_norms_family hcL0 (min_le_right _ _) (le_max_right (2 * Ω₁) 100)
    hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨K₄, hK₄, h4⟩ := h4 0 2 1 le_rfl le_rfl zero_le_one
  obtain ⟨CΛ, hCΛ⟩ : ∃ CΛ, CΛ = max (2 * Ω₁) 100 := ⟨_, rfl⟩
  have hCΛ1 : 100 ≤ CΛ := by rw [hCΛ]; exact le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ K, K = max (max K₁ K₂) (max (max K₃ K₄) (max (4 * Ke + 5) 3000)) := ⟨_, rfl⟩
  have k1 : K₁ ≤ K := by rw [hK]; exact (le_max_left _ _).trans (le_max_left _ _)
  have k2 : K₂ ≤ K := by rw [hK]; exact (le_max_right _ _).trans (le_max_left _ _)
  have k3 : K₃ ≤ K := by
    rw [hK]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k4 : K₄ ≤ K := by
    rw [hK]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k5 : 4 * Ke + 5 ≤ K := by
    rw [hK]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k6 : 3000 ≤ K := by
    rw [hK]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨C₁, n₁, hC₁, β₁, h1⟩ := h1 K k1
  obtain ⟨β₂, h2⟩ := h2 K k2
  obtain ⟨C₃, n₃, hC₃, β₃, h3⟩ := h3 K k3
  obtain ⟨β₄, h4⟩ := h4 K k4
  obtain ⟨CR, hCR, β₅, h5⟩ := hrel hKe hω K k5 k6
  obtain ⟨β₆, h6⟩ := varpi_two_le hνI hlam N₀
  obtain ⟨β₇, h7⟩ := one_le_frameVarpi hνI N₀
  obtain ⟨β₈, h8⟩ := hlam.range hνI
  obtain ⟨Cx, nx, β₉, -, h9⟩ := hcen.eig
  obtain ⟨β₁₁, h11⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₁₂, h12⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₁₀, h10⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le 9 1
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (K + 2) 1
  have he8 : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  obtain ⟨S, hS⟩ : ∃ S, S = C₁ * Real.exp 8 + (C₂ + Cc * (CΛ + 1)) + C₃ := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc * (CΛ + 1) := by positivity
  have hC1e : C₁ ≤ C₁ * Real.exp 8 := le_mul_of_one_le_right (by linarith) he8
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  refine ⟨CR * S, n₁ + n₃ + 2, one_le_mul_of_one_le_of_one_le hCR hS1,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ β₈))
      (max (max β₉ β₁₀) (max (max β₁₁ β₁₂) (max βb (max P₁ P₂))))),
    fun β hβ D l φ hφ P N θ c χu hP hN hc hχu hor => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5, b6⟩, b7, b8⟩, ⟨b9, b10⟩, ⟨b11, b12⟩, bb, bP, bP2⟩ := hβ
  have F0 := h10 β b10 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have h3aP : 3 * refA ν β ≤ P := by
    have q1 := hP₁ P (bP.trans hPβ)
    rw [pow_one] at q1
    have q2 : refA ν β ≤ 3 * Real.log β := F0.halog
    have q3 := Real.log_le_log (by linarith : 0 < β) hPβ
    linarith
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  obtain ⟨χv, hχv⟩ : ∃ χv : ℝ → ℂ, χv = fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x -
    c * (refFaV ν β x : ℂ) := ⟨_, rfl⟩
  -- the reduction to one amplitude
  have key : ∀ M : ℝ, 0 ≤ l → 0 ≤ M → ‖c‖ * |2 * refA ν β - l| ≤ M * P → ‖c‖ ≤ M * P ^ 2 →
      (∀ x, |Dyn.etaCoord P x| ≤ K * Real.log P → ‖χu x‖ ≤ M ∧ ‖χv x‖ ≤ M) →
      (∀ x ∈ Icc 0 (cutPoint (-K) P), ‖χu x‖ ≤ M * Dyn.profF ν β x) → CR * M ≤ θ →
      (∀ x, 0 ≤ x → η₀ ≤ Dyn.etaCoord P x → Dyn.etaCoord P x ≤ Ke * Real.log P →
        ‖χu x‖ ≤ θ * (1 + Dyn.etaCoord P x) * Dyn.profF ν β x) ∧
      (∀ x, 0 ≤ x → Dyn.etaCoord P x ≤ η₀ → ‖χu x‖ ≤ θ * Dyn.profF ν β x) := by
    intro M hl hM0 q1 q2 q3 q4 q5
    obtain ⟨r1, r2⟩ := h5 β b5 ν hν1 hν2 D l φ hφ hl P M c χu χv hP hχu hχv q1 q2 q3 q4
    have hf : ∀ x, 0 ≤ x → 0 ≤ Dyn.profF ν β x := by
      intro x hx
      unfold Dyn.profF; rw [abs_of_nonneg hx]
      exact ((h12 β b12 ν hνI).2 x hx).1.le
    refine ⟨fun x hx0 hx1 hx2 => (r1 x hx0 hx1 hx2).trans ?_, fun x hx0 hx1 =>
      (r2 x hx0 hx1).trans (mul_le_mul_of_nonneg_right q5 (hf x hx0))⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q5 (by linarith)) (hf x hx0)
  have hpw : ∀ {k : ℕ}, k ≤ n₁ + n₃ + 2 → refA ν β ^ k ≤ refA ν β ^ (n₁ + n₃ + 2) := fun h =>
    pow_le_pow_right₀ ha1 h
  -- `CR·t·a^k ≤ N`
  have hNt : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ S → k ≤ n₁ + n₃ + 2 → CR * (t * refA ν β ^ k) ≤ N := by
    intro t k ht0 ht hk
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht (hpw hk) (by positivity) (by linarith))
      (by linarith)
  have hc0 := norm_nonneg c
  -- the frame columns
  have frame : ∀ j ∈ ({1, 2} : Finset ℕ), l = lam j β → (φ : H2Space (refA ν β)) ≠ 0 →
      CR * (C₁ * refA ν β ^ n₁ * frameVarpi ν β (lam j β) N₀ * ‖c‖) ≤ θ →
      (∀ x, 0 ≤ x → η₀ ≤ Dyn.etaCoord P x → Dyn.etaCoord P x ≤ Ke * Real.log P →
        ‖χu x‖ ≤ θ * (1 + Dyn.etaCoord P x) * Dyn.profF ν β x) ∧
      (∀ x, 0 ≤ x → Dyn.etaCoord P x ≤ η₀ → ‖χu x‖ ≤ θ * Dyn.profF ν β x) := by
    intro j hj hlj hφ0 hθ
    obtain ⟨l1, l2⟩ := h8 β b8 j hj
    have hϖ := h7 β b7 (lam j β)
    obtain ⟨χu', χv', -, -, -, -, -, -, r1, r2⟩ := h1 β b1 D j hj φ (by rw [← hlj]; exact hφ) hφ0 P
      (C₁ * refA ν β ^ n₁ * frameVarpi ν β (lam j β) N₀ * ‖c‖) c χu χv hP hc rfl hχu hχv
    obtain ⟨M, hM⟩ : ∃ M, M = C₁ * refA ν β ^ n₁ * frameVarpi ν β (lam j β) N₀ * ‖c‖ := ⟨_, rfl⟩
    rw [← hM] at r1 r2 hθ
    have hcM : ‖c‖ ≤ M := by
      rw [hM]
      exact le_mul_of_one_le_left hc0 (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)) hϖ)
    have hM0 : 0 ≤ M := hc0.trans hcM
    refine key M (by rw [hlj]; linarith) hM0 ?_ ?_ (fun x hx => ?_) (fun x hx => (r2 x hx).1) hθ
    · refine mul_le_mul hcM ?_ (abs_nonneg _) hM0
      rw [hlj, abs_le]; constructor <;> linarith
    · exact hcM.trans (le_mul_of_one_le_right hM0 (one_le_pow₀ hP1))
    · have q1 := r1 x hx
      have q2 : 0 ≤ P⁻¹ * (‖χu' x‖ + ‖χv' x‖) := by positivity
      exact ⟨by linarith [norm_nonneg (χv x)], by linarith [norm_nonneg (χu x)]⟩
  rcases hor with ⟨hl, hφ0, hθ⟩ | ⟨hl, hφ0, hθ⟩ | ⟨hl, hφn, hθ⟩ | ⟨hl, hφ0, hθ⟩
  · refine frame 1 (by simp) hl hφ0 ?_
    have q1 := hNt (t := C₁) (k := n₁) (by linarith) (by rw [hS]; linarith) (by omega)
    have hϖ := h7 β b7 (lam 1 β)
    have q2 := mul_le_mul_of_nonneg_right q1
      (mul_nonneg (by linarith) hc0 : 0 ≤ frameVarpi ν β (lam 1 β) N₀ * ‖c‖)
    rw [hθ]; linarith
  · refine frame 2 (by simp) hl hφ0 ?_
    have q1 := hNt (t := C₁ * Real.exp 8) (k := n₁) (by positivity) (by rw [hS]; linarith) (by omega)
    have hϖ := h6 β b6
    have q2 := mul_le_mul_of_nonneg_right q1 hc0
    have q3 := mul_le_mul_of_nonneg_left hϖ
      (by positivity : 0 ≤ CR * (C₁ * refA ν β ^ n₁) * ‖c‖)
    rw [hθ]; linarith
  · -- the fast column
    obtain ⟨l1, l2⟩ := hbd β bb
    rw [← hP] at l1 l2
    rw [← hCΛ] at l2
    obtain ⟨n1, n2⟩ := norm_le_one_of_sq (norm_nonneg _) (norm_nonneg _) hφn
    have hcC : ‖c‖ ≤ Cc := by
      rw [hc]
      exact (h4 β b4 ν hν1 hν2 D φ (lamF β) (by rw [← hl]; exact hφ)
        (by rw [← hP]; exact l1) (by rw [← hP, ← hCΛ]; exact l2) n1 n2 P _ _ hP rfl rfl).2.2.2.2.1
    obtain ⟨χu', χv', -, -, -, -, -, r1, r2, -⟩ := h2 β b2 D φ (by rw [← hl]; exact hφ) hφn
      (refA ν β) P (C₂ * refA ν β ^ 2 * P) c χu χv rfl hP rfl hc hχu hχv
    obtain ⟨M, hM⟩ : ∃ M, M = (C₂ + Cc * (CΛ + 1)) * refA ν β ^ 2 * P := ⟨_, rfl⟩
    have ha2 : 1 ≤ refA ν β ^ 2 := one_le_pow₀ ha1
    have hMa : C₂ * refA ν β ^ 2 * P ≤ M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hP0.le
    have hMb : Cc * (CΛ + 1) * P ≤ M := by
      rw [hM]
      refine mul_le_mul_of_nonneg_right ?_ hP0.le
      calc Cc * (CΛ + 1) ≤ C₂ + Cc * (CΛ + 1) := by linarith
        _ ≤ (C₂ + Cc * (CΛ + 1)) * refA ν β ^ 2 := le_mul_of_one_le_right (by linarith) ha2
    have hM0 : 0 ≤ M := le_trans (by positivity) hMa
    have hl0 : 0 ≤ l := by
      rw [hl]; exact le_trans (by positivity) l1
    have hla : |2 * refA ν β - l| ≤ (CΛ + 1) * P ^ 2 := by
      have q1 : 0 ≤ CΛ * P ^ 2 := by positivity
      rw [hl, abs_le]; constructor <;> linarith [hl ▸ hl0]
    refine key M hl0 hM0 ?_ ?_ (fun x hx => ?_) (fun x hx => ?_) ?_
    · have q1 := mul_le_mul hcC hla (abs_nonneg _) (by linarith)
      have q2 := mul_le_mul_of_nonneg_right hMb hP0.le
      have e : Cc * (CΛ + 1) * P * P = Cc * ((CΛ + 1) * P ^ 2) := by ring
      linarith
    · have q1 : Cc ≤ Cc * (CΛ + 1) * P := by
        have : 1 ≤ (CΛ + 1) * P := one_le_mul_of_one_le_of_one_le (by linarith) hP1
        have := le_mul_of_one_le_right (by linarith : 0 ≤ Cc) this
        linarith
      exact (hcC.trans (q1.trans hMb)).trans (le_mul_of_one_le_right hM0 (one_le_pow₀ hP1))
    · have q1 := r2 x hx
      have q2 : 0 ≤ P⁻¹ * (‖χu' x‖ + ‖χv' x‖) := by positivity
      exact ⟨by linarith [norm_nonneg (χv x)], by linarith [norm_nonneg (χu x)]⟩
    · obtain ⟨q1, q2, -⟩ := r1 x hx
      exact (q2.trans hMa).trans (le_mul_of_one_le_right hM0 q1)
    · have q1 := hNt (t := C₂ + Cc * (CΛ + 1)) (k := 2) (by linarith) (by rw [hS]; linarith)
        (by omega)
      have q2 := mul_le_mul_of_nonneg_right q1 hP0.le
      rw [hθ, hM]; linarith
  · -- the amplitude column
    obtain ⟨-, hS0, hA0, -, hA32, -⟩ := h9 β b9
    obtain ⟨M, hM⟩ : ∃ M, M = C₃ * refA ν β ^ n₃ / P := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    obtain ⟨hdom, hrep, -⟩ := h11 β b11 ν hνI D.ha
    obtain ⟨r0, r1, r2, -⟩ := h3 β b3 D φ (by rw [← hl]; exact hφ) hφ0 P M c _ _ _ _ _ hP hM hc rfl
      rfl rfl rfl rfl
    have hr1 : ∀ x, 0 ≤ x → χu x = ouRep D.ha
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1 x := fun x hx => by
      rw [(pinned_rep D.ha hdom hrep φ c hx).1, hχu]
    have hr2 : ∀ x, 0 ≤ x → χv x = ouRep D.ha
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).2 x := fun x hx => by
      rw [(pinned_rep D.ha hdom hrep φ c hx).2, hχv]
    refine key M (by rw [hl]; exact hA0.le) hM0 ?_ ?_ (fun x hx => ?_) (fun x hx => ?_) ?_
    · refine mul_le_mul r0 ?_ (abs_nonneg _) hM0
      rw [hl, abs_le]; constructor <;> linarith
    · exact r0.trans (le_mul_of_one_le_right hM0 (one_le_pow₀ hP1))
    · have hx0 : 0 ≤ x := by
        obtain ⟨c1, c2⟩ := innerC0_bounds
        have q1 := hP₂ P (bP2.trans hPβ)
        rw [pow_one] at q1
        have q2 : 2 ≤ Real.log P := by
          have q3 := Real.log_le_log (by linarith : 0 < β) hPβ
          have q4 : 10 ^ 6 ≤ Real.log β := F0.hlogβ
          norm_num at q4; linarith
        have q3 := (abs_le.mp hx).1
        unfold Dyn.etaCoord at q3
        have q4 : -P ≤ P * (x - 1) := by linarith
        have q5 : -1 ≤ x - 1 := by
          refine le_of_mul_le_mul_left ?_ hP0; linarith
        linarith
      have q1 := r2 x hx
      rw [hr1 x hx0, hr2 x hx0]
      have q2 : 0 ≤ P⁻¹ * (‖ouRepD D.ha
          ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1 x‖ + ‖ouRepD D.ha
          ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).2 x‖) := by positivity
      constructor
      · linarith [norm_nonneg (ouRep D.ha
          ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).2 x)]
      · linarith [norm_nonneg (ouRep D.ha
          ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1 x)]
    · rw [hr1 x hx.1]; exact (r1 x hx).1
    · have q1 := hNt (t := C₃) (k := n₃) (by linarith) (by rw [hS]; linarith) (by omega)
      rw [hθ, hM, mul_div_assoc']
      exact div_le_div_of_nonneg_right q1 hP0.le

end ThermoBlowup.CentralCol
