/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned` for the constructed family

* `FrameEigenvalues`, `frame_eigenvalues_family`: the frame eigenvalues `λ_1, λ_2` with `λ_j/a → j`,
  isolated by the circles `|z − ja| = a/8`, whose Riesz projections have rank one and polynomially
  bounded norm (Theorem `frozenallv4:five`);
* `one_le_frameVarpi`: `ϖ_j ≥ 1`;
* **`uc8_pinned_family`**: Theorem `uc8:pinned` (paper lines 27235–27420) for the constructed family,
  with every displayed assertion (`uc8:pin1`)–(`uc8:pin3`), (`uc8:hotsharp`), (`uc8:rj`), without the
  factor `ϖ_j` and without the hypothesis (Q).
-/
import ThermoBlowup.FrameNorms
import ThermoBlowup.DynStmt4

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal

/-! ### The frame eigenvalues -/

/-- **The frame eigenvalues** `λ_1(β), λ_2(β)` of the constructed family (Theorem
`frozenallv4:five`): `λ_j/a → j`, and for all large `β` and every realization of `𝓛_β`, `λ_j` is the
only eigenvalue in the disc `|z − ja| ≤ a/8`, inside its circle; the Riesz projection `Π_j` of this
circle has rank one and `‖Π_j‖ ≤ Ca^n`. -/
structure FrameEigenvalues (ν : ℝ) (lam : ℕ → ℝ → ℝ) : Prop where
  asymp : ∀ j ∈ ({1, 2} : Finset ℕ), Tendsto (fun β => lam j β / refA ν β) atTop (𝓝 (j : ℝ))
  eig : ∃ (C : ℝ) (n : ℕ) (β₁ : ℝ), 1 ≤ C ∧ ∀ β ≥ β₁,
    Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
    ∀ D : ProfileCoupledData ν β (refA ν β), ∀ j ∈ ({1, 2} : Finset ℕ),
      (∀ z : ℂ, dist z ((j * refA ν β : ℝ) : ℂ) ≤ refA ν β / 8 →
        (z ∉ nonEig D.linOp ↔ z = (lam j β : ℂ))) ∧
      dist (lam j β : ℂ) ((j * refA ν β : ℝ) : ℂ) < refA ν β / 8 ∧
      Module.finrank ℂ (LinearMap.range (rieszP D.res ((j * refA ν β : ℝ) : ℂ) (refA ν β / 8) :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 ∧
      ‖rieszP D.res ((j * refA ν β : ℝ) : ℂ) (refA ν β / 8)‖ ≤ C * refA ν β ^ n

set_option maxHeartbeats 1000000 in
/-- The frame eigenvalues exist for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`. -/
theorem frame_eigenvalues_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧ ∃ lam : ℕ → ℝ → ℝ, FrameEigenvalues ν lam := by
  obtain ⟨ε_star, hε, h5⟩ := SpecChain.frozenallv4_five_family canonColdFamily
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, KN, DN, β₀, hΩ₁, hρ_f, -, -, hCN, hKN, huniq, Ps, lamS, lamA,
    lam1, lam2, lamF, -, -, ht1, ht2, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨⟨hν1, hν2⟩, fun j => if j = 1 then lam1 else lam2, ?_, KN * 2 ^ DN, DN, max β₀ βa,
    one_le_mul_of_one_le_of_one_le hKN (one_le_pow₀ (by norm_num)), fun β hβ => ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · rw [ite_eq_left h, h, Nat.cast_one]; exact ht1
    · rw [Finset.mem_singleton.mp h, ite_eq_right (by norm_num)]
      push_cast; exact ht2
  have hb0 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hba : βa ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨ha, P, R, hPE, hPμ, hPF, HR, hPs0, -, o1, o2, o3, o4, o5, hex, -, -, -, -, -, -, -,
    -, s3, d3, -, r3, s4, d4, -, r4, -, -, -, -, hnorm, -⟩ := hall β hb0
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  -- a realization
  obtain ⟨R', HR', hRd', hU', hcpt'⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ProfileCoupledData ν β (refA ν β),
      D₀.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    ⟨⟨⟨rfl, ha, hν1, hν2.le, P, hPE, funext hPF, hPμ⟩, ⟨R', HR', hRd', hU', hcpt'⟩⟩, rfl⟩
  refine ⟨⟨D₀⟩, fun D => ?_⟩
  have hL : D.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    (linOp_eq D D₀).trans hD₀
  have HR2 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hL]; exact HR
  have hcong : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → sphere c r ⊆ nonEig D.linOp →
      rieszP R c r = rieszP D.res c r := fun c r hr hS =>
    rieszP_congr hr fun z hz => resolvent_eq_of_isResolventOn HR2 D.hres (hS hz) (hS hz)
  have ha0 : 0 < refA ν β := D.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have a3 : 0 < refA ν β / 8 := by linarith
  have hex' : ∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
      (z ∉ nonEig D.linOp ↔ z = (lamS β : ℂ) ∨ z = (lamA β : ℂ) ∨ z = (lam1 β : ℂ) ∨
        z = (lam2 β : ℂ) ∨ z = (lamF β : ℂ)) := by rw [hL]; exact hex
  have e2 : (2 * (refA ν β : ℂ)) = ((2 * refA ν β : ℝ) : ℂ) := by push_cast; ring
  have s3' : sphere (refA ν β : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp := by rw [hL]; exact s3
  have s4' : sphere ((2 * refA ν β : ℝ) : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp := by
    rw [← e2, hL]; exact s4
  have d4' : dist (lam2 β : ℂ) ((2 * refA ν β : ℝ) : ℂ) < refA ν β / 8 := by rw [← e2]; exact d4
  have hnorm' : ‖rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)‖ +
      ‖rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))‖ +
      ‖rieszP R (refA ν β : ℂ) (refA ν β / 8)‖ +
      ‖rieszP R ((2 * refA ν β : ℝ) : ℂ) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN := by
    rw [← e2]; exact hnorm
  have hdr : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := fun x y => by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hKNa : KN * (refA ν β + 1) ^ DN ≤ KN * 2 ^ DN * refA ν β ^ DN := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
  -- one circle
  have piece : ∀ (m l : ℝ), sphere (m : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp →
      dist (l : ℂ) (m : ℂ) < refA ν β / 8 →
      Module.finrank ℂ (LinearMap.range (rieszP D.res (m : ℂ) (refA ν β / 8) :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 →
      ‖rieszP D.res (m : ℂ) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN →
      (l : ℂ) ∉ nonEig D.linOp →
      (∀ z : ℂ, dist z (m : ℂ) ≤ refA ν β / 8 → (z ∉ nonEig D.linOp ↔ z = (l : ℂ))) ∧
      dist (l : ℂ) (m : ℂ) < refA ν β / 8 ∧
      Module.finrank ℂ (LinearMap.range (rieszP D.res (m : ℂ) (refA ν β / 8) :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 ∧
      ‖rieszP D.res (m : ℂ) (refA ν β / 8)‖ ≤ KN * 2 ^ DN * refA ν β ^ DN := by
    intro m l hS hd hrank hnm hl
    refine ⟨fun z hz => ⟨fun h => ?_, fun h => by rw [h]; exact hl⟩, hd, hrank, hnm.trans hKNa⟩
    have h1 := h
    simp only [nonEig, mem_ofPred_eq, not_forall] at h hl
    obtain ⟨w, hw, hw0⟩ := h
    obtain ⟨φ, hφ, hφ0⟩ := hl
    rcases lt_or_eq_of_le hz with h2 | h2
    · exact only_of_rank_one D.hres D.hres_open D.hres_diff D.hres_cpt a3 hS hd hrank hφ0 hφ w z
        hw0 hw h2
    · exact absurd (hS (mem_sphere.mpr h2)) h1
  have hn1 : ‖rieszP R (refA ν β : ℂ) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN := by
    refine le_trans ?_ hnorm'
    linarith [norm_nonneg (rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)),
      norm_nonneg (rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))),
      norm_nonneg (rieszP R ((2 * refA ν β : ℝ) : ℂ) (refA ν β / 8))]
  have hn2 : ‖rieszP R ((2 * refA ν β : ℝ) : ℂ) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN := by
    refine le_trans ?_ hnorm'
    linarith [norm_nonneg (rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)),
      norm_nonneg (rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))),
      norm_nonneg (rieszP R (refA ν β : ℂ) (refA ν β / 8))]
  have hl1 : (lam1 β : ℂ) ∉ nonEig D.linOp := by
    refine (hex' _ ?_).mpr (Or.inr (Or.inr (Or.inl rfl)))
    rw [Complex.ofReal_re]; linarith
  have hl2 : (lam2 β : ℂ) ∉ nonEig D.linOp := by
    refine (hex' _ ?_).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [Complex.ofReal_re]; linarith
  intro j hj
  rcases Finset.mem_insert.mp hj with h | h
  · rw [ite_eq_left h, h, Nat.cast_one, one_mul]
    refine piece _ _ s3' d3 ?_ ?_ hl1
    · rw [← hcong _ _ a3.le s3']; exact r3
    · rw [← hcong _ _ a3.le s3']; exact hn1
  · rw [Finset.mem_singleton.mp h, ite_eq_right (by norm_num), Nat.cast_ofNat]
    refine piece _ _ s4' d4' ?_ ?_ hl2
    · rw [← hcong _ _ a3.le s4', ← e2]; exact r4
    · rw [← hcong _ _ a3.le s4']; exact hn2

/-! ### The factor `ϖ_j` -/

/-- `ϖ_j = (N₀(a)P)^{Lδ_j} ≥ 1` for all large `β`. -/
lemma one_le_frameVarpi {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (N₀ : PosPoly) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ l : ℝ, 1 ≤ frameVarpi ν β l N₀ := by
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  have h1 := pow_div_scale hν 0
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp ((tendsto_order.1 h1).2 (N₀.coeff 0) N₀.pos_zero)
  refine ⟨max βa β₁, fun β hβ l => ?_⟩
  obtain ⟨ha5, haP⟩ := hβa β ((le_max_left _ _).trans hβ) ν hν
  have h2 := hβ₁ β ((le_max_right _ _).trans hβ)
  have ha0 : 0 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have h3 : 1 ≤ N₀.eval (refA ν β) * Dyn.refP ν β := by
    rw [pow_zero, div_lt_iff₀ hP0] at h2
    exact h2.le.trans (mul_le_mul_of_nonneg_right (N₀.eval_ge_const ha0) hP0.le)
  unfold frameVarpi
  refine Real.one_le_rpow h3 (mul_nonneg (inv_nonneg.mpr (by linarith [hν.1])) ?_)
  unfold frameDelta
  exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (Real.log_nonneg hP1))

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
/-- **Theorem `uc8:pinned` for the constructed family** (pinned structure of the frame
eigenvectors). For every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` let `λ_1, λ_2` be the frame eigenvalues.
For every pin weight `ω`, every polynomial `N₀` in `ϖ_j = (N₀(a)P)^{Lδ_j}`, all `H ≥ 0`, `J ≥ 1`,
`M ≥ 0` and every cut `K ≥ K₀(H, M)` there is `N(a) = Ca^n` such that for all large `β`, every
realization of `𝓛_β` and `j ∈ {1, 2}`: `ϖ_j ≥ 1`, and every eigenvector `φ_j = (u, v) ≠ 0`,
`𝓛_βφ_j = λ_jφ_j`, satisfies, with `P = P_b`, `c_j = ℓφ_j`, `χ_j = φ_j − c_jF_a`,
`k_j = Pc_j/(λ_j + P)`, `Φ_j = (φ_j − k_jF_a, k_j)` (norm `‖W‖_{Y₀} + |k| + |λ_jk|`):

* `c_j ≠ 0`; `|φ_j| ≤ 3P|c_j|` for `|η| ≤ K log P`, and `‖χ_j‖_{Y₀} ≤ N(a)|c_j|`  (`uc8:pin1`);
* `N(a)⁻¹√P|c_j| ≤ ‖φ_j‖_{X²} ≤ N(a)√P|c_j|`, `‖Dφ_j‖_{X²} ≤ N(a)P|c_j|`  (`uc8:pin2`);
* `‖φ_j‖_𝒢 ≤ N(a)P|c_j|`, `‖Dφ_j‖_𝒢 ≤ N(a)P²|c_j|`  (`uc8:pin3`);
* `|u| + |xu'| ≤ P^{1−H}|c_j|(1 + x)`, `|v'| ≤ N(a)P|c_j|(1 + x)`, `|v| ≤ N(a)|c_j|(1 + x)` for
  `η ≥ K log P`  (`uc8:hotsharp`);
* `½|c_j| ≤ ‖Φ_j‖_𝒴 ≤ N(a)|c_j|`; the row `ψ_j` with `ψ_j𝓛 = λ_jψ_j`, `ψ_jφ_j = 1` exists, and
  `‖Φ_j‖_𝒴‖ψ_j‖_{(X²)*} ≤ N(a)/√P`  (`uc8:rj`).

The paper's bounds carry the factor `ϖ_j ≥ 1` in `‖χ_j‖_{Y₀}`, in the bound of `v` and in `(uc8:rj)`;
here it is not needed. The hypothesis (Q) is not needed either: the eigenvectors of the realized
operator are bounded. -/
theorem uc8_pinned_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lam : ℕ → ℝ → ℝ, FrameEigenvalues ν lam ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ (N₀ : PosPoly) (H J M : ℝ), 0 ≤ H → 1 ≤ J → 0 ≤ M →
        ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β), ∀ j ∈ ({1, 2} : Finset ℕ),
          1 ≤ frameVarpi ν β (lam j β) N₀ ∧
          ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lam j β : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
          ∀ (P N : ℝ) (c k : ℂ) (u u' v v' Du Dv : ℝ → ℂ) (Fa : H2Space (refA ν β)),
            P = Dyn.refP ν β → N = C * refA ν β ^ n → Fa = refColAt ν β (refA ν β) →
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            k = (P : ℂ) * c / ((lam j β : ℂ) + (P : ℂ)) →
            u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
            v = ouRep D.ha (φ : H2Space (refA ν β)).2 → v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 →
            Du = (fun x : ℝ => -((x : ℂ) * u' x)) → Dv = (fun x : ℝ => -((x : ℂ) * v' x)) →
            c ≠ 0 ∧
            ((∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ K * Real.log P → ‖u x‖ + ‖v x‖ ≤ 3 * P * ‖c‖) ∧
              R10.y0Norm D.ha D.prof P M ((φ : H2Space (refA ν β)) - c • Fa) ≤ N * ‖c‖) ∧
            (N⁻¹ * √P * ‖c‖ ≤ ‖(φ : H2Space (refA ν β))‖ ∧
              ‖(φ : H2Space (refA ν β))‖ ≤ N * √P * ‖c‖ ∧
              MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β)) ∧
              ‖((R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) : H2Space (refA ν β))‖ ≤
                N * P * ‖c‖) ∧
            (R10.PreparedLow P H J K (N * P * ‖c‖) (φ : H2Space (refA ν β)) ∧
              R10.PreparedLow P H J K (N * P ^ 2 * ‖c‖)
                (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv)) ∧
            (∀ x, cutPoint K P ≤ x →
              ‖u x‖ + x * ‖u' x‖ ≤ P ^ (1 - H) * ‖c‖ * (1 + x) ∧
              ‖v' x‖ ≤ N * P * ‖c‖ * (1 + x) ∧ ‖v x‖ ≤ N * ‖c‖ * (1 + x)) ∧
            (1 / 2 * ‖c‖ ≤ R10.y0C2Norm D.ha D.prof P M
                ((φ : H2Space (refA ν β)) - k • Fa, k, (lam j β : ℂ) * k) ∧
              R10.y0C2Norm D.ha D.prof P M
                ((φ : H2Space (refA ν β)) - k • Fa, k, (lam j β : ℂ) * k) ≤ N * ‖c‖ ∧
              (∃ ψ : H2Space (refA ν β) →L[ℂ] ℂ,
                (∀ w, ψ (D.linOp w) = (lam j β : ℂ) * ψ w) ∧ ψ φ = 1) ∧
              ∀ ψ : H2Space (refA ν β) →L[ℂ] ℂ, (∀ w, ψ (D.linOp w) = (lam j β : ℂ) * ψ w) →
                ψ φ = 1 → R10.y0C2Norm D.ha D.prof P M
                  ((φ : H2Space (refA ν β)) - k • Fa, k, (lam j β : ℂ) * k) * ‖ψ‖ ≤ N / √P) := by
  obtain ⟨ε_star, hε, hF⟩ := frame_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lam, hlam⟩ := hF hL1 hL2
  refine ⟨lam, hlam, fun {ω} hω N₀ H J M hH hJ hM => ⟨max (190 * H + 2900) M, fun K hK => ?_⟩⟩
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  have hK1 : 190 * H + 2900 ≤ K := (le_max_left _ _).trans hK
  have hK2 : M ≤ K := (le_max_right _ _).trans hK
  obtain ⟨C₁, hC₁, β₁, h1⟩ := frame_norms_family hω.1.continuous hω.2.1 hω.2.2 hH hJ hK1 hK2
  obtain ⟨KZ, Cr, C₂, h₁, -, -, hC₂, -, β₂, h2⟩ :=
    frame_core_family hω.1.continuous hω.2.1 hω.2.2 hH (by linarith : 190 * H + 2500 ≤ K)
  obtain ⟨C₃, n₃, β₃, hC₃, h3⟩ := hlam.eig
  obtain ⟨β₄, h4⟩ := one_le_frameVarpi hνI N₀
  obtain ⟨βF, hFc⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₅, h5⟩ := eventually_atTop.mp
    ((tendsto_order.1 (hlam.asymp 1 (by simp))).1 (9 / 10) (by norm_num))
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * C₁ ^ 2 * C₂ * C₃ := ⟨_, rfl⟩
  have hC₁2 : C₁ ≤ C₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hC₁ (by linarith : 0 ≤ C₁)
    have e : C₁ ^ 2 = C₁ * C₁ := by ring
    linarith
  have hC12 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁
  have hCb : 8 * C₁ ^ 2 * C₃ ≤ C := by
    rw [hC]
    have := mul_le_mul_of_nonneg_left hC₂ (by positivity : 0 ≤ 8 * C₁ ^ 2 * C₃)
    linarith
  have hCa : 8 * C₁ ^ 2 ≤ C := by
    refine le_trans ?_ hCb
    exact le_mul_of_one_le_right (by positivity) hC₃
  have hCc : C₂ ≤ C := by
    rw [hC]
    have h6 : 1 ≤ 8 * C₁ ^ 2 * C₃ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hC₃
    have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ C₂)
    linarith
  refine ⟨C, n₃ + 22, by linarith, max (max (max β₁ β₂) (max β₃ β₄)) (max βF β₅),
    fun β hβ D j hj => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb6, hb5⟩ := hβ
  refine ⟨h4 β hb4 _, fun φ hφ hφ0 P N c k u u' v v' Du Dv Fa hP hN hFa hc hk hu hu' hv hv' hDu hDv => ?_⟩
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h2 β hb2 ν hν.1 hν.2
  obtain ⟨hFN, hnorms⟩ := h1 β hb1 ν hν.1 hν.2 D
  obtain ⟨-, hD⟩ := h3 β hb3
  obtain ⟨hz, hdist, hrank, hPi⟩ := hD D j hj
  obtain ⟨hdom, -, -⟩ := hFc β hb6 ν hνI D.ha
  have ha1 : 1 ≤ refA ν β := by linarith [F.ha]
  have ha0 : 0 < refA ν β := by linarith
  have hP12 := F.hP12
  have haP := F.haP
  rw [← hP] at hP12 haP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  -- the range of the eigenvalue
  have hdr : |lam j β - j * refA ν β| < refA ν β / 8 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdist
    exact hdist
  have hl : 9 / 10 * refA ν β ≤ lam j β ∧ lam j β ≤ 3 * refA ν β := by
    obtain ⟨q1, q2⟩ := abs_lt.mp hdr
    rcases Finset.mem_insert.mp hj with h | h
    · rw [h] at q1 q2 ⊢
      rw [Nat.cast_one, one_mul] at q1 q2
      have := h5 β hb5
      rw [lt_div_iff₀ ha0] at this
      exact ⟨this.le, by linarith⟩
    · rw [Finset.mem_singleton.mp h] at q1 q2 ⊢
      rw [Nat.cast_ofNat] at q1 q2
      exact ⟨by linarith, by linarith⟩
  have B := hcol D φ (lam j β) hφ hφ0 hl.1 hl.2
  rw [← hP, ← hc, ← hu, ← hu', ← hv, ← hv'] at B
  obtain ⟨-, ⟨n1, n2⟩, n3, ⟨m1, m2⟩, ⟨n4, n5⟩, n6, n7, n8⟩ := hnorms φ (lam j β) hφ hφ0 hl.1 hl.2 P ‖c‖ c
    Du Dv hP hc rfl (by rw [hDu, hu']) (by rw [hDv, hv'])
  rw [← hP, ← hFa] at hFN
  rw [← hFa] at n6
  have hM0 : 0 < ‖c‖ := norm_pos_iff.mpr B.hc
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  -- the constants
  have hpw : ∀ {i k : ℕ}, i ≤ k → refA ν β ^ i ≤ refA ν β ^ k := fun h => pow_le_pow_right₀ ha1 h
  have hNge : ∀ {i : ℕ}, i ≤ n₃ + 22 → C₁ * refA ν β ^ i ≤ N := by
    intro i hi
    rw [hN]
    exact mul_le_mul (by linarith) (hpw hi) (by positivity) (by linarith)
  have hN1 : 1 ≤ N := by
    rw [hN]; exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ha1)
  have hN0 : 0 < N := by linarith
  have hN2 : C₂ * refA ν β ^ 9 ≤ N := by
    rw [hN]
    exact mul_le_mul hCc (hpw (by omega)) (by positivity) (by linarith)
  have h10 := hNge (by omega : 10 ≤ n₃ + 22)
  have h11 := hNge (by omega : 11 ≤ n₃ + 22)
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have hFform : R10.pairFormDomain D.ha Fa := by
    rw [hFa]; exact R10.pairFormDomain.of_ouDomain hdom
  -- the augmented column
  have hlP : 0 < lam j β + P := by linarith
  have hcoef : (P : ℂ) / ((lam j β : ℂ) + (P : ℂ)) = ((P / (lam j β + P) : ℝ) : ℂ) := by push_cast; rfl
  have hk1 : ‖k‖ = P / (lam j β + P) * ‖c‖ := by
    rw [hk, mul_div_right_comm, hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hk2 : ‖k‖ ≤ ‖c‖ := by
    rw [hk1]
    exact mul_le_of_le_one_left hM0.le ((div_le_one hlP).mpr (by linarith))
  have hk3 : 1 / 2 * ‖c‖ ≤ ‖k‖ := by
    rw [hk1]
    refine mul_le_mul_of_nonneg_right ?_ hM0.le
    rw [div_le_div_iff₀ (by norm_num) hlP]; linarith
  have hk4 : ‖(lam j β : ℂ) * k‖ ≤ 3 * refA ν β * ‖c‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul hl.2 hk2 (norm_nonneg _) (by linarith)
  have hck : ‖c - k‖ ≤ 3 * refA ν β / P * ‖c‖ := by
    have e : c - k = ((lam j β / (lam j β + P) : ℝ) : ℂ) * c := by
      have h6 : ((lam j β : ℂ) + (P : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hlP.ne'
      rw [hk]; push_cast; field_simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) hlP.le)]
    refine mul_le_mul_of_nonneg_right ?_ hM0.le
    exact div_le_div₀ (by linarith) hl.2 hP0 (by linarith)
  have hY : R10.y0Norm D.ha D.prof P M ((φ : H2Space (refA ν β)) - k • Fa) ≤
      4 * C₁ * refA ν β ^ 12 * ‖c‖ := by
    have e : (φ : H2Space (refA ν β)) - k • Fa =
        ((φ : H2Space (refA ν β)) - c • Fa) + (c - k) • Fa := by
      rw [sub_smul]; abel
    rw [e]
    have q1 := R10.y0Norm_add_le (ha := D.ha) (Pr := D.prof) (P := P) (M := M) hP0
      (hform.sub (hFform.smul c)) (hFform.smul (c - k))
    have q2 := R10.y0Norm_smul_le (ha := D.ha) (Pr := D.prof) (P := P) (M := M) hP0 (c - k) hFform
    have q3 := mul_le_mul hck hFN (R10.y0Norm_nonneg D.ha D.prof P M Fa) (by positivity)
    have e3 : 3 * refA ν β / P * ‖c‖ * (C₁ * refA ν β ^ 11 * P) =
        3 * C₁ * refA ν β ^ 12 * ‖c‖ := by field_simp
    have q4 : C₁ * refA ν β ^ 11 * ‖c‖ ≤ C₁ * refA ν β ^ 12 * ‖c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpw (by norm_num)) (by linarith)) hM0.le
    linarith
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = R10.y0C2Norm D.ha D.prof P M
    ((φ : H2Space (refA ν β)) - k • Fa, k, (lam j β : ℂ) * k) := ⟨_, rfl⟩
  have hYe : Y = R10.y0Norm D.ha D.prof P M ((φ : H2Space (refA ν β)) - k • Fa) + ‖k‖ +
      ‖(lam j β : ℂ) * k‖ := hYd
  have hY1 : 1 / 2 * ‖c‖ ≤ Y := by
    rw [hYe]
    linarith [R10.y0Norm_nonneg D.ha D.prof P M ((φ : H2Space (refA ν β)) - k • Fa),
      norm_nonneg ((lam j β : ℂ) * k)]
  have hY2 : Y ≤ 8 * C₁ * refA ν β ^ 12 * ‖c‖ := by
    rw [hYe]
    have q1 : ‖c‖ ≤ C₁ * refA ν β ^ 12 * ‖c‖ :=
      le_mul_of_one_le_left hM0.le (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1))
    have q2 : refA ν β * ‖c‖ ≤ C₁ * refA ν β ^ 12 * ‖c‖ := by
      refine mul_le_mul_of_nonneg_right ?_ hM0.le
      have := hpw (by norm_num : 1 ≤ 12)
      rw [pow_one] at this
      exact this.trans (le_mul_of_one_le_left (by positivity) hC₁)
    linarith
  rw [← hYd]
  -- the row
  have hR0 : 0 < refA ν β / 8 := by linarith
  have hS : sphere ((j * refA ν β : ℝ) : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp := by
    intro z hzs
    by_contra h
    have h6 := (hz z (mem_sphere.mp hzs).le).mp h
    rw [h6] at hzs
    exact absurd (mem_sphere.mp hzs) hdist.ne
  obtain ⟨ψ₀, r1, r2, r3, -, r5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
    D.hres_cpt hR0 hS hdist hrank hφ0 hφ
  have hrow : ∀ ψ : H2Space (refA ν β) →L[ℂ] ℂ, (∀ w, ψ (D.linOp w) = (lam j β : ℂ) * ψ w) →
      ψ φ = 1 → √P * ‖c‖ * ‖ψ‖ ≤ C₁ * C₃ * refA ν β ^ (n₃ + 10) := by
    intro ψ h6 h7
    have h8 : ψ = ψ₀ := r5 ψ h7 h6
    have hφn : 0 < ‖(φ : H2Space (refA ν β))‖ := norm_pos_iff.mpr hφ0
    have h9 : ‖ψ‖ * ‖(φ : H2Space (refA ν β))‖ ≤ C₃ * refA ν β ^ n₃ := by
      rw [← le_div_iff₀ hφn]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hφn, ← norm_smul, h8, ← r3 g]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hPi (norm_nonneg _))
    have h12 : √P * ‖c‖ ≤ C₁ * refA ν β ^ 10 * ‖(φ : H2Space (refA ν β))‖ :=
      n3.trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity))
    have h13 := mul_le_mul_of_nonneg_right h12 (norm_nonneg ψ)
    have h14 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ C₁ * refA ν β ^ 10)
    have e : C₁ * C₃ * refA ν β ^ (n₃ + 10) =
        C₁ * refA ν β ^ 10 * (C₃ * refA ν β ^ n₃) := by rw [pow_add]; ring
    rw [e]
    linarith
  refine ⟨B.hc, ⟨fun x hx hxs => ?_, n6.trans (mul_le_mul_of_nonneg_right h11 hM0.le)⟩,
    ⟨?_, ?_, m1, m2, ?_⟩, ⟨?_, ?_⟩, fun x hx => ?_, hY1, hY2.trans ?_, ⟨ψ₀, r2, r1⟩,
    fun ψ h6 h7 => ?_⟩
  · -- the strip
    refine B.strip x ?_
    have hx1 := F.hxcK
    have hx2 := F.hxhK
    rw [← hP] at hx1 hx2
    obtain ⟨q1, q2⟩ := abs_le.mp hxs
    constructor
    · refine hx1.trans ?_
      unfold cutPoint
      have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
        rw [div_le_iff₀ hP0]; linarith
      linarith
    · refine le_trans ?_ hx2
      unfold cutPoint
      have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith
      linarith
  · -- the lower bound
    rw [mul_assoc, inv_mul_le_iff₀ hN0]
    exact n3.trans (mul_le_mul h10 (norm_snd_le _) (norm_nonneg _) hN0.le)
  · rw [Prod.norm_def]
    have q : C₁ * refA ν β ^ 10 * √P * ‖c‖ ≤ N * √P * ‖c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hsP0.le) hM0.le
    exact max_le (n1.trans q) (n2.trans q)
  · rw [Prod.norm_def]
    have q : C₁ * refA ν β ^ 10 * P * ‖c‖ ≤ N * P * ‖c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hP0.le) hM0.le
    exact max_le (n4.trans q) (n5.trans q)
  · exact FimiRed.preparedLow_mono hP0 n7
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hP0.le) hM0.le)
  · exact FimiRed.preparedLow_mono hP0 n8
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 (by positivity)) hM0.le)
  · -- the hot region
    obtain ⟨q1, q2, q3, q4⟩ := B.hot x hx
    have hx1 : 1 ≤ x := by
      have h6 := F.hs1.trans F.hsK
      rw [← hP] at h6
      exact h6.trans hx
    have hx2 : 0 ≤ 1 + x := by linarith
    have hq0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
    refine ⟨?_, ?_, q3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2 hM0.le) hx2)⟩
    · have e : P ^ (1 - H) = P * P ^ (-H) := by
        rw [sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_one]
      rw [e]
      have h6 : P ^ (-H) / P ^ 6 ≤ P ^ (-H) := div_le_self hq0.le (one_le_pow₀ hP1)
      have h7 : P ^ (-H) / P ^ 4 ≤ P ^ (-H) := div_le_self hq0.le (one_le_pow₀ hP1)
      have h8 := mul_le_mul_of_nonneg_right (add_le_add h6 h7) (mul_nonneg hM0.le hx2)
      have h9 : 2 * P ^ (-H) ≤ P * P ^ (-H) := mul_le_mul_of_nonneg_right (by linarith) hq0.le
      have h12 := mul_le_mul_of_nonneg_right h9 (mul_nonneg hM0.le hx2)
      linarith
    · have h6 : ‖v' x‖ ≤ x * ‖v' x‖ := le_mul_of_one_le_left (norm_nonneg _) hx1
      refine h6.trans (q4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM0.le) hx2))
      exact hN2.trans (le_mul_of_one_le_right hN0.le hP1)
  · refine mul_le_mul_of_nonneg_right ?_ hM0.le
    rw [hN]
    refine mul_le_mul (le_trans ?_ hCa) (hpw (by omega)) (by positivity) (by linarith)
    linarith
  · -- the row
    have h8 := hrow ψ h6 h7
    have h9 := mul_le_mul_of_nonneg_right hY2 (norm_nonneg ψ)
    rw [le_div_iff₀ hsP0]
    have h12 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 * C₁ * refA ν β ^ 12)
    have h13 := mul_le_mul_of_nonneg_right h9 hsP0.le
    have e : 8 * C₁ * refA ν β ^ 12 * (C₁ * C₃ * refA ν β ^ (n₃ + 10)) =
        8 * C₁ ^ 2 * C₃ * refA ν β ^ (n₃ + 22) := by
      rw [show n₃ + 22 = 12 + (n₃ + 10) by ring, pow_add (refA ν β) 12]; ring
    have h14 : 8 * C₁ ^ 2 * C₃ * refA ν β ^ (n₃ + 22) ≤ N := by
      rw [hN]; exact mul_le_mul_of_nonneg_right hCb (by positivity)
    linarith

end ThermoBlowup.FrameCol
