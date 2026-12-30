/-
Copyright (c) 2026. All rights reserved.

# The pointwise facts of the central columns of the constructed family

* `CentralEigenvalues.ident`: any two eigenvectors for eigenvalues `l₁ < 0`, `l₂ ≠ l₁` of size at most
  `a/32` belong to `λ_s`, `λ_amp`, and the eigenspaces are one-dimensional;
* `CentralRaw`, `central_raw_of`: the pointwise bounds of the central columns at the scale `P_b`;
* **`central_raw_family`**: these bounds for every eigenvector of `λ_s` with `‖φ‖ = 1` and every
  eigenvector of `λ_amp` with `φ_u(0) = 1` (from `centralspacev4:local`, `centralspacev4:hot` and
  `centralspacev4:variation`).
-/
import ThermoBlowup.CentralNamed
import ThermoBlowup.CentralSp11

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### Identification of the central eigenvectors -/

/-- **Identification**: two eigenvectors of `𝓛_β` for real eigenvalues `l₁ < 0`, `l₂ ≠ l₁`,
`|l₁|, |l₂| ≤ a/32`, belong to `λ_s`, `λ_amp`, and every eigenvector for `λ_s` (for `λ_amp`) is a
multiple of the first (of the second). -/
theorem CentralEigenvalues.ident {ν : ℝ} {lamS lamA : ℝ → ℝ} (h : CentralEigenvalues ν lamS lamA) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (l₁ l₂ : ℝ) (φ₁ φ₂ : (ouDomain D.ha).prod (ouDomain D.ha)),
        D.linOp φ₁ = (l₁ : ℂ) • (φ₁ : H2Space (refA ν β)) → (φ₁ : H2Space (refA ν β)) ≠ 0 →
        D.linOp φ₂ = (l₂ : ℂ) • (φ₂ : H2Space (refA ν β)) → (φ₂ : H2Space (refA ν β)) ≠ 0 →
        l₁ < 0 → |l₁| ≤ refA ν β / 32 → |l₂| ≤ refA ν β / 32 → l₂ ≠ l₁ →
        l₁ = lamS β ∧ l₂ = lamA β ∧
        (∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamS β : ℂ) • (φ : H2Space (refA ν β)) →
            ∃ c : ℂ, (φ : H2Space (refA ν β)) = c • (φ₁ : H2Space (refA ν β))) ∧
        ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamA β : ℂ) • (φ : H2Space (refA ν β)) →
            ∃ c : ℂ, (φ : H2Space (refA ν β)) = c • (φ₂ : H2Space (refA ν β)) := by
  obtain ⟨C, n, β₁, -, hE⟩ := h.eig
  refine ⟨β₁, fun β hβ D l₁ l₂ φ₁ φ₂ e1 h1 e2 h2 l1 l2 l3 l4 => ?_⟩
  obtain ⟨-, hS0, hA0, -, -, hD⟩ := hE β hβ
  obtain ⟨hz, hr⟩ := hD D
  have key : ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
      D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
      |l| ≤ refA ν β / 32 → l = lamS β ∨ l = lamA β := by
    intro l φ e hφ hl
    have h3 : (l : ℂ) ∉ nonEig D.linOp := fun h4 => hφ (h4 φ e)
    rcases (hz (l : ℂ) (by rwa [Complex.ofReal_re])).mp h3 with h4 | h4
    · exact Or.inl (Complex.ofReal_injective h4)
    · exact Or.inr (Complex.ofReal_injective h4)
  have e3 : l₁ = lamS β := by
    rcases key l₁ φ₁ e1 h1 l2 with h3 | h3
    · exact h3
    · linarith
  have e4 : l₂ = lamA β := by
    rcases key l₂ φ₂ e2 h2 l3 with h3 | h3
    · exact absurd (h3.trans e3.symm) l4
    · exact h3
  have mult : ∀ (l : ℝ), l = lamS β ∨ l = lamA β →
      ∀ φ₀ : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp φ₀ = (l : ℂ) • (φ₀ : H2Space (refA ν β)) → (φ₀ : H2Space (refA ν β)) ≠ 0 →
      ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
          ∃ c : ℂ, (φ : H2Space (refA ν β)) = c • (φ₀ : H2Space (refA ν β)) := by
    intro l hl φ₀ e hφ φ hφe
    obtain ⟨c, r, hr0, hS, hd, hrank, -⟩ := hr l hl
    obtain ⟨ψ, -, -, -, h5, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt hr0 hS hd hrank hφ e
    exact ⟨ψ φ, h5 φ hφe⟩
  refine ⟨e3, e4, mult _ (Or.inl rfl) φ₁ (by rw [← e3]; exact e1) h1,
    mult _ (Or.inr rfl) φ₂ (by rw [← e4]; exact e2) h2⟩

/-! ### The pointwise facts of the central columns -/

/-- **The pointwise facts of a central column** `φ = (u, v)`, at the scale `P = P_b`, with the
polynomial `T(a) = Na³⁵`: the eigenvalue is `O(T/P)`; beyond `x(−K₁)` the values are at most
`T(1 + x)^{1/2}`, the derivatives at most `TP`; on `[0, x(−101)]` the natural fuel flux is at most
`Tμ`; beyond `x(κ)` the fuel is suppressed and `|v'| ≤ TP⁻¹(1 + x)^{−1/2}`. -/
structure CentralRaw (H₁ K₁ κ N a P ν μ lam : ℝ) (u u' v v' : ℝ → ℂ) : Prop where
  lamb : |lam| ≤ N * a ^ 35 / P
  out : ∀ x, cutPoint (-K₁) P ≤ x →
    (‖u x‖ ≤ N * a ^ 35 * (1 + x) ^ (1 / 2 : ℝ) ∧ ‖v x‖ ≤ N * a ^ 35 * (1 + x) ^ (1 / 2 : ℝ)) ∧
      ‖u' x‖ ≤ N * a ^ 35 * P ∧ ‖v' x‖ ≤ N * a ^ 35 * P
  cold : ∀ x ∈ Icc 0 (cutPoint (-101) P), ouW (a / ν) x * ‖u' x‖ ≤ N * a ^ 35 * μ
  hot : ∀ x, cutPoint κ P ≤ x →
    ‖u x‖ ≤ N * a ^ 35 * P ^ (-H₁) * (1 + x) ^ (1 / 2 : ℝ) ∧
    ‖u' x‖ ≤ N * a ^ 35 * P ^ (-H₁) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
    ‖v' x‖ ≤ N * a ^ 35 / P * (1 + x) ^ (-(1 / 2 : ℝ))

lemma cutPoint_mono {K K' P : ℝ} (hP : 1 ≤ P) (h : K ≤ K') : cutPoint K P ≤ cutPoint K' P := by
  unfold cutPoint
  have := div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_right h
    (Real.log_nonneg hP)) innerC0) (by linarith : 0 ≤ P)
  linarith

set_option maxHeartbeats 1000000 in
/-- The facts at the scale `P_b` from the bounds of the central mode theorems at their scales. -/
lemma central_raw_of {H₁ K₁ a P Ps Ps' ν μ lam Kh Ch Nm Cn CL S : ℝ} {u u' v v' : ℝ → ℂ}
    (ha : 1 ≤ a) (hP : 0 < P) (hlog : 100 ≤ Real.log P) (hH : 1 ≤ H₁)
    (hK₁ : 101 ≤ K₁) (hKh : K₁ + 1 ≤ Kh) (hc0 : 0 ≤ cutPoint (-K₁) P)
    (hμ : 0 ≤ μ) (hCh : 0 ≤ Ch) (hNm : 0 ≤ Nm) (hCn : 0 ≤ Cn) (hCL : 0 ≤ CL)
    (hS : S = Ch + Nm + Cn + CL + 1)
    (h1 : |Ps / P - 1| ≤ 1 / (100 * (Kh + 1))) (h2 : |Ps' / P - 1| ≤ 1 / (100 * (100 + 1)))
    (hmode : ∀ η : ℝ, |η| ≤ Kh * Real.log Ps →
      ‖u (xof Ps innerC0 η)‖ + ‖v (xof Ps innerC0 η)‖ + ‖u' (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖v' (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ Nm * (a + 1) ^ 22)
    (hhot : ∀ x ≥ xof Ps innerC0 (Kh * Real.log Ps),
      ‖v x‖ ≤ Ch * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖u x‖ ≤ Ch * (a + 1) ^ 22 * Ps ^ (-H₁) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖u' x‖ ≤ Ch * (a + 1) ^ 22 * Ps ^ (-H₁) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖v' x‖ ≤ Ch * (a + 1) ^ 22 * (|lam| + Ps ^ (-H₁)) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hnat : ∀ x ∈ Icc 0 (stripX Ps' (-(100 * Real.log Ps'))),
      gw (a / ν) x * ‖u' x‖ ≤ Cn * (a + 1) ^ 35 * μ)
    (hlam : |lam| ≤ CL * (a + 1) ^ 4 / Ps) (hlam1 : |lam| ≤ 1) :
    CentralRaw H₁ K₁ (Kh + 1) (2 ^ 36 * S ^ 2 * 2 ^ H₁) a P ν μ lam u u' v v' := by
  have ha0 : 0 < a := by linarith
  have hKh0 : 0 < Kh := by linarith
  have hP1 : 1 ≤ P := by
    by_contra hneg
    have := Real.log_nonpos hP.le (not_le.mp hneg).le
    linarith
  have hP2 : 2 ≤ P := by
    have h3 := Real.log_le_sub_one_of_pos hP
    linarith
  obtain ⟨k1, k2, k3, k4⟩ := cut_compare (by linarith : 2 ≤ Kh) hP hlog h1
  obtain ⟨-, k5, -, -⟩ := cut_compare (κ := 100) (by norm_num) hP hlog h2
  have hPs1 : P / 2 ≤ Ps := by
    have h3 : 1 / (100 * (Kh + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 := (abs_le.mp h1).1
    have h5 : 1 / 2 ≤ Ps / P := by linarith
    rw [le_div_iff₀ hP] at h5; linarith
  have hPs2 : Ps ≤ 2 * P := by
    have h3 : 1 / (100 * (Kh + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h4 := (abs_le.mp h1).2
    have h5 : Ps / P ≤ 2 := by linarith
    rwa [div_le_iff₀ hP] at h5
  have hPs0 : 0 < Ps := by linarith
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hS2 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ H₁ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 36 * S ^ 2 * 2 ^ H₁ := ⟨_, rfl⟩
  have hNq : N = 2 ^ 36 * (S ^ 2 * q) := by rw [hN, hq]; ring
  have hSq : S ^ 2 ≤ S ^ 2 * q := le_mul_of_one_le_right (by positivity) hq1
  have hSq0 : 0 ≤ S ^ 2 * q := by positivity
  rw [← hN]
  -- powers
  have hpow : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ S ^ 2 * q → k ≤ 35 →
      2 * (t * (a + 1) ^ k) ≤ N * a ^ 35 := by
    intro t k ht0 ht hk
    have e1 : (a + 1) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have e2 : (2 * a) ^ k ≤ (2 * a) ^ 35 := pow_le_pow_right₀ (by linarith) hk
    have e3 : (2 * a) ^ 35 = 2 ^ 35 * a ^ 35 := by rw [mul_pow]
    have e4 := mul_le_mul ht (e1.trans e2) (by positivity) hSq0
    rw [e3] at e4
    rw [hNq]
    calc 2 * (t * (a + 1) ^ k) ≤ 2 * (S ^ 2 * q * (2 ^ 35 * a ^ 35)) := by linarith
      _ = 2 ^ 36 * (S ^ 2 * q) * a ^ 35 := by ring
  have hT0 : 0 ≤ N * a ^ 35 := by rw [hNq]; positivity
  have tS : ∀ {t : ℝ}, t ≤ S → t ≤ S ^ 2 * q := fun h => h.trans (hS2.trans hSq)
  have tCh : Ch ≤ S ^ 2 * q := tS (by rw [hS]; linarith)
  have tNm : Nm ≤ S ^ 2 * q := tS (by rw [hS]; linarith)
  have tCn : Cn ≤ S ^ 2 * q := tS (by rw [hS]; linarith)
  have tCL : CL ≤ S ^ 2 * q := tS (by rw [hS]; linarith)
  have hPsq : Ps ^ (-H₁) ≤ q * P ^ (-H₁) := by
    have e1 : Ps ^ (-H₁) ≤ (P / 2) ^ (-H₁) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hPs1 (by linarith)
    refine e1.trans (le_of_eq ?_)
    rw [Real.div_rpow hP.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hq]
    field_simp
  have hPsi : Ps ^ (-H₁) ≤ 2 / P := by
    have e1 : Ps ^ (-H₁) ≤ Ps ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e2 : Ps ^ (-(1 : ℝ)) = 1 / Ps := by rw [Real.rpow_neg hPs0.le, Real.rpow_one, one_div]
    rw [e2] at e1
    refine e1.trans ?_
    rw [div_le_div_iff₀ hPs0 hP]; linarith
  have hPsq0 : 0 < Ps ^ (-H₁) := Real.rpow_pos_of_pos hPs0 _
  have hPs11 : Ps ^ (-H₁) ≤ 1 := hPsi.trans ((div_le_one hP).mpr hP2)
  have hlamP : |lam| ≤ 2 * (CL * (a + 1) ^ 4) / P := by
    refine hlam.trans ?_
    rw [div_le_div_iff₀ hPs0 hP]
    have := mul_le_mul_of_nonneg_left (by linarith : P ≤ 2 * Ps)
      (by positivity : 0 ≤ CL * (a + 1) ^ 4)
    linarith
  have hsub : cutPoint (-(Kh - 1)) P ≤ cutPoint (-K₁) P := cutPoint_mono hP1 (by linarith)
  have hq12 : ∀ {x : ℝ}, 0 ≤ x → 1 ≤ (1 + x) ^ (1 / 2 : ℝ) := fun h =>
    Real.one_le_rpow (by linarith) (by norm_num)
  have hq14 : ∀ {x : ℝ}, 0 ≤ x → (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 2 : ℝ) := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hqm : ∀ {x : ℝ}, 0 ≤ x → 0 < (1 + x) ^ (-(1 / 2 : ℝ)) ∧ (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    fun h => ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩
  have hhot0 : ∀ {x : ℝ}, xof Ps innerC0 (Kh * Real.log Ps) ≤ x → 0 ≤ x := by
    intro x hx
    have e1 : cutPoint (-K₁) P ≤ cutPoint (Kh - 1) P := cutPoint_mono hP1 (by linarith)
    linarith
  have hmode' : ∀ x, cutPoint (-K₁) P ≤ x → x ≤ xof Ps innerC0 (Kh * Real.log Ps) →
      (‖u x‖ ≤ Nm * (a + 1) ^ 22 ∧ ‖v x‖ ≤ Nm * (a + 1) ^ 22) ∧
        ‖u' x‖ ≤ 2 * (Nm * (a + 1) ^ 22) * P ∧ ‖v' x‖ ≤ 2 * (Nm * (a + 1) ^ 22) * P := by
    intro x hx1 hx2
    have hx3 := (k2.trans hsub).trans hx1
    obtain ⟨η, hη⟩ : ∃ η, η = innerC0 + Ps * (x - 1) := ⟨_, rfl⟩
    have hxη : xof Ps innerC0 η = x := by rw [hη]; unfold xof; field_simp; ring
    have hηa : |η| ≤ Kh * Real.log Ps := by
      rw [abs_le]
      unfold xof at hx2 hx3
      constructor
      · have e1 : (-(Kh * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by linarith
        rw [div_le_iff₀ hPs0] at e1
        rw [hη]; linarith
      · have e1 : x - 1 ≤ (Kh * Real.log Ps - innerC0) / Ps := by linarith
        rw [le_div_iff₀ hPs0] at e1
        rw [hη]; linarith
    have h3 := hmode η hηa
    rw [hxη, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0] at h3
    have n1 := norm_nonneg (u x)
    have n2 := norm_nonneg (v x)
    have n3 : 0 ≤ ‖u' x‖ / Ps := by positivity
    have n4 : 0 ≤ ‖v' x‖ / Ps := by positivity
    have n5 : ∀ {t : ℝ}, 0 ≤ t → t / Ps ≤ Nm * (a + 1) ^ 22 → t ≤ 2 * (Nm * (a + 1) ^ 22) * P := by
      intro t ht h4
      rw [div_le_iff₀ hPs0] at h4
      have := mul_le_mul_of_nonneg_left hPs2 (by positivity : 0 ≤ Nm * (a + 1) ^ 22)
      linarith
    exact ⟨⟨by linarith, by linarith⟩, n5 (norm_nonneg _) (by linarith),
      n5 (norm_nonneg _) (by linarith)⟩
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine hlamP.trans (div_le_div_of_nonneg_right (hpow hCL tCL (by norm_num)) hP.le)
  · have hx0 : 0 ≤ x := hc0.trans hx
    rcases le_total x (xof Ps innerC0 (Kh * Real.log Ps)) with h3 | h3
    · obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hmode' x hx h3
      have e1 := hpow hNm tNm (by norm_num : 22 ≤ 35)
      have e2 : 0 ≤ Nm * (a + 1) ^ 22 := by positivity
      have e3 : N * a ^ 35 ≤ N * a ^ 35 * (1 + x) ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_right hT0 (hq12 hx0)
      have e4 := mul_le_mul_of_nonneg_right e1 hP.le
      exact ⟨⟨by linarith, by linarith⟩, m3.trans e4, m4.trans e4⟩
    · obtain ⟨m1, m2, m3, m4⟩ := hhot x h3
      have e1 := hpow hCh tCh (by norm_num : 22 ≤ 35)
      have e2 : 0 ≤ Ch * (a + 1) ^ 22 := by positivity
      have r0 := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
      obtain ⟨r1, r2⟩ := hqm hx0
      have e3 : Ch * (a + 1) ^ 22 ≤ N * a ^ 35 := by linarith
      have e4 : N * a ^ 35 ≤ N * a ^ 35 * P := le_mul_of_one_le_right hT0 hP1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · refine m2.trans (mul_le_mul_of_nonneg_right ?_ r0)
        exact (mul_le_of_le_one_right e2 hPs11).trans e3
      · exact m1.trans (mul_le_mul e3 (hq14 hx0) (Real.rpow_nonneg (by linarith) _) hT0)
      · refine m3.trans (le_trans ?_ (e3.trans e4))
        exact (mul_le_of_le_one_right (by positivity) r2).trans (mul_le_of_le_one_right e2 hPs11)
      · refine m4.trans (le_trans ?_ (e1.trans e4))
        refine (mul_le_of_le_one_right (by positivity) r2).trans ?_
        have := mul_le_mul_of_nonneg_left (by linarith : |lam| + Ps ^ (-H₁) ≤ 2) e2
        linarith
  · have hx' : x ∈ Icc 0 (stripX Ps' (-(100 * Real.log Ps'))) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have e1 : cutPoint (-101) P ≤ xof Ps' innerC0 (-(100 * Real.log Ps')) := by
        have := (cut_compare (κ := 100) (by norm_num) hP hlog h2).1
        norm_num at this
        exact this
      exact e1
    have h3 := hnat x hx'
    rw [← ouW_eq_gw] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hμ)
    have := hpow hCn tCn (le_refl 35)
    have e2 : 0 ≤ Cn * (a + 1) ^ 35 := by positivity
    linarith
  · have hx3 := k4.trans hx
    have hx0 := hhot0 hx3
    obtain ⟨m1, m2, m3, m4⟩ := hhot x hx3
    have r0 := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
    obtain ⟨r1, r2⟩ := hqm hx0
    have hPq0 : 0 < P ^ (-H₁) := Real.rpow_pos_of_pos hP _
    have e1 : Ch * q ≤ S ^ 2 * q := mul_le_mul_of_nonneg_right
      ((by rw [hS]; linarith : Ch ≤ S).trans hS2) (by linarith)
    have e2 := hpow (by positivity : 0 ≤ Ch * q) e1 (by norm_num : 22 ≤ 35)
    have e3 : Ch * (a + 1) ^ 22 * Ps ^ (-H₁) ≤ N * a ^ 35 * P ^ (-H₁) := by
      have e4 := mul_le_mul_of_nonneg_left hPsq (by positivity : 0 ≤ Ch * (a + 1) ^ 22)
      have e5 : Ch * q * (a + 1) ^ 22 ≤ N * a ^ 35 := by
        have : 0 ≤ Ch * q * (a + 1) ^ 22 := by positivity
        linarith
      have e6 := mul_le_mul_of_nonneg_right e5 hPq0.le
      linarith
    refine ⟨m2.trans (mul_le_mul_of_nonneg_right e3 r0),
      m3.trans (mul_le_mul_of_nonneg_right e3 r1.le),
      m4.trans (mul_le_mul_of_nonneg_right ?_ r1.le)⟩
    have e4 : |lam| + Ps ^ (-H₁) ≤ 2 * ((CL + 1) * (a + 1) ^ 4) / P := by
      have e5 : 2 / P ≤ 2 * (a + 1) ^ 4 / P := by
        refine div_le_div_of_nonneg_right ?_ hP.le
        have : 1 ≤ (a + 1) ^ 4 := one_le_pow₀ (by linarith)
        linarith
      have e6 : 2 * ((CL + 1) * (a + 1) ^ 4) / P = 2 * (CL * (a + 1) ^ 4) / P +
          2 * (a + 1) ^ 4 / P := by ring
      linarith
    have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ Ch * (a + 1) ^ 22)
    refine e5.trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hP.le
    have e6 : Ch * (CL + 1) ≤ S ^ 2 * q := by
      refine le_trans ?_ hSq
      have e7 : Ch * (CL + 1) ≤ S * S := mul_le_mul (by rw [hS]; linarith) (by rw [hS]; linarith)
        (by linarith) (by linarith)
      have e8 : S * S = S ^ 2 := by ring
      linarith
    have e7 := hpow (by positivity : 0 ≤ Ch * (CL + 1)) e6 (by norm_num : 26 ≤ 35)
    have e8 : Ch * (a + 1) ^ 22 * (2 * ((CL + 1) * (a + 1) ^ 4)) =
        2 * (Ch * (CL + 1) * (a + 1) ^ 26) := by ring
    rw [e8]; exact e7

/-- The facts depend only on the norms on `[0, ∞)` and are monotone in the constant. -/
lemma CentralRaw.congr {H₁ K₁ κ N N' a P ν μ lam : ℝ} {u u' v v' w w' z z' : ℝ → ℂ}
    (h : CentralRaw H₁ K₁ κ N a P ν μ lam u u' v v') (ha : 0 ≤ a) (hP : 0 < P) (hμ : 0 ≤ μ)
    (hlog : 100 ≤ Real.log P) (hc : 0 ≤ cutPoint (-K₁) P) (hκ : -K₁ ≤ κ) (hNN : N ≤ N')
    (e : ∀ x, 0 ≤ x → ‖w x‖ = ‖u x‖ ∧ ‖w' x‖ = ‖u' x‖ ∧ ‖z x‖ = ‖v x‖ ∧ ‖z' x‖ = ‖v' x‖) :
    CentralRaw H₁ K₁ κ N' a P ν μ lam w w' z z' := by
  have hP1 : 1 ≤ P := by
    by_contra hneg
    have := Real.log_nonpos hP.le (not_le.mp hneg).le
    linarith
  have hT : N * a ^ 35 ≤ N' * a ^ 35 := mul_le_mul_of_nonneg_right hNN (by positivity)
  refine ⟨h.lamb.trans (div_le_div_of_nonneg_right hT hP.le), fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hx0 := hc.trans hx
    obtain ⟨e1, e2, e3, e4⟩ := e x hx0
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h.out x hx
    have r := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
    rw [e1, e2, e3, e4]
    exact ⟨⟨k1.trans (mul_le_mul_of_nonneg_right hT r), k2.trans (mul_le_mul_of_nonneg_right hT r)⟩,
      k3.trans (mul_le_mul_of_nonneg_right hT hP.le), k4.trans (mul_le_mul_of_nonneg_right hT hP.le)⟩
  · rw [(e x hx.1).2.1]
    exact (h.cold x hx).trans (mul_le_mul_of_nonneg_right hT hμ)
  · have hx0 : 0 ≤ x := hc.trans ((cutPoint_mono hP1 hκ).trans hx)
    obtain ⟨e1, e2, e3, e4⟩ := e x hx0
    obtain ⟨k1, k2, k3⟩ := h.hot x hx
    have r := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (1 / 2 : ℝ)
    have r' := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (-(1 / 2 : ℝ))
    have q := Real.rpow_nonneg hP.le (-H₁)
    rw [e1, e2, e4]
    exact ⟨k1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT q) r),
      k2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT q) r'),
      k3.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hP.le) r')⟩

/-- A unimodular multiple has representatives of the same size. -/
lemma rep_norm_smul {a : ℝ} (ha : 0 < a) {φ φ₀ : (ouDomain ha).prod (ouDomain ha)} {c : ℂ}
    (hc : ‖c‖ = 1) (h : (φ : H2Space a) = c • (φ₀ : H2Space a)) {x : ℝ} (hx : 0 ≤ x) :
    ‖ouRep ha (φ : H2Space a).1 x‖ = ‖ouRep ha (φ₀ : H2Space a).1 x‖ ∧
    ‖ouRepD ha (φ : H2Space a).1 x‖ = ‖ouRepD ha (φ₀ : H2Space a).1 x‖ ∧
    ‖ouRep ha (φ : H2Space a).2 x‖ = ‖ouRep ha (φ₀ : H2Space a).2 x‖ ∧
    ‖ouRepD ha (φ : H2Space a).2 x‖ = ‖ouRepD ha (φ₀ : H2Space a).2 x‖ := by
  have hf : R10.pairFormDomain ha (φ₀ : H2Space a) := R10.pairFormDomain.of_ouDomain φ₀.2
  have hfc := hf.smul c
  obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp φ₀.2
  have d1 := CentralSp.ouRepD_smul_of_ouDomain ha c ⟨_, h1⟩ hx
  have d2 := CentralSp.ouRepD_smul_of_ouDomain ha c ⟨_, h2⟩ hx
  have d1' : ouRepD ha (c • (φ₀ : H2Space a).1) x = c * ouRepD ha (φ₀ : H2Space a).1 x := d1
  have d2' : ouRepD ha (c • (φ₀ : H2Space a).2) x = c * ouRepD ha (φ₀ : H2Space a).2 x := d2
  rw [h, Prod.smul_fst, Prod.smul_snd, ouRep_smul_of_mem ha c hf.1 hfc.1 hx,
    ouRep_smul_of_mem ha c hf.2 hfc.2 hx, d1', d2', norm_mul, norm_mul, norm_mul, norm_mul, hc]
  exact ⟨one_mul _, one_mul _, one_mul _, one_mul _⟩

/-- The realized operator of the constructed family for any profile with the same coefficients. -/
lemma linOp_eq_of_profile {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (ha : 0 < refA ν β) (Pr : CoupledProfile)
    (hE : Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν))
    (hμ : Pr.μ = refMu ν β)
    (hF : ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
    (D : ProfileCoupledData ν β (refA ν β)) :
    D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
  coupledLin_eq_of_eq_profile D.ha D.hν1 D.hν2 (by linarith [D.hν1])
    (D.hE_eq.trans hE.symm) (D.hμ_eq.trans hμ.symm)
    (fun x => (congrFun D.hF_eq x).trans (hF x).symm)

/-- The size of the weak eigenvalue separates it from the amplitude eigenvalue. -/
lemma weak_size {a P Ps ν l N₀ m : ℝ} (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 0 < P)
    (hPs0 : 0 < Ps) (hPs : Ps ≤ 2 * P) (h : |l * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2)
    (hm : |m| ≤ 24 * N₀ * a ^ 2 / P) (hN : 48 * N₀ < a ^ 2) :
    m ≠ l ∧ |l| ≤ 2 / (1 - ν) * (a + 1) ^ 4 / Ps := by
  have h1ν : 0 < 1 - ν := by linarith
  have ha0 : 0 < a := by linarith
  have hw : 0 < (1 - ν) * Ps / a ^ 4 := by positivity
  have h1 := abs_le.mp h
  have h2 : |l * ((1 - ν) * Ps / a ^ 4)| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith
  have h3 : 1 / 2 ≤ |l * ((1 - ν) * Ps / a ^ 4)| := by
    rw [le_abs]; right; linarith
  rw [abs_mul, abs_of_pos hw] at h2 h3
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h3
  constructor
  · intro hml
    rw [hml, le_div_iff₀ hP] at hm
    have h4 : |l| * ((1 - ν) * Ps) ≤ |l| * (1 / 2 * (2 * P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hPs hPs0.le (by norm_num)) (abs_nonneg _)
    have h5 : 48 * N₀ * a ^ 2 < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hN (by positivity)
    have h6 : a ^ 2 * a ^ 2 = a ^ 4 := by ring
    linarith
  · rw [le_div_iff₀ hPs0, div_mul_eq_mul_div, le_div_iff₀ h1ν]
    have h4 : a ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ ha0.le (by linarith) 4
    linarith

set_option maxHeartbeats 4000000 in
/-- **The pointwise facts of the two central columns of the constructed family.** For every fixed
`ν ∈ [½, 1)` with central eigenvalues `λ_s, λ_amp`, every `H₁ ≥ 1` and `K₁ ≥ 101` there are `κ`, `N` such
that for all large `β` and every realization of `𝓛_β`: there are eigenvectors `φ_s` for `λ_s` with
`‖φ_s‖ = 1` and `φ_amp` for `λ_amp` with `φ_{amp,u}(0) = 1`, and every such eigenvector satisfies
`‖φ‖ ≤ Na³⁵` and `CentralRaw`. -/
theorem central_raw_family {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) {H₁ K₁ : ℝ} (hH₁ : 1 ≤ H₁) (hK₁ : 101 ≤ K₁) :
    ∃ κ N : ℝ, K₁ + 2 ≤ κ ∧ 1 ≤ N ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ((∃ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamS β : ℂ) • (φ : H2Space (refA ν β)) ∧ ‖(φ : H2Space (refA ν β))‖ = 1) ∧
        ∃ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamA β : ℂ) • (φ : H2Space (refA ν β)) ∧
            ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) ∧
      ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
        (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
          l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
        ‖(φ : H2Space (refA ν β))‖ ≤ N * refA ν β ^ 35 ∧
        CentralRaw H₁ K₁ κ N (refA ν β) (Dyn.refP ν β) ν (refMu ν β) l
          (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
          (ouRep D.ha (φ : H2Space (refA ν β)).2) (ouRepD D.ha (φ : H2Space (refA ν β)).2) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀4 : 4 ≤ pocketN0 := four_le_pocketN0
  obtain ⟨Kh, Ch, Nm, ND, KA, KN, Cq, hKh, -, hCh, hNm, -, -, hKN, hCq, β₁, hh⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily (N₀ := pocketN0) (r := 1 / 4)
      (K_strip := K₁ + 1) (Hexp := H₁) (q := 0) hν1 hν2 le_rfl (by norm_num) le_rfl (by linarith)
      (by linarith) le_rfl
  obtain ⟨Kh', Ch', C2, CR, CJ, Cn, KA', KN', Cq', hKh', -, -, -, -, hCn, -, -, hCq', β₂, hv⟩ :=
    CentralSp.centralspacev4_variation_family canonColdFamily (N₀ := pocketN0) (r := 1 / 4)
      (R_end := 1) (J := 0) (Hexp := 1) (q := 0) hν1 hν2 le_rfl (by norm_num) le_rfl one_pos le_rfl
      one_pos le_rfl
  have hKh0 : 0 < Kh := by linarith
  obtain ⟨β₃, hid⟩ := h.ident
  obtain ⟨β₄, hs1⟩ := direct_scale_near (Cq := Cq) (ε := 1 / (100 * (Kh + 1))) hCq.le (by positivity)
  obtain ⟨β₅, hs2⟩ := direct_scale_near (Cq := Cq') (ε := 1 / (100 * (100 + 1))) hCq'.le (by norm_num)
  obtain ⟨β₆, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₇, hA⟩ := family_a_mu_large canonColdFamily (48 * pocketN0 + 1) one_pos
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (K₁ + 2) 1
  obtain ⟨CL, hCL⟩ : ∃ CL, CL = 2 / (1 - ν) + 12 * pocketN0 := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by rw [hCL]; positivity
  have hCL1 : 2 / (1 - ν) ≤ CL := by rw [hCL]; linarith
  have hCL2 : 12 * pocketN0 ≤ CL := by
    have : 0 ≤ 2 / (1 - ν) := by positivity
    rw [hCL]; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = Ch + Nm + Cn + CL + 1 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have h2H : 1 ≤ (2 : ℝ) ^ H₁ := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 36 * S ^ 2 * 2 ^ H₁ + 4 * KN + 1 := ⟨_, rfl⟩
  have hNS0 : 0 ≤ 2 ^ 36 * S ^ 2 * 2 ^ H₁ := by positivity
  have hN1 : 2 ^ 36 * S ^ 2 * 2 ^ H₁ ≤ N := by rw [hN]; linarith
  have hN2 : 4 * KN + 1 ≤ N := by rw [hN]; linarith
  refine ⟨Kh + 1, N, by linarith, by linarith,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ P₁)), fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hβ
  have F0 := hC β b6 ν hνI
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hlogβ : 10 ^ 6 ≤ Real.log β := F0.hlogβ
  have hβ1 : 1 < β := F0.hβ
  obtain ⟨hAa, hμpos, -⟩ := hA β b7 ν hνI
  have hAa' : 48 * pocketN0 + 1 ≤ refA ν β := hAa
  have hμ0 : 0 < refMu ν β := hμpos
  obtain ⟨a, ha⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; linarith
  have hlogP : 100 ≤ Real.log P := by
    have := Real.log_le_log (by linarith : 0 < β) hPβ
    rw [hP]; norm_num at hlogβ; linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have ha2 : 48 * pocketN0 < refA ν β ^ 2 := by
    have : refA ν β ≤ refA ν β ^ 2 := le_self_pow₀ ha1 (by norm_num)
    linarith
  -- the witnesses at the first scale
  obtain ⟨ha', Pr, R, Ps, l1, l2, φS, φA, ψA, e1, e2, e3, -, -, -, hPs0, hDir, -, n1, n2, n3, n4, n5,
    -, -, -, m2, m3, m4, m5, m6, -, m8, -, -, -, -, mS, mA, -, -, -, -, -, -, hS', hA', -⟩ :=
    hh β b1
  have hL := linOp_eq_of_profile hν1 hν2 hν0 ha' Pr e1 e2 e3 D
  have hEF : Pr.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext e3
  rw [e1, hEF, e2] at hDir
  have hnear := hs1 β b4 ν hν1 hν2 Ps hDir
  -- the witnesses at the second scale
  obtain ⟨ha'', Pr', R', Ps', l1', l2', φS', φA', ψA', e1', e2', e3', -, -, -, hPs0', hDir', -, n1',
    n2', n3', n4', n5', -, -, m2', m5', m6', -, -, -, -, -, -, -, -, -, -, -, hnS, hnA, -⟩ := hv β b2
  have hL' := linOp_eq_of_profile hν1 hν2 hν0 ha'' Pr' e1' e2' e3' D
  have hEF' : Pr'.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext e3'
  rw [e1', hEF', e2'] at hDir'
  rw [e2'] at hnS hnA
  have hnear' := hs2 β b5 ν hν1 hν2 Ps' hDir'
  rw [← hP] at hnear hnear'
  have hPsb : ∀ {q ε : ℝ}, 0 < q → |q / P - 1| ≤ ε → ε ≤ 1 / 2 → P / 2 ≤ q ∧ q ≤ 2 * P := by
    intro q ε hq h1 h2
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    have h5 : 1 / 2 ≤ q / P := by linarith
    have h6 : q / P ≤ 2 := by linarith
    rw [le_div_iff₀ hP0] at h5
    rw [div_le_iff₀ hP0] at h6
    exact ⟨by linarith, h6⟩
  obtain ⟨p1, p2⟩ := hPsb hPs0 hnear (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨p1', p2'⟩ := hPsb hPs0' hnear' (by norm_num)
  -- the size of the eigenvalues
  have hN₀0 : 0 < pocketN0 := by linarith
  have hl2 : |l2| ≤ 12 * pocketN0 * refA ν β ^ 2 / Ps := m2.le.trans m3
  have hl2' : |l2'| ≤ 12 * pocketN0 * refA ν β ^ 2 / Ps := m2'.le.trans m3
  have hto : 12 * pocketN0 * refA ν β ^ 2 / Ps ≤ 24 * pocketN0 * refA ν β ^ 2 / P := by
    rw [div_le_div_iff₀ hPs0 hP0]
    have := mul_le_mul_of_nonneg_left (by linarith : P ≤ 2 * Ps)
      (by positivity : 0 ≤ 12 * pocketN0 * refA ν β ^ 2)
    linarith
  obtain ⟨g1, g2⟩ := weak_size ha1 hν1 hν2 hP0 hPs0 p2 n3 (hl2.trans hto) ha2
  obtain ⟨g1', -⟩ := weak_size ha1 hν1 hν2 hP0 hPs0' p2' n3' (hl2'.trans hto) ha2
  have hP24 : 24 * pocketN0 * refA ν β ^ 2 / P ≤ 1 := by
    rw [div_le_one hP0]
    have h3 : refA ν β ≤ 3 * Real.log P := by
      have h4 : refA ν β ≤ 3 * Real.log β := F0.halog
      have h5 := Real.log_le_log (by linarith : 0 < β) hPβ
      rw [hP]; linarith
    have h4 := Real.pow_div_factorial_le_exp (Real.log P) (by linarith) 4
    rw [Real.exp_log hP0] at h4
    norm_num [Nat.factorial] at h4
    have h5 : 24 * pocketN0 * refA ν β ^ 2 ≤ refA ν β * refA ν β ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : refA ν β * refA ν β ^ 2 = refA ν β ^ 3 := by ring
    have h7 : refA ν β ^ 3 ≤ (3 * Real.log P) ^ 3 := pow_le_pow_left₀ ha0.le h3 3
    have h8 : (3 * Real.log P) ^ 3 = 27 * Real.log P ^ 3 := by ring
    have h9 : 1000 * Real.log P ^ 3 ≤ Real.log P * Real.log P ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.log_le_log (by linarith : 0 < β) hPβ
      rw [hP]; norm_num at hlogβ; linarith
    have h10 : Real.log P * Real.log P ^ 3 = Real.log P ^ 4 := by ring
    linarith
  -- identification
  have q1 : D.linOp φS = (l1 : ℂ) • (φS.1 : H2Space (refA ν β)) := by rw [hL]; exact n4
  have q2 : D.linOp φA = (l2 : ℂ) • (φA.1 : H2Space (refA ν β)) := by rw [hL]; exact m5
  have q1' : D.linOp φS' = (l1' : ℂ) • (φS'.1 : H2Space (refA ν β)) := by rw [hL']; exact n4'
  have q2' : D.linOp φA' = (l2' : ℂ) • (φA'.1 : H2Space (refA ν β)) := by rw [hL']; exact m5'
  have nS : ‖(φS.1 : H2Space (refA ν β))‖ = 1 := n5
  have nS' : ‖(φS'.1 : H2Space (refA ν β))‖ = 1 := n5'
  have vA : ouRep D.ha (φA.1 : H2Space (refA ν β)).1 0 = 1 := m6
  have vA' : ouRep D.ha (φA'.1 : H2Space (refA ν β)).1 0 = 1 := m6'
  have ne0 : ∀ w : H2Space (refA ν β), ouRep D.ha w.1 0 = 1 → w ≠ 0 := by
    intro w hw h0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hw
    exact zero_ne_one hw
  have hS0 : (φS.1 : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [nS]; exact one_pos)
  have hS0' : (φS'.1 : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [nS']; exact one_pos)
  have ha32 : 1 ≤ refA ν β / 32 := by linarith
  obtain ⟨i1, i2, i3, i4⟩ := hid β b3 D l1 l2 φS φA q1 hS0 q2 (ne0 _ vA) n1 (n2.trans ha32)
    (m4.trans ha32) g1
  obtain ⟨i1', i2', -, -⟩ := hid β b3 D l1' l2' φS' φA' q1' hS0' q2' (ne0 _ vA') n1'
    (n2'.trans ha32) (((hl2'.trans hto).trans hP24).trans ha32) g1'
  refine ⟨⟨⟨φS, by rw [← i1]; exact q1, nS⟩, φA, by rw [← i2]; exact q2, vA⟩,
    fun l φ hφ hor => ?_⟩
  -- the two columns
  have hcut : 0 ≤ cutPoint (-K₁) P := by
    obtain ⟨c1, c2⟩ := innerC0_bounds
    have e1 := hP₁ P (b8.trans (by rw [hP]; exact hPβ))
    rw [pow_one] at e1
    unfold cutPoint
    have e2 : -1 ≤ (-K₁ * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  have key : ∀ (φ₀ φ₀' : (ouDomain D.ha).prod (ouDomain D.ha)) (c c' : ℂ), ‖c‖ = 1 → ‖c'‖ = 1 →
      (φ : H2Space (refA ν β)) = c • (φ₀ : H2Space (refA ν β)) →
      (φ₀' : H2Space (refA ν β)) = c' • (φ₀ : H2Space (refA ν β)) →
      |l| ≤ CL * (refA ν β + 1) ^ 4 / Ps → |l| ≤ 1 →
      (∀ η : ℝ, |η| ≤ Kh * Real.log Ps →
        ‖ouRep D.ha (φ₀ : H2Space (refA ν β)).1 (xof Ps innerC0 η)‖ +
          ‖ouRep D.ha (φ₀ : H2Space (refA ν β)).2 (xof Ps innerC0 η)‖ +
          ‖ouRepD D.ha (φ₀ : H2Space (refA ν β)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
          ‖ouRepD D.ha (φ₀ : H2Space (refA ν β)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
            Nm * (refA ν β + 1) ^ 22) →
      (∀ x ≥ xof Ps innerC0 (Kh * Real.log Ps),
        ‖ouRep D.ha (φ₀ : H2Space (refA ν β)).2 x‖ ≤
          Ch * (refA ν β + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRep D.ha (φ₀ : H2Space (refA ν β)).1 x‖ ≤
          Ch * (refA ν β + 1) ^ 22 * Ps ^ (-H₁) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRepD D.ha (φ₀ : H2Space (refA ν β)).1 x‖ ≤
          Ch * (refA ν β + 1) ^ 22 * Ps ^ (-H₁) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD D.ha (φ₀ : H2Space (refA ν β)).2 x‖ ≤
          Ch * (refA ν β + 1) ^ 22 * (|l| + Ps ^ (-H₁)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      (∀ x ∈ Icc 0 (stripX Ps' (-(100 * Real.log Ps'))),
        gw (refA ν β / ν) x * ‖ouRepD D.ha (φ₀' : H2Space (refA ν β)).1 x‖ ≤
          Cn * (refA ν β + 1) ^ 35 * refMu ν β) →
      CentralRaw H₁ K₁ (Kh + 1) N (refA ν β) P ν (refMu ν β) l
        (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
        (ouRep D.ha (φ : H2Space (refA ν β)).2) (ouRepD D.ha (φ : H2Space (refA ν β)).2) := by
    intro φ₀ φ₀' c c' hc hc' hcφ hcφ' hl hl1 hmode hhot hnat
    have hraw := central_raw_of (a := refA ν β) (P := P) (Ps := Ps) (Ps' := Ps') (ν := ν)
      (μ := refMu ν β) (lam := l) (Kh := Kh) (Ch := Ch) (Nm := Nm) (Cn := Cn) (CL := CL) (S := S)
      ha1 hP0 hlogP hH₁ hK₁ hKh hcut hμ0.le hCh hNm hCn hCL0 hS hnear hnear' hmode hhot
      (fun x hx => by
        rw [← (rep_norm_smul D.ha hc' hcφ' hx.1).2.1]; exact hnat x hx) hl hl1
    exact hraw.congr ha0.le hP0 hμ0.le hlogP hcut (by linarith) hN1
      (fun x hx => rep_norm_smul D.ha hc hcφ hx)
  have hunit : ∀ {w w₀ : H2Space (refA ν β)} {c : ℂ}, ‖w‖ = 1 → ‖w₀‖ = 1 → w = c • w₀ → ‖c‖ = 1 := by
    intro w w₀ c h1 h2 h3
    rw [h3, norm_smul, h2, mul_one] at h1; exact h1
  have hunitA : ∀ (w w₀ : (ouDomain D.ha).prod (ouDomain D.ha)) (c : ℂ),
      ouRep D.ha (w : H2Space (refA ν β)).1 0 = 1 → ouRep D.ha (w₀ : H2Space (refA ν β)).1 0 = 1 →
      (w : H2Space (refA ν β)) = c • (w₀ : H2Space (refA ν β)) → c = 1 := by
    intro w w₀ c h1 h2 h3
    have hf : R10.pairFormDomain D.ha (w₀ : H2Space (refA ν β)) := R10.pairFormDomain.of_ouDomain w₀.2
    rw [h3, Prod.smul_fst, ouRep_smul_of_mem D.ha c hf.1 (hf.smul c).1 le_rfl, h2, mul_one] at h1
    exact h1
  have ha35 : 1 ≤ refA ν β ^ 35 := one_le_pow₀ ha1
  rw [← hP]
  rcases hor with ⟨hl, hn⟩ | ⟨hl, hn⟩
  · obtain ⟨c, hc⟩ := i3 φ (by rw [← hl]; exact hφ)
    obtain ⟨c', hc'⟩ := i3 φS' (by rw [← i1']; exact q1')
    have hll : l = l1 := hl.trans i1.symm
    refine ⟨?_, key φS φS' c c' (hunit hn nS hc) (hunit nS' nS hc') hc hc' ?_ ?_ mS ?_ hnS⟩
    · rw [hn]
      exact one_le_mul_of_one_le_of_one_le (by linarith) ha35
    · rw [hll]
      refine g2.trans (div_le_div_of_nonneg_right ?_ hPs0.le)
      exact mul_le_mul_of_nonneg_right hCL1 (by positivity)
    · rw [hll]; exact n2
    · intro x hx
      obtain ⟨t1, t2, t3, -, t4⟩ := hS' x hx
      rw [hll]
      exact ⟨t1, t2, t3, t4⟩
  · obtain ⟨c, hc⟩ := i4 φ (by rw [← hl]; exact hφ)
    obtain ⟨c', hc'⟩ := i4 φA' (by rw [← i2']; exact q2')
    have hll : l = l2 := hl.trans i2.symm
    have c1 := hunitA φ φA c hn vA hc
    have c1' := hunitA φA' φA c' vA' vA hc'
    refine ⟨?_, key φA φA' c c' (by rw [c1, norm_one]) (by rw [c1', norm_one]) hc hc' ?_ ?_ mA ?_ hnA⟩
    · have h3 : ‖(φA.1 : H2Space (refA ν β))‖ ≤ KN * (refA ν β + 1) ^ 2 := m8
      rw [hc, c1, one_smul]
      refine h3.trans ?_
      have h4 : (refA ν β + 1) ^ 2 ≤ (2 * refA ν β) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 : (2 * refA ν β) ^ 2 = 4 * refA ν β ^ 2 := by ring
      have h6 : refA ν β ^ 2 ≤ refA ν β ^ 35 := pow_le_pow_right₀ ha1 (by norm_num)
      have h7 := mul_le_mul_of_nonneg_left (h4.trans (h5.le.trans (by linarith :
        4 * refA ν β ^ 2 ≤ 4 * refA ν β ^ 35))) hKN
      have h8 := mul_le_mul_of_nonneg_right hN2 (by positivity : 0 ≤ refA ν β ^ 35)
      linarith
    · rw [hll]
      refine hl2.trans (div_le_div_of_nonneg_right ?_ hPs0.le)
      have h4 : refA ν β ^ 2 ≤ (refA ν β + 1) ^ 4 :=
        (pow_le_pow_left₀ ha0.le (by linarith) 2).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      exact mul_le_mul hCL2 h4 (by positivity) hCL0
    · rw [hll]; exact m4
    · intro x hx
      obtain ⟨t1, t2, t3, -, t4⟩ := hA' x hx
      rw [hll]
      exact ⟨t1, t2, t3, t4⟩

/-- **The normalized central columns exist**: for all large `β` and every realization of `𝓛_β` there are
eigenvectors `φ_s` for `λ_s` with `‖φ_s‖ = 1` and `φ_amp` for `λ_amp` with `φ_{amp,u}(0) = 1`. -/
theorem central_columns_exist {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      (∃ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamS β : ℂ) • (φ : H2Space (refA ν β)) ∧ ‖(φ : H2Space (refA ν β))‖ = 1) ∧
        ∃ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lamA β : ℂ) • (φ : H2Space (refA ν β)) ∧
            ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 := by
  obtain ⟨κ, N, -, -, β₀, h1⟩ := central_raw_family hν1 hν2 h (H₁ := 1) (K₁ := 101) le_rfl le_rfl
  exact ⟨β₀, fun β hβ D => (h1 β hβ D).1⟩

end ThermoBlowup.CentralCol
