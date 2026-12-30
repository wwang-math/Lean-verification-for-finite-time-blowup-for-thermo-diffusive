import ThermoBlowup.BootstrapBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Exact identities on a chart interval: `fimiv7:rawvector`, `fimiv7:phase`, `fimiv7:defect`,
`fimiv7:lambda2`

These four results of the evolution part are exact algebraic identities between the unknowns
of the chart (fields, filter variable, phase) once the linear operators are given. The
operators (`𝓛_β`, the projections, the pin `ℓ`, the rows) are abstract linear maps here, and the
time derivatives are given vectors related by the hypotheses that the paper derives by
differentiating along the chart.

* `rawvector_correction`, `rawvector_modal`, `rawvector_modal_hasDerivAt`
  (Lemma `fimiv7:rawvector`): on pairs `Z = (u, v)`, `εZ - μE₁₁Z = (e + 2bμ)Z + μE₂₂Z` when
  `ε = e + (1 + 2b)μ`; pairing `Z_s = [𝓛 + cD + ε - μE₁₁]Z + G + 𝒩` with a row `ψ𝓛 = λψ`
  gives `(d/ds)ψ(Z) = (λ + e + 2bμ)ψ(Z) + μψ((0, v)) + cψ(DZ) + ψ(G) + ψ(𝒩) + eψ̇(Z)`.
* `phase_sigma`, `phase_bs`, `phase_hs`, `phase_bound` (Lemma `fimiv7:phase`): with
  `σ = Σ cᵢψᵢ`, `σ(𝓛U + εU + G_U) = Σ cᵢ(λᵢ + ε)qᵢ + σ(G_U)`; differentiating the gauge
  `bδ_G = k + σV` gives `b_s = k_s + Σ cᵢ(λᵢ + ε)qᵢ + σ(G_U) + eσ̇(U)`; inserting
  `G_U = cDV + X + beḞ_a + b(2h_s - ε)F_a`, `b_s = Ah_s` and `c = 2ab - h_s` gives
  `h_s[A + σ(DV) - 2b(1 - δ_G)] = 𝔥`; a bracket `≥ 1/2` gives `|h_s| ≤ 2|𝔥|`, and
  `|c| ≤ 2a|b| + |h_s|`.
* `defect_frozen`, `defect_ambient` (Lemma `fimiv7:defect`): with `E_st` and `J_st` as in
  the paper, `(W̄, k̄)' = B_s(W̄, k̄) + (H_t + J_st, 0) + (-F_sE_st, E_st)` and
  `R̄' = 𝒜_sR̄ + H_t + (𝓛_t - 𝓛_s)R̄ + (𝓛_s + a_s)Π_sR̄`.
* `lambda2_column`, `lambda2_k_limit` (Corollary `fimiv7:lambda2`): from `𝓛F_a = 2aF_a + 2μF₀`
  and `Π₂𝓛 = 𝓛Π₂`, `ϱ₂ = Π₂F_a - F_a` satisfies `(2a - 𝓛)ϱ₂ = 2μ(I - Π₂)F₀`; and
  `λ₂k₂ = 2a(1 + o(1))` for `k₂ = Pℓφ₂/(λ₂ + P)` when `λ₂/(2a) → 1`, `ℓφ₂ → 1`, `a/P → 0`.

> **Lemma `fimiv7:rawvector`.** `Z_s = [𝓛_β + cD + εI - μE₁₁]Z + G_chart + 𝒩(Z)`; for any
> family of dual rows `ψ(s)` of `𝓛_{β(s)}` with eigenvalue `λ(s)`,
> `(d/ds)ψ(Z) = (λ + e + 2bμ)ψ(Z) + μψ((0, v)) + cψ(DZ) + ψ(G_chart) + ψ(𝒩(Z)) + eψ̇(Z)`.

> **Lemma `fimiv7:phase`.** `b_s = k_s + Σᵢcᵢ(λᵢ + ε)qᵢ + σ(𝒢_U) + eσ̇(U)`, and with `b_s = Ah_s`,
> `c = 2ab - h_s`: `h_s[A + σ(DV) - 2b(1 - δ_G)] = 𝔥`. Under (H1)–(H3), `|h_s| ≤ …`,
> `|c| ≤ 2a|b| + |h_s|`.

> **Lemma `fimiv7:defect`.** With `E_st = (P_tℓ_t - P_sℓ_s)W̄_t - ε_tk̄_t`,
> `(W̄, k̄)' = B_s(W̄, k̄) + (H_t + J_st, 0) + (-F_sE_st, E_st)` exactly, and
> `R̄' = 𝒜_sR̄ + H_t + (𝓛_t - 𝓛_s)R̄ + (𝓛_s + a_s)Π_sR̄`.

> **Corollary `fimiv7:lambda2`.** Normalize `ψ₂(F_a) = 1`. Then `φ₂ = F_a + ϱ₂` with
> `ϱ₂ = -(I - Π₂)F_a = 2μ(2a - 𝓛)⁻¹(I - Π₂)F₀`, …, and `λ₂k₂ = 2a(1 + o(1))`.
-/

namespace ThermoBlowup

open Filter Topology

/-! ### `fimiv7:rawvector` -/

section Raw

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **Lemma `fimiv7:rawvector`, the two descriptions of the correction.** On pairs
`Z = (u, v)`, `εZ - μE₁₁Z = (e + 2bμ)Z + μE₂₂Z` when `ε = e + (1 + 2b)μ`. -/
theorem rawvector_correction {e b μ ε : ℝ} (hε : ε = e + (1 + 2 * b) * μ) (u v : M) :
    ε • (u, v) - μ • (u, (0 : M)) = (e + 2 * b * μ) • (u, v) + μ • ((0 : M), v) := by
  subst hε
  refine Prod.ext ?_ ?_
  · show (e + (1 + 2 * b) * μ) • u - μ • u = (e + 2 * b * μ) • u + μ • (0 : M)
    module
  · show (e + (1 + 2 * b) * μ) • v - μ • (0 : M) = (e + 2 * b * μ) • v + μ • v
    module

/-- **Lemma `fimiv7:rawvector`, the modal pairing.** If `ψ𝓛 = λψ` and `ε = e + (1 + 2b)μ`, then
`ψ([𝓛 + cD + ε - μE₁₁]Z + G + 𝒩) = (λ + e + 2bμ)ψ(Z) + μψ((0, v)) + cψ(DZ) + ψ(G) + ψ(𝒩)`. -/
theorem rawvector_modal (ψ : M × M →ₗ[ℝ] ℝ) (L D : M × M →ₗ[ℝ] M × M) {lam e b μ ε c : ℝ}
    (hψ : ∀ Z, ψ (L Z) = lam * ψ Z) (hε : ε = e + (1 + 2 * b) * μ) (u v : M) (G N : M × M) :
    ψ (L (u, v) + c • D (u, v) + ε • (u, v) - μ • (u, (0 : M)) + G + N) =
      (lam + e + 2 * b * μ) * ψ (u, v) + μ * ψ ((0 : M), v) + c * ψ (D (u, v)) + ψ G + ψ N := by
  have hsplit : ψ (u, (0 : M)) = ψ (u, v) - ψ ((0 : M), v) := by
    rw [← map_sub]
    congr 1
    refine Prod.ext ?_ ?_
    · show u = u - 0
      rw [sub_zero]
    · show (0 : M) = v - v
      rw [sub_self]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hψ]
  rw [hsplit, hε]
  ring

end Raw

/-- **Lemma `fimiv7:rawvector`, equation `fimiv7:modal`.** Let `ψ(s)` be a differentiable family
of rows with `ψ' = eψ̇` and `ψ(s)𝓛 = λψ(s)`, and let `Z` solve
`Z_s = [𝓛 + cD + ε - μE₁₁]Z + G + 𝒩` at `s`, with `ε = e + (1 + 2b)μ`. Then
`(d/ds)ψ(Z) = (λ + e + 2bμ)ψ(Z) + μψ((0, v)) + cψ(DZ) + ψ(G) + ψ(𝒩) + eψ̇(Z)`. -/
theorem rawvector_modal_hasDerivAt {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {ψ : ℝ → (M × M) →L[ℝ] ℝ} {ψd : (M × M) →L[ℝ] ℝ} {Z : ℝ → M × M}
    {L D : (M × M) →L[ℝ] (M × M)} {G N : M × M} {lam e b μ ε c s : ℝ}
    (hψ : HasDerivAt ψ (e • ψd) s)
    (hZ : HasDerivAt Z (L (Z s) + c • D (Z s) + ε • Z s - μ • ((Z s).1, (0 : M)) + G + N) s)
    (heig : ∀ W, ψ s (L W) = lam * ψ s W) (hε : ε = e + (1 + 2 * b) * μ) :
    HasDerivAt (fun t => ψ t (Z t))
      ((lam + e + 2 * b * μ) * ψ s (Z s) + μ * ψ s ((0 : M), (Z s).2) + c * ψ s (D (Z s))
        + ψ s G + ψ s N + e * ψd (Z s)) s := by
  have hsplit : ψ s ((Z s).1, (0 : M)) = ψ s (Z s) - ψ s ((0 : M), (Z s).2) := by
    rw [← map_sub]
    congr 1
    refine Prod.ext ?_ ?_
    · show (Z s).1 = (Z s).1 - 0
      rw [sub_zero]
    · show (0 : M) = (Z s).2 - (Z s).2
      rw [sub_self]
  have h := hψ.clm_apply hZ
  convert h using 1
  simp only [map_add, map_sub, map_smul, smul_eq_mul, heig, smul_apply]
  rw [hsplit, hε]
  ring

/-! ### `fimiv7:phase` -/

section Phase

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **Lemma `fimiv7:phase`, the central rows.** With `σ = Σᵢ cᵢψᵢ` and `ψᵢ𝓛 = λᵢψᵢ`,
`σ(𝓛U + εU + G_U) = Σᵢ cᵢ(λᵢ + ε)ψᵢ(U) + σ(G_U)`. -/
theorem phase_sigma {ι : Type*} (S : Finset ι) (c lam : ι → ℝ) (ψ : ι → M →ₗ[ℝ] ℝ)
    (L : M →ₗ[ℝ] M) (U GU : M) (ε : ℝ) (hψ : ∀ i ∈ S, ∀ x, ψ i (L x) = lam i * ψ i x) :
    (∑ i ∈ S, c i • ψ i) (L U + ε • U + GU) =
      ∑ i ∈ S, c i * (lam i + ε) * ψ i U + (∑ i ∈ S, c i • ψ i) GU := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [LinearMap.smul_apply, map_add, map_smul, hψ i hi, smul_eq_mul]
  ring

/-- **Lemma `fimiv7:phase`, equation `fimiv7:bs`.** Differentiating the gauge `bδ_G = k + σV`,
with `δ_G = 1 - σF_a`, `δ̇_G = -σ̇F_a - σḞ_a`, `U = V + bF_a`, `V_s = U_s - b_sF_a - beḞ_a` and
`σ(U_s) = S + σ(G_U)`, gives `b_s = k_s + S + σ(G_U) + eσ̇(U)`. -/
theorem phase_bs (σ σd : M →ₗ[ℝ] ℝ) {U V Us Vs Fa Fad GU : M} {b bs ks e δG S : ℝ}
    (hδ : δG = 1 - σ Fa) (hU : U = V + b • Fa)
    (hdiff : bs * δG + b * e * (-σd Fa - σ Fad) = ks + σ Vs + e * σd V)
    (hVs : Vs = Us - bs • Fa - (b * e) • Fad) (hUs : σ Us = S + σ GU) :
    bs = ks + S + σ GU + e * σd U := by
  rw [hVs] at hdiff
  simp only [map_sub, map_smul, smul_eq_mul] at hdiff
  rw [hUs, hδ] at hdiff
  rw [hU]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination hdiff

/-- **Lemma `fimiv7:phase`, equation `fimiv7:hs`.** If `b_s = k_s + S + σ(G_U) + eσ̇(U)` with
`G_U = cDV + X + beḞ_a + b(2h_s - ε)F_a`, `δ_G = 1 - σF_a`, `b_s = Ah_s` and `c = 2ab - h_s`, then
`h_s[A + σ(DV) - 2b(1 - δ_G)] = k_s + S + 2abσ(DV) + σ(X) + beσ(Ḟ_a) - bε(1 - δ_G) + eσ̇(U)`. -/
theorem phase_hs (σ σd : M →ₗ[ℝ] ℝ) {U DV X Fa Fad : M} {a b bs hs c A ks e ε δG S : ℝ}
    (hbs : bs = ks + S + σ (c • DV + X + (b * e) • Fad + (b * (2 * hs - ε)) • Fa) + e * σd U)
    (hδ : δG = 1 - σ Fa) (hA : bs = A * hs) (hc : c = 2 * a * b - hs) :
    hs * (A + σ DV - 2 * b * (1 - δG)) =
      ks + S + 2 * a * b * σ DV + σ X + b * e * σ Fad - b * ε * (1 - δG) + e * σd U := by
  simp only [map_add, map_smul, smul_eq_mul] at hbs
  rw [hA, hc] at hbs
  rw [hδ]
  linear_combination hbs

end Phase

/-- **Lemma `fimiv7:phase`, the bounds.** If the bracket `B` of `fimiv7:hs` is at least `1/2`
then `|h_s| ≤ 2|𝔥|`, and `c = 2ab - h_s` gives `|c| ≤ 2a|b| + |h_s|`. -/
theorem phase_bound {hs B H a b c : ℝ} (hB : 1 / 2 ≤ B) (hH : hs * B = H) (ha : 0 ≤ a)
    (hc : c = 2 * a * b - hs) : |hs| ≤ 2 * |H| ∧ |c| ≤ 2 * a * |b| + |hs| := by
  refine ⟨?_, ?_⟩
  · have hB0 : 0 < B := by linarith
    have h1 : |hs| * B = |H| := by rw [← hH, abs_mul, abs_of_pos hB0]
    nlinarith [abs_nonneg hs]
  · rw [hc]
    calc |2 * a * b - hs| ≤ |2 * a * b| + |hs| := abs_sub _ _
      _ = 2 * a * |b| + |hs| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ha]

/-! ### `fimiv7:defect` -/

section Defect

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Lemma `fimiv7:defect`, equation `fimiv7:frozeneq`.** Let `𝒜_j = 𝓛_j - (𝓛_j + a_j)Π_j`,
`B_s(W, k) = (𝒜_s(W + kF_s) - (P_sℓ_sW)F_s, P_sℓ_sW)`, `W̄ = R̄ - k̄F_t` with `Π_tR̄ = 0`, and let
the derivatives satisfy `R̄' = 𝒜_tR̄ + H_t`, `k̄' = P_tℓ_tW̄ - ε_tk̄`,
`W̄' = R̄' - k̄'F_t - k̄e_tḞ_t`, with `𝓛_jF_j = 2a_jF_j + 2μ_jF⁰_j`. Then, with
`E_st = (P_tℓ_t - P_sℓ_s)W̄ - ε_tk̄` and `J_st` as in the paper,
`W̄' = B_s(W̄, k̄)₁ + H_t + J_st - E_stF_s` and `k̄' = B_s(W̄, k̄)₂ + E_st`. -/
theorem defect_frozen (Lt Ls PrT PrS : V →ₗ[ℝ] V) (ℓt ℓs : V →ₗ[ℝ] ℝ)
    {Pt Ps aT aS μT μS εt et kb kd E : ℝ} {Ft Fs F0t F0s Fdt Ht Rb Rd Wb Wd J : V}
    (hW : Wb = Rb - kb • Ft) (hPr : PrT Rb = 0)
    (hR : Rd = Lt Rb - (Lt (PrT Rb) + aT • PrT Rb) + Ht)
    (hk : kd = Pt * ℓt Wb - εt * kb)
    (hWd : Wd = Rd - kd • Ft - (kb * et) • Fdt)
    (hLt : Lt Ft = (2 * aT) • Ft + (2 * μT) • F0t)
    (hLs : Ls Fs = (2 * aS) • Fs + (2 * μS) • F0s)
    (hE : E = Pt * ℓt Wb - Ps * ℓs Wb - εt * kb)
    (hJ : J = Lt Wb - Ls Wb
      + kb • ((2 * aT) • Ft + (2 * μT) • F0t - (2 * aS) • Fs - (2 * μS) • F0s)
      + (Ls (PrS (Rb - kb • (Ft - Fs))) + aS • PrS (Rb - kb • (Ft - Fs)))
      - (kb * et) • Fdt - kd • (Ft - Fs)) :
    Wd = (Ls (Wb + kb • Fs) - (Ls (PrS (Wb + kb • Fs)) + aS • PrS (Wb + kb • Fs))
          - (Ps * ℓs Wb) • Fs) + Ht + J - E • Fs ∧
      kd = Ps * ℓs Wb + E := by
  refine ⟨?_, by rw [hE, hk]; ring⟩
  rw [hWd, hR, hJ, hE, hk, hPr, hW]
  simp only [map_add, map_sub, map_smul, map_zero, smul_zero, add_zero, smul_eq_mul, hLt, hLs]
  module

/-- **Lemma `fimiv7:defect`, equation `fimiv7:ambient`.** If `Π_tR̄ = 0` and
`R̄' = 𝒜_tR̄ + H_t`, then `R̄' = 𝒜_sR̄ + H_t + (𝓛_t - 𝓛_s)R̄ + (𝓛_s + a_s)Π_sR̄`. -/
theorem defect_ambient (Lt Ls PrT PrS : V →ₗ[ℝ] V) {aT aS : ℝ} {Ht Rb Rd : V}
    (hPr : PrT Rb = 0) (hR : Rd = Lt Rb - (Lt (PrT Rb) + aT • PrT Rb) + Ht) :
    Rd = (Ls Rb - (Ls (PrS Rb) + aS • PrS Rb)) + Ht + (Lt Rb - Ls Rb)
      + (Ls (PrS Rb) + aS • PrS Rb) := by
  rw [hR]
  simp only [hPr, map_zero, smul_zero, add_zero, sub_zero]
  abel

/-! ### `fimiv7:lambda2` -/

/-- **Corollary `fimiv7:lambda2`, the column.** If `𝓛F_a = 2aF_a + 2μF₀` and `Π₂` commutes
with `𝓛`, then `ϱ₂ = Π₂F_a - F_a` satisfies `(2a - 𝓛)ϱ₂ = 2μ(I - Π₂)F₀`. -/
theorem lambda2_column (L Pr : V →ₗ[ℝ] V) {Fa F0 : V} {a μ : ℝ}
    (hcomm : ∀ x, Pr (L x) = L (Pr x)) (hfam : L Fa = (2 * a) • Fa + (2 * μ) • F0) :
    (2 * a) • (Pr Fa - Fa) - L (Pr Fa - Fa) = (2 * μ) • (F0 - Pr F0) := by
  have h1 : L (Pr Fa) = (2 * a) • Pr Fa + (2 * μ) • Pr F0 := by
    rw [← hcomm, hfam, map_add, map_smul, map_smul]
  rw [map_sub, h1, hfam]
  module

end Defect

/-- **Corollary `fimiv7:lambda2`, `λ₂k₂ = 2a(1 + o(1))`.** If `k₂ = Pℓφ₂/(λ₂ + P)`,
`λ₂/(2a) → 1`, `ℓφ₂ → 1` and `a/P → 0`, then `λ₂k₂/(2a) → 1`. -/
theorem lambda2_k_limit {ι : Type*} {l : Filter ι} {lam a P ℓφ : ι → ℝ}
    (hP : ∀ i, 0 < P i) (ha : ∀ i, 0 < a i)
    (h1 : Tendsto (fun i => lam i / (2 * a i)) l (𝓝 1)) (h2 : Tendsto ℓφ l (𝓝 1))
    (h3 : Tendsto (fun i => a i / P i) l (𝓝 0)) :
    Tendsto (fun i => lam i * (P i * ℓφ i / (lam i + P i)) / (2 * a i)) l (𝓝 1) := by
  have h4 : Tendsto (fun i => lam i / P i) l (𝓝 0) := by
    have h := h1.mul (h3.const_mul 2)
    simp only [mul_zero] at h
    refine h.congr fun i => ?_
    have ha' := (ha i).ne'
    have hP' := (hP i).ne'
    field_simp
  have hc : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have h5 := (h1.mul h2).mul (hc.div (hc.add h4) (by norm_num : (1 : ℝ) + 0 ≠ 0))
  simp only [add_zero, div_one, mul_one] at h5
  refine h5.congr fun i => ?_
  show lam i / (2 * a i) * ℓφ i * (1 / (1 + lam i / P i)) = _
  rw [one_add_div (hP i).ne', one_div_div]
  ring

end ThermoBlowup
