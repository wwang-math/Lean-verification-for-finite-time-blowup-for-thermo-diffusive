import ThermoBlowup.FrozenEvolution

/-!
# The amplitude eigenvalue is positive: `ampoverlapv4:positive`

The corollary is a computation with limits along the family of profiles. The inputs are the
dual normalization `1 = cI₀(1 + o(1)) + Jφ_amp` with `Jφ_amp = o(1)` (from the amplitude-adjoint
decomposition and the core overlap), `ψ(F₀)/f₀ = cI₀ + J(U₀, 0)` with `J(U₀, 0) = o(1)`,
`n/f₀ → 1` (the amplitude theorem), the projected family equation `λ_amp n = γψ(F₀)`, and
`γ/μ → ν⁻¹` (`ampoverlapv4:gamma`). The family is indexed by a filter `l`.

* `amp_normalization`: `cI₀ → 1`.
* `amp_coefficient_pos`: `c > 0` eventually (for `I₀ > 0`).
* `amp_overlap_limit`: `ψ(F₀)/f₀ → 1`.
* `amp_eigenvalue_limit`: `λ_amp/μ → ν⁻¹`.
* `amp_eigenvalue_pos`: `λ_amp > 0` eventually.

> **Corollary `ampoverlapv4:positive`.** For every fixed `ν ∈ [1/2, 1)` in the constructed
> central splitting, `λ_amp = ν⁻¹μ(1 + o(1)) > 0`. In the core normalization the coefficient
> `c` of Theorem `ampadjv4:theorem` is positive and `cI₀ = 1 + o(1)`.
> *Proof.* `1 = cI₀(1 + o(1)) + Jφ_amp` with `|Jφ_amp| ≤ N(a)μP = o(1)`, so `cI₀ = 1 + o(1)`
> and `c > 0`; `ψ(F₀)/f₀ = cI₀ + J(U₀, 0) = 1 + o(1)`; `n/f₀ = 1 + o(1)`; projecting the family
> equation, `λ_amp n = γψ(F₀)`; divide by `n` and `μ` and use `γ/μ → ν⁻¹`.
-/

namespace ThermoBlowup

open Filter Topology

variable {ι : Type*} {l : Filter ι}

/-- **Corollary `ampoverlapv4:positive`, the core normalization.** If
`1 = cI₀(1 + e) + j` with `e, j → 0`, then `cI₀ → 1`. -/
theorem amp_normalization {c I₀ e j : ι → ℝ}
    (hid : ∀ i, 1 = c i * I₀ i * (1 + e i) + j i)
    (he : Tendsto e l (𝓝 0)) (hj : Tendsto j l (𝓝 0)) :
    Tendsto (fun i => c i * I₀ i) l (𝓝 1) := by
  have hc : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have h2 : Tendsto (fun i => 1 + e i) l (𝓝 (1 + 0)) := hc.add he
  rw [add_zero] at h2
  have h1 : Tendsto (fun i => (1 - j i) / (1 + e i)) l (𝓝 ((1 - 0) / 1)) :=
    (hc.sub hj).div h2 one_ne_zero
  rw [sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [h2.eventually_ne one_ne_zero] with i hi
  rw [div_eq_iff hi]
  linarith [hid i]

/-- **Corollary `ampoverlapv4:positive`, positivity of `c`.** If `cI₀ → 1` and `I₀ > 0`, then
`c > 0` eventually. -/
theorem amp_coefficient_pos {c I₀ : ι → ℝ} (hI : ∀ i, 0 < I₀ i)
    (h : Tendsto (fun i => c i * I₀ i) l (𝓝 1)) : ∀ᶠ i in l, 0 < c i := by
  filter_upwards [h.eventually (eventually_gt_nhds one_pos)] with i hi
  by_contra hc
  nlinarith [not_lt.mp hc, hI i]

/-- **Corollary `ampoverlapv4:positive`, the overlap with `F₀`.** If
`ψ(F₀)/f₀ = cI₀ + J(U₀, 0)` with `cI₀ → 1` and `J(U₀, 0) → 0`, then `ψ(F₀)/f₀ → 1`. -/
theorem amp_overlap_limit {c I₀ J ψF f₀ : ι → ℝ} (hψ : ∀ i, ψF i / f₀ i = c i * I₀ i + J i)
    (hc : Tendsto (fun i => c i * I₀ i) l (𝓝 1)) (hJ : Tendsto J l (𝓝 0)) :
    Tendsto (fun i => ψF i / f₀ i) l (𝓝 1) := by
  have h := hc.add hJ
  rw [add_zero] at h
  exact h.congr fun i => (hψ i).symm

/-- **Corollary `ampoverlapv4:positive`, the eigenvalue.** If `λn = γψ(F₀)` with `n, f₀, μ ≠ 0`,
`n/f₀ → 1`, `ψ(F₀)/f₀ → 1` and `γ/μ → ν⁻¹`, then `λ/μ → ν⁻¹`. Only the normalization `n` and `μ`
are divided by. -/
theorem amp_eigenvalue_limit {lam n γ ψF f₀ μ : ι → ℝ} {ν : ℝ}
    (hid : ∀ i, lam i * n i = γ i * ψF i) (hn : ∀ i, n i ≠ 0) (hf : ∀ i, f₀ i ≠ 0)
    (hμ : ∀ i, μ i ≠ 0)
    (h1 : Tendsto (fun i => n i / f₀ i) l (𝓝 1)) (h2 : Tendsto (fun i => ψF i / f₀ i) l (𝓝 1))
    (h3 : Tendsto (fun i => γ i / μ i) l (𝓝 ν⁻¹)) :
    Tendsto (fun i => lam i / μ i) l (𝓝 ν⁻¹) := by
  have h := (h3.mul h2).div h1 one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr fun i => ?_
  show γ i / μ i * (ψF i / f₀ i) / (n i / f₀ i) = lam i / μ i
  have hl : lam i = γ i * ψF i / n i := by
    rw [eq_div_iff (hn i)]
    exact hid i
  have hn' := hn i
  have hf' := hf i
  have hμ' := hμ i
  rw [hl]
  field_simp

/-- **Corollary `ampoverlapv4:positive`, positivity of `λ_amp`.** If `λ/μ → ν⁻¹` with `ν > 0`
and `μ > 0`, then `λ > 0` eventually. -/
theorem amp_eigenvalue_pos {lam μ : ι → ℝ} {ν : ℝ} (hν : 0 < ν) (hμ : ∀ i, 0 < μ i)
    (h : Tendsto (fun i => lam i / μ i) l (𝓝 ν⁻¹)) : ∀ᶠ i in l, 0 < lam i := by
  filter_upwards [h.eventually (eventually_gt_nhds (inv_pos.mpr hν))] with i hi
  have h2 := mul_pos hi (hμ i)
  rwa [div_mul_cancel₀ _ (hμ i).ne'] at h2

end ThermoBlowup
