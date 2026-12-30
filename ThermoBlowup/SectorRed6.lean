/-
# Task P (round 5), M2 part 4: the exact cold coefficient against `c_out`

The proof of `sectorcoupledv4:reduction`: "Lemma `nativesectorv4:robin` gives the actual cold
data, with arbitrarily small errors relative to the free data. … Thus the exact cold coefficient
`ĉ` differs from `c_out(z)` by `O(κZ) + P^{−9}`." For the actual profile:

* `serSol_evenSol`: the free even solution `serSol ν a 0 (z − a − μ)` is the even solution of the
  cold equation with `E = 0`;
* `actual_cold_free`: the even cold solution of the actual profile (clipped `E`, `EvenSol`) has
  logarithmic derivative within `32e^{625/4}ε_E/√|z|` of the free one `V_ν = evenV ν` on `[0, 1]`
  (`native_cold_difference`), `ε_E = C_qP²e^{−100 log P}`;
* `actual_chat_close`: the exact cut coefficient
  `ĉ_E(b) = (g_c'(b)/g_c(b) − V₁(b))/(V₁(b) − U(b))` at the cold cut `b = x(−100 log P)` satisfies
  `|ĉ_E(b) − c_out(z)| ≤ 2²²√|z|(1 − b) + 64e^{625/4}ε_E/|z|`, and
  `(1 − ν)/432 ≤ |c_out(z)| ≤ 1536(1 − ν)` (Lemma `sectorcoupledv4:outer`), on the region
  `Re z ≥ −σ|z|`, `σ ≤ 1/192`, `(1 − ν)|z| ≥ 497664a²`. Here `√|z|(1 − b) = κ(Z + c₀)`,
  `κ = √|z|/P`.

The recessive thermal solution `g₋` (`U = g₋'/g₋`) enters as given data with its defining
properties (the Kummer `U` solution of the paper, `recU1 = g₋'(1)/g₋(1)`), exactly as in
`sector_rank_inputs` and the low-annulus `red_opnorm`.
-/
import ThermoBlowup.SectorRed2
import ThermoBlowup.SectorRed3

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup.SectorRed

/-- **The free even solution as an `EvenSol` with `E = 0`.** -/
lemma serSol_evenSol {z : ℂ} {a μ d : ℝ} (hd : 0 < d) :
    EvenSol z a μ d (fun _ => 0) (serSol d a 0 (z - a - μ)) (serSol1 d a 0 (z - a - μ))
      (serSol2 d a 0 (z - a - μ)) where
  hg := fun x => serSol_hasDerivAt hd a (by norm_num) _ x
  hg1 := fun x => serSol1_hasDerivAt hd a (by norm_num) _ x
  hgc := continuous_iff_continuousAt.mpr fun x =>
    (serSol_hasDerivAt hd a (by norm_num) (z - a - μ) x).continuousAt
  hg1c := continuous_iff_continuousAt.mpr fun x =>
    (serSol1_hasDerivAt hd a (by norm_num) (z - a - μ) x).continuousAt
  hEc := continuous_const
  hE0 := fun _ => le_rfl
  hode := fun x _ => by
    have := serSol_ode hd a (by norm_num : (0 : ℕ) ≤ 1) (z - a - μ) x
    push_cast at this ⊢
    linear_combination this
  hneu := serSol1_even_zero d a _
  hg0 := serSol_even_zero d a _

section Actual

variable {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- **The actual cold data against the free data** (`nativesectorv4:robin`,
`native_cold_difference`): `|g_c'/g_c − V_ν| ≤ 32e^{625/4}ε_E/√|z|` on `[0, 1]`. -/
theorem actual_cold_free (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    (hCq : Cq ≤ P) {σ : ℝ} {z : ℂ} (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 196 * a ^ 2 ≤ ‖z‖) {g g1 g2 : ℝ → ℂ}
    (hS : EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖g1 x / g x - evenV ν a (z - a - μ) x‖ ≤
      32 * Real.exp (625 / 4) * (Cq * P ^ 2 * Real.exp (-(100 * Real.log P))) / √‖z‖ := by
  obtain ⟨hP8, hlog, hμ0, hμ1⟩ := scale_facts h
  have ha := h.ha
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have hP0 := P_pos h
  have hν0 := nu_pos h
  obtain ⟨hb1, hb2, -, -⟩ := cut_points hP0 hw1 (by linarith : |c₀| ≤ 100 * Real.log P)
  have hb0 : 0 ≤ bAct P c₀ := by unfold bAct; linarith
  have hEε : ∀ x, coldE E (bAct P c₀) x ≤ Cq * P ^ 2 * Real.exp (-(100 * Real.log P)) :=
    fun x => h.hH4 _ (coldE_mem hb0 x)
  have hε1 := epsE_le_one (by linarith) hCq
  exact native_cold_difference (by linarith) hσ hμ0 hμ1 h.hν1 h.hν2.le hε1 hre hR hS hEε
    (serSol_evenSol hν0)

/-- **The exact cold coefficient against `c_out`** (`sectorcoupledv4:reduction`, "`ĉ` differs
from `c_out(z)` by `O(κZ) + P^{−9}`"; Lemma `sectorcoupledv4:outer`): at the cold cut
`b = x(−100 log P)` of the actual profile,
`|ĉ_E(b) − c_out(z)| ≤ 2²²√|z|(1 − b) + 64e^{625/4}ε_E/|z|`, where `ĉ_E` is the cut coefficient
built from the actual even cold solution, and `(1 − ν)/432 ≤ |c_out(z)| ≤ 1536(1 − ν)`. -/
theorem actual_chat_close (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    (hCq : Cq ≤ P) {σ : ℝ} {z : ℂ} (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖) {g g1 g2 : ℝ → ℂ}
    (hS : EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2) {gm gm1 gm2 : ℝ → ℂ}
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 3 / 4 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 3 / 4 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0))
    (hrec : recU1 a (z - a) = gm1 1 / gm 1) :
    ‖(g1 (bAct P c₀) / g (bAct P c₀) - evenV 1 a (z - a) (bAct P c₀)) /
        (evenV 1 a (z - a) (bAct P c₀) - gm1 (bAct P c₀) / gm (bAct P c₀)) - cOut a ν μ z‖ ≤
      2 ^ 22 * √‖z‖ * (1 - bAct P c₀) +
        64 * Real.exp (625 / 4) * (Cq * P ^ 2 * Real.exp (-(100 * Real.log P))) / ‖z‖ ∧
      (1 - ν) / 432 ≤ ‖cOut a ν μ z‖ ∧ ‖cOut a ν μ z‖ ≤ 1536 * (1 - ν) := by
  obtain ⟨hP8, hlog, hμ0, hμ1⟩ := scale_facts h
  have ha := h.ha
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have hP0 := P_pos h
  obtain ⟨hb1, hb2, -, -⟩ := cut_points hP0 hw1 (by linarith : |c₀| ≤ 100 * Real.log P)
  have hb0 : 0 ≤ bAct P c₀ := by unfold bAct; linarith
  have h1ν : 0 < 1 - ν := by linarith [h.hν2]
  -- `|z| ≥ 196a²`
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by
      have := norm_nonneg z; nlinarith [h.hν1]
    nlinarith [sq_nonneg a]
  obtain ⟨-, hsep, hclose, hlow, hup⟩ := sector_rank_inputs ha h.hν1 h.hν2 hμ0 hμ1 hσ hre hR
    hm hm1 hmc hm1c hodem hmnz hmlim hrec (xc := bAct P c₀) ⟨hb1, hb2⟩
  have hcf := actual_cold_free h hc₀ hCq (by linarith) hre hR196 hS (bAct P c₀) ⟨hb0, hb2⟩
  refine ⟨?_, hlow, hup⟩
  -- telescoping through the free coefficient `ĉ(b)`
  set V₁ := evenV 1 a (z - a) (bAct P c₀) with hV₁
  set U := gm1 (bAct P c₀) / gm (bAct P c₀) with hU
  set Vf := evenV ν a (z - a - μ) (bAct P c₀) with hVf
  set Ve := g1 (bAct P c₀) / g (bAct P c₀) with hVe
  set ε := Cq * P ^ 2 * Real.exp (-(100 * Real.log P)) with hε
  have hρ : 0 < √‖z‖ := Real.sqrt_pos.mpr (by nlinarith)
  have hD : 0 < ‖V₁ - U‖ := lt_of_lt_of_le (by positivity) hsep
  have hD0 : V₁ - U ≠ 0 := norm_pos_iff.mp hD
  have hchat : chatC a ν μ z gm gm1 (bAct P c₀) = (Vf - V₁) / (V₁ - U) := rfl
  have e : (Ve - V₁) / (V₁ - U) - cOut a ν μ z =
      (chatC a ν μ z gm gm1 (bAct P c₀) - cOut a ν μ z) + (Ve - Vf) / (V₁ - U) := by
    rw [hchat]; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hclose ?_)
  rw [norm_div]
  have hε0 : 0 ≤ ε := by
    have := (hS.hE0 0).trans (h.hH4 _ (coldE_mem hb0 0))
    rw [hε]; exact this
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = √‖z‖ := ⟨_, rfl⟩
  have hρ2 : ‖z‖ = ρ * ρ := by rw [hρd]; exact (Real.mul_self_sqrt (norm_nonneg _)).symm
  have hρ0 : 0 < ρ := by rw [hρd]; exact hρ
  rw [← hρd] at hsep hcf
  have hnum : 0 ≤ 32 * Real.exp (625 / 4) * ε / ρ :=
    div_nonneg (mul_nonneg (by positivity) hε0) hρ0.le
  calc ‖Ve - Vf‖ / ‖V₁ - U‖ ≤ (32 * Real.exp (625 / 4) * ε / ρ) / (ρ / 2) :=
        div_le_div₀ hnum hcf (by positivity) hsep
    _ = 64 * Real.exp (625 / 4) * ε / ‖z‖ := by
        rw [hρ2]; field_simp; ring

end Actual

end ThermoBlowup.SectorRed
