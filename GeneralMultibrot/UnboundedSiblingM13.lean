/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. SiblingPassage section; genuine rotated predecessor. -/
module
public import GeneralMultibrot.UnboundedSiblingM3
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- **The field `Chains.Ray.passage`**: "Proposition 16.9(a) with `j = l`, `β = 0`: `b_l(u_{q-l}) = τ + O(1/l)`".
At every parameter with `T = 2πi/v = q + τ`, `|τ| ≤ c₂ l`, the outgoing coordinate of `z_{(q-l)n} = u_{q-l}` is within
`C/l` of `τ`. On the ray at the depth `nd`, `d = q + s`, (20.1) with `m = 0` identifies this point with `ζ_l(s)`
(`Rec.z_eq_ze`); the bound itself holds at every such parameter. -/
theorem ray_passage (H : Fam S r) (hL : Lg S L) : ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∀ᶠ i in L, ∀ v τ : ℂ,
    Tq (S i).q v τ → ‖τ‖ ≤ c₂ * ll (S i).q →
    ‖(S i).comp.b (ll (S i).q) v ((S i).z v ((S i).n * ((S i).q - ll (S i).q))) - τ‖ ≤ C / ll (S i).q := by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h169⟩ := Passage.prop_16_9 H.pass
  obtain ⟨k₁, J₁, hJ₁, hest⟩ := Passage.exists_est H.pass (δ := 1 / 400) (by norm_num)
  have hπ := Real.pi_gt_three
  have hcw := Passage.cw_pos
  refine ⟨c₂, C, hc0, hC, ?_⟩
  filter_upwards [(hL.k_top H).eventually_ge_atTop (max k₀ k₁), hL.l_top.eventually_ge_atTop (max l₀ (max J₁ 1)),
    hL.rpow_small (show (1 / 10 : ℝ) < 1 by norm_num) (show 0 < min c₂ (cw / (4 * π)) by positivity), hL.l_small,
    hL.q_top.eventually_gt_atTop 0]
    with i a1 a2 a3 a4 a5 v τ hT hτ
  simp only [max_le_iff] at a1 a2
  rw [Real.rpow_one] at a3
  set q := (S i).q with hqdef
  set l := ll q with hldef
  have hl : (l : ℝ) ≤ min c₂ (cw / (4 * π)) * q := (ll_le q).trans a3
  have hlq : (l : ℝ) ≤ c₂ * q := hl.trans (by gcongr; exact min_le_left _ _)
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 a2.2.2
  have hτq : ‖τ‖ ≤ q / 2 := by
    have : c₂ * (l : ℝ) ≤ q / 2 := by
      have : (l : ℝ) ≤ q := by linarith [a4.1, a4.2]
      have : c₂ ≤ 1 / 2 := by linarith
      nlinarith
    linarith
  have hqv := (hT.bound hτq a5).2.2.1
  have hlv : ‖(l : ℂ) * v‖ ≤ 2 * cw := by
    rw [norm_mul, Complex.norm_natCast]
    have : (l : ℝ) * ‖v‖ ≤ cw / (4 * π) * q * ‖v‖ := by gcongr; exact hl.trans (by gcongr; exact min_le_right _ _)
    have : cw / (4 * π) * q * ‖v‖ ≤ cw := by
      calc cw / (4 * π) * q * ‖v‖ = cw / (4 * π) * (q * ‖v‖) := by ring
        _ ≤ cw / (4 * π) * (4 * π) := by gcongr
        _ = cw := by field_simp
    linarith
  obtain ⟨-, E⟩ := hest i a1.2 l a2.2.1 v hlv
  have h0 := (h169 i a1.1 q l l a2.1 le_rfl hlq v τ hT hτ).1 0 (by simp; positivity) (by simpa using hτ)
  obtain ⟨x, ⟨⟨hx1, hx2⟩, -, hx3⟩, -⟩ := h0
  have hx0 : x = 0 := by
    have e1 : (S i).comp.Ax l v x = (S i).comp.Ax l v 0 := by
      rw [Passage.Est.Ax_zero]; exact hx2
    exact E.Ax_inj (by linarith) hlv (ball_subset_ball (by norm_num) hx1) (mem_ball_self (by norm_num)) e1
  rw [hx0, sub_zero] at hx3
  have hu : ((S i).comp.F v)^[q - l - l] ((S i).comp.ch l v 0) = (S i).z v ((S i).n * (q - l)) := by
    simp only [Comp.ch, mul_zero, add_zero]
    rw [Comp.u, ← Function.iterate_add_apply, ← Rec.comp_u]
    congr 1
    have : 2 * (l : ℝ) ≤ q := by
      have : c₂ * (q : ℝ) ≤ q / 2 := by
        have : c₂ ≤ 1 / 2 := by linarith
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        nlinarith
      linarith
    have : 2 * l ≤ q := by exact_mod_cast this
    omega
  rw [hu] at hx3
  exact hx3

end

end GeneralMultibrot.SibP
