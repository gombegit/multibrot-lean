/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. SiblingPassage section; genuine rotated predecessor. -/
module
public import GeneralMultibrot.UnboundedSiblingM6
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

/-- **[Jas26b, Lemma 20.5] in the form of the field `Chains.Ray.lem205`**: along the parameter ray, at the depth
`nd`, `q - 4 ≤ d ≤ 2q - ρ`, the outgoing coordinate `b_l(z_{(q-l)n})` of the critical orbit is `o(l)`. Here (20.1)
with `m = 0`, `j = q - l` identifies `z_{(q-l)n}` with `ζ_l(d - q)`, and `lemma_20_5` (with its hypotheses `h194`,
`hcrit`) applies at `s = d - q`. The field `Ray.lem205` asks for the bound `ε(q) l` with a function `ε` of `q` alone;
here it is `κ l` for every `κ > 0`, eventually along `L`. -/
theorem lemma_20_5_ray (H : Fam S r) (hL : Lg S L)
    (h194 : ∀ κ > 0, ∀ᶠ i in L, ∀ v τ : ℂ, Tq (S i).q v τ → ‖τ‖ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ s ∈ Icc (-4 : ℝ) (ls (S i).q), (S i).G v 0 < (Deg.d:ℝ) ^ (-((S i).n * ((ll (S i).q : ℝ) + s))) ∧
        pos (S i).comp (ll (S i).q) v ((S i).ze v (ll (S i).q) s) ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v ((S i).ze v (ll (S i).q) s)‖ ≤ κ * l1 (S i).q)
    (hcrit : ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (S i) (1 / 1000) ρ v τ →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c' * ll (S i).q → ∃ κ : ℂ, deriv ((S i).F v)^[ll (S i).q] κ = 0 ∧
        pos (S i).comp (ll (S i).q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(S i).comp.b (ll (S i).q) v κ + j‖ ≤ Cκ) :
    ∃ η > 0, η ≤ cw / 10 ∧ η ≤ 1 / 1000 ∧ ∀ κ > 0, ∀ᶠ i in L, ∀ ρ : ℝ,
      ((S i).q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((S i).q : ℝ) ^ (1 / 4 : ℝ) → ∀ d : ℝ, ((S i).q : ℝ) - 4 ≤ d →
      d ≤ 2 * (S i).q - ρ → ∀ v τ : ℂ, (S i).OnRay v d → Tq (S i).q v τ → ‖τ‖ ≤ η * ρ →
      ‖(S i).comp.b (ll (S i).q) v ((S i).z v ((S i).n * ((S i).q - ll (S i).q)))‖ ≤ κ * ll (S i).q := by
  obtain ⟨η, hη0, hηcw, hη1, h205⟩ := lemma_20_5 H hL h194 hcrit
  refine ⟨η, hη0, hηcw, hη1, fun κ hκ => ?_⟩
  filter_upwards [h205 κ hκ, hL.l_small, On.basic H hL] with i a1 a2 a3 ρ hlo hhi d hd1 hd2 v τ hR hT hτ
  have hq := H.q2 i
  have hlq : ll (S i).q < (S i).q := by
    have : (ll (S i).q : ℝ) < (S i).q := by linarith [a2.1, a2.2]
    exact_mod_cast this
  have hG : (S i).G v 0 ≤ (Deg.d:ℝ) ^ (-((S i).n * ((S i).q - 4 : ℝ))) := by
    rw [hR.1]
    have : (1 : ℝ) ≤ (S i).n := by exact_mod_cast H.hn i
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by nlinarith)
  have hOn : On (S i) η ρ v τ := ⟨hT, hlo, hhi, hτ, hG⟩
  obtain ⟨-, -, -, -, -, -, T⟩ := a3 _ _ _ _ (hη1.trans (by norm_num)) hOn
  have hR' : (S i).OnRay v ((((0 : ℕ) : ℝ) + 1) * (S i).q + (d - (S i).q)) := by
    convert hR using 2; push_cast; ring
  have hz := Rec.z_eq_ze T (H.hn i) (m := 0) (j := (S i).q - ll (S i).q) (by omega) (by omega) hR' hq
  have e1 : (S i).q - ((S i).q - ll (S i).q) = ll (S i).q := by omega
  have e2 : 0 * (S i).q + ((S i).q - ll (S i).q) = (S i).q - ll (S i).q := by omega
  rw [e1, e2] at hz
  rw [hz]
  exact (a1 ρ v τ hOn (d - (S i).q) ⟨by linarith, by linarith⟩).2

end

end GeneralMultibrot.SibP
