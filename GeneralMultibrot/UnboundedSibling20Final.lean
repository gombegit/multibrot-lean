/- General-degree adaptation of Kurik Sibling20 critical center, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedSibling20Critical
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling20
open UnboundedNearRoot (f)
open UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.SatelliteChains (ll JJ)
open ElementarySchottkyConsequences
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
open GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks Entry)
open GeneralMultibrot.ParamRays (Full)
open GeneralMultibrot.Visits (rad nx)
variable {C Λ:ℝ}

lemma toRec_c_diff {X : Full C Λ} {D : Disks X.sat} (W : Sb X D) : DifferentiableOn ℂ W.toRec.c (ball 0 (rad Λ)) := by
  intro v hv
  have h1 := Visits.iter_an_comp X.Y 1 (b := fun _ => (0 : ℂ)) (v := v) (by simpa using hv) analyticAt_const
  have e : (fun v => (f (X.Y.ψ (exp v)))^[1] ((fun _ => (0 : ℂ)) v)) = W.toRec.c := by
    funext w; have hd:Deg.d≠0:=by have:=Deg.hd;omega
    simp [Sb.toRec,ActualSiblingFam.Data.toRec,f,criticalIter,hd]
  rw [e] at h1
  exact h1.differentiableAt.differentiableWithinAt

lemma toRec_hh {X : Full C Λ} {D : Disks X.sat} (W : Sb X D) : 0 < W.toRec.h ∧ W.toRec.h < W.toRec.n :=
  ⟨Nat.pos_of_ne_zero (Visits.nx_ne X.Y), Visits.nx_lt X.Y 0⟩

section
variable {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {ι : Type*} {L : Filter ι} {X : ι → Full C Λ}
  (hX : ∀ i, (X i).sat ∈ 𝓒) (W : ∀ i, Sb (X i) (D _ (hX i)))

/-- The hypothesis `hcrit` of `SibP.lemma_20_5`, `lemma_20_5_ray`, `lemma_20_6` for the records of actual components.
`hcen`: the center of the sibling (Lemma 2.4 and `f^{qn}(0) = 0` there); see `hcrit_of`. -/
theorem hcrit_act (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒)
    (hL : Lg (fun i => (W i).toRec) L)
    (hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ c' > 0, ∃ Cκ : ℝ, ∀ᶠ i in L, ∀ (ρ : ℝ) (v τ : ℂ), On (W i).toRec (1 / 1000) ρ v τ → ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ c' * ll (W i).toRec.q → ∃ κ : ℂ, deriv ((W i).toRec.F v)^[ll (W i).toRec.q] κ = 0 ∧
        pos (W i).toRec.comp (ll (W i).toRec.q) v κ ∈ ball (-1 / 2 : ℂ) (1 / 50) ∧
        ‖(W i).toRec.comp.b (ll (W i).toRec.q) v κ + j‖ ≤ Cκ :=
  hcrit_of (ActualSiblingFam.actual_fam hC hE hX (fun i=>(W i).toData)) hL hS (fun i => toRec_c_diff (W i)) (fun i => toRec_hh (W i)) hcen

/-- **[Jas26b, Lemma 20.5]** in the form of the field `Chains.Ray.lem205`, for the records of actual components, without the
hypotheses `h194` (Lemma 19.4, `ActualSibling19.lemma_19_4`) and `hcrit` (`hcrit_act`). -/
theorem lemma_20_5_act (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) (hL : Lg (fun i => (W i).toRec) L)
    (hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ η > 0, η ≤ cw / 10 ∧ η ≤ 1 / 1000 ∧ ∀ κ > 0, ∀ᶠ i in L, ∀ ρ : ℝ,
      ((W i).toRec.q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ → ρ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) → ∀ d : ℝ, ((W i).toRec.q : ℝ) - 4 ≤ d →
      d ≤ 2 * (W i).toRec.q - ρ → ∀ v τ : ℂ, (W i).toRec.OnRay v d → Tq (W i).toRec.q v τ → ‖τ‖ ≤ η * ρ →
      ‖(W i).toRec.comp.b (ll (W i).toRec.q) v ((W i).toRec.z v ((W i).toRec.n * ((W i).toRec.q - ll (W i).toRec.q)))‖
        ≤ κ * ll (W i).toRec.q :=
  SibP.lemma_20_5_ray (ActualSiblingFam.actual_fam hC hE hX (fun i=>(W i).toData)) hL (ActualSibling19.lemma_19_4 hC hS hSeed hI hE hX W hL)
    (hcrit_act hX W hC hS hE hL hcen)

/-- **[Jas26b, Lemma 20.6]** for the records of actual components, without the hypotheses `h194` and `hcrit`. -/
theorem lemma_20_6_act (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D)
    (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) (hL : Lg (fun i => (W i).toRec) L)
    (hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0) :
    ∃ η > 0, η ≤ 1 / 1000 ∧ ∃ C > 0, ∀ κ > 0, ∀ᶠ i in L, ∀ (m : ℕ) (ρ' ρ s₁ : ℝ) (v τ : ℝ → ℂ), 1 ≤ m →
      ((W i).toRec.q : ℝ) ^ (3 / 20 : ℝ) ≤ ρ' → ρ' ≤ ρ → ρ ≤ ((W i).toRec.q : ℝ) ^ (1 / 4 : ℝ) → s₁ ≤ (W i).toRec.q - ρ →
      ContinuousOn v (Icc (-ρ') s₁) →
      (∀ t ∈ Icc (-ρ') s₁, (W i).toRec.OnRay (v t) ((m + 1) * (W i).toRec.q + t) ∧ Tq (W i).toRec.q (v t) (τ t) ∧
        ‖τ t‖ ≤ η * ρ) →
      ∀ t ∈ Icc (-ρ') s₁,
        ‖pos (W i).toRec.comp (JJ (W i).toRec.q) (v t)
          ((W i).toRec.z (v t) ((W i).toRec.n * (m * (W i).toRec.q + JJ (W i).toRec.q)))‖ < 1 / 50 ∧
        (t ≤ -4 → ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
          ((W i).toRec.z (v t) ((W i).toRec.n * (m * (W i).toRec.q + JJ (W i).toRec.q))) - τ t - ⌈-t⌉₊‖
            ≤ C * ls (W i).toRec.q + 2) ∧
        (-4 ≤ t → ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
          ((W i).toRec.z (v t) ((W i).toRec.n * (m * (W i).toRec.q + JJ (W i).toRec.q))) - τ t‖ ≤ κ * ll (W i).toRec.q) ∧
        ‖(W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
          ((W i).toRec.z (v t) ((W i).toRec.n * (m * (W i).toRec.q + JJ (W i).toRec.q))) - τ t‖ ≤ 2 * ρ' ∧
        |((W i).toRec.comp.A (JJ (W i).toRec.q) (v t)
          ((W i).toRec.z (v t) ((W i).toRec.n * (m * (W i).toRec.q + JJ (W i).toRec.q))) - τ t).im|
          ≤ ll (W i).toRec.q :=
  SibP.lemma_20_6 (ActualSiblingFam.actual_fam hC hE hX (fun i=>(W i).toData)) hL (ActualSibling19.lemma_19_4 hC hS hSeed hI hE hX W hL)
    (hcrit_act hX W hC hS hE hL hcen)

end

end GeneralMultibrot.ActualSibling20
