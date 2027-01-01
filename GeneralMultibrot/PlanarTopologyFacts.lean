/-
SPDX-License-Identifier: Apache-2.0
The plane-topology assumptions of PrimitiveExteriorSeparation are
discharged using the exact public Tau Ceti dependency cone pinned by
the verified Kurik reference.  See TauCeti/PROVENANCE.md.
The arc argument is the first ten lines of TauCeti's JordanCurve.lean
proof, using only the Borsuk criterion and continuous logarithm on arcs.
-/
module

public import GeneralMultibrot.PrimitiveExteriorSeparation
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import GeneralMultibrot.TauCeti.Analysis.Complex.ContinuousLog.Path
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open Set Function Topology
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveExteriorSeparation

namespace GeneralMultibrot.PlanarTopologyFacts

/-- Actual Janiszewski I, no additional axioms. -/
theorem janiszewski_first : FullUnion := by
  intro P Q hP hQ hPc hQc hPQ
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  rw [compl_union] at hx hy
  exact ⟨_,connectedComponentIn_subset _ x,
    mem_connectedComponentIn (by rwa [compl_union]),
    TauCeti.janiszewski hP.isClosed hQ.isClosed hP.isBounded hQ.isBounded hPQ
      (hPc.subset_connectedComponentIn hx.1 subset_rfl hy.1)
      (hQc.subset_connectedComponentIn hx.2 subset_rfl hy.2),
      isPreconnected_connectedComponentIn⟩

/-- Actual Janiszewski II, no additional axioms. -/
theorem janiszewski_second : GeneralMultibrot.CutTopology.Janiszewski ℂ := by
  intro P Q hP hQ hPc hQc h
  by_contra hcon
  exact TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter
    hP.isClosed hQ.isClosed hPc hQc (hP.isBounded.subset inter_subset_left) hcon h

/-- Actual nonseparation by an injective planar path, proved by the
Borsuk continuous-logarithm criterion. -/
theorem simple_path_compl_preconnected {p q : ℂ} (γ : Path p q)
    (hγ : Injective γ) : IsPreconnected (range γ)ᶜ := by
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  exact ⟨connectedComponentIn (range γ)ᶜ a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha,
    TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn hK.isClosed hK.isBounded
      (TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path γ hγ ha hb),
    isPreconnected_connectedComponentIn⟩

/-- The exact arc-fullness input needed for compact physical ray stubs. -/
theorem simple_arc_full : ArcFull := by
  intro γ a b hab hγ hi
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self,image_singleton]
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) _).isPreconnected
  · let e := iccHomeoI a b hlt
    let p : Path (γ (e.symm 0)) (γ (e.symm 1)) :=
      ⟨⟨fun t=>γ (e.symm t),hγ.domRestrict.comp e.symm.continuous⟩,rfl,rfl⟩
    have hp : range p=γ '' Icc a b := by
      rw [show (p : unitInterval→ℂ) = (Icc a b).domRestrict γ ∘ e.symm from rfl,
        e.symm.surjective.range_comp,range_domRestrict]
    rw [←hp]
    exact simple_path_compl_preconnected p fun s t h=>
      e.symm.injective (Subtype.ext (hi (e.symm s).property (e.symm t).property h))

/-- Genuine primitive leaf angular connectedness using only the physical
chart, leaf connected remainder, and proved plane topology. -/
theorem leaf_angular_connected
    {T C : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (R : RayModel (fun θ t=>Ψ (t,θ)) T)
    (hC : IsCompact C) (hCp : IsPreconnected C) (hCT : C⊆T)
    (hConn : IsPreconnected (T\C)) (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    {θ θ' : ℝ} (hθ : θ∈boundaryAngles Ψ C) (hθ' : θ'∈boundaryAngles Ψ C) :
    ∃ n : ℤ, uIcc θ (θ'+n)⊆boundaryAngles Ψ C :=
  actual_leaf_angular_connected E R janiszewski_second janiszewski_first
    simple_arc_full hC hCp hCT hConn honto hθ hθ'

/-- No standalone plane-topology hypothesis remains in this actual
leaf-access proper homotopy theorem. Chart/exterior/collar and connected
physical leaf-remainder inputs are still genuine geometric obligations. -/
theorem leaf_accesses_homotopic
    {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hT : IsClosed T) (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCD : C⊆D) (hDT : D⊆T) (hConn : IsPreconnected (T\C))
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val,E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hFib : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
      (Ψ (t,θ)=Ψ (t',θ') ↔ t=t' ∧ ∃ n : ℤ, θ'=θ+n))
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : γ 0∈C) (h₁ : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1, γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1, γ' t∉T) :
    g.toHalf.Homotopic g'.toHalf :=
  actual_leaf_accesses_homotopic_of_connected_remainder E A janiszewski_second
    janiszewski_first simple_arc_full hT hC hCp hCD hDT hConn hne honto hCover hFib
    g g' h₀ h₁ ha ha'

end GeneralMultibrot.PlanarTopologyFacts
