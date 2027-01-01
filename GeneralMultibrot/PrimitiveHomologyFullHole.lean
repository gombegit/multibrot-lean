/-
SPDX-License-Identifier: Apache-2.0
Generalized actual van Kampen removal lemma. Adapted from Kaarel
Kurik mandelbrot-mlc 1927e00ddc59, SfA, as ported in RouteSfA.
The identical abelianized generator argument works for a genuine
full compact hole with an annular neighborhood, not only a point.
-/
module
public import GeneralMultibrot.RouteSfA
@[expose] public section
open Set Topology Function
open scoped Finset
namespace GeneralMultibrot.RouteSf
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
noncomputable section
variable {Y : Type} [TopologicalSpace Y]
/-- One actual compact full hole, using a simply connected open neighborhood and its actual annular complement. No singleton assumption is used in van Kampen. -/
theorem HGen.remove_full_hole {K : Set Y} (ha : IsClosed K) (hp : IsPathConnected Kᶜ) {D : Set Y} (hD : IsOpen D) (hKD : K⊆D) (h0 : Gen 0 D) (h1 : Gen 1 ↥(Kᶜ ∩ D)) {r : ℕ} (h : HGen r Y) :
    HGen (r + 1) ↥Kᶜ := by
  have hc : IsPathConnected (Kᶜ ∩ D) := isPathConnected_iff_pathConnectedSpace.2 h1.1
  obtain ⟨x, hxa, hxD⟩ := hc.nonempty
  obtain ⟨s, hs, hs'⟩ := gen_at h1 ⟨x, hxa, hxD⟩
  obtain ⟨s0, hs0, hs0'⟩ := gen_at h0 ⟨x, hxD⟩
  have ht : ∀ g : FundamentalGroup D ⟨x, hxD⟩, g = 1 := fun g => by
    have h2 : g ∈ Subgroup.closure (s0 : Set (FundamentalGroup D ⟨x, hxD⟩)) := hs0' ▸ Subgroup.mem_top g
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs0), Finset.coe_empty, Subgroup.closure_empty] at h2
    exact h2
  -- one generator
  obtain ⟨c, hcs⟩ : ∃ c, (s : Set (FundamentalGroup ↥(Kᶜ ∩ D) ⟨x, hxa, hxD⟩)) ⊆ {c} := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨1, by simp⟩
    · exact ⟨c, fun d hd => Finset.card_le_one.1 hs d hd c hc⟩
  let i := FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : Kᶜ ∩ D ⊆ Kᶜ)) ⟨x, hxa, hxD⟩
  let G := Group.Abelianization (FundamentalGroup ↥Kᶜ ⟨x, hxa⟩)
  let c' : G := Group.Abelianization.of (i c)
  let fA : FundamentalGroup ↥Kᶜ ⟨x, hxa⟩ →* G ⧸ Subgroup.zpowers c' := (QuotientGroup.mk' _).comp Group.Abelianization.of
  have hfA : Surjective fA := (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hcov : interior Kᶜ ∪ interior D = univ := by
    rw [ha.isOpen_compl.interior_eq,hD.interior_eq]
    refine eq_univ_of_forall fun y=>?_
    by_cases hy : y∈K
    · exact .inr (hKD hy)
    · exact .inl hy
  have hker : (⊤ : Subgroup (FundamentalGroup ↥(Kᶜ ∩ D) ⟨x, hxa, hxD⟩)) ≤ (fA.comp i).ker := by
    rw [← hs', Subgroup.closure_le]
    intro d hd
    obtain rfl : d = c := hcs hd
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers c')
  have hcomp : fA.comp i = (1 : FundamentalGroup D ⟨x, hxD⟩ →* G ⧸ Subgroup.zpowers c').comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) ⟨x, hxa, hxD⟩) :=
    MonoidHom.ext fun g => hker (Subgroup.mem_top g)
  let d := TauCeti.vanKampenDesc hcov hp (isPathConnected_iff_pathConnectedSpace.2 h0.1) hc hxa hxD fA 1 hcomp
  have hd : Surjective d := fun g => by
    obtain ⟨g, rfl⟩ := hfA g
    exact ⟨_, TauCeti.vanKampenDesc_map_left hcov hp (isPathConnected_iff_pathConnectedSpace.2 h0.1) hc hxa hxD fA 1 hcomp g⟩
  refine ⟨isPathConnected_iff_pathConnectedSpace.1 hp, ⟨x, hxa⟩, gens_ext c' (gens_map (Group.Abelianization.lift d) (fun g => ?_) (h.at x))⟩
  obtain ⟨g, rfl⟩ := hd g
  exact ⟨Group.Abelianization.of g, Group.Abelianization.lift_apply_of d g⟩

end
end GeneralMultibrot.RouteSf
