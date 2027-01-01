/-
Private general-degree Multibrot.
An actual side-trivial/hop segment with a common marked low-collar lift
can be replaced by a fixed-end physical path in its fan neighborhood.
The lifted component is checked by the supplied finite segment, not by
an unmarked winding assertion.
-/
module
public import GeneralMultibrot.CanonicalFanExcursions

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- A finite middle subpath whose actual lifted endpoints are in one
path-connected low-collar region projecting inside D can be homotoped
inside the ambient domain to a D-path. Prefix and suffix already in D
retain their actual endpoints. This converts a checked side/hop
collar-class comparison to the exact gap input of replace_all_excursions.
The cover is the true cover of the finer punctured domain, composed
with inclusion into the filled/coarser domain; p need only be continuous
for this finite argument. -/
theorem replace_gap_via_collar {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [SimplyConnectedSpace E] {p : E→Y} (hp : Continuous p)
    {a b : Y} (γ : Path a b) {s t : I} {x y : E}
    (seg : Path x y) (hx : γ s=p x) (hy : γ t=p y)
    (lift_eq : (seg.map hp).cast hx hy=γ.subpath s t)
    {L : Set E} (hL : IsPathConnected L) (hxl : x∈L) (hyl : y∈L)
    {D : Set Y} (hLD : MapsTo p L D)
    (hstart : ∀ u∈Icc 0 s, γ u∈D) (hend : ∀ u∈Icc t 1,γ u∈D) :
    ∃ β : Path a b, (∀ u,β u∈D) ∧ γ.Homotopic β := by
  obtain ⟨seg',hseg'⟩ := hL.joinedIn x hxl y hyl
  let mid := (seg'.map hp).cast hx hy
  have hmid : ∀ u,mid u∈D := fun u=>hLD (hseg' u)
  have hm : (γ.subpath s t).Homotopic mid := by
    rw [← lift_eq]
    exact ((SimplyConnectedSpace.paths_homotopic seg seg').map ⟨p,hp⟩).pathCast hx hy
  let β₀ := γ.subpath 0 s
  let β₁ := γ.subpath t 1
  have hβ₀ : ∀ u,β₀ u∈D := Path.subpath_apply_mem hstart
    ⟨le_rfl,unitInterval.nonneg s⟩ ⟨unitInterval.nonneg s,le_rfl⟩
  have hβ₁ : ∀ u,β₁ u∈D := Path.subpath_apply_mem hend
    ⟨le_rfl,unitInterval.le_one t⟩ ⟨unitInterval.le_one t,le_rfl⟩
  let β := ((β₀.trans mid).trans β₁).cast γ.source.symm γ.target.symm
  have hβ : ∀ u,β u∈D := by
    intro u
    have hh : β u∈range ((β₀.trans mid).trans β₁) := mem_range_self u
    rw [Path.trans_range,Path.trans_range] at hh
    rcases hh with (⟨v,ev⟩|⟨v,ev⟩)|⟨v,ev⟩
    · exact ev ▸ hβ₀ v
    · exact ev ▸ hmid v
    · exact ev ▸ hβ₁ v
  have he : (γ.subpath 0 1).Homotopic ((β₀.trans mid).trans β₁) := by
    have h₀ := Path.Homotopic.subpath_trans_subpath γ 0 s t
    have h₁ := Path.Homotopic.subpath_trans_subpath γ 0 t 1
    exact (h₁.symm.trans (h₀.symm.hcomp (Path.Homotopic.refl _))).trans
      (((Path.Homotopic.refl _).hcomp hm).hcomp (Path.Homotopic.refl _))
  have he' := he.pathCast γ.source.symm γ.target.symm
  refine ⟨β,hβ,?_⟩
  rwa [Path.subpath_zero_one] at he'

end GeneralMultibrot.CanonicalFullContinuum
