/- Compact connected model corridor, all labels including zero:
a single finite heterogeneous room atlas covers every quantitative
true original or recovered frame. The atlas is selected independently
of physical periods/parameters/copies. Local robust scalar jet
charts at a distinguished boundary label can be adjoined to this
atlas without changing strict-margin coverage. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformZeroRoomAtlas
public import GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveUniformZeroRoomAtlas
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
namespace GeneralMultibrot.ActualPrimitiveFullCorridorRoomAtlas
set_option maxHeartbeats 4500000

theorem actual_full_corridor_room_atlas {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀u∈Y,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (floor:ℝ):
    ∃S:Finset RoomEntry,(∀X∈S,floor<X.cap)∧
      ∀T:CorridorFrame d Y b B C ρ,∃X∈S,ModelRoomFits T.L X.X X.Up X.cap:=by
  classical
  have hLocal:∀y:Y,∃ε>0,∃S:Finset RoomEntry,(∀X∈S,floor<X.cap)∧
      ∀T:CorridorFrame d Y b B C ρ,dist T.a y.val<ε→∃X∈S,ModelRoomFits T.L X.X X.Up X.cap:=by
    intro y
    by_cases hy:y.val=0
    · obtain ⟨ε,hε,A,hA⟩:=actual_universal_zero_room_atlas hd hb hB hC hρ hρ1 hY hYM hClass floor
      let S:=A.image Subtype.val
      refine ⟨ε,hε,S,?_,?_⟩
      · intro X hX
        obtain ⟨Z,hZ,rfl⟩:=Finset.mem_image.1 hX
        exact Z.property
      · intro T hT
        obtain ⟨X,hX,hFit⟩:=hA T (hy ▸ hT)
        exact ⟨X.val,Finset.mem_image_of_mem _ hX,hFit⟩
    · obtain ⟨ε,hε,A,hA⟩:=actual_universal_copy_local_corridor_jet_atlas_operating_radius hd
        hb hB hC hρ hρ1 hY hYM hClass floor y.val hy (fun _=>True)
        (fun X _ _=>⟨X.model.R,X.model.Rpos,le_rfl,trivial⟩)
      let S:=A.image (fun X=>ofJetChart X.val)
      refine ⟨ε,hε,S,?_,?_⟩
      · intro X hX
        obtain ⟨Z,hZ,rfl⟩:=Finset.mem_image.1 hX
        exact Z.property.2.1
      · intro T hT
        obtain ⟨X,hX,hFit⟩:=hA T hT
        exact ⟨ofJetChart X.val,Finset.mem_image_of_mem _ hX,hFit.1⟩
  choose ε hε A hFloor hFit using hLocal
  let V:Y→Set ℂ:=fun y=>ball y.val (ε y)
  have hCover:Y⊆⋃y:Y,V y:=fun y hy=>mem_iUnion.2 ⟨⟨y,hy⟩,mem_ball_self (hε ⟨y,hy⟩)⟩
  obtain ⟨s,hs⟩:=hY.elim_finite_subcover V (fun _=>isOpen_ball) hCover
  let S:=s.biUnion A
  refine ⟨S,?_,?_⟩
  · intro X hX
    obtain ⟨y,hy,hXA⟩:=Finset.mem_biUnion.1 hX
    exact hFloor y X hXA
  · intro T
    obtain ⟨y,hy⟩:=mem_iUnion.1 (hs T.label)
    obtain ⟨hys,hyV⟩:=mem_iUnion.1 hy
    obtain ⟨X,hX,hTX⟩:=hFit y T hyV
    exact ⟨X,Finset.mem_biUnion.2 ⟨y,hys,hX⟩,hTX⟩

end GeneralMultibrot.ActualPrimitiveFullCorridorRoomAtlas
