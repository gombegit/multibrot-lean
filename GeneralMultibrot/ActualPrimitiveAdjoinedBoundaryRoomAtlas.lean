/- Adjoin fixed-y robust jet charts to the complete heterogeneous
compact corridor atlas. Each closure root lies in the SAME global
graph, without an independent count for each local chart. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
namespace GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
set_option maxHeartbeats 3000000

def adjoinedRooms {d:ℕ}{hd:2≤d}{J:Type*}(S:Finset RoomEntry)(A:Finset J)(X:J→JetChart d hd):Finset RoomEntry:=by
  classical
  exact S∪A.image (fun i=>ofJetChart (X i))

theorem actual_adjoined_rooms_cover {d:ℕ}{hd:2≤d}{J:Type*}(S:Finset RoomEntry)(A:Finset J)(X:J→JetChart d hd)
    {Y:Set ℂ}{b B C ρ:ℝ}
    (hCover:∀T:CorridorFrame d Y b B C ρ,∃Z∈S,ModelRoomFits T.L Z.X Z.Up Z.cap):
    ∀T:CorridorFrame d Y b B C ρ,∃i:↥(adjoinedRooms S A X),ModelRoomFits T.L i.val.X i.val.Up i.val.cap:=by
  classical
  intro T
  obtain ⟨Z,hZ,hFit⟩:=hCover T
  exact ⟨⟨Z,Finset.mem_union_left _ hZ⟩,hFit⟩

theorem actual_adjoined_jet_chart_graph_subset {d n:ℕ}{hd:2≤d}{J:Type*}
    (S:Finset RoomEntry)(A:Finset J)(X:J→JetChart d hd){i:J}(hi:i∈A)
    (σ a:ℂ)(L:ℝ)(Y:Set ℂ):
    chartGraph (n:=n) (X i) σ a L Y⊆
      roomAtlasGraph d n (fun k:↥(adjoinedRooms S A X)=>k.val) σ a L Y:=by
  classical
  intro p hp
  have hMem:ofJetChart (X i)∈adjoinedRooms S A X:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  exact mem_iUnion.2 ⟨⟨ofJetChart (X i),hMem⟩,hp⟩

theorem actual_adjoined_room_caps {d:ℕ}{hd:2≤d}{J:Type*}
    (S:Finset RoomEntry)(A:Finset J)(X:J→JetChart d hd)(L:ℝ)
    (hS:∀Z∈S,Z.cap/2<L)(hA:∀i∈A,(X i).cap/2<L):
    ∀Z∈adjoinedRooms S A X,Z.cap/2<L:=by
  classical
  intro Z hZ
  rcases Finset.mem_union.1 hZ with hZ|hZ
  · exact hS Z hZ
  · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 hZ
    exact hA i hi

end GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
