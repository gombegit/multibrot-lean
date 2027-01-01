/- Choose the local cap floor after the finite global and fixed-y rooms
are elected, but before physical samples or residual tolerances. -/
module
public import GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples
public import GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
public import GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
open GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
namespace GeneralMultibrot.ActualPrimitiveUniversalSampleCapElection

theorem actual_finite_room_cap_election {d:ℕ}{hd:2≤d}{J:Type*}
    (S:Finset RoomEntry)(A:Finset J)(X:J→JetChart d hd)(L₀:ℝ):
    ∃Lmin:ℝ,L₀≤Lmin∧
      (∀r∈adjoinedRooms S A X,r.cap/2<Lmin)∧
      (∀j∈A,(X j).cap/2<Lmin):=by
  classical
  let rooms:=adjoinedRooms S A X
  let Lmin:=1+|L₀|+∑r∈rooms,|r.cap/2|
  have hBase: L₀≤Lmin:=by
    have hS:0≤∑r∈rooms,|r.cap/2|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
    dsimp [Lmin]
    linarith [le_abs_self L₀]
  have hR:∀r∈rooms,r.cap/2<Lmin:=by
    intro r hr
    have hSum:|r.cap/2|≤∑z∈rooms,|z.cap/2|:=
      Finset.single_le_sum (s:=rooms) (fun z _=>abs_nonneg (z.cap/2)) hr
    dsimp [Lmin]
    linarith [le_abs_self (r.cap/2),abs_nonneg L₀]
  refine ⟨Lmin,hBase,hR,?_⟩
  intro j hj
  exact hR (ofJetChart (X j)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))

end GeneralMultibrot.ActualPrimitiveUniversalSampleCapElection
