/- Literal same ordered tested raw family and fine center compact
representatives; an actual detoured Conc maps to the exact Piece.raw
family by its marked inverse homeomorphism, with no class witness
substituted. -/
module
public import GeneralMultibrot.ActualPrimitiveMappedPiece
public import GeneralMultibrot.ActualPrimitiveFilledConcJoin
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitivePhysicalConcMap
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
namespace GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
set_option maxHeartbeats 2600000
abbrev RawPair:=C(I,ℂ)×C(I,ℂ)
def pieces(L:List RawPair):List (Piece (S:=ℂ)):=L.map (piece∘Prod.snd)
theorem pieces_compact(L:List RawPair):(pieces L).map Piece.a=L.map Prod.snd:=by
  simp [pieces,List.map_map,Function.comp_def,piece]
theorem pieces_raw {X:Set ℂ}{k:ℂ→ℂ}(hc:ContinuousOn k X)(L:List RawPair)
    (hMaps:∀q∈L,∀t,q.1 t∈X)(hRaw:∀q∈L,∀u:I,q.2 (clos (middleAt u))=k (q.1 u)):
    (pieces L).map Piece.raw=(L.map Prod.fst).map (mapPath hc):=by
  rw [pieces,List.map_map,List.map_map]
  apply List.map_congr_left
  intro q hq
  exact actual_piece_raw_eq hc q.2 q.1 (hMaps q hq) (hRaw q hq)

theorem actual_mapped_ordered_conc {X A J:Set ℂ}{k:ℂ→ℂ}(hc:ContinuousOn k X)
    (L:List RawPair)(δ:C(I,ℂ))(hC:Conc J (L.map Prod.fst) δ)
    (hJ:J⊆X)(hMap:k ''J⊆A)(hMaps:∀q∈L,∀t,q.1 t∈X)
    (hRaw:∀q∈L,∀u:I,q.2 (clos (middleAt u))=k (q.1 u)):
    Conc A ((pieces L).map Piece.raw) (mapPath hc δ):=by
  have hP:∀g∈L.map Prod.fst,∀t,g t∈X:=by
    intro g hg t
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
    exact hMaps q hq t
  have h:=actual_conc_map_on hc hC hJ hP
  rw [←pieces_raw hc L hMaps hRaw] at h
  exact GeneralMultibrot.ActualPrimitiveFilledConcJoin.conc_mono h hMap
end GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
#print axioms GeneralMultibrot.ActualPrimitiveOrderedMappedRaw.actual_mapped_ordered_conc
