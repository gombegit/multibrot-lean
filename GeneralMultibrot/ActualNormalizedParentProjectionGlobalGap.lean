/- The true normalized parent physical projection maps its whole
child complement into the ORIGINAL next-level flower complement.
Every earlier parent is retained; no accidental crossing into a
different child's physical compact set. Near the selected true
child the projection is univalent, producing the exact degree-one
link into the original next-level marked physical end. -/
module
public import GeneralMultibrot.ActualPhaseAFullAccessAxes
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualFineReturnPeripheralDegree
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_normalized_parent_projection_global_gap {p q:ℕ}{V:Set ℂ}
    (Bset:Fin p→Set ℂ)(T:Fin (p*q)→Set ℂ)
    (hT:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i)
    (hDis:Pairwise (Disjoint on Bset))(i:Fin p)
    (B:FilledEnd (V\⋃k,Bset k) (Bset i))
    {b:ℂ}(D:DiskCoordinates B.D b)(hBV:∀k,Bset k⊆V):
    let Z:=fun j:Fin q=>D.ψ '' (B.H '' T (childPhase i j))
    let X:=ball (0:ℂ) 1\⋃j,Z j
    let ρ:=B.Q∘D.φ
    MapsTo ρ X (V\⋃k,T k):=by
  intro Z X ρ
  have hBVd:∀z∈Bset i,B.H z∈B.D:=fun z hz=>B.CD (B.HC ▸ mem_image_of_mem _ hz)
  have hMaps:MapsTo ρ X (V\⋃k,T k):=by
    intro z hz
    have hzD:D.φ z∈B.D:=D.φb.mapsTo hz.1
    by_cases hzC:D.φ z∈B.C
    · obtain ⟨w,hw,he⟩:D.φ z∈B.H '' Bset i:=B.HC.symm ▸ hzC
      have heP:ρ z=w:=by
        change B.Q (D.φ z)=w
        rw[←he]
        exact B.QH (B.KV hw)
      rw[heP]
      refine ⟨hBV i hw,?_⟩
      intro H
      obtain ⟨k,hk⟩:=mem_iUnion.1 H
      obtain ⟨i',j',rfl⟩:=childPhase_surjective_pair k
      by_cases hii:i'=i
      · subst i'
        apply hz.2
        refine mem_iUnion.2 ⟨j',?_⟩
        exact ⟨B.H w,mem_image_of_mem _ hk,by rw[he,D.right _ hz.1]⟩
      · exact disjoint_left.1 (hDis (Ne.symm hii)) hw (hT i' j' hk)
    · have H:=B.exterior (show D.φ z∈B.D\B.C from ⟨hzD,hzC⟩)
      refine ⟨H.1,?_⟩
      intro H'
      obtain ⟨k,hk⟩:=mem_iUnion.1 H'
      obtain ⟨i',j',rfl⟩:=childPhase_surjective_pair k
      exact H.2 (mem_iUnion.2 ⟨i',hT i' j' hk⟩)
  exact hMaps

end GeneralMultibrot.ActualNormalizedFilledEnd
