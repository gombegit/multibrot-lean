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

theorem actual_parent_global_child_end_link {p q:ℕ}{V:Set ℂ}
    (Bset:Fin p→Set ℂ)(T:Fin (p*q)→Set ℂ)
    (hT:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i)
    (hDis:Pairwise (Disjoint on Bset))(i:Fin p)
    (B:FilledEnd (V\⋃k,Bset k) (Bset i))
    {b:ℂ}(D:DiskCoordinates B.D b)(hBV:∀k,Bset k⊆V)
    (j:Fin q)
    {P P':ℂ→ℂ}{h h':ℝ}{θ θ':ℂ→ℂ}
    (A':UniversalEnd (V\⋃k,T k) (𝓝ˢ (T (childPhase i j))) θ' P' h'):
    let Z:=fun j:Fin q=>D.ψ '' (B.H '' T (childPhase i j))
    let X:=ball (0:ℂ) 1\⋃j,Z j
    let ρ:=B.Q∘D.φ
    ∀(A:UniversalEnd X (𝓝ˢ (Z j)) θ P h),
      Nonempty (EndTransport P P' ρ h h'):=by
  intro Z X ρ A
  have hX:IsOpen (ball (0:ℂ) 1):=isOpen_ball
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
  have hDiff:DifferentiableOn ℂ ρ (ball 0 1):=B.Qdiff.comp D.φd D.φb.mapsTo
  have hZD:Z j⊆ball (0:ℂ) 1:=by
    rintro _ ⟨v,⟨w,hw,rfl⟩,rfl⟩
    exact D.ψb.mapsTo (hBVd _ (hT i j hw))
  have hZmap:MapsTo ρ (Z j) (T (childPhase i j)):=by
    rintro _ ⟨v,⟨w,hw,rfl⟩,rfl⟩
    change B.Q (D.φ (D.ψ (B.H w)))∈T (childPhase i j)
    rw[D.left _ (hBVd _ (hT i j hw)),show B.Q (B.H w)=w from B.QH (B.KV (hT i j hw))]
    exact hw
  have hEnd:=actual_local_physical_cover_end_approach hX sdiff_subset hZD hDiff.continuousOn hZmap A.af
  let U:=D.ψ '' (B.H '' B.V)
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (B.H.isOpenMap _ B.Vjordan.isOpen) (D.ψd.mono B.HV) (D.ψb.injOn.mono B.HV)
  have hZU:Z j⊆U:=image_mono (image_mono ((hT i j).trans B.KV))
  obtain ⟨τ,hτ,hτP⟩:=A.af.low U (hUo.mem_nhdsSet.2 hZU)
  have hρi:InjOn ρ U:=by
    rintro _ ⟨u,⟨x,hx,rfl⟩,rfl⟩ _ ⟨v,⟨y,hy,rfl⟩,rfl⟩ he
    change B.Q (D.φ (D.ψ (B.H x)))=B.Q (D.φ (D.ψ (B.H y))) at he
    rw[D.left _ (B.HV (mem_image_of_mem _ hx)),D.left _ (B.HV (mem_image_of_mem _ hy)),
      show B.Q (B.H x)=x from B.QH hx,show B.Q (B.H y)=y from B.QH hy] at he
    rw[he]
  have hLoc:∃τ>0,InjOn ρ (P '' S τ):=by
    let s:=min τ h/2
    have hs:0<s:=half_pos (lt_min hτ A.af.h_pos)
    refine ⟨s,hs,hρi.mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hτP _ ⟨hz.1,hz.2.trans ((half_lt_self (lt_min hτ A.af.h_pos)).trans_le (min_le_right _ _))⟩
      (hz.2.trans ((half_lt_self (lt_min hτ A.af.h_pos)).trans_le (min_le_left _ _)))
  exact actual_inner_end_transport_from_local_injectivity A A' (hDiff.mono sdiff_subset) hMaps hEnd hLoc

end GeneralMultibrot.ActualNormalizedFilledEnd
