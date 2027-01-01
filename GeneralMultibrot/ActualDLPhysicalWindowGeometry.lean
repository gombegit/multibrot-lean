/- Transfer the entire normalized integer marker/window family to
one genuine original old residue and one compact pulled back bush.
Full original endpoint phases under the reduced return, exact
material sectors, and simultaneous angular order are all retained.
No branch labelling or phase equality is postulated. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkerPairs
public import GeneralMultibrot.ActualDLPhysicalWindowFamilyOrderTransfer
public import GeneralMultibrot.ActualDLNormalizedWindowGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLPhysicalMarkerPairs GeneralMultibrot.ActualDLPhysicalWindowFamilyOrderTransfer
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDLOrientedSectorRepresentative GeneralMultibrot.ActualDLNormalizedWindowGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLPhysicalWindowGeometry
set_option maxHeartbeats 2400000

/-- The exact preimage of a chosen model compact subset within the
old actual phase has exactly that image, no missing material. -/
theorem actual_chart_pulled_material {K E S R:Set ℂ}{H:ℂ→ℂ}{M:Set ℂ}
    (hH:Injective H)(hI:H ''K=M)(hE:E⊆M)(hS:H ''(K∩S)=M∩R):
    H ''((K∩H⁻¹'E)∩S)=E∩R:=by
  ext z;constructor
  · rintro ⟨w,⟨⟨hw,he⟩,hs⟩,rfl⟩
    have h:H w∈M∩R:=hS ▸ mem_image_of_mem H ⟨hw,hs⟩
    exact ⟨he,h.2⟩
  · rintro ⟨hzE,hzR⟩
    obtain ⟨w,hw,hW⟩:=hS.symm ▸ (show z∈M∩R from ⟨hE hzE,hzR⟩)
    exact ⟨w,⟨⟨hw.1,by change H w∈E;rw[hW];exact hzE⟩,hw.2⟩,hW⟩

/-- Original actual marker window, including both occupied sides,
true physical sole contacts, exact endpoint return phases, and
strict common cyclic order. If X is the full physical inverse
component supplied by the compact chart transfer, this is the
literal required family of all d^s marks on X. -/
theorem actual_physical_window_marker_geometry {d p q s k m M:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(hM:0<M)(hMD:2*M<d^s)
    (B:RaySector hd a)(P:MarkedSector C m B)
    (Q:Fin (d^s)→RaySector hd a)(R:(j:Fin (d^s))→MarkedSector C (m+s) (Q j))
    (hRet:∀j,(criticalIter d c)^[p*s] (R j).S.x=P.S.x∧
      (phaseAngle (R j).S.A)^(d^(p*s))=phaseAngle P.S.A∧
      (phaseAngle (R j).S.B)^(d^(p*s))=phaseAngle P.S.B)
    (V:RaySector hd a)(hV:(criticalIter d a)^[k] V.x=C.J C.b)
    (hQI:Injective (fun i=>(Q i).x))(hQV:∀i,(Q i).x≠V.x)
    (hQO:StrictMono (fun i=>(Q i).A))(hQ1:∀i,(Q i).A<(Q ⟨0,by omega⟩).A+1)
    (hRight:(Q ⟨M,by omega⟩).A<V.B)(hLeft:V.A+1<(Q ⟨d^s-M,by omega⟩).A)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d a)(hQ:∀i,(Q i).x∈E∧Disjoint E (Q i).reg)
    (hVE:V.x∈E)(hMat:(E∩V.reg).Nonempty∧(E∩V.opp.reg).Nonempty):
    let X:=C.K∩C.H⁻¹'E
    ∃G:Fin (d^s)→RaySector hd c,∃W:RaySector hd c,
      Injective (fun i=>(G i).x)∧
      (∀i,(G i).x∈X∧Disjoint X (G i).reg∧closure (G i).reg∩X={(G i).x}∧
        C.H (G i).x=(Q i).x∧C.H ''(X∩(G i).reg)=E∩(Q i).reg∧
        (criticalIter d c)^[p*s] (G i).x=P.S.x∧
        (phaseAngle (G i).A)^(d^(p*s))=phaseAngle P.S.A∧(phaseAngle (G i).B)^(d^(p*s))=phaseAngle P.S.B)∧
      (∀i,(G i).x≠W.x)∧W.x∈X∧C.H W.x=V.x∧
      C.H ''(X∩W.reg)=E∩V.reg∧C.H ''(X∩W.opp.reg)=E∩V.opp.reg∧
      (X∩W.reg).Nonempty∧(X∩W.opp.reg).Nonempty∧
      StrictMono (fun i=>(G i).A)∧(∀i,(G i).A<(G ⟨0,by omega⟩).A+1)∧
      (G ⟨M,by omega⟩).A<W.B∧W.A+1<(G ⟨d^s-M,by omega⟩).A:=by
  let X:=C.K∩C.H⁻¹'E
  let i₀:Fin (d^s):=⟨0,by omega⟩
  let i₁:Fin (d^s):=⟨M,by omega⟩
  let i₂:Fin (d^s):=⟨d^s-M,by omega⟩
  have hV0:V.A<(Q i₀).A:=by linarith[hLeft,hQ1 i₂]
  have h0V:(Q i₀).A<V.B:=(hQO (show i₀ < i₁ from hM)).trans hRight
  obtain ⟨S⟩:=MarkedSector.lift (C:=C) hV (hQV i₀).symm ⟨hV0,h0V⟩ (R i₀).left
  let F:Fin (d^s)→RaySector hd c:=fun j=>(R j).S
  obtain ⟨G,W,hG,hW,hWreg,hWA,hWB,hGO,hG1,hGR,hGL⟩:=
    actual_transfer_marker_window_order C.hc C.ha hM hMD C.Kgeom.2 C.H C.Himg C.slopeNe C.slopeLim
      F S.S Q V hQI hQV hQO hQ1 hRight hLeft (fun j=>(R j).limA) S.limA S.limB
  have hGK:∀i,(G i).x∈X:=by
    intro i;rw[(hG i).1];exact ⟨(R i).xMem,by change C.H (R i).S.x∈E;rw[(R i).xImage];exact (hQ i).1⟩
  have hGI:∀i,C.H (G i).x=(Q i).x:=fun i=>by rw[(hG i).1];exact (R i).xImage
  have hGE:∀i,C.H ''(X∩(G i).reg)=E∩(Q i).reg:=by
    intro i;rw[(hG i).2.1];exact actual_chart_pulled_material C.H.injective C.Himg hEG (R i).regEq
  have hGD:∀i,Disjoint X (G i).reg:=by
    intro i;refine disjoint_left.2 ?_
    intro z hz hzG
    have hh:C.H z∈E∩(Q i).reg:=hGE i ▸ mem_image_of_mem C.H ⟨hz,hzG⟩
    exact disjoint_left.1 (hQ i).2 hh.1 hh.2
  have hXI:X⊆filledJuliaSet d c:=inter_subset_left.trans C.Kgeom.2
  have hWK:W.x∈X:=by rw[hW];exact ⟨S.xMem,by change C.H S.S.x∈E;rw[S.xImage];exact hVE⟩
  have hWI:C.H W.x=V.x:=by rw[hW];exact S.xImage
  have hWE:C.H ''(X∩W.reg)=E∩V.reg:=by rw[hWreg];exact actual_chart_pulled_material C.H.injective C.Himg hEG S.regEq
  have hOpp:W.opp.reg=S.S.opp.reg:=by rw[W.opp_eq C.hc,S.S.opp_eq C.hc,hWreg]
  have hWEO:C.H ''(X∩W.opp.reg)=E∩V.opp.reg:=by rw[hOpp];exact actual_chart_pulled_material C.H.injective C.Himg hEG S.oppEq
  have hMat' :(X∩W.reg).Nonempty∧(X∩W.opp.reg).Nonempty:=by
    constructor
    · obtain ⟨z,hz⟩:=hMat.1;obtain ⟨w,hw,_⟩:=hWE.symm ▸ hz;exact ⟨w,hw⟩
    · obtain ⟨z,hz⟩:=hMat.2;obtain ⟨w,hw,_⟩:=hWEO.symm ▸ hz;exact ⟨w,hw⟩
  refine ⟨G,W,?_,?_,?_,hWK,hWI,hWE,hWEO,hMat'.1,hMat'.2,hGO,hG1,hGR,hGL⟩
  · intro i j h;apply hQI
    change (Q i).x=(Q j).x
    exact (hGI i).symm.trans ((congrArg C.H h).trans (hGI j))
  · intro i
    refine ⟨hGK i,hGD i,actual_disjoint_sector_sole_contact C.hc hXI (G i) (hGK i) (hGD i),hGI i,hGE i,?_,?_,?_⟩
    · rw[(hG i).1];exact (hRet i).1
    · rw[(hG i).2.2.1];exact (hRet i).2.1
    · rw[(hG i).2.2.2];exact (hRet i).2.2
  · intro i h;exact hQV i ((hGI i).symm.trans ((congrArg C.H h).trans hWI))

end GeneralMultibrot.ActualDLPhysicalWindowGeometry
