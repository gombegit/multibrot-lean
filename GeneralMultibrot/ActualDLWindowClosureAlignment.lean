/-
The independently constructed physical complete integer-marker
window and the chosen physical fat-chain window have exactly
the same CLOSED material on the genuine old phase, because both
transfer the actual model sector and its same vertex. No claim
that the full exterior sectors literally coincide is needed.
-/
module
public import GeneralMultibrot.ActualDLModelWindowChain
public import GeneralMultibrot.ActualDLPhysicalWindowFromModel
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalMarkerPairs GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLWindowClosureAlignment
set_option maxHeartbeats 1300000

theorem actual_context_closed_window_material {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:RaySector hd a)(P:RaySector hd c)
    (hx:P.x∈C.K)(hX:C.H P.x=V.x)
    (hImg:C.H ''(C.K∩P.reg)=filledJuliaSet d a∩V.reg):
    C.H ''(C.K∩closure P.reg)=filledJuliaSet d a∩closure V.reg:=by
  have hE:C.K∩closure P.reg=(C.K∩P.reg)∪{P.x}:=by
    ext z;constructor
    · rintro ⟨hz,hcl⟩
      have hh:z∈closure P.reg∩filledJuliaSet d c:=⟨hcl,C.Kgeom.2 hz⟩
      rw[P.closed_filled C.hc] at hh
      exact hh.elim (fun h=>Or.inl ⟨hz,h.1⟩) Or.inr
    · rintro (hz|hz)
      · exact ⟨hz.1,subset_closure hz.2⟩
      · have he:z=P.x:=mem_singleton_iff.1 hz
        rw[he]
        have hh:P.x∈closure P.reg∩filledJuliaSet d c:=(P.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
        exact ⟨hx,hh.1⟩
  rw[hE,image_union,hImg,image_singleton,hX,inter_comm (filledJuliaSet d a) (closure V.reg),
    V.closed_filled C.ha,inter_comm]

theorem actual_context_window_closed_side_alignment {d p q n:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:RaySector hd a)(P:RaySector hd c)(W:MarkedSector C n V)
    (hx:P.x∈C.K)(hX:C.H P.x=V.x)
    (hImg:C.H ''(C.K∩P.reg)=filledJuliaSet d a∩V.reg):
    C.K∩closure P.reg=C.K∩closure W.S.reg:=by
  apply C.H.injective.image_injective
  rw[actual_context_closed_window_material C V P hx hX hImg,MarkedSector.closed_material W]

/-- The complete marker construction may compare the two model
sectors only on the actual inflated flower X, rather than all of
C.K. This is exactly enough to transport the physical terminal
point of the selected H4 prefix to the chosen fat-chain window. -/
theorem actual_restricted_window_closed_terminal {d p q n:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:RaySector hd a)(P:RaySector hd c)(W:MarkedSector C n V)
    {X M:Set ℂ}(hXK:X⊆C.K)(hMG:M⊆filledJuliaSet d a)
    (hx:P.x∈X)(hX:C.H P.x=V.x)
    (hImg:C.H ''(X∩P.reg)=M∩V.reg)
    {z:ℂ}(hz:z∈X)(hzP:z∈closure P.reg):
    z∈closure W.S.reg:=by
  have hCut:X∩closure P.reg=(X∩P.reg)∪{P.x}:=by
    ext v;constructor
    · rintro ⟨hv,hcl⟩
      have hh:v∈closure P.reg∩filledJuliaSet d c:=⟨hcl,C.Kgeom.2 (hXK hv)⟩
      rw[P.closed_filled C.hc] at hh
      exact hh.elim (fun h=>Or.inl ⟨hv,h.1⟩) Or.inr
    · rintro (hv|hv)
      · exact ⟨hv.1,subset_closure hv.2⟩
      · have he:v=P.x:=mem_singleton_iff.1 hv
        rw[he]
        have hh:P.x∈closure P.reg∩filledJuliaSet d c:=(P.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
        exact ⟨hx,hh.1⟩
  have hc:C.H z∈C.H ''(X∩closure P.reg):=mem_image_of_mem _ ⟨hz,hzP⟩
  rw[hCut,image_union,hImg,image_singleton,hX] at hc
  have hm:C.H z∈filledJuliaSet d a∩closure V.reg:=by
    rcases hc with hv|hv
    · exact ⟨hMG hv.1,subset_closure hv.2⟩
    · have he:C.H z=V.x:=mem_singleton_iff.1 hv
      have hh:V.x∈closure V.reg∩filledJuliaSet d a:=(V.closed_filled C.ha).symm ▸ Or.inr (mem_singleton _)
      exact he.symm ▸ ⟨hh.2,hh.1⟩
  obtain ⟨v,hv,he⟩:=(MarkedSector.closed_material W).symm ▸ hm
  exact C.H.injective he ▸ hv.2

end GeneralMultibrot.ActualDLWindowClosureAlignment
