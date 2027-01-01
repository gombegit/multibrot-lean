/- Literal restriction of an already corrected incoming branch to
the narrower common operating source. The centralizer, physical
cores, QC charts and every phase/room are retained. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
namespace GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
set_option autoImplicit false

def restrict_incoming_branch {d:ℕ}{hd:2≤d}{y:ℂ}{labels:ℕ→ℂ}
    {H:ℂ≃ₜℂ}{X V:Set ℂ}{q:ℕ→Tan d X}
    (hV:V⊆X)(T:IncomingBranch d hd y labels H X q):
    IncomingBranch d hd y labels H V (fun j=>tanRestrict hV (q j)):={
  C:=T.C,H₁:=T.H₁,core:=T.core,align:=T.align,
  B:=T.B,J:=T.J,βB:=T.βB,βJ:=T.βJ,
  K:=T.K,L:=T.L,t:=T.t,ξ:=T.ξ,Kpos:=T.Kpos,Lpos:=T.Lpos,tpos:=T.tpos,ξpos:=T.ξpos,
  Bqc:=T.Bqc,BK:=T.BK,Jqc:=T.Jqc,JK:=T.JK,BId:=T.BId,Bhy:=T.Bhy,Jhy:=T.Jhy,J0:=T.J0,
  Kphys:=T.Kphys,Jcore:=T.Jcore,formula:=T.formula,R₁:=T.R₁,Jraw:=T.Jraw,JrawI:=T.JrawI,
  R₁ext:=T.R₁ext,R₁core:=T.R₁core,comm:=T.comm,
  conj:=by
    intro j z hz hGreen
    rw[fn_tanRestrict_eq hV _ (subset_closure hz)]
    exact T.conj j z (hV hz) hGreen}
end GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
