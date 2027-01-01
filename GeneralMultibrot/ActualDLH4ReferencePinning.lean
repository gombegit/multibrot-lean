/- The same actual marked source and target far-line square fixes
all reference access decks. Any second choice of physical proper
representatives of the SAME prescribed two classes has exactly
the original aligned real return marks. In particular the literal
zero-bin reference, once given by actual geometric inverse arcs,
is not allowed an arbitrary untracked integer offset. -/
module
public import GeneralMultibrot.ActualDLH4TerminalMark
public import GeneralMultibrot.CanonicalActualALAlignedCover

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- An already aligned essential return square pins the exact
lower deck for any actual proper reference of those same source
and target classes. The disjoint true ideal roof intervals rule
out every nonzero integer translate, even if the first alignment
was obtained from a different physical good leaf. -/
theorem actual_H4_reference_mark_pinned {ι κ:Type*}
    {Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (D:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=D.T (a.T z))
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (β:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hPhys:∀t∈Ioo (0:I) 1,Q b.e (β.path t)=F (P a.e (α.path t))):
    C.b (α.path 0).re=(β.path 0).re:=by
  obtain ⟨x,_,_,_,hα⟩:=actual_H4_proper_marked_limits HS a α
  obtain ⟨y,_,_,_,hβ⟩:=actual_H4_proper_marked_limits HT b β
  obtain ⟨n,m,C',D',hC,hD,hNear,_,hSq'⟩:=actual_AL_aligned_essential_isos HS HT a b C D α β hPhys hα hβ
  have hTrans:∀z∈S (k b.e),b.T (z+n)=b.T z+m:=by
    intro z hz
    have he:=hSq' (C.R z) (C.Rm hz)
    rw [hC,hD] at he
    change b.T (C.T (C.R z)+n)=D.T (a.T (C.R z))+m at he
    rw [←hSq _ (C.Rm hz),C.TR _ hz] at he
    exact he
  obtain ⟨l,r,hlr,hJ⟩:=HT.Jv_Ioo b.L b.N
  let w:ℝ:=(l+r)/2
  have hw:w∈b.J:=by change w∈Jv _ _ _;rw [hJ];dsimp [w];constructor <;> linarith
  obtain ⟨z,hz,hzLow,hzRe⟩:=hw
  have hw':w+n∈b.J:=by
    refine ⟨z+n,add_mem hz n,?_ ,?_⟩
    · rw [hTrans _ hz]
      exact add_mem hzLow m
    · simpa [hzRe]
  have hn:n=0:=HT.trans_disj b.L b.N (show w∈b.J from ⟨z,hz,hzLow,hzRe⟩) hw'
  rw [hC] at hNear
  simpa [shiftedMarkedCoverIso,hn] using hNear

end GeneralMultibrot.ActualDLRealAttachment
