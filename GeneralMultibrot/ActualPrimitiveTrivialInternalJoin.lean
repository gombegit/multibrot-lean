/-
Reconstructed actual endpoint behavior of a collapsing proper piece.
No deletion of a nontrivial older class is permitted: a collapsing
piece joining an old hole to a newly filled hole is impossible.
-/
module
public import GeneralMultibrot.ActualPrimitiveEndpointConcFamily
@[expose] public section
noncomputable section
open Set Topology Metric Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveTrivialInternalJoin
set_option maxHeartbeats 3000000
variable {S:Type*}[TopologicalSpace S]{J F:Set S}
variable (hJ:IsClosed J)(hF:IsClosed F)(hd:Disjoint J F)
variable {a:C(I,S)}(hT:Trivial (J∪F) a)

include hJ hF hd hT in
theorem actual_trivial_collapse_track:
    ∃H:C(I×I,S),(∀t,H (0,t)=a t)∧
      (∀s,s≠1→Proper (J∪F) (H.curry s))∧
      (∀t,H (1,t)∈J∪F)∧
      (a 0∈J→(∀s,H (s,0)∈J)∧∀t,H (1,t)∈J)∧
      (a 0∈F→(∀s,H (s,0)∈F)∧∀t,H (1,t)∈F)∧
      (a 1∈J→∀s,H (s,1)∈J)∧(a 1∈F→∀s,H (s,1)∈F):=by
  obtain ⟨H,h0,hPr,h1⟩:=hT
  have hL(s:I):(H.curry s) 0∈J∪F:=by
    by_cases hs:s=1
    · rw [hs];exact h1 0
    · exact (hPr s hs).1
  have hR(s:I):(H.curry s) 1∈J∪F:=by
    by_cases hs:s=1
    · rw [hs];exact h1 1
    · exact (hPr s hs).2.1
  have hStayJ(g:C(I,S))(hg:∀t,g t∈J∪F)(hStart:g 0∈J):∀t,g t∈J:=fun t=>
    stay hJ hF hd (range_pre g) (by rintro _ ⟨z,rfl⟩;exact hg z)
      ⟨g 0,mem_range_self _,hStart⟩ (mem_range_self _)
  have hStayF(g:C(I,S))(hg:∀t,g t∈J∪F)(hStart:g 0∈F):∀t,g t∈F:=fun t=>
    stay hF hJ hd.symm (range_pre g) (by rintro _ ⟨z,rfl⟩;exact (hg z).symm)
      ⟨g 0,mem_range_self _,hStart⟩ (mem_range_self _)
  let L:C(I,S):=⟨fun s=>H (s,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let R:C(I,S):=⟨fun s=>H (s,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hL0:L 0=a 0:=h0 0
  have hR0:R 0=a 1:=h0 1
  refine ⟨H,h0,hPr,h1,?_,?_,?_,?_⟩
  · intro hA
    have hTrack:=hStayJ L hL (hL0.symm ▸ hA)
    exact ⟨hTrack,hStayJ (H.curry 1) h1 (hTrack 1)⟩
  · intro hA
    have hTrack:=hStayF L hL (hL0.symm ▸ hA)
    exact ⟨hTrack,hStayF (H.curry 1) h1 (hTrack 1)⟩
  · intro hA
    exact hStayJ R hR (hR0.symm ▸ hA)
  · intro hA
    exact hStayF R hR (hR0.symm ▸ hA)

include hJ hF hd hT in
theorem actual_trivial_not_mixed (hA:a 0∈J)(hB:a 1∈F):False:=by
  obtain ⟨H,_,_,_,hAJ,_,_,hBF⟩:=actual_trivial_collapse_track hJ hF hd hT
  exact disjoint_left.1 hd ((hAJ hA).2 1) (hBF hB 1)
include hJ hF hd hT in
theorem actual_trivial_not_mixed_rev (hA:a 0∈F)(hB:a 1∈J):False:=by
  obtain ⟨H,_,_,_,_,hAF,hBJ,_⟩:=actual_trivial_collapse_track hJ hF hd hT
  exact disjoint_left.1 hd (hBJ hB 1) ((hAF hA).2 1)
include hJ hF hd hT in
theorem actual_trivial_in_older (hA:a 0∈F)(hB:a 1∈F):Trivial F a:=by
  obtain ⟨H,h0,hP,_,_,hAF,_,hBF⟩:=actual_trivial_collapse_track hJ hF hd hT
  refine ⟨H,h0,fun s hs=>⟨(hAF hA).1 s,hBF hB s,?_⟩,(hAF hA).2⟩
  intro t ht ht' he
  exact (hP s hs).2.2 t ht ht' (Or.inr he)
end GeneralMultibrot.ActualPrimitiveTrivialInternalJoin
