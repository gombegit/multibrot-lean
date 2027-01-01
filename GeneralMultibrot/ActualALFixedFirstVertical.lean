/- Actual first vertical for the fixed model horizontal family.
Deduplication is by equality of true physical geodesic traces,
not by erasing an oriented class. The avoidance union is
preserved exactly. Accessible outer and inner endpoint
provenance remains the original genuine safe ordinary picks.
Reconstructed source awaiting fresh checking. -/
module
public import GeneralMultibrot.ActualALMarkedGeodesicFamily
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.CanonicalAccessibleFirstVertical

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

/-- Every finite disjoint-or-equal physical trace list has an
exact finite disjoint sublist with unchanged union. -/
theorem actual_AL_dedup_equal_traces {κ:Type*}[Fintype κ](T:κ→Set ℂ)
    (hDis:∀i j,Disjoint (T i) (T j)∨T i=T j):
    ∃S:Finset (Set ℂ),∃R:↥S→κ,
      (∀i,T (R i)=i.val)∧(⋃i:↥S,T (R i))=⋃i,T i∧Pairwise (fun i j=>Disjoint (T (R i)) (T (R j))):=by
  classical
  let S:=Finset.univ.image T
  have hR:∀i:↥S,∃j,T j=i.val:=by
    intro i
    obtain ⟨j,_,hj⟩:=Finset.mem_image.1 i.property
    exact ⟨j,hj⟩
  choose R hR using hR
  refine ⟨S,R,hR,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨R i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      let j:↥S:=⟨T i,Finset.mem_image.2 ⟨i,Finset.mem_univ i,rfl⟩⟩
      exact mem_iUnion.2 ⟨j,(hR j).symm ▸ hi⟩
  · intro i j hij
    rcases hDis (R i) (R j) with h|h
    · exact h
    · exact False.elim (hij (Subtype.ext ((hR i).symm.trans (h.trans (hR j)))))

/-- A genuine inner intrinsic class stays inner at both model HP
marked sides. Any quotient representative has the same actual
end names, not just the same physical landing point. -/
theorem actual_AL_marked_pair_inner_ends {p b:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys Y N P h)(num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)(base:Option (Fin p))
    {x:IntrinsicClass P h b}(J:IntrinsicMarkedPair H num r hr hm base x)(hx:InnerMarkedClass x):
    J.first.e≠none∧J.last.e≠none:=by
  have hC:=J.exactClass
  cases x with
  | inl q =>
    obtain ⟨E,hE,_,_,_,_,_,_,_,_,_,_,_,hA,hB⟩:=hC
    obtain ⟨D,hD,he,hf⟩:=hx
    have hEq:E.Equiv D:=Quotient.exact (hE.trans hD.symm)
    rw [hA,hB]
    exact ⟨fun h=>he (hEq.1.symm.trans h),fun h=>hf (hEq.2.1.symm.trans h)⟩
  | inr D =>
    obtain ⟨_,_,_,_,_,_,_,_,_,hA,hB⟩:=hC
    rw [hA,hB]
    exact ⟨hx,hx⟩

/-- Complete horizontal-family first vertical on the genuine
full model surface, from one actual outer and one actual inner
ordinary accessible point. It avoids every fixed horizontal
physical geodesic and keeps a genuine accessible inner landing. -/
theorem actual_AL_fixed_first_vertical
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)(base:ι)
    {F:Finset (IntrinsicClass P h b)}{Bad:Set ℂ}(G:FixedHorizontalFamily H num r hr hm base F Bad)
    (hY:IsBounded Y){out:ι}
    (hEnd:∀x:↥F,(G.J x).first.e≠out∧(G.J x).last.e≠out)
    (hSep:∀e z,z∈Y→Disjoint (N e) (𝓝 z))
    {x y:ℝ}(m:HPOrdinaryPoint H base x)(hx:m.e=out)(n:HPOrdinaryPoint H base y)(hy:n.e≠out)
    {l r₀:ℂ}
    (hmLand:Tendsto (fun t:ℝ=>P m.e ((m.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))
    (hnLand:Tendsto (fun t:ℝ=>P n.e ((n.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 r₀))(hrSafe:r₀∉Bad):
    ∃u:ℝ,∃v:HPOrdinaryPoint H base u,∃r':ℂ,v.e≠out∧x≠u∧r'∉Bad∧
      Disjoint (physicalHP (P base) (h base) ''hpGeodesic x u)
        (⋃i:↥F,physicalHP (P base) (h base) ''hpGeodesic ((G.J i).first.picked G.Q) ((G.J i).last.picked G.Q))∧
      Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic x u] (x:ℂ)) (𝓝 l)∧
      Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic x u] (u:ℂ)) (𝓝 r'):=by
  classical
  let f:=physicalHP (P base) (h base)
  let R:=fun i:↥F=>pickedMarkedArc H num r hr hm base (G.J i) G.Q
  let T:=fun i:↥F=>f '' hpGeodesic (R i).a (R i).b
  have hTr:∀i:↥F,hpGeodesic (R i).a (R i).b=hpGeodesic ((G.J i).first.picked G.Q) ((G.J i).last.picked G.Q):=
    fun i=>picked_marked_arc_trace H num r hr hm base (G.J i) G.Q
  have hDis:∀i j:↥F,Disjoint (T i) (T j)∨T i=T j:=fun i j=>by simpa only [T,hTr] using G.disj i j
  obtain ⟨S,L,_,hUnion,hSep'⟩:=actual_AL_dedup_equal_traces T hDis
  have hEnds:∀i:↥S,(R (L i)).left.e≠out∧(R (L i)).right.e≠out:=by
    intro i;dsimp [R,pickedMarkedArc]
    by_cases hs : (G.J (L i)).first.picked G.Q < (G.J (L i)).last.picked G.Q
    · rw [dif_pos hs];exact hEnd (L i)
    · rw [dif_neg hs];exact (hEnd (L i)).symm
  have hInj:∀i:↥S,InjOn f (hpGeodesic (R (L i)).a (R (L i)).b):=by
    intro i;rw [hTr];exact G.simple (L i)
  have hLand:∀i:↥S,
      (∃l∉Bad,Tendsto (fun t:ℝ=>P (R (L i)).left.e (((R (L i)).left.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))∧
      (∃l∉Bad,Tendsto (fun t:ℝ=>P (R (L i)).right.e (((R (L i)).right.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l)):=by
    intro i
    have hL:=(G.J (L i)).first.picked_radial_landing_safe G.Q G.land
    have hR:=(G.J (L i)).last.picked_radial_landing_safe G.Q G.land
    dsimp [R,pickedMarkedArc]
    by_cases hs : (G.J (L i)).first.picked G.Q < (G.J (L i)).last.picked G.Q
    · rw [dif_pos hs];exact ⟨hL,hR⟩
    · rw [dif_neg hs];exact ⟨hR,hL⟩
  obtain ⟨u,v,r',hV,hXu,hAvoid,hL,hR,hWhich⟩:=actual_accessible_first_vertical_class H (fun i:↥S=>R (L i))
    hEnds hY (fun i=>⟨let ⟨z,_,hz⟩:=(hLand i).1;⟨z,hz⟩,let ⟨z,_,hz⟩:=(hLand i).2;⟨z,hz⟩⟩)
    hSep hInj hSep' m hx n hy hmLand hnLand
  have hr':r'∉Bad:=by
    rcases hWhich with h|⟨i,h|h⟩
    · rwa [h]
    · obtain ⟨z,hz,hzL⟩:=(hLand i).1
      rw [tendsto_nhds_unique h hzL];exact hz
    · obtain ⟨z,hz,hzL⟩:=(hLand i).2
      rw [tendsto_nhds_unique h hzL];exact hz
  refine ⟨u,v,r',hV,hXu,hr',?_,hL,hR⟩
  change Disjoint (f ''hpGeodesic x u) (⋃i:↥F,f ''hpGeodesic ((G.J i).first.picked G.Q) ((G.J i).last.picked G.Q))
  have he:(⋃i:↥F,f ''hpGeodesic ((G.J i).first.picked G.Q) ((G.J i).last.picked G.Q))=⋃i:↥F,T i:=by
    simp only [T,hTr]
  rw [he,←hUnion]
  exact hAvoid

end GeneralMultibrot.ActualALMeasuredSelection
