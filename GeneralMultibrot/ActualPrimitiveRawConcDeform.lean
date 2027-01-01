/-
Reconstructed actual whole raw-to-compact concatenation.
All finite pieces use their own physical compact paths and real
raw intervals; endpoint family tracks all internal broad joins.
The two external stubs shrink in both geometry and time, so at
the final homotopy no artificial pause at an older hole remains.
Unverified central source until imported dependency cone rechecks.
-/
module
public import GeneralMultibrot.ActualPrimitiveShrinkingStubs
public import GeneralMultibrot.ActualPrimitiveEndpointConcFamily
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
open GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveEndpointConcFamily
open GeneralMultibrot.ActualPrimitiveShrinkingStubs
namespace GeneralMultibrot.ActualPrimitiveRawConcDeform
set_option maxHeartbeats 5600000
variable {S:Type*}[TopologicalSpace S]{F F' J J':Set S}
lemma full_restrict(a:C(I,S)):restrictPath a 0 1=a:=by
  ext t
  change a (lerpParam 0 1 t)=a t
  congr 1
  apply Subtype.ext
  simp [lerpParam]

/-- Actual physical raw Conc to whole compact Conc. The same chosen
raw block, original compact segment list, and old proper class are
all retained. There is no assumed finite homotopy transfer. -/
theorem actual_raw_conc_deform (hF:F⊆F')(hJ:IsClosed J)(hJ':IsClosed (J'\J))
    (hDis:Disjoint J F)(L:List (Piece (S:=S)))(b:C(I,S))
    (hConc:Conc J (L.map Piece.raw) b)
    (hProper:∀p∈L,Proper F' p.a)
    (hEnds:∀p∈L,(∀t∈Icc (0:I) p.l,p.a t∈J')∧(∀t∈Icc p.r (1:I),p.a t∈J'))
    {first last:Piece (S:=S)}(he₀:L.head?=some first)(he₁:L.getLast?=some last)
    (hF₀:first.a 0∈F)(hF₁:last.a 1∈F)
    (hJoin₀:restrictPath first.a 0 first.l 1=b 0)
    (hJoin₁:b 1=restrictPath last.a last.r 1 0):
    ∃c:C(I,S),Conc J (L.map Piece.a) c∧
      Hom F (glue (restrictPath first.a 0 first.l) b (restrictPath last.a last.r 1) hJoin₀ hJoin₁) c:=by
  classical
  let exp(p:Piece (S:=S)):C(I×I,S):=expansion p false false
  let Hs:=L.map exp
  have hOrigin:Hs.map (fun H=>H.curry 0)=L.map Piece.raw:=by
    dsimp [Hs]
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact expansion_zero p false false
  have hJF:(J∪J')\J=J'\J:=by
    ext z
    simp only [mem_sdiff,mem_union];tauto
  have hE:∀H∈Hs,∀s,(H.curry s) 0∈J∪J'∧(H.curry s) 1∈J∪J':=by
    intro H hH s
    obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hH
    constructor
    · right
      change p.a (lerpParam (lower p false s) (upper p false s) 0)∈J'
      rw [lerp_zero]
      exact (hEnds p hp).1 _ ⟨(lower p false s).property.1,lower_le p false s⟩
    · right
      change p.a (lerpParam (lower p false s) (upper p false s) 1)∈J'
      rw [lerp_one]
      exact (hEnds p hp).2 _ ⟨upper_ge p false s,(upper p false s).property.2⟩
  obtain ⟨K,hK₀,hKC⟩:=actual_endpoint_conc_family hJ (hJF.symm ▸ hJ') Hs hE b (hOrigin.symm ▸ hConc)
  have hH(s:I):Conc J (L.map (fun p=>(exp p).curry s)) (K.curry s):=by
    simpa [Hs,List.map_map,Function.comp_def] using hKC s
  have hL(s:I):K (s,0)=first.a (lower first false s):=by
    have he:(L.map (fun p=>(exp p).curry s)).head?=some ((exp first).curry s):=by
      simp [List.head?_map,he₀]
    have hh:=concat_start (hH s) ((exp first).curry s) he
    change K (s,0)=(exp first) (s,0) at hh
    rw [hh]
    change first.a (lerpParam (lower first false s) (upper first false s) 0)=_
    rw [lerp_zero]
  have hR(s:I):K (s,1)=last.a (upper last false s):=by
    have he:(L.map (fun p=>(exp p).curry s)).getLast?=some ((exp last).curry s):=by
      simp [List.getLast?_map,he₁]
    have hh:=concat_finish (hH s) ((exp last).curry s) he
    change K (s,1)=(exp last) (s,1) at hh
    rw [hh]
    change last.a (lerpParam (lower last false s) (upper last false s) 1)=_
    rw [lerp_one]
  have hM(s t:I)(ht0:t≠0)(ht1:t≠1):K (s,t)∉F:=by
    apply actual_conc_interior_weak hDis (hH s) ?_ t ht0 ht1
    intro a ha u hu0 hu1
    obtain ⟨p,hp,rfl⟩:=List.mem_map.1 ha
    exact expansion_interior hF p (hProper p hp) false false s u hu0 hu1
  have hC:Conc J (L.map Piece.a) (K.curry 1):=by
    have hh:(L.map (fun p=>(exp p).curry 1))=(L.map Piece.a):=by
      apply List.map_congr_left
      intro p hp
      change (expansion p false false).curry 1=p.a
      rw [expansion_final]
      simpa using full_restrict p.a
    exact hh ▸ hH 1
  have hf:first∈L:=List.mem_of_head? he₀
  have hl:last∈L:=List.mem_of_getLast? he₁
  refine ⟨K.curry 1,hC,?_⟩
  exact actual_shrinking_stub_hom first last K hL hR hF (hProper first hf) (hProper last hl)
    hF₀ hF₁ hM b hK₀ hJoin₀ hJoin₁
end GeneralMultibrot.ActualPrimitiveRawConcDeform
