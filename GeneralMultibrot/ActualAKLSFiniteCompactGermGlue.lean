/- Finite compact local charts with literal matching germs on all
compact overlaps glue to one injective open local map. Compact
product tube lemmas shrink all collars simultaneously, ensuring
injectivity rather than merely pointwise-compatible definitions. -/
module
public import GeneralMultibrot.ActualAKLSContactCoordinateBuild

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualAKLSFiniteCompactGermGlue
set_option maxHeartbeats 4500000

theorem actual_finite_compact_germ_glue {ι:Type*}[Fintype ι]
    (K U:ι→Set ℂ)(F:ι→ℂ→ℂ)
    (hK:∀i,IsCompact (K i))(hU:∀i,IsOpen (U i))(hKU:∀i,K i⊆U i)
    (hCont:∀i,ContinuousOn (F i) (U i))(hInj:∀i,InjOn (F i) (U i))
    (hVal:∀i j,∀x∈K i,∀y∈K j,F i x=F j y↔x=y)
    (hGerm:∀i j,∀x∈K i∩K j,F i=ᶠ[𝓝 x]F j):
    ∃V:ι→Set ℂ, (∀i,IsOpen (V i)∧K i⊆V i∧V i⊆U i)∧
      ∃H:ℂ→ℂ,ContinuousOn H (⋃i,V i)∧InjOn H (⋃i,V i)∧
        (∀i,EqOn H (F i) (V i))∧
        ∀i,∀z∈K i,H=ᶠ[𝓝 z] F i:=by
  classical
  let E(i j:ι):Set ℂ:=interior {z|F i z=F j z}∩U i∩U j
  let W(i j:ι):Set (ℂ × ℂ):=
    ((U i×ˢU j)∩{p|F i p.1≠F j p.2})∪(E i j×ˢE i j)
  have hEo(i j:ι):IsOpen (E i j):=(isOpen_interior.inter (hU i)).inter (hU j)
  have hW(i j:ι):IsOpen (W i j):=by
    apply IsOpen.union _ ((hEo i j).prod (hEo i j))
    have hProd:IsOpen (U i×ˢU j):=(hU i).prod (hU j)
    have hFst:MapsTo (Prod.fst:ℂ × ℂ→ℂ) (U i×ˢU j) (U i):=fun _ hp=>hp.1
    have hSnd:MapsTo (Prod.snd:ℂ × ℂ→ℂ) (U i×ˢU j) (U j):=fun _ hp=>hp.2
    have hF:ContinuousOn (fun p:ℂ × ℂ=>(F i p.1,F j p.2)) (U i×ˢU j):=
      ((hCont i).comp continuous_fst.continuousOn hFst).prodMk
      ((hCont j).comp continuous_snd.continuousOn hSnd)
    exact hF.isOpen_inter_preimage hProd isClosed_diagonal.isOpen_compl
  have hWsub(i j:ι):K i×ˢK j⊆W i j:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy:x=y
    · subst y
      have hEq:x∈interior {z|F i z=F j z}:=mem_interior_iff_mem_nhds.2 (hGerm i j x ⟨hx,hy⟩)
      exact Or.inr ⟨⟨⟨hEq,hKU i hx⟩,hKU j hy⟩,⟨⟨hEq,hKU i hx⟩,hKU j hy⟩⟩
    · exact Or.inl ⟨⟨hKU i hx,hKU j hy⟩,fun h=>hxy ((hVal i j x hx y hy).1 h)⟩
  -- Use the good open relation only in its forward direction:
  have hWF(i j:ι){z w:ℂ}(hp:(z,w)∈W i j)(he:F i z=F j w):z=w:=by
    rcases hp with h|h
    · exact False.elim (h.2 he)
    · have hwEq:F i w=F j w:=interior_subset h.2.1.1
      exact hInj i h.1.1.2 h.2.1.2 (he.trans hwEq.symm)
  have hSep(i j:ι):Disjoint (K i\E i j) (K j):=by
    apply disjoint_left.2
    intro z hz hz'
    have he:z∈interior {z|F i z=F j z}:=mem_interior_iff_mem_nhds.2 (hGerm i j z ⟨hz.1,hz'⟩)
    exact hz.2 ⟨⟨he,hKU i hz.1⟩,hKU j hz'⟩
  have hPair(i j:ι):∃A B:Set ℂ,IsOpen A∧IsOpen B∧K i⊆A∧K j⊆B∧
      A×ˢB⊆W i j∧A∩B⊆E i j:=by
    obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩:=generalized_tube_lemma (hK i) (hK j) (hW i j) (hWsub i j)
    obtain ⟨C,D,hC,hD,hKC,hKD,hCD⟩:=SeparatedNhds.of_isCompact_isCompact
      ((hK i).inter_right (hEo i j).isClosed_compl) (hK j) (hSep i j)
    refine ⟨A∩(C∪E i j),B∩D,hA.inter (hC.union (hEo i j)),hB.inter hD,?_,?_,?_,?_⟩
    · intro z hz
      refine ⟨hKA hz,?_⟩
      by_cases he:z∈E i j
      · exact Or.inr he
      · exact Or.inl (hKC ⟨hz,he⟩)
    · exact fun z hz=>⟨hKB hz,hKD hz⟩
    · exact fun p hp=>hAB ⟨hp.1.1,hp.2.1⟩
    · intro z hz
      rcases hz.1.2 with h|h
      · exact False.elim (disjoint_left.1 hCD h hz.2.2)
      · exact h
  choose A B hAo hBo hKA hKB hProd hInter using hPair
  let V(i:ι):Set ℂ:=U i∩(⋂j,A i j)∩(⋂j,B j i)
  have hVo(i:ι):IsOpen (V i):=((hU i).inter (isOpen_iInter_of_finite (hAo i))).inter
    (isOpen_iInter_of_finite fun j=>hBo j i)
  have hKV(i:ι):K i⊆V i:=fun z hz=>⟨⟨hKU i hz,mem_iInter.2 fun j=>hKA i j hz⟩,mem_iInter.2 fun j=>hKB j i hz⟩
  have hVU(i:ι):V i⊆U i:=fun _ hz=>hz.1.1
  have hEq(i j:ι){z:ℂ}(hi:z∈V i)(hj:z∈V j):F i z=F j z:=
    interior_subset (hInter i j ⟨mem_iInter.1 hi.1.2 j,mem_iInter.1 hj.2 i⟩).1.1
  have hImm(i j:ι){z w:ℂ}(hz:z∈V i)(hw:w∈V j)(he:F i z=F j w):z=w:=
    hWF i j (hProd i j ⟨mem_iInter.1 hz.1.2 j,mem_iInter.1 hw.2 i⟩) he
  let H(z:ℂ):ℂ:=if hz:∃i,z∈V i then F (Classical.choose hz) z else 0
  have hHF(i:ι):EqOn H (F i) (V i):=by
    intro z hz
    have he:∃j,z∈V j:=⟨i,hz⟩
    simp only [H,dif_pos he]
    exact hEq _ _ (Classical.choose_spec he) hz
  refine ⟨V,fun i=>⟨hVo i,hKV i,hVU i⟩,H,?_,?_,hHF,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    have hC:ContinuousAt (F i) z:=(hCont i _ (hVU i hi)).continuousAt ((hU i).mem_nhds (hVU i hi))
    exact (hC.congr_of_eventuallyEq (Filter.eventually_of_mem ((hVo i).mem_nhds hi) (hHF i))).continuousWithinAt
  · intro z hz w hw he
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hw
    rw [hHF i hi,hHF j hj] at he
    exact hImm i j hi hj he
  · intro i z hz
    exact Filter.eventually_of_mem ((hVo i).mem_nhds (hKV i hz)) (hHF i)

end GeneralMultibrot.ActualAKLSFiniteCompactGermGlue
