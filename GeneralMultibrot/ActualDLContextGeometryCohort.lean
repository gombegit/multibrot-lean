/- Actual DL geometry cohort. Exact original source units archived and independently recoverable. -/
module
public import GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLFatChainAttachment
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.ActualDLLittleCycleAttachments
public import GeneralMultibrot.ActualDLTreeHybridCorrespondence
public import GeneralMultibrot.ActualDLFiniteGeometryCohort
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualDLFiniteMarkedUnion
public import GeneralMultibrot.ActualDLRelativeFatThinTrees
public import GeneralMultibrot.ActualDLRepellingStageLevel
public import GeneralMultibrot.ActualGRStageZeroAnchors
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
@[expose] public section
noncomputable section

/- Source unit: ActualDLContextPhysicalFatChain; original SHA256 ac1d70064fdc619ca14c0e858fc5ea5e49b5d9af5f9f960bbe7d28560446e7db -/
section
/- Synchronize the genuine globally extended positive-phase
marked context with the already proved true physical full
inverse-component chain. Its target petals are the exact
absolute phase images, correctly shifted by q-1. -/
open Set Topology Function
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualDLFatChainAttachment GeneralMultibrot.ActualDLThinInversePetalFamily
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLContextPhysicalFatChain
set_option maxHeartbeats 2300000

theorem actual_context_fat_chain_components {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(N:MarkedReturnData d (p*q) c)
    (hSub:littleFill N.L⊆littleFill C.P.L)
    (L:LittleReturn d a q)
    (hLU:L.U=connectedComponentIn (((criticalIter d a)^[q])⁻¹' L.V) 0)
    (hLVc:IsPreconnected L.V)(hLVb:Bornology.IsBounded L.V)(hL0:(0:ℂ)∈littleFill L)
    (hImg:C.J ''littleFill N.L=littleFill L)
    (R:ℕ→Set ℂ)(hRG:∀t,R t⊆filledJuliaSet d a)(hRn:∀t,(R t).Nontrivial)
    (hRcomp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[s])⁻¹'((criticalIter d a)^[s-t] ''littleFill L)) z):
    let Q:ℕ→Set ℂ:=fun j=>(criticalIter d c)^[(q-1+j)*p+C.i.val+1] ''littleFill N.L
    let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
    (∀t,IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial∧P t⊆C.K)∧
    (∀j,IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial∧Q j⊆C.K∧
      C.H ''Q j=(criticalIter d a)^[j] ''littleFill L)∧
    (∀t s,t≤s→∀z∈P t,P t=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q (s-t)) z)∧
    ∀t s,t≤s→((criticalIter d c)^[p*s]) ''P t=Q (s-t):=by
  let f:=criticalIter d c
  let F:=f^[p]
  let Q:ℕ→Set ℂ:=fun j=>f^[(q-1+j)*p+C.i.val+1] ''littleFill N.L
  let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
  let J:=C.J∘(f^[p-C.i.val-1])
  let Z:ℕ→Set ℂ:=fun t=>C.K∩J⁻¹'R t
  have hEq(t:ℕ):P t=Z t:=(actual_context_model_subset C (hRG t)).trans (actual_context_local_global_material C (R t))
  obtain ⟨hGeo,hComp,hQImg,_,_,_,_,_⟩:=actual_physical_fat_components hd C.hp C.hq C.P N hSub L
    hLU hLVc hLVb hL0 C.J C.conj C.img hImg R hRG hRn hRcomp C.i
  have hGeoP(t:ℕ):IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial∧P t⊆C.K:=by
    rw[hEq]
    exact ⟨(hGeo t).2.1,(hGeo t).2.2.1,(hGeo t).2.2.2.1,(hGeo t).2.2.2.2,inter_subset_left⟩
  obtain ⟨hNC,hNp,hNF,hNn⟩:=actual_little_fill_geometry hd (Nat.mul_pos C.hp C.hq) N.L N.component N.bounded N.full N.skip N.zero
  have hNRet:=actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero
  have hQK:∀j,Q j⊆C.K:=by
    intro j
    rintro z ⟨w,hw,rfl⟩
    have hF:(F^[q-1+j]) w∈littleFill C.P.L:=(show MapsTo F (littleFill C.P.L) (littleFill C.P.L)
      from fun z hz=>littleFill_return_invariant C.P.L hz).iterate _ (hSub hw)
    refine ⟨_,hF,?_⟩
    change f^[C.i.val+1] (F^[q-1+j] w)=f^[(q-1+j)*p+C.i.val+1] w
    rw[←iterate_mul,←iterate_add_apply,show C.i.val+1+p*(q-1+j)=(q-1+j)*p+C.i.val+1 by ring]
  have hQGeo(j:ℕ):IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial∧Q j⊆C.K∧
      C.H ''Q j=(criticalIter d a)^[j] ''littleFill L:=by
    obtain ⟨hc,hc',hf⟩:=actual_arbitrary_phase_compact_full hd (Nat.mul_pos C.hp C.hq) N.L hNC hNp hNF N.zero hNRet
      ((q-1+j)*p+C.i.val+1)
    have hn:(Q j).Nontrivial:=by
      by_contra! h
      obtain ⟨z,hz⟩:=hNn.nonempty
      have hSub':littleFill N.L⊆{w:ℂ|f^[(q-1+j)*p+C.i.val+1] w=f^[(q-1+j)*p+C.i.val+1] z}:=by
        intro w hw
        exact h (mem_image_of_mem _ hw) (mem_image_of_mem _ hz)
      exact (hNp.infinite_of_nontrivial hNn) ((GeneralMultibrot.ActualSelectedDiskCapture.actual_iterate_fiber_finite hd c _ _).subset hSub')
    have hIm:C.H ''Q j=J ''Q j:=Set.image_congr (fun z hz=>C.eq (C.Ksub (hQK j hz)))
    exact ⟨hc,hc',hf,hn,hQK j,hIm.trans (hQImg j)⟩
  have hCompP:∀t s,t≤s→∀z∈P t,P t=connectedComponentIn ((f^[p*s])⁻¹'Q (s-t)) z:=by
    intro t s ht z hz
    have hz':z∈Z t:=by rw[←hEq];exact hz
    exact (hEq t).trans (hComp t s ht z hz')
  refine ⟨hGeoP,hQGeo,hCompP,?_⟩
  intro t s hts
  obtain ⟨z,hz⟩:=(hGeoP t).2.2.2.1.nonempty
  have hC:=hCompP t s hts z hz
  have hz':z∈connectedComponentIn ((f^[p*s])⁻¹'Q (s-t)) z:=hC ▸ hz
  have hzQ:z∈(f^[p*s])⁻¹'Q (s-t):=connectedComponentIn_subset _ _ hz'
  change f^[p*s] '' P t=Q (s-t)
  rw[hC]
  exact actual_iterate_full_component_surj hd c (hQGeo _).1 (hQGeo _).2.1 (hQGeo _).2.2.1
    (hQGeo _).2.2.2.1 _ _ hzQ

end GeneralMultibrot.ActualDLContextPhysicalFatChain
end

/- Source unit: ActualDLContextChainAttachments; original SHA256 06d881bb56b3fd27f0c6bb75bb0cc16cd2c3515f7bf975c38434555f805454c0 -/
section
/- Arbitrary absolute phase residues have the actual complete
marked attachment relation. Apply this to the synchronized
context's true fat inverse component chain, so no selected
source attachment hypothesis is needed. -/
open Set Topology Function
open GeneralMultibrot.ActualDLLittleCycleAttachments GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLContextPhysicalFatChain GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualDLFatChainAttachment
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDLFinitePetalUnion
namespace GeneralMultibrot.ActualDLContextChainAttachments
set_option maxHeartbeats 2200000

theorem actual_arbitrary_marked_child_phase {d n p:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    (hc:c∈multibrotSet d)(L:MarkedReturnData d n c)
    (G:Level (n:=n) hd c y A B (criticalIter d c ''littleFill L.L))
    (hper:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(j:ℕ):
    let Q:=(criticalIter d c)^[j] ''littleFill L.L
    IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆filledJuliaSet d c∧
      AttachedMarked hd c y Q∧AttachedAdjacent hd c Q:=by
  let f:=criticalIter d c
  obtain ⟨hQ,_⟩:=actual_little_cycle_attach_and_noncut hc L.L L.component L.connected L.bounded L.full L.skip L.zero
    G hper hMu hAP
  have hRet:=actual_return_image_little_fill hd L.L L.component L.connected L.bounded L.zero
  have he:f^[j] ''littleFill L.L=f^[j%n] ''littleFill L.L:=by
    calc
      f^[j] ''littleFill L.L=f^[j%n+n*(j/n)] ''littleFill L.L:=by rw[Nat.mod_add_div]
      _=f^[j%n] ''littleFill L.L:=by rw[iterate_add,image_comp,actual_return_cycle_image L.L hRet]
  rw[he]
  exact hQ ⟨j%n,Nat.mod_lt _ G.pos⟩

theorem actual_context_fat_chain_attached_from_actual_level {d p q:ℕ}{hd:2≤d}{c a y:ℂ}{A B:ℝ}
    (C:Context d p q hd c a)(N:MarkedReturnData d (p*q) c)
    (G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill N.L))
    (hper:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hSub:littleFill N.L⊆littleFill C.P.L)
    (L:LittleReturn d a q)
    (hLU:L.U=connectedComponentIn (((criticalIter d a)^[q])⁻¹' L.V) 0)
    (hLVc:IsPreconnected L.V)(hLVb:Bornology.IsBounded L.V)(hL0:(0:ℂ)∈littleFill L)
    (hImg:C.J ''littleFill N.L=littleFill L)
    (R:ℕ→Set ℂ)(hRG:∀t,R t⊆filledJuliaSet d a)(hRn:∀t,(R t).Nontrivial)
    (hRcomp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[s])⁻¹'((criticalIter d a)^[s-t] ''littleFill L)) z):
    ∀t,AttachedMarked hd c y (C.H.symm ''R t)∧Attached hd c (C.H.symm ''R t):=by
  obtain ⟨_,_,hComp,_⟩:=actual_context_fat_chain_components C N hSub L hLU hLVc hLVb hL0 hImg R hRG hRn hRcomp
  let Q:= (criticalIter d c)^[(q-1)*p+C.i.val+1] ''littleFill N.L
  have hQ:=actual_arbitrary_marked_child_phase C.hc N G hper hMu hAP ((q-1)*p+C.i.val+1)
  have hFull:∀t,∀z∈C.K∩C.H⁻¹'R t,C.K∩C.H⁻¹'R t=connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'Q) z:=by
    intro t z hz
    rw[←actual_context_model_subset C (hRG t)] at hz ⊢
    have h:=hComp t t le_rfl z hz
    simpa [Q] using h
  exact actual_original_fat_chain_attached C G.pos G.avoidOrbit hper hMu G.gap.1 hAP
    hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2.1 hQ.2.2.2.2.2.1
    R (fun t=>(hRn t).nonempty) hRG hFull

end GeneralMultibrot.ActualDLContextChainAttachments
end

/- ActualDLRelativeTargetPhaseIndices is imported above, not redeclared here. -/

/- Source unit: ActualDLAutomaticPrunedMaterial; original SHA256 4150e97a013294e43390d05f49e319f5e091bde672f0b9c43d95d95e7b5d5d8b -/
section
/-
The finite fat neighbour petals and the entire thin full-inverse
bushes are retained by the genuine actual prunings. We only use
the exact target periodic phase and its absolute residue. There
is no hypothetical exterior conjugacy of the whole pruned tree
and no requirement that the infinitely many backward-chain
petals all belong to a finite selected outer cap.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLPhysicalChainTreeMembership GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
namespace GeneralMultibrot.ActualDLAutomaticPrunedMaterial
set_option maxHeartbeats 1600000

theorem actual_phase_material_in_every_tree {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K E:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(m i₀ j:ℕ):
    ((criticalIter d c)^[j] ''K)∩E⊆Tree G m i₀ E:=by
  let f:=criticalIter d c
  intro z hz
  obtain ⟨w,hw,rfl⟩:=hz.1
  refine ⟨hz.2,?_⟩
  intro k i hi h
  have hh:=h.1
  rw[←iterate_add_apply] at hh
  have he:=actual_phase_strip_membership G i (k*m+j) hw hh
  exact h.2 (by simpa only [iterate_add_apply] using he)

/-- A true attached child bouquet in the outer cap maps into the
fat tree; its nonselected phase neighbours map into the thin
tree, and all entire next-level petals in that cap are retained.
These statements use absolute phase images (of the value fill),
so are independent of relative-return angular parametrization. -/
theorem actual_relative_pruned_material {d n N t:ℕ}{hd:2≤d}{c y z:ℂ}{A B C D:ℝ}
    {K L T₀ Kcap:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(H:Level (n:=N) hd c z C D L)
    (hNest:∀j:Fin N,H.W j⊆G.W ⟨j.val%n,Nat.mod_lt _ G.pos⟩)
    (m i₀ i₁:ℕ)(P Q:ℕ→Set ℂ)
    (s:ℕ)(hPQ:∀j≤s,((criticalIter d c)^[t]) ''P j=Q (s-j))
    (hPcap:∀j≤s,P j⊆Kcap)
    (jQ:ℕ→ℕ)(hQ:∀j,Q j=(criticalIter d c)^[jQ j] ''K)
    (hQ₀:∀j,Q j⊆T₀):
    let T:=Tree G m i₀ T₀
    let Y:=Tree H n i₁ T
    (∀j,Q j⊆T)∧
    (∀j≤s,P j⊆Kcap∩((criticalIter d c)^[t])⁻¹'T)∧
    (∀j≤s,(jQ (s-j))%n≠i₁%n→P j⊆Kcap∩((criticalIter d c)^[t])⁻¹'Y)∧
    (∀U:Set ℂ,∀j:ℕ,U⊆Kcap→((criticalIter d c)^[t]) ''U⊆((criticalIter d c)^[j] ''L)∩T→
      U⊆Kcap∩((criticalIter d c)^[t])⁻¹'Y):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let T:=Tree G m i₀ T₀
  let Y:=Tree H n i₁ T
  have hRet:∀j,Q j⊆T:=by
    intro j w hw
    exact actual_phase_material_in_every_tree G m i₀ (jQ j) ⟨hQ j ▸ hw,hQ₀ j hw⟩
  refine ⟨hRet,?_,?_,?_⟩
  · intro j hj w hw
    exact ⟨hPcap j hj hw,hRet _ (hPQ j hj ▸ mem_image_of_mem F hw)⟩
  · intro j hj hne
    apply actual_neighbor_chain_in_thin_source G H hNest i₁ (jQ (s-j)) hne (hPcap j hj)
    intro w hw
    have hwQ:w∈Q (s-j):=hPQ j hj ▸ hw
    exact ⟨hQ _ ▸ hwQ,hRet _ hwQ⟩
  · intro U j hUK hU w hw
    exact ⟨hUK hw,actual_phase_material_in_every_tree H n i₁ j (hU (mem_image_of_mem F hw))⟩

/-- If the long return is a multiple of q, the two neighbours
of either true middle member of the beta chain have absolute
value-phase residues different from the selected central petal
of the thin tree. -/
theorem actual_relative_chain_neighbor_residue {p q s:ℕ}(hp:0<p)(hq:2≤q)
    (i:Fin p)(hs:q∣s){k:ℕ}(hk:q∣k)(hk₁:0<k)(hsk:k+1≤s):
    (targetPhase hp (by omega:0<q) i (q-1+(s-(k-1)))).val≠(q-1)*p+i.val∧
      (targetPhase hp (by omega:0<q) i (q-1+(s-(k+1)))).val≠(q-1)*p+i.val:=by
  have hq0:0<q:=by omega
  obtain ⟨a,ha⟩:=hs
  obtain ⟨b,hb⟩:=hk
  have hab:b<a:=by
    by_contra! h
    have hm:=Nat.mul_le_mul_left q h
    rw[←ha,←hb] at hm
    omega
  have hb0:0<b:=by
    by_contra! h
    rw[Nat.eq_zero_of_le_zero h,mul_zero] at hb
    omega
  have hprod:q*(a-b)=s-k:=by rw[Nat.mul_sub,←ha,←hb]
  have hprod0:0<q*(a-b):=Nat.mul_pos hq0 (Nat.sub_pos_of_lt hab)
  have hL:q-1+(s-(k-1))=q*(a-b+1):=by
    rw[Nat.mul_add,Nat.mul_one,hprod];omega
  have hR:q-1+(s-(k+1))=q*(a-b)+(q-2):=by rw[hprod];omega
  have hLm:(q-1+(s-(k-1)))%q=0:=by rw[hL,Nat.mul_mod_right]
  have hRm:(q-1+(s-(k+1)))%q=q-2:=by
    rw[hR,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:q-2<q)]
  constructor
  · change ((q-1+(s-(k-1)))%q)*p+i.val≠(q-1)*p+i.val
    rw[hLm,zero_mul,zero_add]
    have hPos:0<(q-1)*p:=Nat.mul_pos (by omega) hp
    omega
  · change ((q-1+(s-(k+1)))%q)*p+i.val≠(q-1)*p+i.val
    rw[hRm]
    intro e
    have hEq:=Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel e)
    omega

/-- An entire selected inverse next-level flower, not just each
of its petals, belongs to the selected thin source. -/
theorem actual_full_inverse_flower_retained {d N t:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    {L T Kcap E:Set ℂ}(G:Level (n:=N) hd c y A B L)(m i₀:ℕ)
    {ι:Type*}(j:ι→ℕ)(hEK:E⊆Kcap)
    (hMap:((criticalIter d c)^[t]) ''E⊆⋃i:ι,(((criticalIter d c)^[j i] ''L)∩T)):
    E⊆Kcap∩((criticalIter d c)^[t])⁻¹'(Tree G m i₀ T):=by
  intro w hw
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hMap (mem_image_of_mem _ hw))
  exact ⟨hEK hw,actual_phase_material_in_every_tree G m i₀ (j i) hi⟩

end GeneralMultibrot.ActualDLAutomaticPrunedMaterial
end

/- Source unit: ActualDLPhysicalFlowerAttachment; original SHA256 c8a5aea137897300f5614fdb44b4589f6480d149cdeb635bc86812d8b04a2f99 -/
section
/-
Actual finite flowers admit the same marked-sector attachment
property as their constituent true phase petals. The index
j*p+i+1 is reduced at the critical-value-to-zero wrap, and the
reduced phase index is still injective over the q petals.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLContextChainAttachments
open GeneralMultibrot.ActualDLPhysicalFatComponents GeneralMultibrot.ActualDLLittleCycleAttachments
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLFiniteMarkedUnion GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualDLFinitePetalUnion
namespace GeneralMultibrot.ActualDLPhysicalFlowerAttachment
set_option maxHeartbeats 1600000

/-- Exact wrapped actual petal index at an arbitrary flower phase. -/
def phaseIndex {p q:ℕ}(hp:0<p)(hq:0<q)(i:Fin p)(j:Fin q):Fin (p*q):=
  ⟨(j.val*p+i.val+1)%(p*q),Nat.mod_lt _ (Nat.mul_pos hp hq)⟩

theorem phaseIndex_injective {p q:ℕ}(hp:0<p)(hq:0<q)(i:Fin p):Injective (phaseIndex hp hq i):=by
  intro j k he
  have h: (j.val*p+i.val+1)≡(k.val*p+i.val+1) [MOD p*q]:=congrArg Fin.val he
  have h' : (i.val+1+j.val*p)≡(i.val+1+k.val*p) [MOD p*q]:=by
    simpa only[Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have hm:=Nat.ModEq.add_left_cancel' (i.val+1) h'
  have hj:j.val*p<p*q:=by rw[Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right j.isLt hp
  have hk:k.val*p<p*q:=by rw[Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right k.isLt hp
  change (j.val*p)%(p*q)=(k.val*p)%(p*q) at hm
  rw[Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at hm
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp hm)

/-- Actual physical flower attachment, obtained from the full
actual child Level. Pairwise noncut at EVERY shared physical
point follows from the verified full little-cycle geometry. -/
theorem actual_flower_attached_from_level {d p q:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}
    (hc:c∈multibrotSet d)(hp:0<p)(hq:0<q)(L:MarkedReturnData d (p*q) c)
    (G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill L.L))
    (hPer:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (i:Fin p)(hCon:IsPreconnected (actualFlower L.L i)):
    AttachedMarked hd c y (actualFlower L.L i)∧Attached hd c (actualFlower L.L i):=by
  classical
  let f:=criticalIter d c
  let Q:Fin q→Set ℂ:=fun j=>f^[j.val*p+i.val+1] ''littleFill L.L
  let I:=phaseIndex hp hq i
  obtain ⟨hGeo,hNC⟩:=actual_little_cycle_attach_and_noncut hc L.L L.component L.connected L.bounded L.full L.skip L.zero
    G hPer hMu hAP
  have hRet:=actual_return_image_little_fill hd L.L L.component L.connected L.bounded L.zero
  have hEq(j:Fin q):Q j=f^[(I j).val] ''littleFill L.L:=by
    exact actual_little_phase_image_mod hd L.L L.component L.connected L.bounded L.zero (j.val*p+i.val+1)
  have hQG(j:Fin q):IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial∧
      Q j⊆filledJuliaSet d c∧AttachedMarked hd c y (Q j)∧AttachedAdjacent hd c (Q j):=by rw[hEq j];exact hGeo (I j)
  letI:Nonempty (Fin q):=⟨⟨0,hq⟩⟩
  have hA:AttachedMarked hd c y (actualFlower L.L i):=actual_finite_petal_union_attached_marked hc Q
    (fun j=>(hQG j).1) (fun j=>(hQG j).2.1.isPreconnected) (fun j=>(hQG j).2.2.2.2.1)
    (fun j=>actual_refine_marked_adjacent hd G.pos hc hPer hMu G.gap.1 hAP (hQG j).2.2.2.2.2.1)
    hCon (by
      intro j k hne z hz
      rw[hEq j,hEq k] at hz
      rw[hEq j]
      exact hNC (I j) (I k) (fun he=>hne (phaseIndex_injective hp hq i he)) z hz)
  exact ⟨hA,fun z hz=>by
    obtain ⟨R,hx,_,hzR,hDis,hCl⟩:=hA z hz
    exact ⟨R,hx,hzR,hDis,hCl⟩⟩

/-- The literal selected physical child phase is contained in the
corresponding actual previous periodic flower, by division with
remainder of the absolute phase label. -/
theorem actual_value_phase_in_previous_flower {d p q:ℕ}{c:ℂ}(hp:0<p)
    (L:LittleReturn d c (p*q))(i:Fin (p*q)):
    (criticalIter d c)^[i.val+1] ''littleFill L⊆actualFlower L ⟨i.val%p,Nat.mod_lt _ hp⟩:=by
  let j:Fin q:=⟨i.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa only[Nat.mul_comm p q] using i.isLt)⟩
  have he:j.val*p+i.val%p=i.val:=by dsimp[j];rw[Nat.mul_comm (i.val/p) p,Nat.add_comm];exact Nat.mod_add_div _ _
  change (criticalIter d c)^[i.val+1] ''littleFill L⊆⋃k:Fin q,(criticalIter d c)^[k.val*p+i.val%p+1] ''littleFill L
  have h:=subset_iUnion (fun k:Fin q=>(criticalIter d c)^[k.val*p+i.val%p+1] ''littleFill L) j
  simpa only[he] using h

end GeneralMultibrot.ActualDLPhysicalFlowerAttachment
end

/- Source unit: ActualDLSelectedOuterTrees; original SHA256 0c90fbefb31542e97d228ca930591dcd7e07bebc521a12ce3ac2d659ffc1d5af -/
section
/-
Exact genuine fat/ thin prunings of the selected previous outer
physical bouquet. They retain the whole relevant periodic petals,
all actual critical values, and their exact local raw-strip material.
All inner target return invariances follow from the true residue
divisibility, not a claim that the thin tree is f-invariant.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLRelativeFatThinTrees GeneralMultibrot.ActualDLAutomaticPrunedMaterial
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLSelectedOuterTrees
set_option maxHeartbeats 1600000

/-- Actual target tree bundle. The single outer compact E need
only be invariant under its original period m, never under the
one-iterate global polynomial. -/
theorem actual_selected_outer_trees {d n N m i₀ i₁ r:ℕ}{hd:2≤d}{c y z:ℂ}
    {A B C D:ℝ}{K L E:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)(H:Level (n:=N) hd c z C D L)
    (hm:0<m)(hmn:m∣n)(hnN:n∣N)
    (hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEG:E⊆filledJuliaSet d c)
    (hEM:MapsTo ((criticalIter d c)^[m]) E E)(hEA:Attached hd c E)
    (hK₀:((criticalIter d c)^[i₀] ''K)⊆E)(hK₀N:(((criticalIter d c)^[i₀] ''K)).Nontrivial)
    (hL₀:((criticalIter d c)^[i₁] ''L)⊆E)(hL₀N:(((criticalIter d c)^[i₁] ''L)).Nontrivial)
    (hNest:((criticalIter d c)^[i₁] ''L)⊆((criticalIter d c)^[r] ''K)):
    let T:=Tree G m i₀ E
    let Y:=Tree H n i₁ T
    (IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧T.Nontrivial∧T⊆E∧Attached hd c T∧
      MapsTo ((criticalIter d c)^[m]) T T∧MapsTo ((criticalIter d c)^[n]) T T∧
      (∀i:Fin n,i.val%m=i₀%m→T∩G.W i⊆((criticalIter d c)^[i.val] ''K))∧
      ∀j:ℕ,((criticalIter d c)^[j] ''K)∩E⊆T)∧
    (IsCompact Y∧IsConnected Y∧IsPreconnected Yᶜ∧Y.Nontrivial∧Y⊆T∧Attached hd c Y∧
      MapsTo ((criticalIter d c)^[n]) Y Y∧MapsTo ((criticalIter d c)^[N]) Y Y∧
      (∀i:Fin N,i.val%n=i₁%n→Y∩H.W i⊆((criticalIter d c)^[i.val] ''L))∧
      ∀j:ℕ,((criticalIter d c)^[j] ''L)∩T⊆Y)∧
    ∀t:ℕ,E∩criticalValueSet d c t⊆T∧E∩criticalValueSet d c t⊆Y:=by
  let f:=criticalIter d c
  let T:=Tree G m i₀ E
  let Y:=Tree H n i₁ T
  have hA:(E∩(f^[i₀] ''K)).Nonempty:=by
    obtain ⟨w,hw⟩:=hK₀N.nonempty
    exact ⟨w,hK₀ hw,hw⟩
  have hB:(E∩(f^[i₁] ''L)).Nonempty:=by
    obtain ⟨w,hw⟩:=hL₀N.nonempty
    exact ⟨w,hL₀ hw,hw⟩
  obtain ⟨hTc,hTp,hTf,hTM,hTA,hTs,hTret,hYc,hYp,hYf,hYM,hYA,hYs,hYret,hCV⟩:=
    actual_relative_fat_thin_trees hc G H hm hmn G.pos hnN hmn hE hEc hEf hEG hEM hEA hA hB hNest
  have hKT:f^[i₀] ''K⊆T:=fun w hw=>hTret i₀ ⟨hw,hK₀ hw⟩
  have hLT:f^[i₁] ''L⊆T:=fun w hw=>hTret r ⟨hNest hw,hL₀ hw⟩
  have hLY:f^[i₁] ''L⊆Y:=fun w hw=>hYret i₁ ⟨hw,hLT hw⟩
  have hTn:MapsTo (f^[n]) T T:=by
    obtain ⟨k,hk⟩:=hmn
    rw[hk,iterate_mul];exact hTM.iterate k
  have hYN:MapsTo (f^[N]) Y Y:=by
    obtain ⟨k,hk⟩:=hnN
    rw[hk,iterate_mul];exact hYM.iterate k
  exact ⟨⟨hTc,hTp,hTf,hK₀N.mono hKT,fun w hw=>hw.1,hTA,hTM,hTn,hTs,hTret⟩,
    ⟨hYc,hYp,hYf,hL₀N.mono hLY,fun w hw=>hw.1,hYA,hYM,hYN,hYs,hYret⟩,hCV⟩

end GeneralMultibrot.ActualDLSelectedOuterTrees
end

/- Source unit: ActualDLStageMarkedReturn; original SHA256 2c0cde2bdef63f3e3726ee5148f4a87e9d296ecce78aee93c2cab63dc179253c -/
section
/-
The actual finite Stage and its canonical survivor provide one
true marked return, its exact DL Level on the same physical
critical-value filled set, and the genuine absolute divider
period. No separately chosen point or model label.
-/
open Set Function Filter Topology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLRepellingStageLevel
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLStageMarkedReturn
set_option maxHeartbeats 1500000

theorem actual_DL_stage_marked_return {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈S.copy)(hR:c∈RepellingInfinite d)(hne:c≠S.r):
    ∃L:MarkedReturnData d (p*q) c,∃y:ℂ,
      littleFill L.L=stageZeroSurvivor S c∧
      ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      Nonempty (Level (n:=p*q) hd c y S.A S.B (criticalIter d c ''littleFill L.L)):=by
  obtain ⟨L,hLU,hVc,hVb,hVf,hSkip,h0,hS⟩:=actual_stage_zero_survivor_is_littleFill hd E hE S hc hne
  let R:MarkedReturnData d (p*q) c:=⟨L,hLU,hVc,hVb,hVf,hSkip,h0⟩
  obtain ⟨y,⟨G⟩⟩:=actual_DL_level_at_repellingInfinite S hE hc hR hne
  have hY:c∈S.wake:=(hc.2.resolve_left hne).1
  obtain ⟨z,hz,hRep,hAL,hBL,_⟩:=S.mark hE hR.1 hY
  have he:y=z:=tendsto_nhds_unique G.gap.1 hAL
  subst z
  have hEq:criticalIter d c ''littleFill R.L=stageValueSurvivor S c:=by
    change criticalIter d c ''littleFill L=stageValueSurvivor S c
    rw[←hS,actual_value_survivor_eq_image_zero S]
  refine ⟨R,y,hS.symm,hz,hRep,?_⟩
  rw[hEq]
  exact ⟨G⟩

end GeneralMultibrot.ActualDLStageMarkedReturn
end

/- Source unit: ActualDLCellLevelAnchor; original SHA256 20c70ebcf926e09d86316d7f5b234c7662a1f9a74fb19e0709b8d1b0c9a9fb22 -/
section
/-
The actual DL Level and the independently constructed complete
Phase A cell system on the same little return have the SAME
critical value divider and characteristic open sector. A point
in the value phase fixed by any smaller iterate must be the
divider: otherwise it is both inside the characteristic gap
and in a prohibited nonvalue phase. No symbolic mark identity
is assumed.
-/
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLCellLevelAnchor
set_option maxHeartbeats 1000000

theorem actual_level_punctured_inside {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K):
    K\{y}⊆inside hd c y A B:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  intro z hz
  rcases closure_comp hLine.1 _ (G.closed_capture hz.1) with h|h
  · exact h
  · have he:z∈filledJuliaSet d c∩cut hd c y A B:=⟨G.global hz.1,h⟩
    exact (hz.2 (hLine.2 ▸ he)).elim

theorem actual_level_earlier_fixed_unique {d n k:ℕ}{hd:2≤d}{c y z:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hk:0<k)(hkn:k<n)(hz:z∈K)(hFix:(criticalIter d c)^[k] z=z):z=y:=by
  by_contra h
  have hIn:=actual_level_punctured_inside hc G (show z∈K\{y} from ⟨hz,h⟩)
  exact disjoint_left.1 (G.nonvalue k hk hkn) ⟨z,hz,hFix⟩ hIn

theorem actual_DL_cell_level_anchor {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B H:ℝ}
    (hc:c∈multibrotSet d)(L:LittleReturn d c n){X:Set ℂ}(C:CellSystem hd c H L X)
    (G:Level (n:=n) hd c y A B (criticalIter d c '' littleFill L)):
    C.y=y ∧ inside hd c C.y C.A C.B=inside hd c y A B:=by
  have hy:C.y∈(criticalIter d c) '' littleFill L:=by
    have h:C.y∈X∩((criticalIter d c)^[ (⟨0,G.pos⟩:Fin n).val+1] '' littleFill L):=by
      rw[C.contact];simp
    simpa using h.2
  have h:=actual_level_earlier_fixed_unique hc G C.per.1 C.smaller hy C.per.periodic.2
  have hGap:NextGap (landingAngles d hd c y) C.A C.B:=h ▸ C.gap
  have hIn:c∈inside hd c y C.A C.B:=h ▸ C.valueIn
  have hcIn:=actual_level_punctured_inside hc G
    (show c∈(criticalIter d c ''littleFill L)\{y} from ⟨G.critical,by simpa using G.avoidOrbit 0⟩)
  have he:=actual_shared_adjacent_gap_sectors_equal hd hc hGap C.gapWidth G.gap G.short ⟨c,hIn,hcIn⟩
  exact ⟨h,by rw[h];exact he⟩

end GeneralMultibrot.ActualDLCellLevelAnchor
end

/- Source unit: ActualDLBoundedCellLevels; original SHA256 75aa1d52da569d9700c1075c7af714afd123014be4893c9a83d10219ed191ece -/
section
/-
Every true controlled Stage of the coherent physical cell tower
has its complete actual DL Level on the SAME chosen physical
critical-value little filled set. The Stage ray pair and exact
period are retained, and the actual return can be shrunk without
changing the survivor. This gives coherent level data for the
actual bounded satellite wave construction.
-/
open Set Function Topology
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualDLStageMarkedReturn
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualDLBoundedCellLevels
set_option maxHeartbeats 1500000

structure DLLevelAt {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {T:BoundedTower hd E c b}(S:∀i,ControlledStage T i)(i:ℕ) where
  y:ℂ
  A:ℝ
  B:ℝ
  per:ExactPeriodicPoint d c y (towerPeriod 1 T.relative i)
  rep:1<‖cycleMultiplier d c y (towerPeriod 1 T.relative i)‖
  G:Level (n:=towerPeriod 1 T.relative (i+1)) hd c y A B (criticalIter d c ''littleFill (S i).P.L)
  phaseFixed:(phaseAngle A)^(d^(towerPeriod 1 T.relative (i+1)))=phaseAngle A
  phaseMinimal:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→towerPeriod 1 T.relative (i+1)≤j

theorem actual_DL_levels_on_controlled_tower {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d)(S:∀i,ControlledStage T i):
    ∃G:∀i,DLLevelAt S i,True:=by
  classical
  have hp:∀i,T.period i=towerPeriod 1 T.relative i:=by
    intro i;induction i with
    | zero=>exact T.first
    | succ i ih=>rw[T.next i,ih,towerPeriod]
  have hG(i:ℕ):Nonempty (DLLevelAt S i):=by
    let A:Stage hd E c (towerPeriod 1 T.relative i) (T.relative i):=hp i ▸ T.S i
    have hAc:c∈A.copy:=A.aInCopy
    have hNe:c≠A.r:=A.a_ne_root
    obtain ⟨R,y,hR,hy,hRep,⟨G⟩⟩:=actual_DL_stage_marked_return A hE hAc hc hNe
    have hFill:littleFill R.L=littleFill (S i).P.L:=
      hR.trans ((stage_cast_parent_survivor_eq (hp i) (T.S i)).trans (S i).fill.symm)
    let G':Level (n:=towerPeriod 1 T.relative (i+1)) hd c y A.A A.B (criticalIter d c ''littleFill (S i).P.L):=by
      rw[←hFill]
      exact G
    exact ⟨⟨y,A.A,A.B,hy,hRep,G',A.AP,A.AM⟩⟩
  exact ⟨fun i=>Classical.choice (hG i),trivial⟩

end GeneralMultibrot.ActualDLBoundedCellLevels
end

/- Source unit: ActualDLContextChildBushImage; original SHA256 02c560f6e76493aaa023273fa5a84546bea181f154768c8bbfb65771fd9d49d8 -/
section
/-
The q normalized child phases, with the necessary q−1 positive
physical offset, exhaust exactly the actual original flower.
The whole union uses a bijective cyclic residue shift, no chosen
symbolic marking and no exterior-angle conjugacy.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLRelativeTargetPhaseIndices GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLContextPhysicalFatChain GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLContextChildBushImage
set_option maxHeartbeats 1500000

theorem actual_context_child_bush_image {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(N:MarkedReturnData d (p*q) c)
    (L:LittleReturn d a q)
    (hQ:∀j:ℕ,C.H ''((criticalIter d c)^[(q-1+j)*p+C.i.val+1] ''littleFill N.L)=
      (criticalIter d a)^[j] ''littleFill L):
    let Q:ℕ→Set ℂ:=fun j=>(criticalIter d c)^[(q-1+j)*p+C.i.val+1] ''littleFill N.L
    let B:=actualFlower N.L C.i
    let B':=⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L
    B=⋃j:Fin q,Q j.val∧C.H ''B=B'∧B=C.H.symm ''B':=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let B:=actualFlower N.L C.i
  let Q:ℕ→Set ℂ:=fun j=>f^[(q-1+j)*p+C.i.val+1] ''littleFill N.L
  let B':=⋃j:Fin q,g^[j.val] ''littleFill L
  have hRet:=actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero
  have hEq(j:ℕ):Q j=f^[((q-1+j)%q)*p+C.i.val+1] ''littleFill N.L:=by
    exact actual_relative_target_phase_image C.hp C.hq N.L hRet C.i (q-1+j)
  have hSurj:∀k:Fin q,∃j:Fin q,(q-1+j.val)%q=k.val:=by
    intro k
    by_cases h:k.val+1=q
    · refine ⟨⟨0,C.hq⟩,?_⟩
      rw[Nat.add_zero,Nat.mod_eq_of_lt (by omega:q-1<q)];omega
    · have hk:k.val+1<q:=by have:=k.isLt;omega
      refine ⟨⟨k.val+1,hk⟩,?_⟩
      have hQ:q-1+(k.val+1)=q+k.val:=by omega
      rw[hQ,Nat.add_mod_left,Nat.mod_eq_of_lt k.isLt]
  have hB:B=⋃j:Fin q,Q j.val:=by
    ext z;constructor
    · intro hz
      obtain ⟨k,hk⟩:=mem_iUnion.1 hz
      obtain ⟨j,hj⟩:=hSurj k
      refine mem_iUnion.2 ⟨j,?_⟩
      rw[hEq,hj]
      exact hk
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      let k:Fin q:=⟨(q-1+j.val)%q,Nat.mod_lt _ C.hq⟩
      refine mem_iUnion.2 ⟨k,?_⟩
      exact (hEq j.val) ▸ hj
  have hImg:C.H ''B=B':=by rw[hB,image_iUnion];exact congrArg (fun M:Fin q→Set ℂ=>⋃j,M j) (funext fun j=>hQ j.val)
  have hQEq:B=C.H.symm ''B':=by rw[←hImg,←image_comp];simp
  exact ⟨hB,hImg,hQEq⟩

end GeneralMultibrot.ActualDLContextChildBushImage
end

/- Source unit: ActualDLContextPeriodicPhaseData; original SHA256 086f07309be14f0be5d04bc6fd7703a32247e56d268839c6377b11e803c5bb05 -/
section
/-
The chosen positive-residue normalized Context has exact full
physical periodic-phase component geometry at every later
relative return. This furnishes the actual global component and
continuous injection facts for the thin-obstacle transfer
without any assumed local model component lifting.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLContextFiniteConjugacy GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLContextPeriodicPhaseData
set_option maxHeartbeats 1800000

theorem actual_context_periodic_phase_data {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a):
    IsCompact C.K∧C.K⊆filledJuliaSet d c∧
      MapsTo ((criticalIter d c)^[p]) C.K C.K∧
      (∀z∈C.K,C.H ((criticalIter d c)^[p] z)=criticalIter d a (C.H z))∧
      ∀s:ℕ,∀z∈C.K,C.K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'C.K) z:=by
  let f:=criticalIter d c
  let F:=f^[p]
  obtain ⟨hKc,hKG⟩:=C.Kgeom
  have hInv:MapsTo F C.K C.K:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    refine ⟨F w,littleFill_return_invariant C.P.L hw,?_⟩
    change f^[C.i.val+1] (f^[p] w)=f^[p] (f^[C.i.val+1] w)
    rw[←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  obtain ⟨W,_,hKW,hCon⟩:=actual_context_finite_conjugacy C 1
  have hConj:∀z∈C.K,C.H (F z)=criticalIter d a (C.H z):=by
    intro z hz
    simpa only[iterate_one] using hCon z (hKW hz) 1 le_rfl
  obtain ⟨_,hPp,_,_⟩:=actual_little_fill_geometry hd C.hp C.P.L C.P.component C.P.bounded C.P.full C.P.skip C.P.zero
  have hRet:=actual_return_image_little_fill hd C.P.L C.P.component C.P.connected C.P.bounded C.P.zero
  refine ⟨hKc,hKG,hInv,hConj,?_⟩
  intro s z hz
  have hEq:f^[C.i.val+1+p*s] ''littleFill C.P.L=C.K:=by
    change f^[C.i.val+1+p*s] ''littleFill C.P.L=f^[C.i.val+1] ''littleFill C.P.L
    rw[iterate_add,image_comp,actual_return_cycle_image C.P.L hRet]
  have he:=actual_periodic_little_phase_iterated_component hd C.hp C.P.L hPp hRet (p*s) (C.i.val+1) z hz
  change C.K=connectedComponentIn ((f^[p*s])⁻¹'(f^[C.i.val+1+p*s] ''littleFill C.P.L)) z at he
  rw[hEq] at he
  exact he

/-- Pullbacks of true connected compact model material through the
chosen actual full plane homeomorphism are compact and connected,
on exactly the actual old phase. -/
theorem actual_context_pullback_compact_connected {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a){R:Set ℂ}(hRG:R⊆filledJuliaSet d a)(hRc:IsCompact R)(hRp:IsConnected R):
    IsCompact (C.K∩C.H⁻¹'R)∧IsConnected (C.K∩C.H⁻¹'R):=by
  rw[←actual_context_model_subset C hRG]
  exact ⟨hRc.image C.H.symm.continuous,C.H.symm.isConnected_image.mpr hRp⟩

end GeneralMultibrot.ActualDLContextPeriodicPhaseData
end
