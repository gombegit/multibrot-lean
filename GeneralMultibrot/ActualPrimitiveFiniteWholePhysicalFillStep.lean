/- Actual all-generation Kahn `whole`: the raw ordered physical Conc, exact
marked inverse maps, and same compact representatives yield an old
center Hom after filling precisely the new center disks. The physical
source connector square and broad buffer are obtained in the marked
source geometry; no proper-class/cut conclusion is an input. -/
module
public import GeneralMultibrot.ActualPrimitiveTowerFilledLabels
public import GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
public import GeneralMultibrot.ActualPrimitiveCenterFilledClass
public import GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
@[expose] public section
noncomputable section
open Set Topology Function Metric unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveAdjacentTowerData
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveTowerFilledLabels
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass
open GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitivePhysicalConcDetour
open GeneralMultibrot.ActualPrimitivePhysicalConcMap
open GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveCenterFilledClass
open GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveMappedRawBlock (actual_norm_end_of_approach)
namespace GeneralMultibrot.ActualPrimitiveFiniteWholePhysicalFillStep
set_option maxHeartbeats 8500000
variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n m:ℕ)(hn:∀j≤m,2≤(P.P (n+j)).n)
variable (EE:∀t:ℕ,Fin (P.P t).n→ℂ≃ₜℂ)(hEE:∀t≤n+m,∀i,(P.P t).E i=disk (EE t) i)
variable (BB:∀t:ℕ,Fin (P.P t).n→ℝ)
variable (hBB:∀t≤n+m,∀k,1<BB t k)(hDD:∀t≤n+m,Pairwise (Disjoint on broad (EE t) (BB t)))
variable (j₀ j₁:Fin (Q.P n).n)

variable (a:C(I,ℂ))(ha:Proper (⋃i,disk (EE n) i) a)
variable (ha₀:‖((EE n) (oldLabel M n j₀)).symm (a 0)‖=1)(ha₁:‖((EE n) (oldLabel M n j₁)).symm (a 1)‖=1)
variable (α:J→lev G L n)(hα:IsProperMap α)
variable (hCoarse:PHom (inverseMap M n (EE n) (hEE n (by omega))∘α) (actualGap (EE n) a ha))
variable (γ:C(I,ℂ))(hRaw:∀u:I,(α (middleAt u):ℂ)=γ u)
variable (hTails:∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(α t:ℂ)∈lev G L (n+m))
variable (hNear0:Near (fun t=>(α t:ℂ)) ((Q.P n).E j₀))
variable (hNear1:Near (fun t=>(α (revJ t):ℂ)) ((Q.P n).E j₁))
variable (hBuf0:∀t:J,(t:ℝ)≤1/3→M.k (n+m) (α t)∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀)))
variable (hBuf1:∀t:J,2/3≤(t:ℝ)→M.k (n+m) (α t)∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁)))

variable {ξ:Type*}[Finite ξ](A:ξ→ℂ≃ₜℂ)
variable (hA:Pairwise (Disjoint on fun i=>GeneralMultibrot.ActualPrimitiveConcBoundaryDetour.filled (A i)))
variable (hOld:Closed A⊆lev G L n)(hNew:Boundary A⊆lev G L (n+m))
variable (hMap:M.k (n+m) '' Boundary A⊆newBroad (EE (n+m)) (BB (n+m)) (range (olderAt P n m)))
variable (ll:List RawPair)(cRaw:C(I,ℂ))
variable (hConc:Conc (Closed A) (ll.map Prod.fst) cRaw)
variable (hFixed:Fixed (lev G L n) γ cRaw)
variable (hEnd:∀q∈ll,(q.1 0∈Closed A→q.1 0∈Boundary A)∧(q.1 1∈Closed A→q.1 1∈Boundary A))
variable (hMaps:∀q∈ll,∀t,q.1 t∈lev G L (n+m))
variable (hEq:∀q∈ll,∀t:I,q.2 (clos (middleAt t))=M.k (n+m) (q.1 t))
variable (hPr:∀q∈ll,Proper (fineCore (EE (n+m))) q.2)
variable (hEnds:∀q∈ll,(∀t:I,(t:ℝ)≤1/3→q.2 t∈allBroad (EE (n+m)) (BB (n+m)))∧(∀t:I,2/3≤(t:ℝ)→q.2 t∈allBroad (EE (n+m)) (BB (n+m))))
variable {u v:RawPair}(hFirst:ll.head?=some u)(hLast:ll.getLast?=some v)
variable (hStart:u.2 0∈disk (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀)))(hFinish:v.2 1∈disk (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁)))
variable (hFirstBuf:∀t:I,(t:ℝ)≤1/3→u.2 t∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀)))
variable (hLastBuf:∀t:I,2/3≤(t:ℝ)→v.2 t∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁)))

include hMatch hn hEE hBB hDD ha₀ ha₁ hα hCoarse hRaw hTails hNear0 hNear1 hBuf0 hBuf1
  hA hOld hNew hMap hConc hFixed hEnd hMaps hEq hPr hEnds hFirst hLast hStart hFinish hFirstBuf hLastBuf in
theorem actual_whole_physical_fill_step:
    ∃c:C(I,ℂ),Conc (newCore (EE (n+m)) (range (olderAt P n m))) (ll.map Prod.snd) c∧Hom (⋃i,disk (EE n) i) c a:=by
  have hEnd':∀ (g:C(I,ℂ)), g ∈ ll.map Prod.fst → (g 0 ∈ Closed A → g 0 ∈ Boundary A) ∧ (g 1 ∈ Closed A → g 1 ∈ Boundary A):=by
    intro g hg;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg;exact hEnd q hq
  have hRaw':∀ (g:C(I,ℂ)), g ∈ ll.map Prod.fst → ∀ t, g t ∈ lev G L n ∩ lev G L (n+m) := by
    intro g hg t;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
    exact ⟨level_anti Q (Nat.le_add_right n m) (hMaps q hq t),hMaps q hq t⟩
  obtain ⟨δ,hδC,hδ,_,_,H,h0,h1,hL,hR,hH⟩:=actual_physical_conc_detour A hA hOld hNew _ cRaw hConc hEnd' hRaw'
  have hFixed':Fixed (lev G L n) cRaw δ:=⟨H,h0,h1,hL,hR,hH⟩
  obtain ⟨β,hβ,hTail,hMid,hN0,hN1,he₀,he₁,hTow⟩:=actual_detoured_all_levels M n m EE hEE T hMatch BB hBB hDD hn α hα γ δ hRaw hδ hTails (hFixed.trans hFixed') j₀ j₁ hNear0 hNear1
  let fβ:J→ext (EE (n+m)):=inverseMap M (n+m) (EE (n+m)) (hEE (n+m) le_rfl)∘β
  have hfβ:∀t:J,(fβ t:ℂ)=M.k (n+m) (β t):=fun t=>inverseMap_value M (n+m) (EE (n+m)) (hEE (n+m) le_rfl) (β t)
  have hfβc:Continuous fβ:=(inverseMap M (n+m) (EE (n+m)) (hEE (n+m) le_rfl)).continuous.comp hβ.continuous
  have hN0':Near (fun t=>(β t:ℂ)) ((Q.P (n+m)).E (olderAt Q n m j₀)):=by rw [olderAt_eq];exact hN0
  have hN1':Near (fun t=>(β (revJ t):ℂ)) ((Q.P (n+m)).E (olderAt Q n m j₁)):=by rw [olderAt_eq];exact hN1
  have hF0:Near (fun t=>(fβ t:ℂ)) (disk (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀))):=actual_inverse_mark_near M (n+m) (EE (n+m)) (hEE (n+m) le_rfl) β (olderAt Q n m j₀) hN0'
  have hF1:Near (fun t=>(fβ (revJ t):ℂ)) (disk (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁))):=actual_inverse_mark_near M (n+m) (EE (n+m)) (hEE (n+m) le_rfl) (β∘revJ) (olderAt Q n m j₁) hN1'
  have hLow:=actual_norm_end_of_approach (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀)) fβ hF0
  have hHi':∀ε>0,∃η>0,∀t:J,(t:ℝ)<η→‖((EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁))).symm (fβ (revJ t):ℂ)‖<1+ε:=
    actual_norm_end_of_approach (EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁)) (fβ∘revJ) hF1
  have hHi:∀ε>0,∃η>0,∀t:J,1-η<(t:ℝ)→‖((EE (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁))).symm (fβ t:ℂ)‖<1+ε:=by
    intro ε hε;obtain ⟨η,hη,hA⟩:=hHi' ε hε
    refine ⟨η,hη,fun t ht=>?_⟩
    have hT:(revJ t:ℝ)<η:=by change 1-(t:ℝ)<η;linarith
    have he:revJ (revJ t)=t:=Subtype.ext (by change 1-(1-(t:ℝ))=t;ring)
    simpa only [he] using hA (revJ t) hT
  have hT0:∀t:J,(t:ℝ)≤1/3→(fβ t:ℂ)∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₀)):=by
    intro t ht;rw [hfβ,hTail t (Or.inl ht)];exact hBuf0 t ht
  have hT1:∀t:J,2/3≤(t:ℝ)→(fβ t:ℂ)∈broad (EE (n+m)) (BB (n+m)) (oldLabel M (n+m) (olderAt Q n m j₁)):=by
    intro t ht;rw [hfβ,hTail t (Or.inr ht)];exact hBuf1 t ht
  have hOldEq:=actual_older_core_union (P:=P) n m EE hEE
  have hKeep0:(oldLabel M (n+m) (olderAt Q n m j₀))∈(range (olderAt P n m)):=⟨(oldLabel M n j₀),he₀.symm⟩
  have hKeep1:(oldLabel M (n+m) (olderAt Q n m j₁))∈(range (olderAt P n m)):=⟨(oldLabel M n j₁),he₁.symm⟩
  have hSame:fillOld (EE n) (EE (n+m)) (range (olderAt P n m)) hOldEq∘fβ=oldPath M n m EE hEE β m le_rfl:=by
    funext t;apply Subtype.ext
    exact (hfβ t).trans (widePath_value M n m EE hEE β m le_rfl t).symm
  have hPh:PHom (actualGap (EE n) a ha) (fillOld (EE n) (EE (n+m)) (range (olderAt P n m)) hOldEq∘fβ):=by
    rw [hSame];exact phom_trans (phom_symm hCoarse) hTow
  have hk:ContinuousOn (M.k (n+m)) (lev G L (n+m)):=GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy.totalHomeo_continuousOn (M.H (n+m)).symm
  let middle:=mapPath hk δ
  have hMC:Conc (newBroad (EE (n+m)) (BB (n+m)) (range (olderAt P n m))) ((pieces ll).map Piece.raw) middle:=
    actual_mapped_ordered_conc hk ll δ hδC hNew hMap hMaps hEq
  have hM:∀t:I,(fβ (middleAt t):ℂ)=middle t:=by
    intro t;rw [hfβ,hMid,mapPath_apply hk δ hδ]
  have hPr':∀q∈pieces ll,Proper (fineCore (EE (n+m))) q.a:=by
    intro q hq;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hq;exact hPr s hs
  have hEnds':∀q∈pieces ll,(∀t∈Icc (0:I) q.l,q.a t∈allBroad (EE (n+m)) (BB (n+m)))∧(∀t∈Icc q.r (1:I),q.a t∈allBroad (EE (n+m)) (BB (n+m))):=by
    intro q hq;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hq
    exact ⟨fun t ht=>(hEnds s hs).1 t ht.2,fun t ht=>(hEnds s hs).2 t ht.1⟩
  have hFirst':(pieces ll).head?=some (piece u.2):=by simp [pieces,List.head?_map,hFirst]
  have hLast':(pieces ll).getLast?=some (piece v.2):=by simp [pieces,List.getLast?_map,hLast]
  obtain ⟨c,hC,hHom⟩:=actual_center_filled_class (EE n) (EE (n+m)) (range (olderAt P n m)) (BB n) (BB (n+m)) (hBB n (by omega)) (hDD n (by omega)) (hBB (n+m) le_rfl) (hDD (n+m) le_rfl) hOldEq (oldLabel M n j₀) (oldLabel M n j₁) (oldLabel M (n+m) (olderAt Q n m j₀)) (oldLabel M (n+m) (olderAt Q n m j₁)) hKeep0 hKeep1
    a ha ha₀ ha₁ fβ hfβc hLow hHi hT0 hT1 hPh (pieces ll) middle hMC hPr' hEnds' hFirst' hLast'
    rfl rfl hStart hFinish hFirstBuf hLastBuf hM
  rw [pieces_compact] at hC
  exact ⟨c,hC,hHom.symm⟩
end GeneralMultibrot.ActualPrimitiveFiniteWholePhysicalFillStep
#print axioms GeneralMultibrot.ActualPrimitiveFiniteWholePhysicalFillStep.actual_whole_physical_fill_step
