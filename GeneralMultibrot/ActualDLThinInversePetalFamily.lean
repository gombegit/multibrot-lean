/-
Finite genuine complete inverse petals making up a whole thin
obstacle. Each actual inverse component maps onto its designated
target petal. A regular mark labels each with one point of the
actual selected fiber, so the number within an older physical
phase is at most r*d^s, not r*d^(p*s).
-/
module
public import GeneralMultibrot.ActualDLReducedLocalDegree
public import GeneralMultibrot.ActualDLIteratedAttachment
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
@[expose] public section
noncomputable section
open Set Function BigOperators Topology
open GeneralMultibrot.ActualDLReducedLocalDegree GeneralMultibrot.ActualDLIteratedAttachment
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualSelectedDiskCapture GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLThinInversePetalFamily
set_option maxHeartbeats 2000000

/-- Each full compact inverse component of a genuine compact full
connected nontrivial target maps onto the entire target through
its true polynomial iterate. This includes critical branches. -/
theorem actual_iterate_full_component_surj {d:ℕ}(hd:2≤d)(c:ℂ){B:Set ℂ}
    (hB:IsCompact B)(hBp:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial):
    ∀t:ℕ,∀z:ℂ,(criticalIter d c)^[t] z∈B→
      (criticalIter d c)^[t] ''connectedComponentIn (((criticalIter d c)^[t])⁻¹'B) z=B:=by
  let f:=criticalIter d c
  intro t
  induction t with
  | zero=>
    intro z hz
    have hz':z∈B:=hz
    simpa only[iterate_zero,preimage_id,image_id] using (hBp.isPreconnected.connectedComponentIn hz')
  | succ t ih=>
    intro z hz
    have hz':f^[t] (f z)∈B:=by rwa[iterate_succ_apply] at hz
    let C:=connectedComponentIn ((f^[t])⁻¹'B) (f z)
    let D:=connectedComponentIn (f⁻¹'C) z
    have hEq:connectedComponentIn ((f^[t+1])⁻¹'B) z=D:=by
      rw[iterate_succ];exact actual_inverse_component_compose (by simpa only[iterate_one] using return_continuous d c 1) hz'
    have hCImg:f^[t] ''C=B:=ih (f z) hz'
    have hCn:C.Nontrivial:=by
      obtain ⟨x,hx,y,hy,hxy⟩:=hBn
      obtain ⟨u,hu,he⟩:=hCImg.symm ▸ hx
      obtain ⟨v,hv,he'⟩:=hCImg.symm ▸ hy
      exact ⟨u,hu,v,hv,fun h=>hxy (he.symm.trans ((congrArg (f^[t]) h).trans he'))⟩
    obtain ⟨hCc,hCp,hCf⟩:=actual_inverse_component_compact_full hd c hB hBf hz'
    have hzC:f z∈C:=mem_connectedComponentIn hz'
    have hShape:=actual_one_step_fine_island_shape hd c hCc hCp hCf hCn hzC
    change (c∈C→D=f⁻¹'C)∧(c∉C→BijOn f D C) at hShape
    have hDimg:f ''D=C:=by
      by_cases hc:c∈C
      · rw[hShape.1 hc]
        ext w;constructor
        · rintro ⟨v,hv,rfl⟩;exact hv
        · intro hw
          obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq (w-c) (by omega:0<d)
          have he:f v=w:=by change v^d+c=w;rw[hv,sub_add_cancel]
          exact ⟨v,show f v∈C from he.symm ▸ hw,he⟩
      · exact (hShape.2 hc).image_eq
    change f^[t+1] ''connectedComponentIn ((f^[t+1])⁻¹'B) z=B
    rw[hEq,iterate_succ,image_comp,hDimg,hCImg]

/-- All below the selected physical whole inverse bush W, the
genuine full inverse components of individual target petals form
a finite complete physical family. Their number is at most
r*d^s by actual normalized selected marked fiber. -/
theorem actual_thin_inverse_petal_family {d p s r n m:ℕ}(hd:2≤d)(hp:0<p)
    {c a y:ℂ}(hc:c∈multibrotSet d)
    {K W:Set ℂ}(hWK:W⊆K)
    {J:ℂ→ℂ}(hJi:InjOn J K)(hInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hConj:∀z∈K,J (((criticalIter d c)^[p]) z)=criticalIter d a (J z))
    (B:Fin r→Set ℂ)(mark:Fin r→ℂ)(hMark:∀i,mark i∈B i)
    (hMarkReg:∀i,J (mark i)∉criticalValueSet d a s)
    (hB:∀i,IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial∧B i⊆filledJuliaSet d c∧AttachedMarked hd c y (B i))
    (hReg:∀j:ℕ,(criticalIter d c)^[j] c≠y)(hN:0<n)(hPer:ExactPeriodicPoint d c y m)
    (hMu:cycleMultiplier d c y m≠0){A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hWComp:∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'(⋃i,B i)) z):
    ∃ι:Type,∃hι:Finite ι,∃I:ι→Fin r,∃U:ι→Set ℂ,
      Nat.card ι≤r*d^s∧W=⋃i:ι,U i∧
      ∀i:ι,U i⊆W∧IsCompact (U i)∧IsConnected (U i)∧IsPreconnected (U i)ᶜ∧
        (U i).Nontrivial∧U i⊆filledJuliaSet d c∧AttachedMarked hd c y (U i)∧
        (((criticalIter d c)^[p*s]) ''U i=B (I i))∧
        ∀z∈U i,U i=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'B (I i)) z:=by
  classical
  let F:=(criticalIter d c)^[p*s]
  let Z:Fin r→Set ℂ:=fun i=>{z:ℂ|z∈W∧F z=mark i}
  let ι:Type:=Σi:Fin r,Z i
  let I:ι→Fin r:=fun i=>i.1
  let U:ι→Set ℂ:=fun i=>connectedComponentIn (F⁻¹'B i.1) i.2.val
  have hZF:∀i,(Z i).Finite:=fun i=>(actual_iterate_fiber_finite hd c (mark i) (p*s)).subset (fun z hz=>hz.2)
  letI hZi(i:Fin r):Finite (Z i):=hZF i
  letI:Finite ι:=inferInstance
  have hCardZ:∀i,Nat.card (Z i)≤d^s:=by
    intro i
    exact actual_reduced_fiber_degree_le (L:=∅) hd hp hWK hJi hInv hConj (hMarkReg i)
  have hCard:Nat.card ι≤r*d^s:=by
    calc
      Nat.card ι=∑i:Fin r,Nat.card (Z i):=Nat.card_sigma
      _≤∑i:Fin r,d^s:=Finset.sum_le_sum (fun i _=>hCardZ i)
      _=r*d^s:=by simp
  have hZp(i:ι):F i.2.val∈B (I i):=i.2.2.2.symm ▸ hMark i.1
  have hUW(i:ι):U i⊆W:=by
    rw[hWComp _ i.2.2.1]
    exact connectedComponentIn_mono _ (preimage_mono (subset_iUnion B (I i)))
  have hUgeo(i:ι):IsCompact (U i)∧IsConnected (U i)∧IsPreconnected (U i)ᶜ∧
      (U i).Nontrivial∧U i⊆filledJuliaSet d c∧AttachedMarked hd c y (U i):=
    actual_iterate_component_marked_attachment hd hN hc hReg hPer hMu hA hAP
      (hB (I i)).1 (hB (I i)).2.1 (hB (I i)).2.2.1 (hB (I i)).2.2.2.1 (hB (I i)).2.2.2.2.1
      (hB (I i)).2.2.2.2.2 (p*s) _ (hZp i)
  have hUImg(i:ι):F ''U i=B (I i):=actual_iterate_full_component_surj hd c
    (hB (I i)).1 (hB (I i)).2.1 (hB (I i)).2.2.1 (hB (I i)).2.2.2.1 _ _ (hZp i)
  have hUComp(i:ι):∀z∈U i,U i=connectedComponentIn (F⁻¹'B (I i)) z:=fun z hz=>connectedComponentIn_eq hz
  have hUeq:W=⋃i:ι,U i:=by
    refine subset_antisymm ?_ ?_
    · intro z hz
      have hzQ:F z∈⋃i,B i:=(show z∈F⁻¹'(⋃i,B i) from connectedComponentIn_subset _ _ (hWComp z hz ▸ hz))
      obtain ⟨i,hzi⟩:=mem_iUnion.1 hzQ
      let C:=connectedComponentIn (F⁻¹'B i) z
      have hCW:C⊆W:=by rw[hWComp z hz];exact connectedComponentIn_mono _ (preimage_mono (subset_iUnion B i))
      have hCImg:F ''C=B i:=actual_iterate_full_component_surj hd c (hB i).1 (hB i).2.1 (hB i).2.2.1 (hB i).2.2.2.1 _ _ hzi
      obtain ⟨u,hu,he⟩:=hCImg.symm ▸ hMark i
      let j:ι:=⟨i,⟨u,hCW hu,he⟩⟩
      have hEq:U j=C:=(connectedComponentIn_eq hu).symm
      exact mem_iUnion.2 ⟨j,hEq.symm ▸ mem_connectedComponentIn hzi⟩
    · intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact hUW i hi
  refine ⟨ι,inferInstance,I,U,hCard,hUeq,?_⟩
  intro i
  exact ⟨hUW i,(hUgeo i).1,(hUgeo i).2.1,(hUgeo i).2.2.1,(hUgeo i).2.2.2.1,(hUgeo i).2.2.2.2.1,
    (hUgeo i).2.2.2.2.2,hUImg i,hUComp i⟩

end GeneralMultibrot.ActualDLThinInversePetalFamily
