/- Actual Phase A time-one fine hole geometry for any true
relative satellite pair: specialize the exact whole physical
inverse hole census to the actual successive flower family
in its true finRotate order. The critical branch is the actual
last/first wrap and every other branch is a bijective regular
relative-bush step. -/
module
public import GeneralMultibrot.ActualALOneStepPhysicalHoles
public import GeneralMultibrot.ActualALRelativeFlowerFull
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualALRelativeFanCensus

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALRegularBushGeometry GeneralMultibrot.ActualALRelativeFlowerFull
open GeneralMultibrot.ActualALOneStepPhysicalHoles GeneralMultibrot.ActualALBushTopology
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
set_option maxHeartbeats 2800000

theorem actual_AL_PhaseA_fine_physical_holes {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {x:ℝ}(hx:x∈landingAngles d hd c y)(hPer:(phaseAngle x)^(d^(p*q))=phaseAngle x)
    (hMin:∀k:ℕ,0<k→(phaseAngle x)^(d^k)=phaseAngle x→p*q≤k)
    (hDis:Pairwise (Disjoint on actualFlower L)):
    let B:=actualFlower L
    let i₀:Fin p:=⟨p-1,by have:=hy.1;omega⟩
    let σ:=finRotate p
    let A:=fineHole (c:=c) B σ i₀
    let target:=fineTarget (d:=d) σ i₀
    let C:=⋃i,B i
    (∀j,IsCompact (A j)∧IsPreconnected (A j)∧IsPreconnected (A j)ᶜ∧(A j).Nontrivial)∧
    Pairwise (Disjoint on A)∧
    (criticalIter d c)⁻¹'C=⋃j,A j∧
    (∀j,MapsTo (criticalIter d c) (A j) (B (target j)))∧
    A none∩C=B i₀∧
    (∀j:RegIndex d (Fin p) i₀,(j.2.val=1→A (some j)∩C=B j.1.val)∧(j.2.val≠1→Disjoint (A (some j)) C))∧
    (∀j z,z∈A j→connectedComponentIn ((criticalIter d c)⁻¹'B (target j)) z=A j):=by
  intro B i₀ σ A target C
  let f:=criticalIter d c
  have hp:0<p:=hy.1
  have hGeom(i:Fin p):=actual_relative_flower_full hd hq hc hy Lold L O R hSub hyK hx hPer hMin i
  have hReg(i:Fin p)(hi:i≠i₀):(0:ℂ)∉B i∧c∉B (σ i)∧BijOn f (B i) (B (σ i)):=by
    have hir:i.val+1<p:=by
      by_contra! hn
      exact hi (Fin.ext (by have:=i.isLt;change i.val=p-1;omega))
    have hσ:(σ i).val=i.val+1:=by
      letI:NeZero p:=⟨hp.ne'⟩
      change (finRotate p i).val=i.val+1
      rw[finRotate_apply,Fin.val_add_one_of_lt' (by omega)]
    obtain ⟨_,_,_,_,_,_,_,_,hC0,hP0,hMap,hInj,hSurj⟩:=
      actual_positive_relative_bush_bij hd hq (show 0 < i.val+1 by omega) hir hc hy Lold L O R hSub hyK hx hPer hMin
    have hEq:B i=bush (fun j:Fin q=>f^[j.val*p+(i.val+1)] '' littleFill L):=by
      simp only[B,actualFlower,bush,Nat.add_assoc,f]
    have hEq':B (σ i)=bush (fun j:Fin q=>f^[j.val*p+(i.val+1)+1] '' littleFill L):=by
      simp only[B,actualFlower,bush,hσ,f]
    exact ⟨hEq.symm ▸ hC0,hEq'.symm ▸ hP0,⟨by rw[hEq,hEq'];exact hMap,by rw[hEq];exact hInj,by rw[hEq,hEq'];exact hSurj⟩⟩
  have hσ0:(σ i₀).val=0:=by
    change (finRotate p i₀).val=0
    cases p with
    | zero=>omega
    | succ n=>
      have he:i₀=Fin.last n:=Fin.ext (by simp[i₀])
      rw[he,finRotate_last]
      rfl
  obtain ⟨_,_,_,_,hEc,hEconn,hEf,hEnon,_,_⟩:=
    actual_relative_bush_and_inverse_full hd hq hc hy Lold L O R hSub hyK hx hPer hMin
  have hEq:B (σ i₀)=bush (fun j:Fin q=>f^[j.val*p+1] '' littleFill L):=by
    simp[B,actualFlower,bush,hσ0,f]
  have hCrit:IsCompact (f⁻¹'B (σ i₀))∧IsPreconnected (f⁻¹'B (σ i₀))∧IsPreconnected ((f⁻¹'B (σ i₀))ᶜ)∧
      (f⁻¹'B (σ i₀)).Nontrivial:=by rw[hEq];exact ⟨hEc,hEconn,hEf,hEnon⟩
  exact actual_all_one_step_fine_holes hd B σ i₀ (fun i=>(hGeom i).1) (fun i=>(hGeom i).2.1)
    (fun i=>(hGeom i).2.2.1) (fun i=>(hGeom i).2.2.2) hDis (actual_flower_forward_rotate L) hReg hCrit

end GeneralMultibrot.ActualALPhaseAFinePhysicalHoles
