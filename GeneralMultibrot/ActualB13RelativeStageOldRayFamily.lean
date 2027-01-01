/- Complete true global ray correspondence at all model value
orbit vertices of one genuine physical Stage, in the SAME fixed
prefix chart. Specialize the checked relative marked inverse
family at inverse depth ZERO, retaining the correct absolute
phase residue N(i+1)-1. Thus the whole old marked family, not
merely the chosen characteristic pair, is transferred. -/
module
public import GeneralMultibrot.ActualALRelativeStageMarkMatch
public import GeneralMultibrot.ActualB13FiniteDictionaryFromGlobalMatch
public import GeneralMultibrot.ActualB13ModelRawAnchorOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALRelativeStageMarkMatch GeneralMultibrot.ActualALRelativeFlowerPairMaterial
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_relative_stage_complete_old_ray_family {d N p q:ℕ}(hd:2≤d)(hN:0<N)(hp:0<p)(hq:2≤q)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d N c)(Old:MarkedReturnData d (N*p) c)(Child:MarkedReturnData d ((N*p)*q) c)
    (hOld:littleFill Old.L⊆littleFill P.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hy:ExactPeriodicPoint d c y (N*p))(hyK:y∈criticalIter d c '' littleFill Child.L)
    {A B:ℝ}(hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^((N*p)*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→(N*p)*q≤k)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[N] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a)(hPG:littleFill P.L⊆filledJuliaSet d c):
    let f:=criticalIter d c
    let z₀:=f^[N*p-1] y
    let V:=range (fun i:Fin p=>f^[N*(i.val+1)] z₀)
    TrueGlobalMarkMatch hd c a J V (J '' V):=by
  intro f z₀ V
  let F:=f^[N]
  have hNP:0<N*p:=Nat.mul_pos hN hp
  have hzK:z₀∈littleFill Child.L:=by
    obtain ⟨z,hz,he⟩:=hyK
    have hP:PeriodicPointOfPeriod d c y (N*p):=hy.periodic
    have hMul:(N*p)*q-1=(N*p-1)+(N*p)*(q-1):=by
      have hq':0<q:=by omega
      have hqE:q=(q-1)+1:=by omega
      calc
        (N*p)*q-1=(N*p)*((q-1)+1)-1:=by rw[←hqE]
        _=(N*p-1)+(N*p)*(q-1):=by rw[Nat.mul_add,Nat.mul_one];omega
    have hFix:f^[(N*p)*(q-1)] y=y:=
      (show IsPeriodicPt f (N*p) y from hP.2).mul_const (q-1)
    have hzEq:z₀=f^[((N*p)*q)-1] y:=by
      dsimp[z₀]
      rw[hMul,iterate_add_apply,hFix]
    rw[hzEq,←he,←iterate_succ_apply,show ((N*p)*q-1).succ=(N*p)*q by
      have :=Nat.mul_pos hNP (show 0<q by omega);omega]
    exact littleFill_return_invariant Child.L hz
  have hSub:littleFill Child.L⊆littleFill P.L:=hChild.trans hOld
  let U:=fun i:Fin p=>({f^[N*(i.val+1)] z₀}:Set ℂ)
  have hV:V=⋃i,U i:=by
    ext z
    simp[V,U,eq_comm]
  have hJ: J '' V=⋃i,J '' U i:=by rw[hV,image_iUnion]
  rw[hV,image_iUnion]
  apply actual_global_mark_match_iUnion
  intro i
  let r:Fin (N*p):=⟨N*(i.val+1)-1,by
    have h:=Nat.mul_le_mul_left N (show i.val+1≤p by omega)
    have hp':0<N*(i.val+1):=Nat.mul_pos hN (by omega)
    omega⟩
  have hR:r.val+1=N*(i.val+1):=by
    dsimp[r]
    have :=Nat.mul_pos hN (show 0 < i.val+1 by omega)
    omega
  let b:=f^[r.val] y
  have hr:f^[N*(i.val+1)] z₀=b:=by
    dsimp[z₀,b]
    rw[←iterate_add_apply,show N*(i.val+1)+(N*p-1)=r.val+N*p by omega,
      iterate_add_apply,show f^[N*p] y=y from hy.periodic.2]
  let K:=actualFlower Child.L r
  have hK:K⊆littleFill P.L:=by
    intro w hw
    obtain ⟨j,v,hv,rfl⟩:=mem_iUnion.1 hw
    have hExp:j.val*(N*p)+r.val+1=N*(j.val*p+i.val+1):=by
      rw[show j.val*(N*p)+r.val+1=j.val*(N*p)+(r.val+1) by omega,hR]
      ring
    rw[hExp,Function.iterate_mul]
    exact (show MapsTo F (littleFill P.L) (littleFill P.L) from
      fun _ hz=>littleFill_return_invariant P.L hz).iterate _ (hSub hv)
  let O:ReturnGeom Old.L:=⟨Old.component,Old.connected,Old.bounded,Old.full,Old.skip,Old.zero⟩
  let C:ReturnGeom Child.L:=⟨Child.component,Child.connected,Child.bounded,Child.full,Child.skip,Child.zero⟩
  obtain ⟨hbK,_⟩:=actual_relative_flower_every_pair_material hd hq hc hy Old.L Child.L O C hChild hyK hA hPer hMin r
  let I:=connectedComponentIn K b
  have hBi:b∈I:=mem_connectedComponentIn hbK
  have hI:I⊆littleFill P.L:=(connectedComponentIn_subset _ _).trans hK
  have hMatch:=actual_relative_stage_mark_match hd hN hp hq hc ha P Old Child hOld hChild hy hyK
    hA hB hNe hPer hMin (b₀:=z₀) rfl hzK J hConj hImg hPG (i.val+1) r hr 0 b
  have hM:TrueGlobalMarkMatch hd c a J {z∈I|z=b} (J '' {z∈I|z=b}):=by
    simpa only[Nat.mul_zero,iterate_zero,preimage_id,id_eq] using
      hMatch (by simpa only[Nat.mul_zero,iterate_zero,preimage_id,id_eq] using hI)
  have hEq:{z∈I|z=b}={b}:=by
    ext z;constructor
    · exact fun hz=>hz.2
    · intro hz;exact ⟨(mem_singleton_iff.1 hz).symm ▸ hBi,mem_singleton_iff.1 hz⟩
  rw[hEq] at hM
  simpa only[U,hr] using hM

end GeneralMultibrot.ActualNormalizedFilledEnd
