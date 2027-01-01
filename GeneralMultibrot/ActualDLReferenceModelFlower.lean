/- Literal relative-child phase shift under the actual global
positive chart. The physical flower has positive index j*p+i+1;
its normalized model image has index j+1 (not j), and the final
relative phase wraps to the zero petal. Thus the ENTIRE physical
flower is exactly the full normalized cyclic little Julia union. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkContext
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
@[expose] public section
open Set Function Topology
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRelativeChildChartImages GeneralMultibrot.ActualLittleFillProperties
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

theorem actual_H4_context_flower_image {d p q:ℕ}{hd:2 ≤ d}{c a:ℂ}
    (C:Context d p q hd c a)(M:LittleReturn d c (p*q))(L:LittleReturn d a q)
    (hSub:littleFill M⊆littleFill C.P.L)(hImg:C.J ''littleFill M=littleFill L)
    (hRet:(criticalIter d a)^[q] ''littleFill L=littleFill L):
    C.H ''actualFlower M C.i=⋃j:Fin q,(criticalIter d a)^[j.val] ''littleFill L:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let K:=littleFill C.P.L
  let E:=littleFill M
  have hPhase(j:Fin q):f^[j.val*p+C.i.val+1] ''E⊆C.K:=by
    rintro _ ⟨z,hz,rfl⟩
    have hMap:MapsTo (f^[p]) K K:=fun _ hz=>littleFill_return_invariant C.P.L hz
    refine ⟨(f^[p])^[j.val] z,hMap.iterate _ (hSub hz),?_⟩
    change f^[C.i.val+1] ((f^[p])^[j.val] z)=f^[j.val*p+C.i.val+1] z
    rw [←iterate_mul,←iterate_add_apply]
    congr 1
    ring
  have hH(j:Fin q):C.H ''(f^[j.val*p+C.i.val+1] ''E)=g^[j.val+1] ''littleFill L:=by
    rw [((C.eq.mono ((hPhase j).trans C.Ksub)).image_eq)]
    exact actual_relative_child_model_image C.i.isLt C.P.L M L (littleFill_subset_U C.P.L) C.conj hSub hImg j.val
  unfold actualFlower
  rw [image_iUnion]
  change (⋃j:Fin q,C.H ''(f^[j.val*p+C.i.val+1] ''E))=(⋃j:Fin q,g^[j.val] ''littleFill L)
  rw [show (⋃j:Fin q,C.H ''(f^[j.val*p+C.i.val+1] ''E))=(⋃j:Fin q,g^[j.val+1] ''littleFill L) from by congr 1;funext j;exact hH j]
  apply subset_antisymm
  · intro z hz
    obtain ⟨j,hz⟩:=mem_iUnion.1 hz
    by_cases h:j.val+1<q
    · exact mem_iUnion.2 ⟨⟨j.val+1,h⟩,hz⟩
    · have he:j.val+1=q:=by have:=j.isLt;omega
      have hz':z∈littleFill L:=by
        have he':g^[j.val+1] ''littleFill L=littleFill L:=(congrArg (fun t:ℕ=>g^[t] ''littleFill L) he).trans hRet
        exact he' ▸ hz
      refine mem_iUnion.2 ⟨⟨0,C.hq⟩,?_⟩
      simpa only [iterate_zero,image_id] using hz'
  · intro z hz
    obtain ⟨j,hz⟩:=mem_iUnion.1 hz
    by_cases h:j.val=0
    · let j':Fin q:=⟨q-1,by have:=C.hq;omega⟩
      refine mem_iUnion.2 ⟨j',?_⟩
      have he:j'.val+1=q:=by dsimp [j'];have:=C.hq;omega
      rw [he,hRet]
      simpa only [h,iterate_zero,image_id] using hz
    · let j':Fin q:=⟨j.val-1,by have:=j.isLt;omega⟩
      refine mem_iUnion.2 ⟨j',?_⟩
      have he:j'.val+1=j.val:=by dsimp [j'];omega
      rw [he]
      exact hz

end GeneralMultibrot.ActualDLRealAttachment
