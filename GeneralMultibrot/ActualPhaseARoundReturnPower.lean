/- Actual degree-d disk normal form on every physical Phase A
ordinary return collar, not merely on the zero-containing phase. -/
module
public import GeneralMultibrot.ActualReturnDiskScaleControl
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualComponentVisitDegree
open GeneralMultibrot.ActualUniqueVisitCriticalFiber
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_base_return_flower_onto {d p q:ℕ}(hd:2≤d)(hq:0<q){c:ℂ}
    (L:LittleReturn d c (p*q))(G:ReturnGeom L)(i:Fin p):
    ((criticalIter d c)^[p]) '' actualFlower L i=actualFlower L i:=by
  let f:=criticalIter d c
  have hIm:=actual_return_image_little_fill hd L G.Ueq G.Vconn G.Vbounded G.zero
  ext z;constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hx
    change f^[p] (f^[j.val*p+i.val+1] w)∈actualFlower L i
    rw [←iterate_add_apply,show p+(j.val*p+i.val+1)=(j.val+1)*p+i.val+1 by rw[Nat.add_mul,one_mul];omega]
    by_cases hj:j.val+1<q
    · exact mem_iUnion.2 ⟨⟨j.val+1,hj⟩,w,hw,rfl⟩
    · have hjQ:j.val+1=q:=by have:=j.isLt;omega
      rw [hjQ,Nat.mul_comm q p,show p*q+i.val+1=(i.val+1)+p*q by omega,iterate_add_apply]
      apply mem_iUnion.2
      refine ⟨⟨0,hq⟩,f^[p*q] w,littleFill_return_invariant L hw,?_⟩
      change f^[0*p+i.val+1] (f^[p*q] w)=f^[i.val+1] (f^[p*q] w)
      simp only [zero_mul,zero_add]
  · intro hz
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    by_cases hj:j.val=0
    · obtain ⟨v,hv,hev⟩:w∈f^[p*q] '' littleFill L:=hIm.symm ▸ hw
      let k:Fin q:=⟨q-1,by omega⟩
      refine ⟨f^[k.val*p+i.val+1] v,mem_iUnion.2 ⟨k,v,hv,rfl⟩,?_⟩
      change f^[p] (f^[k.val*p+i.val+1] v)=f^[j.val*p+i.val+1] w
      rw [←iterate_add_apply,hj,zero_mul,zero_add,←hev,←iterate_add_apply]
      have he:k.val*p+p=p*q:=by dsimp[k];rw [←Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm]
      congr 1
      omega
    · let k:Fin q:=⟨j.val-1,by have:=j.isLt;omega⟩
      refine ⟨f^[k.val*p+i.val+1] w,mem_iUnion.2 ⟨k,w,hw,rfl⟩,?_⟩
      change f^[p] (f^[k.val*p+i.val+1] w)=f^[j.val*p+i.val+1] w
      rw [←iterate_add_apply]
      have he:p+k.val*p=j.val*p:=by dsimp[k];rw [add_comm p ((j.val-1)*p),←Nat.succ_mul,show (j.val-1).succ=j.val by omega]
      congr 1
      omega

theorem actual_PhaseA_round_return_disk_power {d p q:ℕ}(hd:2≤d)(hq:0<q){c:ℂ}
    (L:LittleReturn d c (p*q))(G:ReturnGeom L)
    {D:Fin p→Set ℂ}(hD:∀i,IsBounded (D i))(hIn:∀i,actualFlower L i⊆D i)
    (hDis:Pairwise (Disjoint on D))(i:Fin p)
    {φ θ:ℂ→ℂ}(E:ExteriorPair (actualFlower L i) φ θ)
    (hK:IsCompact (actualFlower L i))(hKc:IsPreconnected (actualFlower L i))
    {R:ℝ}(hR:1<R)(hV:roundInside (actualFlower L i) θ R⊆D i)
    {a:ℂ}(ha:a∈actualFlower L i):
    let K:=actualFlower L i
    let V:=roundInside K θ R
    let F:=((criticalIter d c)^[p])
    let U:=connectedComponentIn (F⁻¹'V) a
    F '' K=K∧K⊆U∧MapsTo F U V∧
      ∃b∈K,∃C₁:DiskCoordinates U b,∃C₂:DiskCoordinates V (F b),
        ∃ω:ℂ,‖ω‖=1∧∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d:=by
  intro K V F U
  have hFK: F '' K=K:=actual_base_return_flower_onto hd hq L G i
  have hKV:K⊆V:=subset_union_left
  have hM:MapsTo F K K:=fun z hz=>hFK ▸ mem_image_of_mem _ hz
  have haV:F a∈V:=hKV (hM ha)
  have hKU:K⊆U:=hKc.subset_connectedComponentIn ha (fun z hz=>hKV (hM hz))
  have hMU:MapsTo F U V:=connectedComponentIn_subset _ _
  have hOnly:∀j:ℕ,0<j → j≤p → (criticalIter d c)^[j] 0∈V → j=i.val+1:=
    fun j hj hjp H=>actual_PhaseA_disjoint_collar_unique_visit L hq G.zero hIn hDis i j hj hjp (hV H)
  obtain ⟨b,hb,hCrit⟩:=actual_flower_contains_critical_return hd hq L G i
  obtain ⟨j,hj,he⟩:=(iterate_deriv_zero_iff hd c b p).1 hCrit
  have hTime:(criticalIter d c)^[p-j] 0∈V:=by
    rw [←he,←iterate_add_apply,show p-j+j=p by omega]
    exact hKV (hM hb)
  have hEq:=hOnly (p-j) (by omega) (by omega) hTime
  have hCrit':(criticalIter d c)^[p-(i.val+1)] b=0:=by
    rw [show p-(i.val+1)=j by omega]
    exact he
  obtain ⟨C₁,C₂,ω,hω,hPow⟩:=actual_unique_visit_return_disk_power hd c
    (actual_round_inside_open hK E hR) (actual_round_inside_preconnected hK hKc ⟨a,ha⟩ E hR)
    ((hD i).subset hV) (actual_round_inside_full E hR)
    (show 0 < i.val + 1 by omega) (show i.val + 1 ≤ p from i.isLt) hOnly haV (hKU hb) hCrit'
  exact ⟨hFK,hKU,hMU,b,hb,C₁,C₂,ω,hω,hPow⟩

end GeneralMultibrot.ActualCircleEnergySeparation
