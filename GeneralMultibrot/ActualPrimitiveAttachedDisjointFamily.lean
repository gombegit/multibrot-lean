/- Actual simultaneous proper attached source arcs, with their original
raw crossings and physical radial collar tails. Pairwise disjointness
is derived from true circle fibers, not stipulated for the new paths. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveAttachedDisjointFamily
set_option maxHeartbeats 3500000
local notation "I₀"=>unitInterval
variable {ι:Type*}(W G:ι→Set ℂ)(A:∀i,Collar (W i) (G i))
def Middle (γ:C(I₀,ℂ))(z:ℂ):Prop:=z∈range γ∧∀k,z∉W k
def Spoke (γ:C(I₀,ℂ))(z:ℂ):Prop:=
  ∃(k:ι)(s t:ℝ)(u:I₀),t∈Ioo (0:ℝ) 1∧(A k).rad (s,1)=γ u∧(A k).rad (s,t)=z
variable {i j:ι}(γ:C(I₀,ℂ))
variable (hWo:∀i,IsOpen (W i))(hD:Pairwise (Disjoint on fun i=>closure (W i)))
variable (h0:γ 0∈frontier (W i))(h1:γ 1∈frontier (W j))
variable (hMid:∀u:I₀,u≠0→u≠1→∀k:ι,γ u∉closure (W k))
include hWo hD h0 h1 hMid in
theorem actual_raw_avoids_open (u:I₀)(k:ι):γ u∉W k:=by
  intro hz
  by_cases hu:u=0
  · subst u
    by_cases hk:k=i
    · subst k
      exact h0.2 ((hWo i).interior_eq.symm ▸ hz)
    · exact disjoint_left.1 (hD hk) (subset_closure hz) h0.1
  by_cases hu':u=1
  · subst u
    by_cases hk:k=j
    · subst k
      exact h1.2 ((hWo j).interior_eq.symm ▸ hz)
    · exact disjoint_left.1 (hD hk) (subset_closure hz) h1.1
  exact hMid u hu hu' k (subset_closure hz)
variable (S:Attached W G i j γ)
variable (s v:ℝ)(hS:(A i).rad (s,1)=γ 0)(hV:(A j).rad (v,1)=γ 1)
variable (hL:∀t:J,(t:ℝ)≤1/3→(S.path t:ℂ)=(A i).rad (s,3*(t:ℝ)))
variable (hR:∀t:J,2/3≤(t:ℝ)→(S.path t:ℂ)=(A j).rad (v,3*(1-(t:ℝ))))
variable (hM:∀t:J,1/3≤(t:ℝ)→(t:ℝ)≤2/3→(S.path t:ℂ)=γ (middleTime t))
include hWo hD h0 h1 hMid hS hV hL hR hM in
theorem actual_attached_support(t:J):Middle W γ (S.path t:ℂ)∨Spoke W G A γ (S.path t:ℂ):=by
  by_cases hlt:(t:ℝ)<1/3
  · right
    exact ⟨i,s,3*(t:ℝ),0,⟨mul_pos (by norm_num) t.property.1,by linarith⟩,hS,(hL t hlt.le).symm⟩
  by_cases hgt:2/3<(t:ℝ)
  · right
    exact ⟨j,v,3*(1-(t:ℝ)),1,⟨mul_pos (by norm_num) (sub_pos.2 t.property.2),by linarith⟩,hV,(hR t hgt.le).symm⟩
  left
  rw [hM t (le_of_not_gt hlt) (le_of_not_gt hgt)]
  exact ⟨⟨middleTime t,rfl⟩,actual_raw_avoids_open W γ hWo hD h0 h1 hMid (middleTime t)⟩

theorem actual_spoke_inside {γ:C(I₀,ℂ)}{z:ℂ}(h:Spoke W G A γ z):∃k,z∈W k:=by
  obtain ⟨k,s,t,u,ht,he,hz⟩:=h
  exact ⟨k,hz ▸ ((A k).interior s t ht).1⟩
include hD in
theorem actual_spoke_disjoint {γ η:C(I₀,ℂ)}(h:Disjoint (range γ) (range η)){z:ℂ}
    (hS:Spoke W G A γ z)(hT:Spoke W G A η z):False:=by
  obtain ⟨k,s,t,u,ht,he,hz⟩:=hS
  obtain ⟨k',s',t',u',ht',he',hz'⟩:=hT
  by_cases hk:k=k'
  · subst k'
    obtain ⟨_,n,hn⟩:=(A k).fib s s' t t' ⟨ht.1,ht.2.le⟩ ⟨ht'.1,ht'.2.le⟩ (hz.trans hz'.symm)
    have hEnd:γ u=η u':=he.symm.trans (by
      rw [hn] at he'
      exact ((A k).periodic s 1 ⟨one_pos,le_rfl⟩ n).symm.trans he')
    exact disjoint_left.1 h ⟨u,rfl⟩ ⟨u',hEnd.symm⟩
  · exact disjoint_left.1 (hD hk) (subset_closure (hz ▸ ((A k).interior s t ht).1))
      (subset_closure (hz' ▸ ((A k').interior s' t' ht').1))

include hD in
theorem actual_attached_paths_disjoint {γ η:C(I₀,ℂ)}(h:Disjoint (range γ) (range η))
    {f g:J→↥((coreUnion G)ᶜ)}
    (hf:∀t,Middle W γ (f t:ℂ)∨Spoke W G A γ (f t:ℂ))
    (hg:∀t,Middle W η (g t:ℂ)∨Spoke W G A η (g t:ℂ)):
    Disjoint (range f) (range g):=by
  apply disjoint_left.2
  intro z hz h'z
  obtain ⟨t,hft⟩:=hz
  obtain ⟨u,hgu⟩:=h'z
  have hF:=hf t
  have hG:=hg u
  rw [hft] at hF
  rw [hgu] at hG
  rcases hF with hm|hs
  · rcases hG with hm'|hs'
    · exact disjoint_left.1 h hm.1 hm'.1
    · obtain ⟨k,hk⟩:=actual_spoke_inside W G A hs'
      exact hm.2 k hk
  · rcases hG with hm'|hs'
    · obtain ⟨k,hk⟩:=actual_spoke_inside W G A hs
      exact hm'.2 k hk
    · exact actual_spoke_disjoint W G A hD h hs hs'

section
variable {κ:Type*}(γf:κ→C(I₀,ℂ))(lf rf:κ→ι)
variable (h0f:∀u,γf u 0∈frontier (W (lf u)))(h1f:∀u,γf u 1∈frontier (W (rf u)))
variable (hMf:∀u t,t≠0→t≠1→∀k,γf u t∉closure (W k))
variable (hIf:∀u,Injective (γf u))(hDf:Pairwise (Disjoint on fun u=>range (γf u)))
variable (hCore:∀k,G k⊆W k)
include A hWo hD h0f h1f hMf hIf hDf hCore in
theorem actual_attached_family:
    ∃S:∀u,Attached W G (lf u) (rf u) (γf u),
      Pairwise (Disjoint on fun u=>range (S u).path):=by
  classical
  have hExists(u:κ):∃S:Attached W G (lf u) (rf u) (γf u),
      ∀t:J,Middle W (γf u) (S.path t:ℂ)∨Spoke W G A (γf u) (S.path t:ℂ):=by
    obtain ⟨S,s,v,hS,hV,hL,hR,hM⟩:=actual_radial_attached_source_block W G A (γf u) hWo hD hCore
      (h0f u) (h1f u) (hMf u) (hIf u)
    exact ⟨S,actual_attached_support W G A (γf u) hWo hD (h0f u) (h1f u) (hMf u) S s v hS hV hL hR hM⟩
  choose S hS using hExists
  exact ⟨S,fun u v huv=>actual_attached_paths_disjoint W G A hD (hDf huv) (hS u) (hS v)⟩
end
end GeneralMultibrot.ActualPrimitiveAttachedDisjointFamily
#print axioms GeneralMultibrot.ActualPrimitiveAttachedDisjointFamily.actual_attached_family
