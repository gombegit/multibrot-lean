/- Actual normalized-return power fibers. A shorter proof avoids
the full LittleReturn geometry: the actual target misses EVERY first
p-1 critical value, since the true critical source contains zero and
all intermediate physical phases are disjoint from the target.
Consequently the entire polynomial tail is a true covering above
this target. Its restriction to a simply connected target component
gives an honest inverse branch. No original critical boundedness. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
set_option maxHeartbeats 3200000

/-- An actual tail (f^{p-i}), i>0, is injective on the entire
genuine i-th forward phase of the admissible source. -/
theorem actual_admissible_tail_inj {d p:ℕ}(hd:2≤d)(hp:0 < p){c:ℂ}
    (D:AdmissibleSource d p c)(hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ){i:ℕ}(hi:0 < i)(hip:i ≤ p):
    InjOn ((criticalIter d c)^[p-i]) ((criticalIter d c)^[i] ''D.E):=by
  let f:=criticalIter d c
  let G:=f^[p-i]
  let F:=f^[p]
  let W:=f^[i] ''D.E
  let V:=connectedComponentIn D.V (F 0)
  have hf:Continuous f:=by unfold f criticalIter;fun_prop
  have hFc:Continuous F:=hf.iterate p
  have hGc:Continuous G:=hf.iterate (p-i)
  have hEcon:IsPreconnected D.E:=hE.symm ▸ isPreconnected_connectedComponentIn
  have hV0:F 0∈D.V:=D.ret D.zero
  have hVo:IsOpen V:=D.openV.connectedComponentIn
  have hVs:IsSimplyConnected V:=simply_connected_component_full_complement D.openV hVb hVf hV0
  letI:SimplyConnectedSpace V:=hVs
  letI:LocallyPathConnectedSpace V:=hVo.locallyPathConnectedSpace
  have hFV:MapsTo F D.E V:=by
    intro z hz
    exact (hEcon.image _ hFc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ D.zero) (D.ret.image_subset) (mem_image_of_mem _ hz)
  have hAvoid:D.V⊆(criticalValueSet d c (p-i))ᶜ:=by
    intro z hz
    apply not_mem_criticalValueSet_iff.2
    intro j hj hj'
    intro he
    exact disjoint_left.1 (D.phase j hj (by omega)) ⟨0,D.zero,he.symm⟩ hz
  have hVavoid:V⊆(criticalValueSet d c (p-i))ᶜ:=(connectedComponentIn_subset _ _).trans hAvoid
  have hComp:∀z,G ((f^[i]) z)=F z:=by
    intro z; dsimp[G,F];rw[←iterate_add_apply,Nat.sub_add_cancel hip]
  have hWG:MapsTo G W V:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[hComp];exact hFV hz
  let pG:=show MapsTo G (G⁻¹'V) V from fun z hz=>hz
  have hCov:IsCoveringMap pG.restrict:=
    ((iterate_isCoveringMapOn hd c (p-i)).mono hVavoid).isCoveringMap_restrictPreimage
  let x₀:V:=⟨F 0,mem_connectedComponentIn hV0⟩
  let y₀:G⁻¹'V:=⟨f^[i] 0,by change G (f^[i] 0)∈V;rw[hComp];exact x₀.2⟩
  obtain ⟨L,⟨hL0,hL⟩,-⟩:=hCov.existsUnique_continuousMap_lifts (ContinuousMap.id V)
    x₀ y₀ (Subtype.ext (hComp 0))
  letI:PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.mp
    (hEcon.image _ (hf.iterate i).continuousOn)
  let L₁:W→(G⁻¹'V):=fun z=>L ⟨G z,hWG z.2⟩
  let L₂:W→(G⁻¹'V):=fun z=>⟨z,hWG z.2⟩
  have hL₁:Continuous L₁:=L.continuous.comp ((hGc.comp continuous_subtype_val).subtype_mk _)
  have hL₂:Continuous L₂:=continuous_subtype_val.subtype_mk _
  have hEq:pG.restrict ∘ L₁ = pG.restrict ∘ L₂:=by
    funext z
    exact congrFun hL ⟨G z,hWG z.2⟩
  let w₀:W:=⟨f^[i] 0,mem_image_of_mem _ D.zero⟩
  have hw₀:L₁ w₀=L₂ w₀:=by
    have he:(⟨G w₀,hWG w₀.2⟩:V)=x₀:=Subtype.ext (hComp 0)
    change L ⟨G w₀,hWG w₀.2⟩=y₀
    rw[he,hL0]
  have hAll:=hCov.eq_of_comp_eq hL₁ hL₂ hEq w₀ hw₀
  intro x hx y hy he
  have h1:L ⟨G x,hWG hx⟩=⟨x,hWG hx⟩:=congrFun hAll ⟨x,hx⟩
  have h2:L ⟨G y,hWG hy⟩=⟨y,hWG hy⟩:=congrFun hAll ⟨y,hy⟩
  have h3:(⟨G x,hWG hx⟩:V)=⟨G y,hWG hy⟩:=Subtype.ext he
  rw[h3,h2] at h1
  exact congrArg Subtype.val h1.symm

theorem actual_return_power_fiber {d p:ℕ}(hd:2≤d)(hp:0 < p){c:ℂ}
    (D:AdmissibleSource d p c)(hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ):
    ∀x∈D.E,∀y∈D.E,(criticalIter d c)^[p] x=(criticalIter d c)^[p] y→x^d=y^d:=by
  intro x hx y hy he
  let f:=criticalIter d c
  have hTail:=actual_admissible_tail_inj hd hp D hE hVb hVf (i:=1) (by omega) (by omega)
  have hEq:f x=f y:=hTail (by simpa only[iterate_one] using mem_image_of_mem f hx)
    (by simpa only[iterate_one] using mem_image_of_mem f hy) (by
      rw[←iterate_succ_apply,←iterate_succ_apply,show (p-1).succ=p by omega]
      exact he)
  change x^d+c=y^d+c at hEq
  exact add_right_cancel hEq

end GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
