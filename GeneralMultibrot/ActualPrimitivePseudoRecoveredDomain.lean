/- Actual recovered original polynomial restriction, independent of
LittleReturn connectedness. Finite correction support is wholly inside
the physical source; intermediate closed images avoid that support.
The original analytic return has genuine compact preimages, and its
source is the entire inverse component containing zero. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhaseAgreement
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
set_option maxHeartbeats 2100000

theorem actual_pseudo_recovered_domain {d p:ℕ}(hp:0<p){c:ℂ}
    {φ:ℂ≃ₜℂ}{C U V:Set ℂ}(h0:(0:ℂ)∈U)(hCU:C⊆U)(hOff:∀z∉C,φ z=z)
    (hU:IsOpen U)(hUc:IsPreconnected U)(hV:IsOpen V)(hUV:closure U⊆V)
    (hPhase:∀ i:ℕ,0 < i → i < p →Disjoint (((criticalIter d c∘φ)^[i]) '' U) V)
    (hMap:MapsTo ((criticalIter d c∘φ)^[p]) U V)
    (hFront:∀z∈frontier U,(criticalIter d c∘φ)^[p] z∉V):
    ∃ D:AdmissibleSource d p c,D.E=U∧D.V=V∧
      D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0∧
      (∀z∈frontier U,(criticalIter d c)^[p] z∉V)∧
      ∀i:ℕ,0 < i → i ≤ p →(criticalIter d c)^[i] ''U=(criticalIter d c∘φ)^[i] ''U:=by
  let f:=criticalIter d c
  let F:ℂ→ℂ:=f∘φ
  have hf:Continuous f:=by unfold f criticalIter;fun_prop
  have hF:Continuous F:=hf.comp φ.continuous
  have hSub:U⊆V:=subset_closure.trans hUV
  have hEqIm:=ActualPrimitivePseudoPhaseAgreement.actual_pseudo_original_all_phase_images hp hCU hOff hSub hPhase
  have hClos:∀ i : ℕ, 0 < i → i < p → (F^[i] ''closure U)⊆Vᶜ:=by
    intro i hi hip
    have hIm:F^[i] ''U⊆Vᶜ:=fun z hz=>fun hv=>disjoint_left.1 (hPhase i hi hip) hz hv
    exact (image_closure_subset_closure_image (hF.iterate i)).trans
      (closure_minimal hIm hV.isClosed_compl)
  have hEq:∀z∈closure U,∀i:ℕ,0 < i → i ≤ p →F^[i] z=f^[i] (φ z):=by
    intro z hz i hi
    induction i,hi using Nat.le_induction with
    | base=>intro _;rfl
    | succ k hk ih=>
      intro hkp
      have hAvoid:F^[k] z∉C:=fun h=>hClos k hk (by omega) (mem_image_of_mem _ hz) (hSub (hCU h))
      rw[iterate_succ_apply',iterate_succ_apply',←ih (by omega)]
      change f (φ (F^[k] z))=f (F^[k] z)
      rw[hOff _ hAvoid]
  have hFMap:MapsTo (f^[p]) U V:=by
    apply image_subset_iff.1
    rw[←hEqIm p hp le_rfl]
    exact image_subset_iff.2 hMap
  have hBound:∀z∈frontier U,f^[p] z∉V:=by
    intro z hz
    have hzC:z∉C:=fun h=>hz.2 (by simpa[hU.interior_eq] using hCU h)
    have he:=hEq z hz.1 p hp le_rfl
    rw[hOff z hzC] at he
    exact he ▸ hFront z hz
  have hPhase':∀ i : ℕ, 0 < i → i < p → Disjoint (f^[i] ''U) V:=by
    intro i hi hip;rw[←hEqIm i hi hip.le];exact hPhase i hi hip
  let D:AdmissibleSource d p c:=⟨U,V,hU,hV,hSub,h0,hPhase',hFMap⟩
  have hComp:U=connectedComponentIn ((f^[p])⁻¹'V) 0:=by
    apply subset_antisymm (hUc.subset_connectedComponentIn h0 hFMap)
    apply isPreconnected_connectedComponentIn.subset_of_disjoint_frontier
    · apply disjoint_left.2
      intro z hz hFr
      have hzF:z∈(f^[p])⁻¹'V:=connectedComponentIn_subset _ _ hz
      exact hBound z hFr hzF
    · exact ⟨0,mem_connectedComponentIn (hFMap h0),h0⟩
  exact ⟨D,rfl,rfl,hComp,hBound,fun i hi hip=>(hEqIm i hi hip).symm⟩

theorem actual_recovered_domain_proper {F:ℂ→ℂ}(hF:Continuous F)
    {U V:Set ℂ}(hU:IsOpen U)(hUb:IsCompact (closure U))
    (hFront:∀z∈frontier U,F z∉V){K:Set ℂ}(hK:IsCompact K)(hKV:K⊆V):
    IsCompact (U∩F⁻¹'K):=by
  have he:U∩F⁻¹'K=closure U∩F⁻¹'K:=by
    apply subset_antisymm (inter_subset_inter_left _ subset_closure)
    rintro z ⟨hz,hzK⟩
    refine ⟨?_,hzK⟩
    by_contra hzU
    exact hFront z (by rw[hU.frontier_eq];exact ⟨hz,hzU⟩) (hKV hzK)
  rw[he]
  exact hUb.inter_right (hK.isClosed.preimage hF)

end GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
