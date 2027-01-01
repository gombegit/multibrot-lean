/-
True normalized model inverse islands transfer to complete physical
polynomial inverse components, not merely a local clipped hybrid
image. The old physical phase is itself a complete inverse
component, so no other global branch can attach to the selected
model island.
-/
module
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualHybridPeriodicAccess
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLHybridInverseComponents
set_option maxHeartbeats 1300000

/-- The actual exclusion of all other physical inverse components
is retained by a genuine homeomorphism on the entire old filled
phase and exact iterate conjugacy. -/
theorem actual_hybrid_model_inverse_component {d p t:ℕ}{c a:ℂ}
    {K Q:Set ℂ}(hQK:Q⊆K){J:ℂ→ℂ}(e:K≃ₜfilledJuliaSet d a)
    (he:∀z:K,(e z:ℂ)=J z)
    (hJc:ContinuousOn J K)(hJi:InjOn J K)(hImg:J ''K=filledJuliaSet d a)
    (hInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hConj:∀z∈K,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    {x:ℂ}(hx:x∈K)(hxQ:((criticalIter d c)^[p*t]) x∈Q)
    (hOld:K=connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'K) x)
    (hd:2≤d):
    let S:=connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'Q) x
    let P:=connectedComponentIn (((criticalIter d a)^[t])⁻¹'(J ''Q)) (J x)
    S⊆K∧J ''S=P∧∀z∈K,z∈S↔J z∈P:=by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  let S:=connectedComponentIn ((f^[p*t])⁻¹'Q) x
  let P:=connectedComponentIn ((g^[t])⁻¹'(J ''Q)) (J x)
  have hSK:S⊆K:=hOld.symm ▸ connectedComponentIn_mono _ (preimage_mono hQK)
  have hxS:x∈S:=mem_connectedComponentIn hxQ
  have hJRet(j:ℕ)(z:ℂ)(hz:z∈K):J (F^[j] z)=g^[j] (J z):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hInv.iterate j) hz),ih]
  have hJt(z:ℂ)(hz:z∈K):J (f^[p*t] z)=g^[t] (J z):=by rw[iterate_mul];exact hJRet _ _ hz
  have hSP:J ''S⊆P:=by
    refine (isPreconnected_connectedComponentIn.image _ (hJc.mono hSK)).subset_connectedComponentIn
      (mem_image_of_mem _ hxS) ?_
    rintro _ ⟨z,hz,rfl⟩
    have hzQ:f^[p*t] z∈Q:=(show z∈(f^[p*t])⁻¹'Q from connectedComponentIn_subset _ _ hz)
    change g^[t] (J z)∈J ''Q
    rw[←hJt z (hSK hz)]
    exact mem_image_of_mem _ hzQ
  have hPG:P⊆filledJuliaSet d a:=by
    intro z hz
    have hz':g^[t] z∈J ''Q:=(show z∈(g^[t])⁻¹'(J ''Q) from connectedComponentIn_subset _ _ hz)
    have hQ:J ''Q⊆filledJuliaSet d a:=hImg ▸ image_mono hQK
    have he:=hQ hz'
    have hPre:∀j:ℕ,(g^[j])⁻¹'filledJuliaSet d a=filledJuliaSet d a:=by
      intro j;induction j with | zero=>simp | succ j ih=>rw[iterate_succ,preimage_comp,ih,preimage_filledJuliaSet hd]
    exact hPre t ▸ (show z∈(g^[t])⁻¹'filledJuliaSet d a from he)
  let C:Set ℂ:=K∩J⁻¹'P
  let U:Set (filledJuliaSet d a):=(Subtype.val)⁻¹'P
  have hUc:IsPreconnected U:=by
    rw[←IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.2 hPG]
    exact isPreconnected_connectedComponentIn
  have hCeq:C=((Subtype.val:K→ℂ)∘e.symm) '' U:=by
    ext z;constructor
    · intro hz
      refine ⟨e ⟨z,hz.1⟩,?_,?_⟩
      · change (e ⟨z,hz.1⟩:ℂ)∈P;rw[he];exact hz.2
      · simp
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(e.symm w).2,?_⟩
      change J (e.symm w)∈P
      rw[←he (e.symm w),e.apply_symm_apply];exact hw
  have hCc:IsPreconnected C:=by rw[hCeq];exact hUc.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  have hxC:x∈C:=⟨hx,hSP (mem_image_of_mem _ hxS)⟩
  have hCS:C⊆S:=by
    refine hCc.subset_connectedComponentIn hxC ?_
    intro z hz
    have hFz:g^[t] (J z)∈J ''Q:=
      (show J z∈(g^[t])⁻¹'(J ''Q) from connectedComponentIn_subset _ _ hz.2)
    rw[←hJt z hz.1] at hFz
    obtain ⟨w,hw,hEq⟩:=hFz
    have hzK:f^[p*t] z∈K:=by rw[iterate_mul];exact (hInv.iterate t) hz.1
    change f^[p*t] z∈Q
    rw[←hJi (hQK hw) hzK hEq];exact hw
  have hSC:S⊆C:=fun z hz=>⟨hSK hz,hSP (mem_image_of_mem _ hz)⟩
  have hEq:S=C:=subset_antisymm hSC hCS
  have hImgP:J ''C=P:=by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩;exact hz.2
    · intro w hw
      obtain ⟨z,hz,he⟩:=(hImg.symm ▸ hPG hw:w∈J ''K)
      refine ⟨z,⟨hz,?_⟩,he⟩
      change J z∈P;rw[he];exact hw
  exact ⟨hSK,by change J ''S=P;rw[hEq];exact hImgP ,fun z hz=>⟨fun h=>(hSC h).2,fun h=>hCS ⟨hz,h⟩⟩⟩

end GeneralMultibrot.ActualDLHybridInverseComponents
