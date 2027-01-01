/- Actual compact corrected-cycle marking, reconstructed from the
physical compact phase hypotheses. No center/parameter correspondence
is added as an assumption. Fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitiveNoncriticalCompactPhase
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveNoncriticalCompactPhase
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
structure CycleData (d p:ℕ)[NeZero p](c:ℂ)(φ:ℂ≃ₜℂ)(A:Set ℂ) where
  zero : 0∈A
  compact : ∀i:Fin p,IsCompact (((criticalIter d c∘φ)^[i.val]) '' A)
  connected : ∀i:Fin p,IsPreconnected (((criticalIter d c∘φ)^[i.val]) '' A)
  full : ∀i:Fin p,IsPreconnected ((((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
  nontriv : ∀i:Fin p,(((criticalIter d c∘φ)^[i.val]) '' A).Nontrivial
  disjoint : ∀{i j:Fin p},i≠j→Disjoint (((criticalIter d c∘φ)^[i.val]) '' A)
    (((criticalIter d c∘φ)^[j.val]) '' A)
  map : ∀i:Fin p,(criticalIter d c∘φ) ''(((criticalIter d c∘φ)^[i.val]) '' A)=
    ((criticalIter d c∘φ)^[(next i).val]) '' A
  criticalComplete : (criticalIter d c∘φ)⁻¹'(((criticalIter d c∘φ)^[(next (phase (0:ZMod p))).val]) '' A)=
    (((criticalIter d c∘φ)^[(phase (0:ZMod p)).val]) '' A)
  regularInjective : ∀i:Fin p,i≠phase 0→InjOn (criticalIter d c∘φ) (((criticalIter d c∘φ)^[i.val]) '' A)

namespace CycleData
variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{A:Set ℂ}
variable (C:CycleData d p c φ A)
include C in
theorem hConn (i:Fin p):IsConnected (((criticalIter d c∘φ)^[i.val]) '' A):=
  ⟨(C.nontriv i).nonempty,C.connected i⟩
end CycleData

theorem actual_pseudo_cycle_mark_data {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p)
    {c:ℂ}{φ:ℂ≃ₜℂ}{A:Set ℂ}(hφ0:φ 0=0)(hZ:0∈A)
    (hCompact:∀i:Fin p,IsCompact (((criticalIter d c∘φ)^[i.val]) '' A))
    (hConn:∀i:Fin p,IsPreconnected (((criticalIter d c∘φ)^[i.val]) '' A))
    (hFull:∀i:Fin p,IsPreconnected ((((criticalIter d c∘φ)^[i.val]) '' A)ᶜ))
    (hNon:∀i:Fin p,(((criticalIter d c∘φ)^[i.val]) '' A).Nontrivial)
    (hDis:∀i j:Fin p,i≠j→Disjoint (((criticalIter d c∘φ)^[i.val]) '' A)
      (((criticalIter d c∘φ)^[j.val]) '' A))
    (hRet:((criticalIter d c∘φ)^[p]) '' A=A)
    (hComplete:(criticalIter d c∘φ)⁻¹'((criticalIter d c∘φ) ''A)=A):
    Nonempty (CycleData d p c φ A):=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  have hK0:K (phase (0:ZMod p))=A:=by
    simp [K,phase_val,ZMod.val_zero]
  have hMap(i:Fin p):F ''K i=K (next i):=by
    dsimp [K]
    rw [image_image]
    change (F∘F^[i.val]) '' A=F^[(next i).val] '' A
    rw[←iterate_succ',next_val hp]
    by_cases h:i.val+1<p
    · rw [Nat.mod_eq_of_lt h]
    · have he:i.val.succ=p:=by have:=i.isLt;omega
      change F^[p] '' A=A at hRet
      change F^[i.val+1] '' A=F^[(i.val+1)%p] '' A
      rw [show i.val+1=p from he,Nat.mod_self,hRet,iterate_zero,image_id]
  have hFc:F 0=c:=by change criticalIter d c (φ 0)=c;rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
  have hcK:c∈K (next (phase (0:ZMod p))):=by
    rw[←hMap,hK0,←hFc]
    exact mem_image_of_mem F hZ
  have hReg(i:Fin p)(hi:i≠phase 0):InjOn F (K i):=by
    have hne:c∉K (next i):=fun hz=>disjoint_left.1 (hDis _ _ (fun he=>hi (next_inj he))) hz hcK
    intro z hz w hw he
    have hS:IsPreconnected (φ ''K i):=(hConn i).image _ φ.continuous.continuousOn
    have hSB:φ ''K i⊆(criticalIter d c)⁻¹'K (next i):=by
      rintro _ ⟨u,hu,rfl⟩
      exact hMap i▸mem_image_of_mem F hu
    have hB:=actual_noncritical_compact_injective (by omega:0<d) c (hCompact (next i))
      (hConn (next i)) (hFull (next i)) (hNon (next i)) hne hS hSB
    exact φ.injective (hB (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) he)
  refine ⟨⟨hZ,hCompact,hConn,hFull,hNon,fun h=>hDis _ _ h,hMap,?_,hReg⟩⟩
  change F⁻¹'K (next (phase (0:ZMod p)))=K (phase (0:ZMod p))
  rw[←hMap,hK0,hComplete]
end GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
