/-
Both actual compact/open proper-class implications, without assuming
an abstract correspondence as an axiom. The reverse implication
uses compact projection of the inverse image of a physical compact
set on the whole closed homotopy square.
-/
module
public import GeneralMultibrot.ActualPrimitiveCompactClassReflection
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveCompactClassReflection
namespace GeneralMultibrot.ActualPrimitiveCompactClassBothWays
set_option maxHeartbeats 2600000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(γ η:C(I₀,ℂ))
def OpenHom:Prop:=∃H:I₀×J→ext E,IsProperMap H∧
  (∀t:J,(H (0,t):ℂ)=γ (clos t))∧∀t:J,(H (1,t):ℂ)=η (clos t)

theorem actual_compact_to_open_class(h:CompactHom E γ η):OpenHom E γ η:=by
  obtain ⟨H,h0,h1,hPr⟩:=(compactHom_iff E).1 h
  let F:I₀×J→ext E:=fun z=>⟨H (z.1,clos z.2),
    (hPr z.1).2.2 _ (fun he=>z.2.property.1.ne' (congrArg Subtype.val he))
      (fun he=>z.2.property.2.ne (congrArg Subtype.val he))⟩
  have hc:Continuous clos:=continuous_subtype_val.subtype_mk _
  have hFc:Continuous F:=(H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))).subtype_mk _
  refine ⟨F,actual_uniform_proper F hFc (fun C hC=>?_),fun t=>h0 (clos t),fun t=>h1 (clos t)⟩
  let A:=H⁻¹' (Subtype.val '' C)
  have hAc:IsCompact A:=((hC.image continuous_subtype_val).isClosed.preimage H.continuous).isCompact
  let T:=Prod.snd '' A
  have hTc:IsCompact T:=hAc.image continuous_snd
  have hT0:(0:I₀)∉T:=by
    rintro ⟨z,hz,he⟩
    have hMem:H (z.1,0)∈⋃i,disk E i:=(hPr z.1).1
    obtain ⟨w,hw,hw'⟩:=hz
    have he':(w:ℂ)=H (z.1,0):=by rw [←he];exact hw'
    exact w.property (he'.symm ▸ hMem)
  have hT1:(1:I₀)∉T:=by
    rintro ⟨z,hz,he⟩
    have hMem:H (z.1,1)∈⋃i,disk E i:=(hPr z.1).2.1
    obtain ⟨w,hw,hw'⟩:=hz
    have he':(w:ℂ)=H (z.1,1):=by rw [←he];exact hw'
    exact w.property (he'.symm ▸ hMem)
  rcases eq_empty_or_nonempty T with he|hN
  · refine ⟨1,one_pos,fun s t _ hT=>?_⟩
    have ht:clos t∈T:=⟨(s,clos t),⟨F (s,t),hT,rfl⟩,rfl⟩
    rw [he] at ht
    exact ht
  · obtain ⟨a,ha,hMin⟩:=hTc.exists_isMinOn hN continuous_subtype_val.continuousOn
    obtain ⟨b,hb,hMax⟩:=hTc.exists_isMaxOn hN continuous_subtype_val.continuousOn
    have hap:0<(a:ℝ):=lt_of_le_of_ne a.property.1 (fun he=>hT0 ((Subtype.ext he.symm :a=0) ▸ ha))
    have hbp:(b:ℝ)<1:=lt_of_le_of_ne b.property.2 (fun he=>hT1 ((Subtype.ext he :b=1) ▸ hb))
    let δ:=min (a:ℝ) (1-(b:ℝ))
    refine ⟨δ,lt_min hap (sub_pos.2 hbp),fun s t ht hT=>?_⟩
    have htime:clos t∈T:=⟨(s,clos t),⟨F (s,t),hT,rfl⟩,rfl⟩
    rcases ht with ht|ht
    · exact (ht.trans_le (min_le_left _ _)).not_ge (hMin htime)
    · have hh:=hMax htime
      change (t:ℝ)≤(b:ℝ) at hh
      have he:δ≤1-(b:ℝ):=min_le_right _ _
      linarith

variable (B:ι→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (i j:ι)
variable (hG0:‖(E i).symm (γ 0)‖=1)(hG1:‖(E j).symm (γ 1)‖=1)
variable (hGi:∀t:I₀,t≠0→t≠1→γ t∈ext E)
variable (hEi:∀t:I₀,t≠0→t≠1→η t∈ext E)
include hB hDis hG0 hG1 hGi hEi in
theorem actual_compact_open_equivalence:CompactHom E γ η↔OpenHom E γ η:=by
  refine ⟨actual_compact_to_open_class E γ η,?_⟩
  rintro ⟨H,hH,h0,h1⟩
  exact actual_open_to_compact_class E B hB hDis γ η i j hG0 hG1 hGi hEi H hH h0 h1
end GeneralMultibrot.ActualPrimitiveCompactClassBothWays
#print axioms GeneralMultibrot.ActualPrimitiveCompactClassBothWays.actual_compact_to_open_class
#print axioms GeneralMultibrot.ActualPrimitiveCompactClassBothWays.actual_compact_open_equivalence
