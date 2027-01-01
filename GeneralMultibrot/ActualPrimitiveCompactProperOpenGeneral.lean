/- Every actual compact endpoint-separated family gives a true proper
homotopy on the actual open complementary surface, even if the
outer excluded set is unbounded. Compact forbidden-target preimages
in the full unit square have a positive time gap from both ends. -/
module
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
public import GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
set_option maxHeartbeats 3500000
variable {F:Set ℂ}
def openGap (a:C(I₀,ℂ))(ha:Proper F a)(t:J):↥(Fᶜ):=
  ⟨a (clos t),ha.2.2 _ (fun he=>t.property.1.ne' (congrArg Subtype.val he)) (fun he=>t.property.2.ne (congrArg Subtype.val he))⟩
theorem clos_continuous:Continuous clos:=continuous_subtype_val.subtype_mk _
variable (H:C(I₀×I₀,ℂ))(hH:∀s,Proper F (H.curry s))
def openFamily(z:I₀×J):↥(Fᶜ):=openGap (H.curry z.1) (hH z.1) z.2
theorem openFamily_cont:Continuous (openFamily H hH):=
  (H.continuous.comp (continuous_fst.prodMk (clos_continuous.comp continuous_snd))).subtype_mk _
theorem actual_compact_family_proper:IsProperMap (openFamily H hH):=by
  apply actual_uniform_proper _ (openFamily_cont H hH)
  intro C hC
  let D:Set ℂ:=Subtype.val ''C
  have hDc:IsClosed D:=(hC.image continuous_subtype_val).isClosed
  let Q:Set I₀:=Prod.snd ''(H ⁻¹'D)
  have hQ:IsCompact Q:=((hDc.preimage H.continuous).isCompact).image continuous_snd
  have hIn:∀t∈Q,t≠0∧t≠1:=by
    intro t ht
    obtain ⟨⟨s,u⟩,hu,rfl⟩:=ht
    have hv:(H (s,u))∉F:=by obtain ⟨z,hz,hEq⟩:=hu;rw [←hEq];exact z.property
    change u≠0∧u≠1
    exact ⟨fun he=>by subst u;exact hv (hH s).1,fun he=>by subst u;exact hv (hH s).2.1⟩
  rcases Q.eq_empty_or_nonempty with h|h
  · refine ⟨1,one_pos,fun s t ht hC'=>?_⟩
    have he:clos t∈Q:=⟨(s,clos t),⟨openFamily H hH (s,t),hC',rfl⟩,rfl⟩
    rwa [h] at he
  · obtain ⟨l,hl,hmin⟩:=hQ.exists_isMinOn h continuous_subtype_val.continuousOn
    obtain ⟨r,hr,hmax⟩:=hQ.exists_isMaxOn h continuous_subtype_val.continuousOn
    have hl0:0<(l:ℝ):=lt_of_le_of_ne l.property.1 (fun he=>(hIn l hl).1 (Subtype.ext he.symm))
    have hr1:(r:ℝ)<1:=lt_of_le_of_ne r.property.2 (fun he=>(hIn r hr).2 (Subtype.ext he))
    let ε:=min (l:ℝ) (1-r)
    refine ⟨ε,lt_min hl0 (sub_pos.2 hr1),fun s t ht hC'=>?_⟩
    have he:clos t∈Q:=⟨(s,clos t),⟨openFamily H hH (s,t),hC',rfl⟩,rfl⟩
    rcases ht with ht|ht
    · exact (ht.trans_le (min_le_left _ _)).not_ge (hmin he)
    · have hU:=hmax he
      change (t:ℝ)≤(r:ℝ) at hU
      have hh:ε≤1-(r:ℝ):=min_le_right _ _
      linarith
theorem actual_compact_Hom_open {a b:C(I₀,ℂ)}(ha:Proper F a)(hb:Proper F b)(h:Hom F a b):
    PHom (openGap a ha) (openGap b hb):=by
  obtain ⟨H,h0,h1,hPr⟩:=hom_iff.1 h
  exact ⟨openFamily H hPr,actual_compact_family_proper H hPr,
    fun t=>Subtype.ext (h0 (clos t)),fun t=>Subtype.ext (h1 (clos t))⟩
end GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
#print axioms GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral.actual_compact_Hom_open
