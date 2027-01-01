/- All actual internal gap cases from one selected literal
invariant registry representative. A periodic fine component
cannot contain either interior contact: hence avoiding
neighborhoods are required only for components with genuine
nonperiodic material. -/
module
public import GeneralMultibrot.ActualALGapRegistrySelection
public import GeneralMultibrot.ActualALInvariantInternalAllCases
public import GeneralMultibrot.ActualALReverseSelectedGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices GeneralMultibrot.ActualALReverseSelectedGap
open GeneralMultibrot.ActualALGapRegistrySelection GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.ActualALInternalHopAllCases GeneralMultibrot.ActualALSelectedEssentialGap
noncomputable section
namespace GeneralMultibrot.ActualALInternalSelectedGap
set_option maxHeartbeats 2600000

theorem actual_AL_internal_selected_gap {d:ℕ}(hd:2≤d){c:ℂ}
    {ι:Type*}{Y Z Periodic Davo Bad Cusp:Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ P:ι→ℂ→ℂ}{η:ι→ℝ→ℂ}{h:ι→ℝ}
    (HS:Sys Y (fun i=>𝓝ˢ (A i)) P h)
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (EF:∀i,ExteriorPair (A i) (ψ i) (ξ i))
    (hA:∀i,IsCompact (A i))(hAF:∀i,A i⊆filledJuliaSet d c)(hYA:∀i,Y⊆(A i)ᶜ)
    {bs:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j < num i → r i j < r i (j+1))(hp:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (RF i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    (hZ:IsOpen Z)(hYZ:Y⊆Z)(hDo:IsOpen Davo)
    (hGeo:∀i,¬A i⊆Periodic→ActualIslandContactGeometry hd c (A i) (M i) (W i) Davo Periodic (η i) (φ:=ψ i) (RF i))
    (hSafe:MapsTo (criticalIter d c) (Y\Davo) Bad)
    {N:Filter ℂ}{Q:ℂ→ℂ}{k:ℝ}(C:AF Z N Q k)
    {a b:S k}(γ:Path a b)(g:C(I,ℂ))(hg:∀t:I,g t=Q (γ t))
    (ha:Q a∉Periodic)(hb:Q b∉Periodic)
    (hChoice:ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo num r) (paddedHi num r)
      (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) g Bad Cusp):
    ∃δ:Path ((C.maps.restrict:S k→Z) a) ((C.maps.restrict:S k→Z) b),
      (∀v,(δ v:ℂ)∈Davo)∧(γ.map (C.actual_cover hZ).continuous).Homotopic δ:=by
  have hc0:g 0=Q a:=(hg 0).trans (congrArg (fun z:S k=>Q z) γ.source)
  have hc1:g 1=Q b:=(hg 1).trans (congrArg (fun z:S k=>Q z) γ.target)
  rcases hChoice with hHop|⟨δ,⟨D⟩,hδ₀,hδ₁,hAvoid⟩
  · obtain ⟨i,j,j',n,n',β,hx,hy,hPhys,hRel⟩:=hHop
    have h0:=actual_literal_gap_start_mem (hA i) (HS.af i) β g hPhys
    have h1:=actual_literal_peripheral_gap_finish_mem (hA i) (HS.af i) β g hPhys
    rw[hc0] at h0
    rw[hc1] at h1
    have hGeo':¬ A i⊆Periodic:=fun hn=>ha (hn h0)
    have hCase:=actual_island_two_contacts hd (RF i) (hGeo i hGeo') h0 h1 ha hb
    have hJ:=actual_padded_interval_consecutive num r hr hp hMarks hx
    have hK:=actual_padded_interval_consecutive num r hr hp hMarks hy
    exact actual_AL_trivial_hop_internal_all_cases hd (RF i) hDo (hA i) (hAF i) hYZ hZ (hYA i) (HS.af i) C (EF i)
      γ h0 h1 hCase β (fun v hv=>(hPhys v hv).trans (hg v)) hx hy hJ.2.2.symm hK.2.2.symm hRel
  · have h0:=actual_literal_gap_start_mem (hA D.near) (HS.af D.near) D.α g D.physicalOrig
    rw[hc0] at h0
    obtain ⟨R,hnear,hfar,hRT,hRT',hlo,hhi,hlo',hhi',hRev⟩:=actual_AL_reverse_selected_gap HS D
    have h1:=actual_literal_gap_start_mem (hA R.near) (HS.af R.near) R.α (reversePhysical g) R.physicalOrig
    have hR0:reversePhysical g 0=g 1:=by simp[reversePhysical]
    rw[hR0,hc1,hnear] at h1
    have hD0:=actual_island_material_contact hd (RF D.near) (hGeo _ (fun hn=>ha (hn h0))) h0 ha
    have hD1:=actual_island_material_contact hd (RF D.far) (hGeo _ (fun hn=>hb (hn h1))) h1 hb
    have hβ(v:I)(hv:v∈Ioo (0:I) 1):P D.near (D.β.path v)∈Davo:=by
      by_contra hn
      exact hAvoid v hv ((D.physicalNew v hv) ▸ hSafe ⟨(HS.af D.near).maps (D.β.interior v hv),hn⟩)
    exact actual_AL_essential_internal_fixed_end hd hZ hYZ hDo (hAF _) (hAF _) (hYA _) (hYA _)
      (EF _) (EF _) (HS.af _) (HS.af _) (RF _) (RF _) C D.lift D.α D.β γ
      (fun v hv=>(D.physicalOrig v hv).trans (hg v)) hβ hD0 hD1
      D.nearMarked.2.2.symm D.farMarked.2.2.symm D.αnear D.βnear D.xFar D.yFar D.αfar D.βfar

end GeneralMultibrot.ActualALInternalSelectedGap
