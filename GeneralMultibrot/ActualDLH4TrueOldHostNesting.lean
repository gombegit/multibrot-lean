/- Genuine dynamic complete old cut host nests under a full old-star
return. This deliberately does NOT assert that the later annular CutCell
vertical cuts are forward invariant. It supplies simultaneous inclusion
and positive-return host membership of the native fixed β half reference
when the original host is the actual complete old cell. Source only. -/
module
public import GeneralMultibrot.ActualALCompletePreimageCutCells
public import GeneralMultibrot.ActualALInnerPrimaryHostClosure
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualALCompletePreimageCutCells
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualDLRealAttachment

/-- Completeness of the actual dynamic cut, forward invariance of the
old landing-center set, and reduced equipotential height give the true
inverse host nested in the same original host. -/
theorem actual_H4_complete_old_host_nested {d:ℕ}(hd:2≤d){c z a:ℂ}
    (hc:c∈multibrotSet d){X:Set ℂ}{n:ℕ}{H:ℝ}(hH:0≤H)
    (hX:MapsTo ((criticalIter d c)^[n]) X X)
    (hz:z∈cell d hd c X H a)
    (hFz:((criticalIter d c)^[n]) z∈cell d hd c X H a):
    connectedComponentIn (((criticalIter d c)^[n])⁻¹'cell d hd c X H a) z⊆cell d hd c X H a:=by
  let F:=((criticalIter d c)^[n])
  have hXpre:X⊆F⁻¹'X:=fun w hw=>hX hw
  have hCut:oldCuts d hd c X⊆oldCuts d hd c (F⁻¹'X):=by
    intro w hw
    obtain ⟨v,hv,hW⟩:=mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨v,hXpre hv,hW⟩
  have hD:1≤(d:ℝ)^n:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hHeight:H/(d:ℝ)^n≤H:=div_le_self hH hD
  have hCuts:truncatedCuts d hd c X H⊆truncatedCuts d hd c (F⁻¹'X) (H/(d:ℝ)^n):=by
    intro w hw
    rcases hw with hw|hw
    · exact Or.inl (hCut hw)
    · exact Or.inr (hHeight.trans hw)
  have hC:=actual_inverse_host_is_full_cut_cell hd hc X n H hFz
  rw [hC]
  change connectedComponentIn (truncatedCuts d hd c (F⁻¹'X) (H/(d:ℝ)^n))ᶜ z⊆
    connectedComponentIn (truncatedCuts d hd c X H)ᶜ a
  rw [connectedComponentIn_eq hz]
  exact connectedComponentIn_mono z (compl_subset_compl.mpr hCuts)

/-- Old landing centers are individually fixed by every whole old
period iterate; no clipping or annular coordinate introduced here. -/
theorem actual_H4_old_centers_fixed_iterate {d:ℕ}{c:ℂ}{X:Set ℂ}{p s:ℕ}
    (hFix:∀x∈X,((criticalIter d c)^[p]) x=x):
    MapsTo ((criticalIter d c)^[s*p]) X X:=by
  intro x hx
  rw [Nat.mul_comm,iterate_mul]
  rw [Function.iterate_fixed (hFix x hx) s]
  exact hx

/-- Both literal matched return half paths remain in the original
complete dynamic phase host under inclusion. The fine path also avoids
the old base compact because its actual inflated compact contains it.
This gives the simultaneous two half-host membership needed at the
fixed β reference (not a claim about arbitrary measured gaps or
clipped vertical cuts). -/
theorem actual_H4_fixed_reference_both_inclusion_return_host
    {d p:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}{L:LittleReturn d c p}
    (St:CellSystem hd c H L X)(hc:c∈RepellingInfinite d)(hH:0<H)
    (i:Fin p)(s:ℕ){x y β:ℂ}{K E:Set ℂ}(hKE:K⊆E)
    (hx:x∈cell d hd c X H (St.sample i))
    (hy:(criticalIter d c)^[s*p] x∈cell d hd c X H (St.sample i))
    (Γ:Path x β)(Λ:Path y β)
    (hFine:∀t∈Ioo (0:I) 1,
      Γ t∈connectedComponentIn (((criticalIter d c)^[s*p])⁻¹'cell d hd c X H (St.sample i)) x\E)
    (hOld:∀t∈Ioo (0:I) 1,Λ t∈cell d hd c X H (St.sample i)\K):
    ∀t∈Ioo (0:I) 1,
      Γ t∈cell d hd c X H (St.sample i)\K∧Λ t∈cell d hd c X H (St.sample i)\K:=by
  have hF:MapsTo ((criticalIter d c)^[s*p]) X X:=
    actual_H4_old_centers_fixed_iterate (s:=s) (fun z hz=>(St.oldFullReturn z hz).1)
  have hNest:=actual_H4_complete_old_host_nested hd hc.1 hH.le hF hx hy
  exact fun t ht=>⟨⟨hNest (hFine t ht).1,fun h=>(hFine t ht).2 (hKE h)⟩,hOld t ht⟩

/-- The genuine inflated compact lies wholly in the nested
original complete host, because its actual mapped flower lies in
that original host and the connected inflated compact contains the
chosen source inverse tip. -/
theorem actual_H4_inflated_compact_original_host
    {d p:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}{L:LittleReturn d c p}
    (St:CellSystem hd c H L X)(hc:c∈RepellingInfinite d)(hH:0<H)
    (i:Fin p)(s:ℕ){E K:Set ℂ}{x:ℂ}
    (hE:IsPreconnected E)(hx:x∈E)
    (hxΩ:x∈cell d hd c X H (St.sample i))
    (hK:K⊆cell d hd c X H (St.sample i))
    (hF:MapsTo ((criticalIter d c)^[s*p]) E K):
    E⊆cell d hd c X H (St.sample i):=by
  let F:=((criticalIter d c)^[s*p])
  let Ω:=cell d hd c X H (St.sample i)
  have hMap:MapsTo F E Ω:=hF.mono_right hK
  have hES:E⊆connectedComponentIn (F⁻¹'Ω) x:=hE.subset_connectedComponentIn hx hMap
  have hFix:MapsTo F X X:=actual_H4_old_centers_fixed_iterate (s:=s) (fun z hz=>(St.oldFullReturn z hz).1)
  exact hES.trans (actual_H4_complete_old_host_nested hd hc.1 hH.le hFix hxΩ (hMap hx))

/-- Whole source low collar in the actual original annular
host complement, not just a chosen approaching sequence. -/
theorem actual_H4_inflated_low_collar_in_original {E B Ω Y:Set ℂ}
    {P:ℂ→ℂ}{h:ℝ}
    (A:AF Y (𝓝ˢ E) P h)(hΩ:IsOpen Ω)(hEΩ:E⊆Ω)
    (hBE:B⊆E)(hY:Y⊆Eᶜ):
    ∃r∈Ioo 0 h,∀z∈S r,P z∈Ω\B:=by
  exact actual_H4_fine_low_physical A (hΩ.mem_nhdsSet.mpr (fun w hw=>hEΩ hw))
    (fun w hw=>⟨hw.1,fun h=>hY hw.2 (hBE h)⟩)

end GeneralMultibrot.ActualDLRealAttachment
