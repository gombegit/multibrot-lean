/-
Private general-degree Multibrot AL8.1. Full UNTRIMMED canonical
rectangle lifts through the genuine regular physical cover need
not project injectively. The true full holomorphic lift is nevertheless
well defined by its physical anchor; its restriction to the trimmed
embedded rectangle is exactly a single analytic sheet. This prevents
an unjustified whole-rectangle physical embedding assumption.
-/
module
public import GeneralMultibrot.ActualFineRectangleLifts

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFineRectangleLifts
noncomputable section
namespace GeneralMultibrot.ActualUntrimmedRectangleLift
set_option maxHeartbeats 1500000

/-- Genuine anchored holomorphic lift over a convex open domain.
Unlike the sheet census, no global injectivity of the target chart
is required. -/
theorem actual_full_analytic_cover_lift {A X Y:Set ℂ}{G k:ℂ→ℂ}
    (hAo:IsOpen A)(hAc:Convex ℝ A)(hX:IsOpen X)(hG:DifferentiableOn ℂ G X)
    (hGn:∀x∈X,deriv G x≠0)(hGM:MapsTo G X Y)(hCov:IsCoveringMap hGM.restrict)
    (hk:DifferentiableOn ℂ k A)(hkm:MapsTo k A Y){z₀ x₀:ℂ}(hz₀:z₀∈A)(hx₀:x₀∈X)(hEq:G x₀=k z₀):
    ∃L:ℂ→ℂ,DifferentiableOn ℂ L A∧MapsTo L A X∧(∀z∈A,G (L z)=k z)∧L z₀=x₀:=by
  let g:X→Y:=hGM.restrict
  let k':C(A,Y):=⟨fun z=>⟨k z.1,hkm z.2⟩,(hk.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2)).subtype_mk _⟩
  letI:ContractibleSpace A:=hAc.contractibleSpace ⟨z₀,hz₀⟩
  letI:LocallyPathConnectedSpace A:=hAo.locallyPathConnectedSpace
  obtain ⟨l,⟨hl₀,hl⟩,_⟩:=hCov.existsUnique_continuousMap_lifts k' ⟨z₀,hz₀⟩ ⟨x₀,hx₀⟩ (Subtype.ext hEq)
  classical
  let L:ℂ→ℂ:=fun z=>if hz:z∈A then (l ⟨z,hz⟩).1 else 0
  have hLc:ContinuousOn L A:=by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh:Continuous (fun z:A=>(l z).1):=continuous_subtype_val.comp l.continuous
    convert hh using 1
    funext z;simp [L,Set.domRestrict_apply]
  have hLm:MapsTo L A X:=fun z hz=>by simpa [L,hz] using (l ⟨z,hz⟩).2
  have hLrel:∀z∈A,G (L z)=k z:=by
    intro z hz
    have h:=congrArg Subtype.val (congrFun hl ⟨z,hz⟩)
    simpa [L,g,k',hz,Function.comp_apply,ContinuousMap.comp_apply] using h
  exact ⟨L,actual_regular_analytic_lift hAo hX hG hGn hk hLc hLm hLrel,hLm,hLrel,
    by simpa [L,hz₀] using congrArg (fun z:X=>z.1) hl₀⟩

/-- Two genuine physical lifts of the same target chart, once matched
at an interior anchor, agree throughout any connected restriction. -/
theorem actual_cover_lifts_eq_on_preconnected {A X Y:Set ℂ}{G k L M:ℂ→ℂ}
    (hA:IsPreconnected A)(hGM:MapsTo G X Y)(hCov:IsCoveringMap hGM.restrict)
    (hL:ContinuousOn L A)(hM:ContinuousOn M A)(hLm:MapsTo L A X)(hMm:MapsTo M A X)
    (hLrel:∀z∈A,G (L z)=k z)(hMrel:∀z∈A,G (M z)=k z){z₀:ℂ}(hz₀:z₀∈A)(hBase:L z₀=M z₀):
    EqOn L M A:=by
  letI:PreconnectedSpace A:=isPreconnected_iff_preconnectedSpace.mp hA
  let l:A→X:=hLm.restrict
  let m:A→X:=hMm.restrict
  have hl:Continuous l:=(continuousOn_iff_continuous_domRestrict.mp hL).subtype_mk _
  have hm:Continuous m:=(continuousOn_iff_continuous_domRestrict.mp hM).subtype_mk _
  have hComp:hGM.restrict∘l=hGM.restrict∘m:=funext fun z=>Subtype.ext ((hLrel z z.2).trans (hMrel z z.2).symm)
  have he:=hCov.eq_of_comp_eq hl hm hComp ⟨z₀,hz₀⟩ (Subtype.ext hBase)
  intro z hz
  exact congrArg (fun z:X=>z.1) (congrFun he ⟨z,hz⟩)

/-- The restriction of a full analytic lift to the genuine trim
must be precisely one of the actual complete analytic sheets.
The same global sheet is retained at every reentry of a path into
that trim. -/
theorem actual_full_lift_selected_trim_sheet {A Z X Y:Set ℂ}{G k L:ℂ→ℂ}
    (hZA:Z⊆A)(hZc:IsPreconnected Z)(hZn:Z.Nonempty)
    (hGM:MapsTo G X Y)(hCov:IsCoveringMap hGM.restrict)
    (hL:ContinuousOn L A)(hLm:MapsTo L A X)(hLrel:∀z∈A,G (L z)=k z)
    (hkI:InjOn k Z){m:ℕ}(Q:Fin m→ℂ→ℂ)
    (hQ:∀i,ContinuousOn (Q i) Z∧MapsTo (Q i) Z X∧∀z∈Z,G (Q i z)=k z)
    (hQF:(⋃i,Q i '' Z)=X∩G ⁻¹'(k '' Z)):
    ∃i:Fin m,EqOn L (Q i) Z:=by
  obtain ⟨z,hz⟩:=hZn
  have hLz:L z∈X∩G ⁻¹'(k '' Z):=⟨hLm (hZA hz),⟨z,hz,(hLrel z (hZA hz)).symm⟩⟩
  obtain ⟨i,u,hu,he⟩:=mem_iUnion.mp (hQF.symm ▸ hLz)
  have huz:u=z:=hkI hu hz (((hQ i).2.2 u hu).symm.trans ((congrArg G he).trans (hLrel z (hZA hz))))
  refine ⟨i,actual_cover_lifts_eq_on_preconnected hZc hGM hCov (hL.mono hZA) (hQ i).1 (hLm.mono_left hZA) (hQ i).2.1
    (fun v hv=>hLrel v (hZA hv)) (hQ i).2.2 hz ?_⟩
  exact (huz ▸ he).symm

end GeneralMultibrot.ActualUntrimmedRectangleLift
