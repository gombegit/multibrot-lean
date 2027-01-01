/-
Private general-degree Multibrot AL S3. The exact physical homotopy
from a canonical rectangle leaf to a genuine marked star-disk arc
induces the actual bijection of complete analytic rectangle lifts
with physical inverse star components. Every inverse star component
contains exactly one lift of the chosen marked center. The bijection
is derived from coherent proper covering lift, not prescribed from
symbolic labels.
-/
module
public import GeneralMultibrot.ActualFineStarCoverSheets
public import GeneralMultibrot.ActualProperMarkedCoverHomotopy

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualFineRectangleLifts GeneralMultibrot.ActualFineStarCoverSheets
open GeneralMultibrot.ActualProperMarkedCoverHomotopy
noncomputable section
namespace GeneralMultibrot.ActualRectangleStarCorrespondence
set_option maxHeartbeats 1800000

/-- Exact one rectangle sheet per genuine marked star component,
using the actual proper path homotopy through the base complement.
A₀ is the true rectangle domain, A₁ the true Riemann chart of Δ.
The whole charts and all inverse connected components are produced. -/
theorem actual_rectangle_star_sheet_correspondence {A₀ A₁ X Y:Set ℂ}{G q₀ q₁:ℂ→ℂ}
    (hA₀:IsOpen A₀)(hC₀:Convex ℝ A₀)(hA₁:IsOpen A₁)(hC₁:Convex ℝ A₁)
    (hX:IsOpen X)(hG:DifferentiableOn ℂ G X)(hGn:∀x∈X,deriv G x≠0)
    (hGM:MapsTo G X Y)(hCov:IsCoveringMap hGM.restrict)
    (hq₀:DifferentiableOn ℂ q₀ A₀)(hM₀:MapsTo q₀ A₀ Y)(hI₀:InjOn q₀ A₀)
    (hq₁:DifferentiableOn ℂ q₁ A₁)(hM₁:MapsTo q₁ A₁ Y)(hI₁:InjOn q₁ A₁)
    {z₀:ℂ}(hz₀:z₀∈A₀){z₁:ℂ}(hz₁:z₁∈A₁){m:ℕ}
    (hCard:∀w∈Y,{z:ℂ|z∈X∧G z=w}.Finite∧{z:ℂ|z∈X∧G z=w}.ncard=m)
    (u:J→A₀)(v:J→A₁)(hu:Continuous u)(hv:Continuous v)
    (H:I×J→Y)(hH:IsProperMap H)
    (hH₀:∀t:J,(H (0,t):ℂ)=q₀ (u t))(hH₁:∀t:J,(H (1,t):ℂ)=q₁ (v t)):
    ∃ L₀ L₁:Fin m→ℂ→ℂ,
      (∀j,DifferentiableOn ℂ (L₀ j) A₀∧MapsTo (L₀ j) A₀ X∧InjOn (L₀ j) A₀∧∀z∈A₀,G (L₀ j z)=q₀ z)∧
      (∀i j,i≠j→Disjoint ((L₀ i) '' A₀) ((L₀ j) '' A₀))∧(⋃j,L₀ j '' A₀)=X∩G ⁻¹'(q₀ '' A₀)∧
      (∀j,DifferentiableOn ℂ (L₁ j) A₁∧MapsTo (L₁ j) A₁ X∧InjOn (L₁ j) A₁∧∀z∈A₁,G (L₁ j z)=q₁ z)∧
      (∀j,L₁ j '' A₁=connectedComponentIn (X∩G ⁻¹'(q₁ '' A₁)) (L₁ j z₁)∧
        ∀w∈L₁ j '' A₁,G w=q₁ z₁→w=L₁ j z₁)∧
      (∀w∈X∩G ⁻¹'(q₁ '' A₁),∃!j:Fin m,w∈L₁ j '' A₁)∧
      ∃ E:Fin m≃Fin m,∀i:Fin m,∃ K:I×J→X,IsProperMap K∧
        (∀s t,G (K (s,t))=(H (s,t):ℂ))∧(∀t:J,(K (0,t):ℂ)=L₀ i (u t))∧
        ∀t:J,(K (1,t):ℂ)=L₁ (E i) (v t):=by
  classical
  obtain ⟨L₀,hL₀,hD₀,hF₀⟩:=actual_complete_rectangle_sheet_family hA₀ hC₀ hX hG hGn hGM hCov hq₀ hM₀ hI₀ hz₀
    (hCard _ (hM₀ hz₀)).1 (hCard _ (hM₀ hz₀)).2
  obtain ⟨L₁,hL₁,hC₁',hF₁⟩:=actual_complete_marked_star_sheets hA₁ hC₁ hX hG hGn hGM hCov hq₁ hM₁ hI₁ hz₁
    (hCard _ (hM₁ hz₁)).1 (hCard _ (hM₁ hz₁)).2
  let g:X→Y:=hGM.restrict
  let α:Fin m→J→X:=fun j t=>⟨L₀ j (u t),(hL₀ j).2.1 (u t).2⟩
  let β:Fin m→J→X:=fun j t=>⟨L₁ j (v t),(hL₁ j).2.1 (v t).2⟩
  have hα(j:Fin m):Continuous (α j):=((hL₀ j).1.continuousOn.comp_continuous (continuous_subtype_val.comp hu)
    (fun t=>(u t).2)).subtype_mk _
  have hβ(j:Fin m):Continuous (β j):=((hL₁ j).1.continuousOn.comp_continuous (continuous_subtype_val.comp hv)
    (fun t=>(v t).2)).subtype_mk _
  have hInit(j:Fin m)(t:J):g (α j t)=H (0,t):=Subtype.ext
    (((hL₀ j).2.2.2 _ (u t).2).trans (hH₀ t).symm)
  have hFinal(j:Fin m)(t:J):g (β j t)=H (1,t):=Subtype.ext
    (((hL₁ j).2.2.2 _ (v t).2).trans (hH₁ t).symm)
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  have hαI:Injective (fun j=>α j t₀):=by
    intro i j he
    by_contra hn
    have hEq:=congrArg (fun z:X=>z.1) he
    exact disjoint_left.mp (hD₀ i j hn) (mem_image_of_mem _ (u t₀).2)
      ⟨u t₀,(u t₀).2,hEq.symm⟩
  have hβFull:∀x:X,g x=H (1,t₀)→∃j:Fin m,β j t₀=x:=by
    intro x hx
    have hGx:G x.1=q₁ (v t₀):=(congrArg (fun z:Y=>z.1) hx).trans (hH₁ t₀)
    have hxY:x.1∈X∩G ⁻¹'(q₁ '' A₁):=⟨x.2,⟨v t₀,(v t₀).2,hGx.symm⟩⟩
    obtain ⟨j,⟨z,hz,he⟩,_⟩:=hF₁ x.1 hxY
    have hz':z=v t₀:=hI₁ hz (v t₀).2 (((hL₁ j).2.2.2 z hz).symm.trans ((congrArg G he).trans hGx))
    exact ⟨j,Subtype.ext (show L₁ j (v t₀)=x.1 by rw [←hz'];exact he)⟩
  obtain ⟨E,hE⟩:=actual_proper_sheet_homotopy_equiv hCov hH α β hα hβ hInit hFinal hαI hβFull
  refine ⟨L₀,L₁,hL₀,hD₀,hF₀,hL₁,hC₁',hF₁,E,?_⟩
  intro i
  obtain ⟨K,hKP,hKRel,hK0,hK1⟩:=hE i
  exact ⟨K,hKP,fun s t=>congrArg (fun z:Y=>z.1) (hKRel s t),fun t=>congrArg (fun z:X=>z.1) (hK0 t),fun t=>congrArg (fun z:X=>z.1) (hK1 t)⟩

end GeneralMultibrot.ActualRectangleStarCorrespondence
