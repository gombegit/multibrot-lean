/- Literal full-coordinate path in a genuine selected analytic
sheet has the actual compact source start label of that sheet.
Use whole proper return compact-fiber capture and the identical
full/trim chart. The source physical label is not inferred from
the returned target phase alone. This is what lets the first
other-star excursion be charged to the finite local palette.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALLiteralSheetEndPin
public import GeneralMultibrot.ActualALNoncornerOrientedSheetGain
public import GeneralMultibrot.CanonicalWideSimultaneous
public import GeneralMultibrot.ActualALWideSheetEndCensus
public import GeneralMultibrot.ActualRectangleSelectedPathEnd
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualFinePeripheralSheetCensus GeneralMultibrot.ActualFineRectangleEndCount
open GeneralMultibrot.ActualRectangleSelectedPathEnd
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALWideSheetMiddleLines
open GeneralMultibrot.ActualALWideSheetEndCensus GeneralMultibrot.ActualALGivenSheetEndCount
open GeneralMultibrot.ActualALSheetMetricAggregate GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualALNoncornerOrientedSheetGain GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALLiteralSheetEndPin
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {p m n e:ℕ}{Y X:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(Wset:Finset (Fin m))(hw:∀i:Wset,5<(M i.val).M.R.W)
variable {F:ℂ→ℂ}(B:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)
variable (Mid:∀i:Wset,MiddleLines (M i.val))
variable (K:Fin n→Set ℂ)(phase:Fin n→Fin p)
variable (E:SheetEndLabels a M Wset B Mid K phase)
variable (hK:∀i,IsCompact (K i))(hDis:Pairwise (Disjoint on K))
variable {Dₛ Dₜ:Set ℂ}(hDt:IsOpen Dₜ)(hX:X⊆Dₛ)
variable (FM:MapsTo F Dₛ Dₜ)(hProp:IsProperMap FM.restrict)

include hw hK hDis hDt hX FM hProp in
/-- If the canonical orientation is reversed, the literal original
start lies at the TOP of its chosen full rectangle. Reflect the
rectangle by W+Complex.I-z and the parameter by 1-t; true proper compact
fiber capture then identifies the actual upper sheet label. -/
theorem actual_sheet_label_of_literal_finish
    (i:Wset)(l:Fin e)(k:Fin n){Q:Set ℂ}(hQD:Q⊆Dₜ)
    (hN:N (a i.val).f=𝓝ˢ Q)
    (hPre:Dₛ∩F⁻¹'Q⊆⋃j,K j)
    {u g:ℝ→ℂ}(um:MapsTo u Ipar (Bx (M i.val).M.R.W))
    (hPath:∀t∈Ipar,g t=B.L i l (u t)){y:ℝ}(hy:y∈Ioo 0 (M i.val).M.R.W)
    (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I)))
    (hNear:∀O∈𝓝ˢ (K k),g⁻¹'O∈𝓝[<] (1:ℝ)):
    E.hi (i,l)=k:=by
  classical
  let W:ℝ:=(M i.val).M.R.W
  let K₂:=⋃j∈Finset.univ.filter (·≠k),K j
  have hK₂:IsCompact K₂:=(Finset.univ.filter (·≠k)).finite_toSet.isCompact_biUnion fun j _=>hK j
  have hSep:Disjoint (K k) K₂:=by
    refine disjoint_left.2 ?_
    intro z hz hOther
    obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.1 hOther
    exact disjoint_left.1 (hDis (Ne.symm (Finset.mem_filter.1 hj).2)) hz hzj
  have hPre':Dₛ∩F⁻¹'Q⊆K k∪K₂:=by
    intro z hz
    obtain ⟨j,hzj⟩:=mem_iUnion.1 (hPre hz)
    by_cases hj:j=k
    · exact Or.inl (hj ▸ hzj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,hj⟩,hzj⟩)
  let flip:ℂ→ℂ:=fun z=>(W:ℂ)+Complex.I-z
  have hf:Continuous flip:=by unfold flip;fun_prop
  have hFlip:MapsTo flip (Bx W) (Bx W):=by
    intro z hz
    simp only [Bx,Complex.mem_reProdIm,flip,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_add,add_zero]
    exact ⟨⟨sub_pos.mpr hz.1.2,sub_lt_self _ hz.1.1⟩,⟨sub_pos.mpr hz.2.2,sub_lt_self _ hz.2.1⟩⟩
  have hInv:∀z:ℂ,flip (flip z)=z:=by intro z;dsimp[flip];ring
  have hFlipR:∀r:ℝ,flip (r:ℂ)=((W-r:ℝ):ℂ)+Complex.I:=by intro r;dsimp [flip];push_cast;ring
  let q:=ActualALWideSheetAtlas.k a M Wset i∘flip
  let L:=B.L i l∘flip
  have hPoint:∀r∈Ioo 0 W,∀O∈𝓝ˢ Q,q⁻¹'O∈𝓝[Bx W] (r:ℂ):=by
    intro r hr O hO
    have hr':W-r∈Ioo 0 W:=⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    have hF:Tendsto flip (𝓝[Bx W] (r:ℂ)) (𝓝[Bx W] (((W-r:ℝ):ℂ)+Complex.I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · rw [←hFlipR]
        exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact hFlip hz
    exact hF (full_marked_physical_high (M i.val) hr' (hN.symm ▸ hO))
  let rev:ℝ→ℝ:=fun t=>1-t
  have hrm:MapsTo rev Ipar Ipar:=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hrL:Tendsto rev (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=approach_flip_zero
  let u':ℝ→ℂ:=flip∘u∘rev
  let g':ℝ→ℂ:=g∘rev
  have hu':MapsTo u' Ipar (Bx W):=hFlip.comp (um.comp hrm)
  have hg':∀t∈Ipar,g' t=L (u' t):=by
    intro t ht
    change g (rev t)=B.L i l (flip (flip (u (rev t))))
    rw [hInv,hPath _ (hrm ht)]
  have hu0:Tendsto u' (𝓝[>] (0:ℝ)) (𝓝 ((W-y:ℝ):ℂ)):=by
    have hL:=hf.continuousAt.tendsto.comp (h1.comp hrL)
    have he:flip ((y:ℂ)+Complex.I)=((W-y:ℝ):ℂ):=by dsimp[flip];push_cast;ring
    rwa [he] at hL
  have hNear':∀O∈𝓝ˢ (K k),g'⁻¹'O∈𝓝[>] (0:ℝ):=fun O hO=>hrL (hNear O hO)
  have hLow:=actual_selected_path_end hDt FM hProp hQD (hK k) hK₂ hSep hPre'
    ((B.fullLift i l).1.continuousOn.comp hf.continuousOn hFlip)
    (((B.fullLift i l).2.1.comp hFlip).mono_right hX)
    (fun z hz=>(B.fullLift i l).2.2.1 _ (hFlip hz)) hPoint hu' hg'
    (show W-y∈Ioo 0 W from ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩) hu0 hNear'
  let r:ℝ:=W/2
  have hr:r∈Ioo 0 W:=⟨by dsimp[r,W];linarith[hw i],by dsimp[r,W];linarith[hw i]⟩
  have hApp:approaches (K:=K k) (chosenVertical (B.Q i) (lc a M Wset B i) (Mid i).v₁ l):=by
    intro O hO
    obtain ⟨δ,hδ,hA⟩:=hLow r hr O hO
    refine ⟨δ,hδ,?_⟩
    intro t ht
    have hCoord:((Mid i).v₁ t:ℂ)=(r:ℂ)+((1-(t.1:ℝ):ℝ):ℂ)*Complex.I:=(Mid i).coord₁ t
    have he:(B.L i l) ((Mid i).v₁ t)=B.Q i l ((Mid i).v₁ t):=(B.fullLift i l).2.2.2 ((Mid i).v₁ t).2
    have hFlipC:flip ((r:ℂ)+((t.1:ℝ):ℂ)*Complex.I)=((Mid i).v₁ t:ℂ):=by
      rw[hCoord]
      dsimp[flip,r]
      push_cast
      ring
    change B.Q i l ((Mid i).v₁ t)∈O
    rw [←he,←hFlipC]
    exact hA _ ⟨t.2.1,ht⟩
  by_contra hn
  exact actual_compact_approaches_unique (hK (E.hi (i,l))) (hK k) (hDis hn) _
    (E.upperApproach (i,l)) hApp

end GeneralMultibrot.ActualALLiteralSheetEndPin
