/- Literal full-coordinate path in a genuine selected analytic
sheet has the actual compact source start label of that sheet.
Use whole proper return compact-fiber capture and the identical
full/trim chart. The source physical label is not inferred from
the returned target phase alone. This is what lets the first
other-star excursion be charged to the finite local palette.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALNoncornerLiteralSheetGain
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
open GeneralMultibrot.ActualALNoncornerLiteralSheetGain GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALLiteralSheetEndPin
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- One genuine short-tail lift cannot approach two disjoint
compact fine holes. No Euclidean landing of the full curve
is required. -/
theorem actual_compact_approaches_unique {X K L:Set ℂ}
    (hK:IsCompact K)(hL:IsCompact L)(hDis:Disjoint K L)
    (v:ActualFinePeripheralSheetCensus.J→X)
    (h₀:approaches (K:=K) v)(h₁:approaches (K:=L) v):False:=by
  obtain ⟨O,V,hO,hV,hKO,hLV,hOV⟩:=normal_separation hK.isClosed hL.isClosed hDis
  obtain ⟨δ,hδ,hNear⟩:=h₀ O (hO.mem_nhdsSet.2 hKO)
  obtain ⟨ε,hε,hFar⟩:=h₁ V (hV.mem_nhdsSet.2 hLV)
  let r:=min (min δ ε) 1/2
  have hr:0<r:=half_pos (lt_min (lt_min hδ hε) one_pos)
  have hrδ:r<δ:=(half_lt_self (lt_min (lt_min hδ hε) one_pos)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hrε:r<ε:=(half_lt_self (lt_min (lt_min hδ hε) one_pos)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have hr1:r<1:=(half_lt_self (lt_min (lt_min hδ hε) one_pos)).trans_le (min_le_right _ _)
  let t:ActualFinePeripheralSheetCensus.J:=⟨⟨r,hr.le,hr1.le⟩,hr,hr1⟩
  exact disjoint_left.1 hOV (hNear t hrδ) (hFar t hrε)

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
theorem actual_sheet_label_of_literal_start
    (i:Wset)(l:Fin e)(k:Fin n){Q:Set ℂ}(hQD:Q⊆Dₜ)
    (hN:N (a i.val).e=𝓝ˢ Q)
    (hPre:Dₛ∩F⁻¹'Q⊆⋃j,K j)
    {u g:ℝ→ℂ}(um:MapsTo u Ipar (Bx (M i.val).M.R.W))
    (hPath:∀t∈Ipar,g t=B.L i l (u t)){x:ℝ}(hx:x∈Ioo 0 (M i.val).M.R.W)
    (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (hNear:∀O∈𝓝ˢ (K k),g⁻¹'O∈𝓝[>] (0:ℝ)):
    E.lo (i,l)=k:=by
  classical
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
  have hPoint:∀r∈Ioo 0 (M i.val).M.R.W,∀O∈𝓝ˢ Q,
      (ActualALWideSheetAtlas.k a M Wset i)⁻¹'O∈𝓝[Bx (M i.val).M.R.W] (r:ℂ):=by
    intro r hr O hO
    exact full_marked_physical_low (M i.val) hr (hN.symm ▸ hO)
  have hLow:=actual_selected_path_end hDt FM hProp hQD (hK k) hK₂ hSep hPre'
    (B.fullLift i l).1.continuousOn ((B.fullLift i l).2.1.mono_right hX)
    (B.fullLift i l).2.2.1 hPoint um hPath hx h0 hNear
  let r:ℝ:=(M i.val).M.R.W/2
  have hr:r∈Ioo 0 (M i.val).M.R.W:=⟨by dsimp[r];linarith[hw i],by dsimp[r];linarith[hw i]⟩
  have hApp:approaches (K:=K k) (chosenVertical (B.Q i) (lc a M Wset B i) (Mid i).v₀ l):=by
    intro O hO
    obtain ⟨δ,hδ,hA⟩:=hLow r hr O hO
    refine ⟨δ,hδ,?_⟩
    intro t ht
    have hCoord:((Mid i).v₀ t:ℂ)=(r:ℂ)+((t.1:ℝ):ℂ)*Complex.I:=(Mid i).coord₀ t
    have he:(B.L i l) ((Mid i).v₀ t)=B.Q i l ((Mid i).v₀ t):=(B.fullLift i l).2.2.2 ((Mid i).v₀ t).2
    change B.Q i l ((Mid i).v₀ t)∈O
    rw[←he,hCoord]
    exact hA _ ⟨t.2.1,ht⟩
  by_contra hn
  exact actual_compact_approaches_unique (hK (E.lo (i,l))) (hK k) (hDis hn) _
    (E.lowerApproach (i,l)) hApp

end GeneralMultibrot.ActualALLiteralSheetEndPin
