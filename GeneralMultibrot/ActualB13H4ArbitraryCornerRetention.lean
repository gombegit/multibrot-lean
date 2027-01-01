/-  Actual corner pruning of an arbitrary retained transverse
set. Neither AL Good nor the chosen two-depth Ret need measurable
representatives. All mass estimates are outer-measure inequalities,
on the SAME labels; no measurable-subset selection is used. -/
module
public import GeneralMultibrot.ActualDLH4RetainedFamily
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
theorem actual_H4_arbitrary_corner_retention {W δ:ℝ}(hW:0<W)(hδ:0≤δ)(hδ1:δ<1)
    (hBudget:6≤δ*W)(T:Set ℝ)(hT:T⊆Ioo 0 W)
    (hMass:ENNReal.ofReal ((1-δ)*W)≤volume T)
    (A B:Set ℝ)(hA:volume A≤3)(hB:volume B≤3):
    ∃T':Set ℝ,T'⊆T∧Disjoint T' A∧Disjoint T' B∧
      ENNReal.ofReal ((1-2*δ)*W)≤volume T':=by
  let E:=toMeasurable volume A∪toMeasurable volume B
  let T':=T\E
  have hEm:MeasurableSet E:=(measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)
  have hE:volume E≤6:=by
    calc
      volume E≤volume (toMeasurable volume A)+volume (toMeasurable volume B):=measure_union_le _ _
      _=volume A+volume B:=by rw [measure_toMeasurable,measure_toMeasurable]
      _≤6:=(add_le_add hA hB).trans_eq (by norm_num : (3:ℝ≥0∞)+3=6)
  have hCover:T⊆T'∪E:=by intro x hx;by_cases he:x∈E;exact Or.inr he;exact Or.inl ⟨hx,he⟩
  have hM:volume T≤volume T'+volume E:=(measure_mono hCover).trans (measure_union_le _ _)
  have hTfin:volume T≠⊤:=ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hT)
  have hT'fin:volume T'≠⊤:=ne_top_of_le_ne_top hTfin (measure_mono sdiff_subset)
  have hEfin:volume E≠⊤:=ne_top_of_le_ne_top (by norm_num) hE
  have hMr:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT'fin,hEfin⟩) hM
  rw [ENNReal.toReal_add hT'fin hEfin] at hMr
  have hEr:(volume E).toReal≤6:=by simpa using ENNReal.toReal_mono (show (6:ℝ≥0∞)≠⊤ by norm_num) hE
  have hMass' := ENNReal.toReal_mono hTfin hMass
  rw [ENNReal.toReal_ofReal (by positivity)] at hMass'
  have hFinal:(1-2*δ)*W≤(volume T').toReal:=by nlinarith
  refine ⟨T',sdiff_subset,?_ ,?_ ,?_⟩
  · exact disjoint_left.mpr fun x hx ha=>hx.2 (Or.inl (subset_toMeasurable _ _ ha))
  · exact disjoint_left.mpr fun x hx hb=>hx.2 (Or.inr (subset_toMeasurable _ _ hb))
  · rw [←ENNReal.ofReal_toReal hT'fin]
    exact ENNReal.ofReal_le_ofReal hFinal


theorem actual_periodic_H4_arbitrary_retained_family {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q f:ℂ→ℂ}{D K:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)
    (qi:InjOn q (Bx (M.R.W-2))){T:Set ℝ}(hT:T⊆Ioo 0 (M.R.W-2))
    (G:∀x:T,PeriodicH4RawGap (HS:=HS) C M L K (x:ℝ))
    {δ:ℝ}(hδ:0≤δ)(hδ1:δ<1)(hBudget:6≤δ*(M.R.W-2))
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume T):
    ∃T':Set ℝ,∃hSub:T'⊆T,
      ENNReal.ofReal ((1-2*δ)*(M.R.W-2))≤volume T'∧
      ∃G':∀x:T',PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ),
        ∀x:T',let V:=G ⟨x,hSub x.2⟩
          (G' x).s=V.s∧(G' x).t=V.t∧(G' x).p=V.p∧(G' x).β=V.β:=by
  let A:Set ℝ:={x|∃hx:x∈T,M.lower (C.b ((G ⟨x,hx⟩).β.path 0).re)<2}
  let B:Set ℝ:={x|∃hx:x∈T,M.R.W-2<M.lower (C.b ((G ⟨x,hx⟩).β.path 0).re)}
  have hAT:A⊆T:=fun _ hx=>hx.choose
  have hBT:B⊆T:=fun _ hx=>hx.choose
  have hA:volume A≤3:=actual_periodic_H4_corner_bad_mass HS HT a b C E hSq M hW L qi hT G false A hAT
    (by intro x;simpa using x.2.choose_spec)
  have hB:volume B≤3:=actual_periodic_H4_corner_bad_mass HS HT a b C E hSq M hW L qi hT G true B hBT
    (by intro x;simpa using x.2.choose_spec)
  obtain ⟨T',hSub,hDA,hDB,hMass'⟩:=actual_H4_arbitrary_corner_retention
    (show 0<M.R.W-2 by linarith) hδ hδ1 hBudget T hT hMass A B hA hB
  have hLeft(x:T'):2≤M.lower (C.b ((G ⟨x,hSub x.2⟩).β.path 0).re):=by
    by_contra! hn
    exact disjoint_left.mp hDA x.2 ⟨hSub x.2,hn⟩
  have hRight(x:T'):M.lower (C.b ((G ⟨x,hSub x.2⟩).β.path 0).re)≤M.R.W-2:=by
    by_contra! hn
    exact disjoint_left.mp hDB x.2 ⟨hSub x.2,hn⟩
  let G':∀x:T',PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ):=fun x=>
    (G ⟨x,hSub x.2⟩).toGood (hLeft x) (hRight x)
  exact ⟨T',hSub,hMass',G',fun x=>⟨rfl,rfl,rfl,rfl⟩⟩


end GeneralMultibrot.ActualDLRealAttachment
