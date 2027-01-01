/-
Actual DL-bridge Lemma 1. Remove the two genuine corner-bad
families of the already marked essential middles; each costs at
most three units of transverse OUTER measure. Measurable hulls
produce a measurable retained set and preserve the originally
chosen physical prefix/middle data. No assumed measurability
of the combinatorial bad-label condition.
-/
module
public import GeneralMultibrot.ActualDLSelectedH4Family
public import GeneralMultibrot.ActualDLOuterVerticalWidth
public import GeneralMultibrot.ActualALFullRectangleCornerLoss

@[expose] public section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLOuterVerticalWidth
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualALFullRectangleCornerLoss
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Same genuine physical good-leaf class and earlier seed before
the actual two corner exclusions. -/
structure PeriodicH4RawGap {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HS:Sys Y N P h}{HT:Sys Y' N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b)
    {q f:ℂ→ℂ}{D:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)(K:Set ℂ)(x:ℝ) where
  hx:x∈Ioo 0 (M.R.W-2)
  s:ℝ
  t:ℝ
  hs:s∈Ipar
  st:s<t
  ht:t≤1
  p:ℂ
  hp:p∈K
  low:∃ε>0,∃r∈Ipar,∀x'∈Metric.ball x ε,∀v∈Ioc 0 r,linePt x' v∈L.L
  start:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p))
  split:targetLeaf q x s∉Y
  β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J
  middle:∀r∈Ioo (0:I) 1,P a.e (β.path r)=targetLeaf q x (s+(r:ℝ)*(t-s))

/-- The exact full periodic chart is a local holomorphic immersion
on the entire untrimmed rectangle, even off its embedded core. -/
theorem actual_periodic_H4_chart_regular {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b):
    DifferentiableOn ℂ (periodicH4FullChart C M) (Bx M.R.W)∧
      ∀z∈Bx M.R.W,deriv (periodicH4FullChart C M) z≠0:=by
  let g:=C.R∘M.R.Φ
  have gd:DifferentiableOn ℂ g (Bx M.R.W):=C.Rd.comp M.R.q.d M.R.q.m
  have gm:MapsTo g (Bx M.R.W) (S (h a.e)):=C.Rm.comp M.R.q.m
  have gi:InjOn g (Bx M.R.W):=by
    intro z hz w hw he
    have h:=congrArg C.T he
    change C.T (C.R (M.R.Φ z))=C.T (C.R (M.R.Φ w)) at h
    rw [C.TR _ (M.R.q.m hz),C.TR _ (M.R.q.m hw)] at h
    rw [←M.R.q.l _ hz,←M.R.q.l _ hw,h]
  have Ld:DifferentiableOn ℂ (periodicH4FullChart C M) (Bx M.R.W):=(HS.af _).diff.comp gd gm
  refine ⟨Ld,fun z hz=>?_⟩
  have hDer:=((HS.af _).diff.differentiableAt ((GeneralMultibrot.CanonicalQuadCore.isOpen_S _).mem_nhds (gm hz))).hasDerivAt.comp z
    (gd.differentiableAt ((isOpen_Bx _).mem_nhds hz)).hasDerivAt
  change deriv (P a.e∘g) z≠0
  rw [hDer.deriv]
  exact mul_ne_zero ((HS.af _).deriv_ne _ (gm hz)) (TauCeti.deriv_ne_zero_of_injOn gd (isOpen_Bx _) gi hz)

/-- Either one of the two actual corner-bad families has outer
transverse mass at most three. The physical middle, not the whole
leaf, supplies the analytic corner metric; exact affine overflow
transfers the bound to the original embedded vertical leaves. -/
theorem actual_periodic_H4_corner_bad_mass {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q f:ℂ→ℂ}{D K:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)
    (qi:InjOn q (Bx (M.R.W-2))){T:Set ℝ}(hT:T⊆Ioo 0 (M.R.W-2))
    (G:∀x:T,PeriodicH4RawGap (HS:=HS) C M L K (x:ℝ))
    (right:Bool)(B:Set ℝ)(hBT:B⊆T)
    (hBad:∀x:B,let g:=G ⟨x,hBT x.2⟩
      if right then M.R.W-2<M.lower (C.b (g.β.path 0).re) else M.lower (C.b (g.β.path 0).re)<2):
    volume B≤3:=by
  obtain ⟨Ld,Ln⟩:=actual_periodic_H4_chart_regular HS HT a b C M
  let GG:∀x:B,PeriodicH4RawGap (HS:=HS) C M L K (x:ℝ):=fun x=>G ⟨x,hBT x.2⟩
  let g: B→ℝ→ℂ:=fun x r=>targetLeaf q x ((GG x).s+r*((GG x).t-(GG x).s))
  have gd (x:B):DifferentiableOn ℝ (g x) Ipar:=actual_H4_leaf_interval_diff (targetLeaf_diff L (GG x).hx)
    (GG x).hs.1.le (GG x).st (GG x).ht
  let Γ:Set (Curve Ipar ℂ):=range fun x:B=>smoothCurve (g x) (gd x).continuousOn
  have hWΓ:width volume Γ≤3:=by
    apply actual_AL_physical_rectangle_one_corner_width hW Ld Ln right Γ
    rintro γ ⟨x,rfl⟩
    obtain ⟨z,zd,zm,hRel,zlo,y,zhi⟩:=actual_periodic_H4_middle_coordinate HS HT a b C E hSq M
      (gd x) (GG x).β (GG x).middle
    have hLow:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar:=Ioo_mem_nhdsGT one_pos
    have hHigh:∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar:=Ioo_mem_nhdsLT one_pos
    refine ⟨z,zd,zm,smoothCurve_eqOn hRel,?_,?_,?_⟩
    · intro t ht
      have he:=zlo.eventually ((isOpen_lt continuous_im continuous_const).mem_nhds
        (show (M.lower (C.b ((GG x).β.path 0).re):ℂ).im<t by simpa using ht))
      exact (hLow.and he).exists
    · intro t ht
      have he:=zhi.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds
        (show t<((M.upper y:ℂ)+Complex.I).im by simpa using ht))
      exact (hHigh.and he).exists
    · have hBad':if right then M.R.W-2<M.lower (C.b ((GG x).β.path 0).re) else
          M.lower (C.b ((GG x).β.path 0).re)<2:=hBad x
      cases right
      · simp only [Bool.false_eq_true,if_false] at hBad' ⊢
        intro t ht
        have he:=zlo.eventually ((isOpen_lt continuous_re continuous_const).mem_nhds
          (show (M.lower (C.b ((GG x).β.path 0).re):ℂ).re<t by simpa using hBad'.trans ht))
        exact (hLow.and he).exists
      · simp only [if_true] at hBad' ⊢
        intro t ht
        have he:=zlo.eventually ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show t<(M.lower (C.b ((GG x).β.path 0).re):ℂ).re by simpa using ht.trans hBad'))
        exact (hLow.and he).exists
  have hSub:∀γ∈leafFamily L.qdiff B (hBT.trans hT),∃r∈Γ,Subcurve γ r:=by
    rintro γ ⟨x,hx,hx',rfl⟩
    let x':B:=⟨x,hx⟩
    let s:ℝ:=(GG x').s
    let t:ℝ:=(GG x').t
    have hpos:0<t-s:=sub_pos.mpr (GG x').st
    have hm:MapsTo (fun r:ℝ=>s+r*(t-s)) Ipar Ipar:=by
      intro r hr
      exact ⟨by nlinarith [(GG x').hs.1,mul_pos hr.1 hpos],
        by nlinarith [(GG x').ht,mul_lt_mul_of_pos_right hr.2 hpos]⟩
    obtain ⟨dd,hOverflow⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
      (targetLeaf_diff L hx') hpos.ne' hm
    exact ⟨smoothCurve (g x') (gd x').continuousOn,⟨x',rfl⟩,hOverflow⟩
  have hBW:width volume (leafFamily L.qdiff B (hBT.trans hT))=volume B:=
    actual_smooth_leaf_outer_width L.qdiff qi B (hBT.trans hT)
  rw [←hBW]
  exact (actual_subcurve_family_mono hSub).trans hWΓ

/-- Exact measurable retained set after removing two arbitrary
corner-bad outer-measure families. The loss is at most 6, hence at
most δ times the original central width under the actual budget. -/
theorem actual_H4_measurable_corner_retention {W δ:ℝ}(hW:0<W)(hδ:0≤δ)(hδ1:δ<1)
    (hBudget:6≤δ*W)(T:Set ℝ)(hT:T⊆Ioo 0 W)(hTm:MeasurableSet T)
    (hMass:ENNReal.ofReal ((1-δ)*W)≤volume T)
    (A B:Set ℝ)(hA:volume A≤3)(hB:volume B≤3):
    ∃T':Set ℝ,MeasurableSet T'∧T'⊆T∧Disjoint T' A∧Disjoint T' B∧
      ENNReal.ofReal ((1-2*δ)*W)≤volume T':=by
  let E:=toMeasurable volume A∪toMeasurable volume B
  let T':=T\E
  have hEm:MeasurableSet E:=(measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)
  have hT'm:MeasurableSet T':=hTm.diff hEm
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
  refine ⟨T',hT'm,sdiff_subset,?_ ,?_ ,?_⟩
  · exact disjoint_left.mpr fun x hx ha=>hx.2 (Or.inl (subset_toMeasurable _ _ ha))
  · exact disjoint_left.mpr fun x hx hb=>hx.2 (Or.inr (subset_toMeasurable _ _ hb))
  · rw [←ENNReal.ofReal_toReal hT'fin]
    exact ENNReal.ofReal_le_ofReal hFinal

end GeneralMultibrot.ActualDLRealAttachment
