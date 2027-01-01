/-
Final analytic DL record adapter once the actual AL good-family
H4 physical split and actual fat/thin/spiral prefix registry have
been constructed. Only genuine actual earlier affine prefix and
actual middle-coordinate traversal are supplied. The series
metric path, retained lower width, and finite record gain are
derived using those same literal physical curves.
-/
module
public import GeneralMultibrot.ActualDLMeasuredRegistry
public import GeneralMultibrot.ActualDLSeriesRegistry
public import GeneralMultibrot.ActualDLVerifiedRecordGain

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Literal H4 two-scale path geometry: the earlier physical affine
prefix lies before a point outside the embedded middle core;
the same later subinterval traverses from base to roof in its
actual full marked rectangle coordinate. -/
structure ActualH4SeriesInput (B:ℝ)(L:ℂ→ℂ)(U:Set ℂ)
    (Γ:Set (Curve Ipar ℂ))(γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  curve:γ=smoothCurve g gd.continuousOn
  split:ℝ
  left:ℝ
  right:ℝ
  splitIn:split∈Ipar
  splitOut:g split∉U
  splitLe:split≤left
  midOrder:left<right
  midEnd:right≤1
  prefixLeft:ℝ
  prefixRight:ℝ
  prefixStart:0≤prefixLeft
  prefixOrder:prefixLeft<prefixRight
  prefixEnd:prefixRight≤split
  prefixDiff:DifferentiableOn ℝ (fun t:ℝ=>g (prefixLeft+t*(prefixRight-prefixLeft))) Ipar
  prefixMem: smoothCurve (fun t:ℝ=>g (prefixLeft+t*(prefixRight-prefixLeft))) prefixDiff.continuousOn∈Γ
  z:ℝ→ℂ
  zd:DifferentiableOn ℝ z Ipar
  zm:MapsTo z Ipar (Bx B)
  midRelation:∀t∈Ipar,g (left+t*(right-left))=L (z t)
  bottom:∀t>0,∃y∈Ipar,(z y).im<t
  top:∀t<1,∃y∈Ipar,t<(z y).im
  leftNear:∀t<2,∃y∈Ipar,t<(z y).re
  rightNear:∀t>B-2,∃y∈Ipar,(z y).re<t

/-- True series metric paths from the already proved physical
prefix registry and the actual literal H4 split. -/
theorem actual_H4_series_registry_paths {B:ℝ}(hB:5<B){L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {N:ℕ}(C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (Γ G:Set (Curve Ipar ℂ))
    (hPrior:∀γ∈Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ)
    (hH4:∀γ∈G,Nonempty (ActualH4SeriesInput B L U Γ γ)):
    ∀γ∈G,SeriesMetricPath (physicalPrefixRegistry C A) U Q (B-2) γ:=by
  intro γ hγ
  obtain ⟨P⟩:=hH4 γ hγ
  obtain ⟨δ,hδ,hSub⟩:=hPrior _ P.prefixMem
  have hEarlier:∃a' b':ℝ,0≤a'∧a'<b'∧b'≤P.split∧
      ∃ld:DifferentiableOn ℝ (fun t:ℝ=>P.g (a'+t*(b'-a'))) Ipar,
        ∃δ∈C∪⋃i,A i,Subcurve (smoothCurve (fun t:ℝ=>P.g (a'+t*(b'-a'))) ld.continuousOn) δ:=
    ⟨P.prefixLeft,P.prefixRight,P.prefixStart,P.prefixOrder,P.prefixEnd,P.prefixDiff,δ,hδ,hSub⟩
  exact P.curve.symm ▸ actual_prefix_registry_series_middle hB Ld H hCore C A P.gd
    P.splitIn P.splitOut P.splitLe P.midOrder P.midEnd hEarlier P.zd P.zm P.midRelation
    P.bottom P.top P.leftNear P.rightNear

/-- Final record geometry adapter from the actual retained AL
Lebesgue mass and same actual H4 split. No assumed lower curve
width or abstract record gain, no independent physical arc choices. -/
theorem actual_measured_H4_record_data {B M δ V:ℝ}(hB:5<B)
    {N Dmax m:ℕ}{L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {q₀:ℂ→ℂ}(qd:DifferentiableOn ℂ q₀ (Bx (B-2)))(qi:InjOn q₀ (Bx (B-2)))
    (T:Set ℝ)(hT:T⊆Ioo 0 (B-2))(hMeas:MeasurableSet T)
    (hMass:ENNReal.ofReal ((1-2*δ)*(B-2))≤volume T)
    {X:Set ℂ}(hX:IsOpen X){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J X)(Jn:∀z∈X,deriv J z≠0)
    (Γ G C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar X),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)))
    (hPrior:∀γ∈Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ)
    (hH4:∀γ∈G,Nonempty (ActualH4SeriesInput B L U Γ γ))
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1))):
    Nonempty (VerifiedRecordData (B-2) M δ N Dmax m V):=
  actual_measured_registry_record_data qd qi T hT hMeas hMass hX Jd Jn H G C A hLift
    (actual_H4_series_registry_paths hB Ld H hCore C A Γ G hPrior hH4) hA hC

end GeneralMultibrot.ActualDLRealAttachment
