/- The selected original complete physical source curve itself
is the spiral-prefix record. Its original physical parameters
remain fixed; the actual entire old-strip lift and its upper
interior mixed contact provide the two labels. -/
module
public import GeneralMultibrot.ActualDLSpiralTranslatedSelection
public import GeneralMultibrot.ActualDLH4CommonRingPrefix
@[expose] public section
open Set Function Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 900000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_spiral_complete_prefix {U K T:Set ℂ}(A:RingCoordinates U K)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h){γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)
    (h0:P.g 0∈T)(h1:P.g 1∈T)
    {g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S A.h))
    (hPhys:∀t∈Ipar,A.P (g t)=P.g t){x y:ℝ}(hx:g 0=(x:ℂ))(hy:MixedContactLabel (T:=T) A RA y (g 1)):
    ∃Z:SpiralCompletedPrefix (T:=T) A RA γ,Z.g=g∧Z.Γ=P.g∧Z.x=x∧Z.y=y:=by
  have hInj:InjOn (A.P∘g) Ipar:=by
    intro u hu v hv he
    apply P.simple hu hv
    exact (hPhys _ hu).symm.trans (he.trans (hPhys _ hv))
  have hc:γ=smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm):=
    P.curve.trans (smoothCurve_eqOn (fun t ht=>(hPhys _ ht).symm))
  exact ⟨⟨g,gc,gd,gm,hInj,hc,P.g,P.continuous,fun t ht=>(hPhys _ ht).symm,h0,h1,x,y,Or.inl hx,hy⟩,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualDLRealAttachment
