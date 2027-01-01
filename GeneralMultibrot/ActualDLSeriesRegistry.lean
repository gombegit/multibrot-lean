/-
Physical prefix registry for the overlapping DL series law.
Members are actual smooth curves that overflow a selected marked
side or a nontrivial crossing. The real H4 gap parametrization
is fixed on the original completed lift, so no independently
chosen curves may be used for the suffix metric or prefix budget.
-/
module
public import GeneralMultibrot.ActualDLExactMiddleCore
public import GeneralMultibrot.ActualDLVerifiedRecordGain

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLExactMiddleCore
open GeneralMultibrot.ActualDLVerifiedRecordGain
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar" => Ioo (0:ℝ) 1

def physicalPrefixRegistry {N:ℕ}(C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ)):
    Set (Curve Ipar ℂ):={γ|∃δ∈C∪⋃i,A i,Subcurve γ δ}

/-- Registry membership from the already selected physical
subsegment, without assuming a separate homotopy or metric. -/
theorem actual_prefix_registry_series_middle {B:ℝ}(hB:5<B){L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {N:ℕ}(C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){s a b:ℝ}
    (hs:s∈Ipar)(hOut:g s∉U)(hsa:s≤a)(hab:a<b)(hb:b≤1)
    (hEarlier:∃a' b':ℝ,0≤a'∧a'<b'∧b'≤s∧
      ∃ld:DifferentiableOn ℝ (fun t:ℝ=>g (a'+t*(b'-a'))) Ipar,
        ∃δ∈C∪⋃i,A i,
          Subcurve (smoothCurve (fun t:ℝ=>g (a'+t*(b'-a'))) ld.continuousOn) δ)
    {u:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(um:MapsTo u Ipar (Bx B))
    (hRel:∀t∈Ipar,g (a+t*(b-a))=L (u t))
    (hbot:∀t>0,∃y∈Ipar,(u y).im<t)(htop:∀t<1,∃y∈Ipar,t<(u y).im)
    (hLend:∀t<2,∃y∈Ipar,t<(u y).re)(hRend:∀t>B-2,∃y∈Ipar,(u y).re<t):
    SeriesMetricPath (physicalPrefixRegistry C A) U Q (B-2) (smoothCurve g gd.continuousOn):=by
  obtain ⟨a',b',ha',hab',hb',ld,δ,hδ,hSub⟩:=hEarlier
  exact actual_series_path_from_full_middle hB Ld H hCore gd hs hOut hsa hab hb
    ⟨a',b',ha',hab',hb',ld,δ,hδ,hSub⟩ ud um hRel hbot htop hLend hRend

/-- The physical registry itself has the exact already-proved
side budgets and earlier-overflow upper bound. It feeds the
record gain only after every retained genuine lift supplies
its literal H4 split and physical side/crossing witness. -/
theorem actual_registry_record_data {R M δ V:ℝ}{N Dmax m:ℕ}
    {U:Set ℂ}{Q q:ℂ→ℂ}(H:PhysicalRect R U Q q)
    (G C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hMass:ENNReal.ofReal ((1-2*δ)*R)≤width volume G)
    (hPaths:∀γ∈G,SeriesMetricPath (physicalPrefixRegistry C A) U Q R γ)
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (GeneralMultibrot.ActualDLPhysicalSide.sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1))):
    Nonempty (VerifiedRecordData R M δ N Dmax m V):=
  ⟨⟨U,Q,q,H,physicalPrefixRegistry C A,G,hMass,hPaths,C,A,hA,hC,fun _ h=>h⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
