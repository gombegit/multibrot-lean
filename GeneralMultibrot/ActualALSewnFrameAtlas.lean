/- Recovery reconstruction: finite exact factor degree and numbered
real covering atlas for the same actual regular Galois frame.
The actual stabilizer cardinal is the repeated-sheet measure factor. -/
module
public import GeneralMultibrot.ActualALSewnFrameMeasure
public import GeneralMultibrot.ActualALSewnMeasuredUpperFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnFrameMeasure GeneralMultibrot.ActualPrimitivePhysicalFactorCover
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnFrameAtlas
set_option maxHeartbeats 2400000
variable {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
def facDegree:ℕ:=Nat.card (MulAction.stabilizer (monodromyGroup D.cover w) (u 0))
include D in
theorem actual_factor_finite(z:source R):(factor u⁻¹'{z}).Finite:=
  (actual_frame_projection_finite D w u (proj R z)).subset (fun v hv=>by
    change factor u v=z at hv
    change π v=proj R z
    rw[←projection_factor,hv])
theorem actual_factor_card(z:source R):Nat.card (factor u⁻¹'{z})=facDegree D w u:=by
  letI:PathConnectedSpace (source R):=isPathConnected_iff_pathConnectedSpace.1 D.sourcePath
  exact factor_degree D.cover u z
theorem actual_factor_card_product:
    facDegree D w u*Nat.card (Sheet w)=Nat.card (monodromyGroup D.cover w):=by
  letI:PathConnectedSpace (source R):=isPathConnected_iff_pathConnectedSpace.1 D.sourcePath
  rw[←actual_factor_card D w u (u 0).val]
  exact actual_factor_degree_product D.cover u (u 0).val

theorem actual_countable_factor_charts:
    ∃T:ℕ→Chart (factor u) (facDegree D w u),∀z:source R,∃k,z∈(T k).U:=by
  letI:Nonempty (source R):=⟨(u 0).val⟩
  exact countable_numbered_chart_cover (factor u) (facDegree D w u)
    (actual_frame_factor_cover D w u).2 (actual_factor_finite D w u) (actual_factor_card D w u)

end GeneralMultibrot.ActualALSewnFrameAtlas
