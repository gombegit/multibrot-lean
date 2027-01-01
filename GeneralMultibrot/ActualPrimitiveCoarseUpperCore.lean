/- RECONSTRUCTED umbrella for actual core nesting and physical raw blocks. -/
module
public import GeneralMultibrot.ActualPrimitiveCoreNesting
public import GeneralMultibrot.ActualPrimitiveCoarseCoreLabels
public import GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
public import GeneralMultibrot.ActualPrimitiveAllRawBlocks
public import GeneralMultibrot.ActualPrimitivePhysicalDiagram
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
namespace GeneralMultibrot.ActualPrimitiveCoarseCoreLabels
def phaseCore {d p:ℕ}{c:ℂ}(R:MarkedReturnData d p c)(i:Fin p):Set ℂ:=
  (criticalIter d c)^[i.val] ''littleFill R.L
def outerCap (d:ℕ)(c:ℂ):Set ℂ:={z|greenPotential d c z<1}
end GeneralMultibrot.ActualPrimitiveCoarseCoreLabels
