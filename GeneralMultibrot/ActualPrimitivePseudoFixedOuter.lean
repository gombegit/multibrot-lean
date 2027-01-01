/- Literal actual outer mark: only the ambient set is rewritten by
its exact equality. All QC and physical geometry proofs unchanged. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMarkedCover
@[expose] public section
noncomputable section
open Set Topology
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
namespace GeneralMultibrot.ActualPrimitivePseudoBaseSetup
set_option autoImplicit false
variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}

/-- Choose the identical physical ambient set as a definitional
outer mark, while retaining all genuine topological witnesses. -/
def outerFixed {M:PseudoMarked d p c φ}(O:Outer M)(U:Set ℂ)(hU:O.U=U):Outer M where
  β:=O.β
  qc:=O.qc
  U:=U
  Uopen:=hU ▸ O.Uopen
  Ubounded:=hU ▸ O.Ubounded
  Uconn:=hU ▸ O.Uconn
  Ufull:=hU ▸ O.Ufull
  inside:=fun i=>hU ▸ O.inside i

end GeneralMultibrot.ActualPrimitivePseudoBaseSetup
