/- The genuine linked comparison calibrates every initial physical
center phase, not an arbitrary permutation. Resolve the actual
selected finite partition labels using compact-end uniqueness.
The same B.asrc and B.atgt physical phase indices are retained when
the measured arc family is rekeyed to the actual base partition. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
public import GeneralMultibrot.ActualPrimitiveCompactEndUniqueness
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveCompactEndUniqueness
namespace GeneralMultibrot.ActualPrimitiveBasePhaseCalibration
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q){p:ℕ}
variable (D E:Fin p→Set ℂ)
variable (eP:Fin p≃Fin (P.P 0).n)(eQ:Fin p≃Fin (Q.P 0).n)
variable (hD:∀i,(P.P 0).E (eP i)=D i)(hE:∀i,(Q.P 0).E (eQ i)=E i)
variable (hLink:∀i,EndTo (D i) (E i) (M.h 0))
include hD hE hLink in
theorem actual_base_phase_eq(i:Fin p):M.e 0 (eP i)=eQ i:=by
  by_contra hn
  have hF:EndTo ((P.P 0).E (eP i)) ((Q.P 0).E (M.e 0 (eP i))) (M.h 0):=M.endF 0 (eP i)
  have hL:EndTo ((P.P 0).E (eP i)) ((Q.P 0).E (eQ i)) (M.h 0):=by rw[hD,hE];exact hLink i
  exact actual_disjoint_compact_end_unique ((P.P 0).compact _) ((P.P 0).nonempty _)
    ((Q.P 0).compact _) ((Q.P 0).compact _) ((Q.P 0).disj hn) hF hL
include hD hE hLink in
theorem actual_base_phase_inverse(i:Fin p):(M.e 0).symm (eQ i)=eP i:=by
  rw[←actual_base_phase_eq M D E eP eQ hD hE hLink i,(M.e 0).symm_apply_apply]
include hD hE hLink in
theorem actual_base_center_phase(i:Fin p):(P.P 0).E ((M.e 0).symm (eQ i))=D i:=by
  rw[actual_base_phase_inverse M D E eP eQ hD hE hLink,hD]
end GeneralMultibrot.ActualPrimitiveBasePhaseCalibration
#print axioms GeneralMultibrot.ActualPrimitiveBasePhaseCalibration.actual_base_center_phase
