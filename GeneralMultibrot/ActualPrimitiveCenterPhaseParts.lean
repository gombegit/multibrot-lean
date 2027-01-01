/- Source-only exact center phase partition and marked phase
calibration. This supplies the phase-indexed mark_src field directly
from the actual coherent phase-end comparison. -/
module
public import GeneralMultibrot.ActualPrimitiveBasePhaseCalibration
public import GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
public import GeneralMultibrot.ActualPrimitiveCenterBeforeRefinement
public import GeneralMultibrot.CenterPrimitiveAccessExhaustion
public import GeneralMultibrot.CenterPrimitiveLevelHull
public import GeneralMultibrot.CenterPhaseJordan
@[expose] public section
noncomputable section
open Set Metric Function Topology
open GeneralMultibrot
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveConnector
open GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCenterBeforeRefinement
open GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
open GeneralMultibrot.ActualPrimitiveBasePhaseCalibration
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPrimitiveLevelExterior
namespace GeneralMultibrot.ActualPrimitiveCenterPhaseParts
variable {d p:ℕ}{c:ℂ}
theorem actual_center_phase_union: Kcenter d p c=phaseDisks d p c:=by
  ext z;constructor
  · intro hz
    obtain ⟨i,hi,hz⟩:=hz
    exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨i.val,i.isLt,hi⟩
variable (hd:2≤d)(hc:IsCenter d c p)(GC:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc GC in
theorem actual_center_phase_compact(i:Fin p):IsCompact (closure (U d c i)):=by
  obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc GC (compU hd hc i.val)
  rw[←hE]
  exact (isCompact_closedBall _ _).image E.continuous
include hd hc GC in
theorem actual_center_phase_connected(i:Fin p):IsPreconnected (closure (U d c i)):=by
  obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc GC (compU hd hc i.val)
  rw[←hE]
  exact (convex_closedBall (0:ℂ) 1).isPreconnected.image E E.continuous.continuousOn
include hd hc GC in
theorem actual_center_phase_nontrivial(i:Fin p):(closure (U d c i)).Nontrivial:=by
  obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc GC (compU hd hc i.val)
  rw[←hE]
  exact ⟨E 0,mem_image_of_mem _ (by norm_num),E 1,mem_image_of_mem _ (by norm_num),fun h=>zero_ne_one (E.injective h)⟩
include hd hc GC hDis in
def actual_center_parts:Parts (core (criticalIter d c) (Kcenter d p c) 0) where
  n:=p
  E:=fun i=>closure (U d c i)
  compact:=actual_center_phase_compact hd hc GC
  connected:=actual_center_phase_connected hd hc GC
  full:=fun i=>phase_full hd hc GC i.val
  nontriv:=actual_center_phase_nontrivial hd hc GC
  disj:=fun i j hij=>hDis i.val i.isLt j.val j.isLt (fun h=>hij (Fin.ext h))
  whole:=by
    rw [core,Function.iterate_zero,preimage_id,actual_center_phase_union]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact ⟨i.val,i.isLt,hi⟩
    · rintro ⟨i,hi,hz⟩
      exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩
variable {G:ℂ→ℂ}{L:Set ℂ}{P:PartTower (criticalIter d c) (Kcenter d p c)}{Q:PartTower G L}
variable (M:MarkedParts (criticalIter d c) G (Kcenter d p c) L P Q)
variable (Kphase:Fin p→Set ℂ)(e:Fin (Q.P 0).n≃Fin p)
variable (hE:∀i,(Q.P 0).E i=Kphase (e i))
variable (hLink:∀i:Fin p,EndTo (closure (U d c i.val)) (Kphase i) (M.h 0))
include hd hc GC hDis hE hLink in
theorem actual_center_base_phase(i:Fin p):
    (P.P 0).E ((M.e 0).symm (e.symm i))=closure (U d c i):=by
  obtain ⟨eP,hP⟩:=actual_part_relabel (P.P 0) (actual_center_parts hd hc GC hDis)
  have hp(k:Fin p):(P.P 0).E (eP.symm k)=closure (U d c k):=by
    let k':Fin (actual_center_parts hd hc GC hDis).n:=k
    have he':eP (eP.symm k')=k':=eP.apply_symm_apply k'
    exact (hP (eP.symm k')).trans (congrArg (actual_center_parts hd hc GC hDis).E he')
  have he(k:Fin p):(Q.P 0).E (e.symm k)=Kphase k:=by rw[hE,e.apply_symm_apply]
  exact actual_base_center_phase M (fun i=>closure (U d c i.val)) Kphase eP.symm e.symm hp he hLink i
end GeneralMultibrot.ActualPrimitiveCenterPhaseParts
