/- Recovery reconstruction: actual closed physical lifted segment
endpoints determine upper enlarged-island marks. At the interior
proper open path, the radial target has its genuine corresponding
low end. Openness pins the physical component, not a symbolic sheet
number. The final escape end is the unique physical outer filter. -/
module
public import GeneralMultibrot.ActualALSewnLiteralUpperRep
public import GeneralMultibrot.ActualALSewnUpperMarkedEnds
public import GeneralMultibrot.ActualALRelativeLowerMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALUpperProperSegments hiding J
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualALSewnUpperLiteralEnds
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S₀:Type}[TopologicalSpace S₀](G:S₀→target R)(hG:IsCoveringMap G)
variable {X:Set S₀}
variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)(q:X→Z)
variable (γ:C(unitInterval,S₀))
variable (hγ:∀u:J,γ (toClosed u)∈X)
def properPart:J→X:=fun u=>⟨γ (toClosed u),hγ u⟩
theorem actual_proper_part_continuous:Continuous (properPart γ hγ):=
  (γ.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
variable (hLow:∀i x,q x∈O H L (some (phase i))→(x:S₀)∈islandRegion Q G i)
variable (hProper:IsProperMap q)

theorem actual_closed_contact_island(i:ZMod p)(u:unitInterval)
    (hTarget:(G (γ u):ℂ)∈closure (M.V i)):
    ∃I:Isl Q G,I.1=i∧γ u∈fineClosed Q G I:=by
  have hIn:γ u∈islandRegion Q G i:=Q.closedSub i (G (γ u)) hTarget
  exact ⟨islAt Q G i (γ u) hIn,rfl,mem_connectedComponentIn hIn,hTarget⟩

include hG in
theorem actual_upper_lower_mark_tail(I:Isl Q G)(hI:γ 0∈I.2.val)
    (hTail:∃r>0,∀u:J,(u:ℝ)<r→q (properPart γ hγ u)∈O H L (some (phase I.1))):
    ∃r>0,∀u:J,(u:ℝ)<r→properPart γ hγ u∈near Q G Subtype.val H L q (some I):=by
  obtain ⟨r,hr,hR⟩:=hTail
  have hOpen:=actual_island_component_open Q G hG I
  have hEv:∀ᶠ u:unitInterval in 𝓝 0,γ u∈I.2.val:=
    γ.continuous.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hI)
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.1 hEv
  refine ⟨min r ε,lt_min hr hε,fun u hu=>⟨hR u (hu.trans_le (min_le_left _ _)),hE ?_⟩⟩
  change dist (toClosed u) (0:unitInterval)<ε
  change dist (u:ℝ) 0<ε
  rw[Real.dist_eq,sub_zero,abs_of_pos u.property.1]
  exact hu.trans_le (min_le_right _ _)

include hG in
theorem actual_upper_high_mark_tail(I:Isl Q G)(hI:γ 1∈I.2.val)
    (hTail:∃r>0,∀u:J,1-r<(u:ℝ)→q (properPart γ hγ u)∈O H L (some (phase I.1))):
    ∃r>0,∀u:J,1-r<(u:ℝ)→properPart γ hγ u∈near Q G Subtype.val H L q (some I):=by
  obtain ⟨r,hr,hR⟩:=hTail
  have hOpen:=actual_island_component_open Q G hG I
  have hEv:∀ᶠ u:unitInterval in 𝓝 1,γ u∈I.2.val:=
    γ.continuous.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hI)
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.1 hEv
  refine ⟨min r ε,lt_min hr hε,fun u hu=>⟨hR u (by linarith[min_le_left r ε]),hE ?_⟩⟩
  change dist (toClosed u) (1:unitInterval)<ε
  change dist (u:ℝ) 1<ε
  rw[Real.dist_eq,abs_of_neg (sub_neg.2 u.property.2)]
  linarith[min_le_right r ε]

theorem actual_upper_outer_mark_tail
    (hTail:∃r>0,∀u:J,1-r<(u:ℝ)→q (properPart γ hγ u)∈O H L none):
    ∃r>0,∀u:J,1-r<(u:ℝ)→properPart γ hγ u∈near Q G Subtype.val H L q none:=hTail

end GeneralMultibrot.ActualALSewnUpperLiteralEnds
