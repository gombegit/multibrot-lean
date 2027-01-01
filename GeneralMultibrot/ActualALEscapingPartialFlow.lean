/- Recovery reconstruction: actual holomorphic partial-lift
area/length Flow on any measurable set of escaping original
transverse labels. The same original coordinates and heights remain;
there is no rescaling by the maximal cut height and no global degree. -/
module
public import GeneralMultibrot.CanonicalActualPartialLiftFlow
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.HolomorphicImmersionArea
namespace GeneralMultibrot.ActualALEscapingPartialFlow
set_option maxHeartbeats 2100000
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
variable (A:∀i,MarkedInitialLift (X i) (q i) f D)
variable (hD:IsOpen D)
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable (hqD:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
variable {S₀:Set (Fin m×ℝ)}(hS:MeasurableSet S₀)

include hD hqI hqD hS in
theorem actual_escaping_unit_flow:
    ∃F:GeneralMultibrot.PrimitiveQuantitative.Flow ((lm X).comap (Subtype.val:S₀→Fin m×ℝ))
      (volume.restrict D) 1,
    (∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(A ℓ.val.1).Good→
      F.pos (ℓ,t)=(A ℓ.val.1).endpoint (linePt ℓ.val.2 t))∧
    (∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(A ℓ.val.1).Good→
      F.speed (ℓ,t)=‖deriv (A ℓ.val.1).endpoint (linePt ℓ.val.2 t)‖ₑ)∧
    ∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∉(A ℓ.val.1).Good→F.speed (ℓ,t)=0:=by
  have hId:DifferentiableOn ℂ (id:ℂ→ℂ) D:=differentiable_id.differentiableOn
  obtain ⟨F,hPos,hSp,hOut⟩:=actual_partial_rectangular_flow X q hD A hqI hqD hId
  have hArea:(volume.restrict D).withDensity (jacobianDensity (id:ℂ→ℂ))=volume.restrict D:=by
    have hJ:jacobianDensity (id:ℂ→ℂ)=1:=by
      funext z
      simp[jacobianDensity]
    rw[hJ,withDensity_one]
  let G:=flowOn F S₀ hS
  let F':GeneralMultibrot.PrimitiveQuantitative.Flow ((lm X).comap (Subtype.val:S₀→Fin m×ℝ))
      (volume.restrict D) 1:=
    ⟨G.pos,G.speed,G.pos_meas,G.speed_meas,fun B hB=>by simpa only[hArea] using G.area_le B hB⟩
  refine ⟨F',fun ℓ t ht=>hPos (ℓ.val,t) ht,fun ℓ t ht=>?_,fun ℓ t ht=>hOut (ℓ.val,t) ht⟩
  have he:=hSp (ℓ.val,t) ht
  simpa[F',G,flowOn] using he

include hS in
theorem actual_escaping_flow_measure:
    let μ:Measure S₀:=(lm X).comap Subtype.val
    IsFiniteMeasure μ∧(∀ℓ:S₀,μ {ℓ}=0)∧μ univ=lm X S₀:=by
  intro μ
  refine ⟨finite_comap hS,?_,?_⟩
  · intro ℓ
    change ((lm X).comap (Subtype.val:S₀→Fin m×ℝ)) {ℓ}=0
    rw[(MeasurableEmbedding.subtype_coe hS).comap_apply,image_singleton]
    exact lm_noatom ℓ.val
  · change ((lm X).comap (Subtype.val:S₀→Fin m×ℝ)) univ=_
    rw[(MeasurableEmbedding.subtype_coe hS).comap_apply,image_univ,Subtype.range_coe]
end GeneralMultibrot.ActualALEscapingPartialFlow
