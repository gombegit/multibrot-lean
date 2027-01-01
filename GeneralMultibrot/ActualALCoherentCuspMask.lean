/- The finite, actual time-cusp removal on the SAME measured
rectangle labels. Every completed deep source path avoiding the
one finite union of physical images avoids ALL marked cusps at
every earlier sewn level. This covers endpoints and interior
without assuming local connectivity or measurable arbitrary
class selection.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentLeafTower
public import GeneralMultibrot.CanonicalActualCuspFreeLeaves

@[expose] public section
open Set Function Topology Complex Filter MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualNestedTimePieceGapTransport GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}(C:CoherentTimeTower G V A₀)

def timeCuspProjection {N:ℕ}(Z:Fin (N+1)→Set ℂ):Set ℂ:=
  ⋃t:Fin (N+1),(C.incAt 0 t.val (Nat.zero_le _)).G '' Z t

theorem timeCuspProjection_finite {N:ℕ}(Z:Fin (N+1)→Set ℂ)(hZ:∀t,(Z t).Finite):
    (timeCuspProjection C Z).Finite:=
  Set.finite_iUnion fun t=>(hZ t).image _

/-- Exact preservation of no-cusp throughout the earlier complete
lifts. No injectivity of the nonproper inclusions is used. -/
theorem actual_AL_all_time_cusp_free {N:ℕ}(Z:Fin (N+1)→Set ℂ)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈(C.A N).D)
    (β:C(I,ℂ))(hβ:∀t,β t=(C.incAt 0 N (Nat.zero_le N)).G (γ t))
    (hNo:∀t,β t∉timeCuspProjection C Z):
    ∀r:Fin (N+1),∀t:I,(C.incAt r.val N (by omega)).G (γ t)∉Z r:=by
  intro r t h
  apply hNo t
  apply mem_iUnion.mpr
  refine ⟨r,_,h,?_⟩
  change (C.incAt 0 r.val (Nat.zero_le r.val)).G
    ((C.incAt r.val N (by omega)).G (γ t))=β t
  rw [hβ]
  exact C.incAt_comp (Nat.zero_le r.val) (by omega:r.val≤N) (hγ t)

/-- One null exceptional set for actual canonical leaves at every
time, even if the prescribed finite projected cusp sets meet the
interior of some rectangle. The measured label family is unchanged. -/
theorem actual_AL_ae_all_time_target_cusp_free
    {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y (fun i=>𝓝ˢ (K i)) P h}{m:ℕ}{a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a)(hY:Bornology.IsBounded Y)(hK:∀i,IsCompact (K i))
    (hKY:∀i,Disjoint (K i) Y){N:ℕ}(Z:Fin (N+1)→Set ℂ)(hZ:∀t,(Z t).Finite):
    ∀ᵐ ell ∂lm D.X,ell∈Lv D.X∧
      ∃p∈K (a ell.1).e,∃q∈K (a ell.1).f,∃β:Path p q,
        (∀t∈Ioo (0:I) 1,β t=D.q ell.1 (linePt ell.2 (t:ℝ)))∧
        ∀t:I,β t∉timeCuspProjection C Z:=by
  simpa only [linePt] using D.actual_ae_completed_cusp_free_leaf hY hK hKY
    (timeCuspProjection_finite C Z hZ)

end GeneralMultibrot.ActualALMeasuredSelection
