/- Physical exterior angle loop is a genuine simple loop between two
distinct accesses, and its full normalized sheet gives bounded
logarithmic winding. The degree-independent path theorem is used. -/
module
public import GeneralMultibrot.ActualSimpleAccessTurn
public import GeneralMultibrot.ActualDynamicalRaySectors
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_physical_ray_loop_injective {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {α θ:ℝ}(h:α<θ)(h1:θ<α+1):
    InjOn (fun s=>physicalStrip hd c (actualRayLoopPotential s,actualRayLoopAngle α θ s))
      (Ioo (0:ℝ) 1):=by
  intro s hs s' hs' e
  obtain ⟨e1,j,hj⟩:=(physicalStrip_fibers hd hc (actualRayLoopPotential_mem hs).1
    (actualRayLoopPotential_mem hs').1).1 e
  have a1:=actualRayLoopAngle_mem h.le s
  have a2:=actualRayLoopAngle_mem h.le s'
  have hj0:j=0:=by
    have h2:(j:ℝ)<1:=by linarith[a1.1,a1.2,a2.1,a2.2]
    have h3:(-1:ℝ)<j:=by linarith[a1.1,a1.2,a2.1,a2.2]
    have h2':j<1:=by exact_mod_cast h2
    have h3':-1<j:=by exact_mod_cast h3
    omega
  rw[hj0,Int.cast_zero,add_zero] at hj
  rcases lt_trichotomy s s' with h4|h4|h4
  · exact (actualRayLoop_ne h h4 hj.symm e1).elim
  · exact h4
  · exact (actualRayLoop_ne h h4 hj e1.symm).elim

end GeneralMultibrot.ActualNormalizedFilledEnd
