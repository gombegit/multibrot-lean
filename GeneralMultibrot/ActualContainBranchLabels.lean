/- Exact physical periodic-cycle labels and prefix collision exclusions instantiate the motion Branch interface. The finite cycle uses the genuine holomorphic anchored Z, not independent arbitrary root choices. -/
module
public import GeneralMultibrot.ActualContainRadialCarry
public import GeneralMultibrot.UnboundedMovingUnitCapLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingUnitCapLabels
namespace GeneralMultibrot.ActualContainRadialSteps
set_option maxHeartbeats 1100000

/-- Orbit labels on any actual analytic marked branch with the L41
finite critical-prefix injection. The number of allowed marks is n,
while the injection horizon is at least 2n. -/
theorem actual_branch_from_cycle_labels {d n N:ℕ}(hn:0<n)(hN:2*n≤N)
    {S:Set ℂ}{c Z:ℂ → ℂ}(hc:AnalyticOnNhd ℂ c S)(hZ:AnalyticOnNhd ℂ Z S)
    (hPer:∀μ∈S,ExactPeriodicPoint d (c μ) (Z μ) n)
    (hPrefix:∀μ∈S,μ≠0  →  InjOn (fun j:ℕ=>criticalOrbit d (c μ) j) (Iic N)):
    Branch d n S c (fun i:Fin n=>fun μ=>orbitPoint d (c μ) (Z μ) i.val):=by
  refine ⟨hc.differentiableOn,?_,?_,?_,?_,?_⟩
  · intro i
    exact (show AnalyticOnNhd ℂ (fun μ=>orbitPoint d (c μ) (Z μ) i.val) S from
      fun μ hμ=>(analyticAt_orbitPoint_joint d i.val (c μ,Z μ)).comp_of_eq ((hc μ hμ).prod (hZ μ hμ)) rfl).differentiableOn
  · intro μ hμ i;exact ((hPer μ hμ).periodic.iterate i.val).2
  · intro μ hμ i j he
    have hI:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d (c μ)) (x:=Z μ)
    rw [(hPer μ hμ).2] at hI
    exact Fin.ext (hI i.isLt j.isLt he)
  · intro μ hμ hμ0 i j he
    have hI:=hPrefix μ hμ hμ0
    have he':i.val+1=j.val+1:=hI (by have hi:=i.isLt;show i.val+1≤N;omega) (by have hj:=j.isLt;show j.val+1≤N;omega) he
    exact Fin.ext (by omega)
  · intro μ hμ hμ0 i j
    exact prefix_avoids_periodic hn ((hPer μ hμ).periodic.iterate j.val) (hPrefix μ hμ hμ0)
      (by have hi:=i.isLt;omega)

/-- The actual moving dividing vertex, fixed by the marked return,
is excluded from the whole necessary positive critical prefix. -/
lemma actual_vertex_avoids_prefix {d n l N:ℕ}(hn:0<n)(hN:(l+1)*n≤N)
    {c α:ℂ}(hα:PeriodicPointOfPeriod d c α n)
    (hPrefix:InjOn (fun j:ℕ=>criticalOrbit d c j) (Iic N)):
    ∀j:ℕ,0 < j  →  j ≤ l*n  →  α≠criticalOrbit d c j:=by
  intro j hj hjn
  exact (prefix_avoids_periodic hn hα hPrefix (by rw [Nat.succ_mul] at hN;omega)).symm

end GeneralMultibrot.ActualContainRadialSteps
