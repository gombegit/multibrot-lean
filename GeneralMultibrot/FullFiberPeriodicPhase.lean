/-
Elementary actual periodic parameter phase to rational root-of-unity
bridge. The identical elementary argument in the released
ActualLimbRationalFiber is factored here into a small new private
module so the ordinary fiber work does not import the unrelated
unbounded-limb metric proof cone merely for this arithmetic fact.
-/
module
public import GeneralMultibrot.FullParameterFiber
public import GeneralMultibrot.UnramifiedRaySwitch

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch

namespace GeneralMultibrot.FullFiberPeriodicPhase

theorem periodic_landed_root_of_unity {d : ℕ} (hd : 2≤d)
    {E : ExteriorData d} {c u : ℂ} (h : PeriodicLanded E c u) :
    ∃ m : ℕ,0<m ∧ u^m=1 := by
  obtain ⟨hnorm,⟨n,hn,hpow⟩,_⟩:=h
  have hD:1<d^n:=one_lt_pow₀ (by omega) hn.ne'
  have hu:u≠0:=by intro he;rw [he,norm_zero] at hnorm;norm_num at hnorm
  refine ⟨d^n-1,by omega,?_⟩
  have he:=hpow
  rw [show d^n=(d^n-1)+1 by omega,pow_succ] at he
  exact mul_right_cancel₀ hu (he.trans (one_mul u).symm)

end GeneralMultibrot.FullFiberPeriodicPhase
