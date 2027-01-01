/-
Actual all-degree algebraic/dynamical parameter census before any
renormalization classification. All parabolic and repeating-critical
parameters form a countable exceptional set by genuine finite
polynomial/resultant loci. Hyperbolic parameters are genuine interior
points, and all remaining nonrepelling parameters have an actual
irrational neutral exact-period cycle. No assumed local connectivity.
-/
module
public import GeneralMultibrot.ContinuumBadSet
public import GeneralMultibrot.RepellingLandingMotion
public import GeneralMultibrot.NonrepellingClosure
public import GeneralMultibrot.ActualParameterBoettcher
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ContinuumBadSet GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.NonrepellingClosure
noncomputable section
namespace GeneralMultibrot.ActualParameterCensus
set_option maxHeartbeats 1600000

/-- A true multiplier-one periodic return (all parabolic multiplicities
included by passing to a repeated period). -/
def parabolicExceptional (d:ℕ):Set ℂ :=
  {c | ∃ p z,PeriodicPointOfPeriod d c z p ∧ cycleMultiplier d c z p=1}

/-- A true critical orbit repetition, including finite superattracting
centers and eventual strict preperiodicity. -/
def repeatingCriticalExceptional (d:ℕ):Set ℂ :=
  {c | ¬Function.Injective (criticalOrbit d c)}

def algebraicExceptional (d:ℕ):Set ℂ :=
  parabolicExceptional d ∪ repeatingCriticalExceptional d

/-- Genuine irrational neutral exact-period parameter class. -/
def IrrationalNeutral (d:ℕ) (c:ℂ):Prop :=
  ∃ p z,ExactPeriodicPoint d c z p ∧ ‖cycleMultiplier d c z p‖=1 ∧
    ∀ k:ℕ,0<k→(cycleMultiplier d c z p)^k≠1

theorem parabolicExceptional_countable {d:ℕ} (hd:2≤d) :
    (parabolicExceptional d).Countable := by
  refine (countable_iUnion fun n:ℕ=>(finite_parameters_of_period_multiplier hd (Nat.succ_pos n) 1).countable).mono ?_
  rintro c ⟨p,z,hP,hμ⟩
  refine mem_iUnion.2 ⟨p-1,?_⟩
  change ∃ z,PeriodicPointOfPeriod d c z (p-1+1) ∧ cycleMultiplier d c z (p-1+1)=1
  rw [show p-1+1=p by have := hP.1; omega]
  exact ⟨z,hP,hμ⟩

theorem repeatingCriticalExceptional_countable {d:ℕ} (hd:2≤d) :
    (repeatingCriticalExceptional d).Countable := by
  let S:ℕ×ℕ→Set ℂ:=fun p=>{c | criticalOrbit d c ((p.1+1)+(p.2+1))=criticalOrbit d c (p.1+1)}
  have hS:∀p,(S p).Countable:=fun p=>(finite_critical_orbit_repetition hd (Nat.succ_pos p.1) (Nat.succ_pos p.2)).countable
  refine (countable_iUnion hS).mono ?_
  intro c hc
  change ¬ Function.Injective (criticalOrbit d c) at hc
  unfold Function.Injective at hc
  push_neg at hc
  obtain ⟨i,j,he,hne⟩:=hc
  have hAux(a b:ℕ) (hab:a<b) (he:criticalOrbit d c a=criticalOrbit d c b):c∈⋃p,S p := by
    refine mem_iUnion.2 ⟨(a,b-a-1),?_⟩
    change criticalOrbit d c (a+1+(b-a-1+1))=criticalOrbit d c (a+1)
    rw [show a+1+(b-a-1+1)=b+1 by omega,criticalOrbit_succ,criticalOrbit_succ,he]
  rcases lt_or_gt_of_ne hne with h|h
  · exact hAux i j h he
  · exact hAux j i h he.symm

theorem algebraicExceptional_countable {d:ℕ} (hd:2≤d) :
    (algebraicExceptional d).Countable :=
  (parabolicExceptional_countable hd).union (repeatingCriticalExceptional_countable hd)

/-- Local connectivity at every actual attracting-cycle parameter, no
density of hyperbolicity or boundary regularity assumed. -/
theorem actual_hyperbolic_connectedNeighborhoods {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈hyperbolicLocus d) :
    ConnectedNeighborhoods (⟨c,attracting_mem_multibrotSet hd hc⟩:multibrotSet d) := by
  apply connectedNeighborhoods_of_relative_metric
  intro ε hε
  have hI:c∈interior (multibrotSet d) := attracting_mem_interior_multibrotSet hd hc
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1
    (inter_mem (isOpen_interior.mem_nhds hI) (ball_mem_nhds c hε))
  have hSub:ball c r⊆multibrotSet d := fun z hz=>interior_subset (hR hz).1
  refine ⟨ball c r,isOpen_ball,mem_ball_self hr,?_,fun z hz=>(hR hz.2).2⟩
  rw [inter_eq_right.2 hSub]
  exact (convex_ball c r).isPreconnected

/-- Actual exhaustive first parameter census. No arbitrary case
predicates: the only nonhyperbolic nonexceptional nonrepelling class
is the actual irrational neutral cycle class. -/
theorem actual_parameter_census {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) :
    c∈algebraicExceptional d ∨ c∈hyperbolicLocus d ∨ IrrationalNeutral d c ∨ c∈RepellingInfinite d := by
  by_cases hE:c∈algebraicExceptional d
  · exact Or.inl hE
  right
  by_cases hAtt:c∈hyperbolicLocus d
  · exact Or.inl hAtt
  right
  have hNoPar:c∉parabolicExceptional d := fun h=>hE (Or.inl h)
  have hInj:Function.Injective (criticalOrbit d c) := by
    by_contra he
    exact hE (Or.inr he)
  by_cases hRep:∀ z:ℂ,∀ n:ℕ,PeriodicPointOfPeriod d c z n→1<‖cycleMultiplier d c z n‖
  · exact Or.inr ⟨hc,hRep,hInj⟩
  left
  push_neg at hRep
  obtain ⟨z,n,hPer,hμ⟩:=hRep
  let p:=minimalPeriod (criticalIter d c) z
  have hP:ExactPeriodicPoint d c z p := periodicPoint_minimalPeriod hPer
  obtain ⟨k,hk⟩:=(show IsPeriodicPt (criticalIter d c) n z from hPer.2).minimalPeriod_dvd
  have hk0:k≠0 := by
    intro he
    exact hPer.1.ne' (by rwa [he,mul_zero] at hk)
  rw [show n=p*k from hk,cycleMultiplier_period_mul hP.periodic,norm_pow] at hμ
  have hPle:‖cycleMultiplier d c z p‖≤1 := by
    by_contra! hlarge
    exact (not_lt_of_ge hμ) (one_lt_pow₀ hlarge hk0)
  have hPge:1≤‖cycleMultiplier d c z p‖ := by
    by_contra! hs
    exact hAtt ⟨p,z,hP.periodic,hs⟩
  refine ⟨p,z,hP,le_antisymm hPle hPge,?_⟩
  intro j hj he
  apply hNoPar
  refine ⟨p*j,z,⟨Nat.mul_pos hP.1 hj,?_⟩,?_⟩
  · exact (show IsPeriodicPt (criticalIter d c) p z from hP.periodic.2).mul_const j
  · rw [cycleMultiplier_period_mul hP.periodic,he]

/-- A true repelling infinite-critical-orbit parameter is outside the
closures of every actual hyperbolic component. -/
theorem repellingInfinite_outside_hyperbolic_closures {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈RepellingInfinite d) :
    ¬ ∃ a∈hyperbolicLocus d,c∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
  intro he
  obtain ⟨p,z,hP,hμ⟩:=(nonrepelling_iff_in_hyperbolic_closure hd).mpr he
  exact (not_lt_of_ge hμ) (hc.2.1 z p hP)

/-- Actual all-degree global reduction: the hyperbolic class and the
countable exceptional algebraic class need no further pointwise LC
work. The precise remaining analytic inputs are local connectivity at
actual irrational neutral parameters and actual repelling infinite-orbit
parameters. -/
theorem actual_multibrot_lc_of_remaining_classes {d:ℕ} (hd:2≤d)
    (hNeutral:∀ c:multibrotSet d,IrrationalNeutral d c→ConnectedNeighborhoods c)
    (hRep:∀ c:multibrotSet d,(c:ℂ)∈RepellingInfinite d→ConnectedNeighborhoods c) :
    LocallyConnectedSpace (multibrotSet d) := by
  have hM: IsConnected (multibrotSet d) := (GeneralMultibrot.ActualParameterBoettcher.actual_parameter_chart_bij_and_connected d hd).2
  apply locallyConnected_of_countable_exceptions hM.isPreconnected (isCompact_multibrotSet_of_two_le hd)
    (algebraicExceptional_countable hd)
  intro c hE
  rcases actual_parameter_census hd c.2 with he|hAttr|hneu|hrep
  · exact (hE he).elim
  · exact actual_hyperbolic_connectedNeighborhoods hd hAttr
  · exact hNeutral c hneu
  · exact hRep c hrep

end GeneralMultibrot.ActualParameterCensus
