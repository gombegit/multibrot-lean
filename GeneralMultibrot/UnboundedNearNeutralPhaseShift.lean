/-
Private GeneralMultibrot research development.
Exact cyclic re-marking of an actual stationary-cycle differential.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralActualIdentity
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
noncomputable section
open Set Function Complex
namespace GeneralMultibrot.UnboundedNearNeutralPhaseShift
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector
set_option maxHeartbeats 1500000

theorem orbitPoint_shift_comm {d : ℕ} {c z : ℂ} (k i : ℕ) :
    orbitPoint d c (orbitPoint d c z k) i=orbitPoint d c z (k+i) := by
  rw [←orbitPoint_add,Nat.add_comm i k]

theorem poleCoeff_shift {d : ℕ} {c z a : ℂ} (k i : ℕ) :
    poleCoeff d c (orbitPoint d c z k) (poleCoeff d c z a k) i =
      poleCoeff d c z a (k+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [poleCoeff_succ,ih,orbitPoint_shift_comm,←Nat.add_assoc,poleCoeff_succ]

theorem orbitPoint_add_period {d p : ℕ} {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (i : ℕ) :
    orbitPoint d c z (p+i)=orbitPoint d c z i := by
  rw [Nat.add_comm p i,orbitPoint_add,hz.2]

theorem poleCoeff_add_period {d p : ℕ} {c z a : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (ha : poleCoeff d c z a p=a) (i : ℕ) :
    poleCoeff d c z a (p+i)=poleCoeff d c z a i := by
  rw [←poleCoeff_shift,hz.2,ha]

theorem sum_range_periodic_phase {p : ℕ} (g : ℕ→ℂ)
    (hg : ∀ i,g (p+i)=g i) (k : ℕ) :
    (∑ i∈Finset.range p,g (k+i))=∑ i∈Finset.range p,g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _=∑ i∈Finset.range p,g (k+(i+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        omega
      _=∑ i∈Finset.range p,g (k+i) :=
        sum_range_shift_eq p (fun i=>g (k+i)) (by
          rw [Nat.add_comm k p,hg,Nat.add_zero])
      _=_ := ih

theorem shifted_cycleQ {d p : ℕ} {c z a : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (ha : poleCoeff d c z a p=a) (k : ℕ) :
    cycleQ d p c (orbitPoint d c z k) (poleCoeff d c z a k)=cycleQ d p c z a := by
  funext w
  unfold cycleQ
  simp only [orbitPoint_shift_comm,poleCoeff_shift]
  apply sum_range_periodic_phase (fun i=>1/(w-orbitPoint d c z i)^2+poleCoeff d c z a i*(1/(w-orbitPoint d c z i)))
  intro i
  rw [orbitPoint_add_period hz,poleCoeff_add_period hz ha]

theorem shifted_residueSum {d p : ℕ} {c z a : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (ha : poleCoeff d c z a p=a) (k : ℕ) :
    (∑ i∈Finset.range p,poleCoeff d c (orbitPoint d c z k) (poleCoeff d c z a k) i)=
      ∑ i∈Finset.range p,poleCoeff d c z a i := by
  simp only [poleCoeff_shift]
  exact sum_range_periodic_phase (poleCoeff d c z a) (poleCoeff_add_period hz ha) k

/-- The genuine invariant differential data at every exact cycle
phase are the original differential with cyclically permuted
poles and coefficients. Nothing is assumed about the multiplier
derivative after changing the mark. -/
def shiftedInvariantCycleData {d p : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z) (k : ℕ) :
    InvariantCycleData d p c (orbitPoint d c z k) where
  initialCoeff := poleCoeff d c z A.initialCoeff k
  periodicCoeff := by
    rw [poleCoeff_shift,Nat.add_comm k p,poleCoeff_add_period hz.periodic A.periodicCoeff]
  residueSum := by
    rw [shifted_residueSum hz.periodic A.periodicCoeff,A.residueSum]
  momentSum := by
    simp only [orbitPoint_shift_comm,poleCoeff_shift]
    rw [sum_range_periodic_phase (fun i=>orbitPoint d c z i*poleCoeff d c z A.initialCoeff i)
      (fun i=>by rw [orbitPoint_add_period hz.periodic,poleCoeff_add_period hz.periodic A.periodicCoeff])]
    exact A.momentSum
  pushInvariant := by
    intro w hwc hw
    rw [shifted_cycleQ hz.periodic A.periodicCoeff]
    apply A.pushInvariant _ hwc
    intro i hi h
    let j := (i+p-k%p)%p
    have hj : j<p := Nat.mod_lt _ hz.1
    apply hw j hj
    rw [orbitPoint_shift_comm]
    have hmod : (k+j)%p=i := by
      have hk : k%p<p := Nat.mod_lt _ hz.1
      have hle : k%p ≤ i+p := by omega
      unfold j
      have hsum : k%p+(i+p-k%p)=i+p := by omega
      calc
        _=(k+(i+p-k%p))%p := Nat.add_mod_mod _ _ _
        _=(k%p+(i+p-k%p))%p := (Nat.mod_add_mod _ _ _).symm
        _=_ := by rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    rw [orbitPoint_mod_period hz.periodic (k+j),hmod]
    exact h

end GeneralMultibrot.UnboundedNearNeutralPhaseShift
