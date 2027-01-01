/-  Remove the complete grand orbit of countably many actual early
return contact points. The complement is both forward and backward
invariant under the genuine unicritical polynomial, and conull.
Thus restriction of an a.e. return-invariant coefficient to this
domain does not lose a positive-measure line field. -/
module
public import GeneralMultibrot.PrimitiveMarkedContacts
public import GeneralMultibrot.ActualPrimitivePeriodicCoefficientSpread
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.PrimitiveMarkedContacts
namespace GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
set_option maxHeartbeats 3000000

def actualCountableContactGrandOrbit (d:ℕ)(a:ℂ)(A:Set ℂ):Set ℂ:=
  ⋃n:ℕ,((criticalIter d a)^[n]) ⁻¹' (⋃m:ℕ,((criticalIter d a)^[m]) '' A)

theorem actual_countable_contact_grand_orbit_countable {d:ℕ}(hd:2≤d){a:ℂ}{A:Set ℂ}
    (hA:A.Countable):(actualCountableContactGrandOrbit d a A).Countable:=by
  have hB:(⋃m:ℕ,((criticalIter d a)^[m]) '' A).Countable:=
    Set.countable_iUnion (fun m=>hA.image ((criticalIter d a)^[m]))
  unfold actualCountableContactGrandOrbit
  apply Set.countable_iUnion
  intro n
  let B:=⋃m:ℕ,((criticalIter d a)^[m]) '' A
  have he:((criticalIter d a)^[n]) ⁻¹' B=⋃w∈B,((criticalIter d a)^[n]) ⁻¹' {w}:=by
    ext z;simp
  rw[show (⋃m:ℕ,((criticalIter d a)^[m]) '' A)=B from rfl,he]
  exact hB.biUnion (fun w _=>(actual_iterate_finite_fiber hd a n w).countable)

theorem actual_countable_contact_grand_orbit_contains {d:ℕ}{a:ℂ}{A:Set ℂ}:
    A⊆actualCountableContactGrandOrbit d a A:=by
  intro z hz
  exact mem_iUnion.2 ⟨0,mem_iUnion.2 ⟨0,⟨z,hz,by simp⟩⟩⟩

theorem actual_countable_contact_grand_orbit_invariant {d:ℕ}{a:ℂ}{A:Set ℂ}(z:ℂ):
    criticalIter d a z∈actualCountableContactGrandOrbit d a A↔
      z∈actualCountableContactGrandOrbit d a A:=by
  let f:=criticalIter d a
  constructor
  · intro hz
    obtain ⟨n,hm⟩:=mem_iUnion.1 hz
    obtain ⟨m,w,hw,he⟩:=mem_iUnion.1 (show f^[n] (f z)∈⋃k:ℕ,(f^[k]) ''A from hm)
    refine mem_iUnion.2 ⟨n+1,mem_iUnion.2 ⟨m,w,hw,?_⟩⟩
    rw[iterate_succ_apply]
    exact he
  · intro hz
    obtain ⟨n,hm⟩:=mem_iUnion.1 hz
    obtain ⟨m,w,hw,he⟩:=mem_iUnion.1 (show f^[n] z∈⋃k:ℕ,(f^[k]) ''A from hm)
    refine mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨m+1,w,hw,?_⟩⟩
    calc
      f^[m+1] w=f (f^[m] w):=by rw[iterate_succ_apply']
      _=f (f^[n] z):=congrArg f he
      _=f^[n] (f z):=(iterate_succ_apply' f n z).symm.trans (iterate_succ_apply f n z)

theorem actual_countable_contact_grand_orbit_good_iterate {d:ℕ}{a:ℂ}{A:Set ℂ}(z:ℂ)(n:ℕ):
    (criticalIter d a)^[n] z∉actualCountableContactGrandOrbit d a A↔
      z∉actualCountableContactGrandOrbit d a A:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw[iterate_succ_apply',actual_countable_contact_grand_orbit_invariant,ih]

theorem actual_countable_contact_grand_orbit_conull {d:ℕ}(hd:2≤d){a:ℂ}{A:Set ℂ}(hA:A.Countable):
    ∀ᵐ z:ℂ,z∉actualCountableContactGrandOrbit d a A:=
  measure_eq_zero_iff_ae_notMem.1 ((actual_countable_contact_grand_orbit_countable hd hA).measure_zero volume)

end GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
