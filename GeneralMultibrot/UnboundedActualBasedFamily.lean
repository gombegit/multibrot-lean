/-
Private GeneralMultibrot research development.
Canonical integer-periodic actual based inverse family at the finite
marked vertex cycle. Its full composition, identity and derivative
return relations follow from physical lift uniqueness.
-/
module
public import GeneralMultibrot.ActualBasedRayTransfer
public import GeneralMultibrot.UnboundedCenterGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualBasedFamily
open UnboundedActualCenterWind UnboundedCuspTheory
open ActualBasedRayTransfer
open UnboundedPunctureCharts (lift_eq)
open UnboundedCenterGeometry.Data (per_congr)
set_option maxHeartbeats 1300000

/-- Two true inverse lifts of the same physical projected iterate
agree on the actual disk if their marked bases coincide. -/
theorem actual_based_inverse_unique {d : ℕ} (hd : 2≤d) (c : ℂ) (m : ℕ)
    {P Q R S : ℂ→ℂ}
    (hP : Univ (centerMarks d c)ᶜ P) (hQ : Univ (centerMarks d c)ᶜ Q)
    (hR : DifferentiableOn ℂ R (ball 0 1)) (hS : DifferentiableOn ℂ S (ball 0 1))
    (hRm : MapsTo R (ball 0 1) (ball 0 1)) (hSm : MapsTo S (ball 0 1) (ball 0 1))
    (hR0 : R 0=0) (hS0 : S 0=0)
    (hRe : ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (R u))=Q u)
    (hSe : ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (S u))=Q u) :
    EqOn R S (ball (0:ℂ) 1) := by
  have hb : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hEq : ∀ z∈ball (0:ℂ) 1,P (R z)=P (S z) := by
    apply lift_eq (convex_ball (0:ℂ) 1).isPreconnected (q:=(criticalIter d c)^[m])
      (hP.diff.continuousOn.comp hR.continuousOn hRm)
      (hP.diff.continuousOn.comp hS.continuousOn hSm)
    · intro z hz
      apply local_iterate_inj_of_avoids_marks hd c m
      change (criticalIter d c)^[m] (P (R z))∉centerMarks d c
      rw [hRe z hz]
      exact hQ.maps hz
    · intro z hz
      change (criticalIter d c)^[m] (P (R z))=(criticalIter d c)^[m] (P (S z))
      rw [hRe z hz,hSe z hz]
    · exact hb
    · change P (R 0)=P (S 0)
      rw [hR0,hS0]
  exact hP.lift_unique hR hS hRm hEq hb (hR0.trans hS0.symm)

lemma based_orbit_base {d : ℕ} {c : ℂ} {P : ℤ→ℂ→ℂ}
    (hStep : ∀ i : ℤ,criticalIter d c (P i 0)=P (i+1) 0) (m : ℕ) (i : ℤ) :
    (criticalIter d c)^[m] (P (i-m) 0)=P i 0 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',show i-(m+1:ℕ)=i-1-m by push_cast;ring,ih (i-1),hStep]
    congr 2
    ring

/-- Every actual based cover repeats after the old period; choose
inverse lifts by integer residue, so periodicity is literal equality
of total maps, not just an equality on the disk. -/
theorem actual_based_inverse_family {d : ℕ} (hd : 2≤d) (c : ℂ) {p : ℕ} (hp : 0<p)
    {P : ℤ→ℂ→ℂ} (hP : ∀ i,Univ (centerMarks d c)ᶜ (P i))
    (hPer : ∀ i,P (i+p)=P i)
    (hStep : ∀ i : ℤ,criticalIter d c (P i 0)=P (i+1) 0) :
    ∃ R : ℤ→ℕ→ℂ→ℂ,
      (∀ i m,DifferentiableOn ℂ (R i m) (ball 0 1)) ∧
      (∀ i m,MapsTo (R i m) (ball 0 1) (ball 0 1)) ∧
      (∀ i,R (i+p)=R i) ∧
      (∀ i m,R i m 0=0) ∧
      (∀ i m,∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (i-m) (R i m u))=P i u) ∧
      (∀ i,∀ u∈ball (0:ℂ) 1,R i 0 u=u) ∧
      (∀ i (a b : ℕ),∀ u∈ball (0:ℂ) 1,R (i-a) b (R i a u)=R i (a+b) u) ∧
      ∀ i,deriv (R i p) 0*cycleMultiplier d c (P i 0) p=1 := by
  letI : CuspDegree := ⟨d,hd⟩
  have hExist : ∀ i : ℤ,∀ m : ℕ,∃ R : ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1) ∧
      MapsTo R (ball 0 1) (ball 0 1) ∧ R 0=0 ∧
      ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (i-m) (R u))=P i u :=
    fun i m=>actual_based_inverse_shift hd c m (hP (i-m)) (hP i) (based_orbit_base hStep m i)
  choose J hJd hJm hJ0 hJe using hExist
  let R := fun i : ℤ=>J (i%(p:ℤ))
  have hPMod : ∀ i : ℤ,P (i%p)=P i := by
    intro i
    exact per_congr hPer (i:=i) (j:=i%p) (by
      rw [←dvd_neg,neg_sub]
      exact Int.dvd_self_sub_emod)
  have hPSource : ∀ i : ℤ,∀ m : ℕ,P (i%p-m)=P (i-m) := by
    intro i m
    apply per_congr hPer (i:=i-m) (j:=i%p-m)
    rw [show i%p-(m:ℤ)-(i-m)=i%p-i by ring,←dvd_neg,neg_sub]
    exact Int.dvd_self_sub_emod
  have hRd : ∀ i m,DifferentiableOn ℂ (R i m) (ball 0 1) := fun i m=>hJd _ _
  have hRm : ∀ i m,MapsTo (R i m) (ball 0 1) (ball 0 1) := fun i m=>hJm _ _
  have hR0 : ∀ i m,R i m 0=0 := fun i m=>hJ0 _ _
  have hRp : ∀ i : ℤ,R (i+p)=R i := by
    intro i
    unfold R
    rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
  have hRe : ∀ i m,∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (i-m) (R i m u))=P i u := by
    intro i m u hu
    unfold R
    have hh:=hJe (i%p) m u hu
    rwa [hPMod,hPSource] at hh
  have hId : ∀ i,∀ u∈ball (0:ℂ) 1,R i 0 u=u := by
    intro i u hu
    have hh := actual_based_inverse_unique hd c 0 (hP (i-0)) (hP i)
      (hRd i 0) differentiableOn_id (hRm i 0) (mapsTo_id _) (hR0 i 0) rfl (hRe i 0)
      (by intro z hz;simp)
    exact hh hu
  have hComp : ∀ i (a b : ℕ),∀ u∈ball (0:ℂ) 1,R (i-a) b (R i a u)=R i (a+b) u := by
    intro i a b u hu
    have hIndex : i-(a+b:ℕ)=i-a-b := by push_cast;ring
    let L := R (i-a) b ∘ R i a
    have hL : DifferentiableOn ℂ L (ball 0 1) := (hRd _ _).comp (hRd _ _) (hRm _ _)
    have hLm : MapsTo L (ball 0 1) (ball 0 1) := (hRm _ _).comp (hRm _ _)
    have hL0 : L 0=0 := by unfold L;simp [hR0]
    have hLe : ∀ z∈ball (0:ℂ) 1,(criticalIter d c)^[a+b] (P (i-(a+b:ℕ)) (L z))=P i z := by
      intro z hz
      rw [hIndex,Function.iterate_add_apply,show L z=R (i-a) b (R i a z) from rfl,hRe _ _ _ (hRm _ _ hz),hRe _ _ _ hz]
    exact actual_based_inverse_unique hd c (a+b) (hP (i-(a+b:ℕ))) (hP i)
      hL (hRd i (a+b)) hLm (hRm _ _) hL0 (hR0 _ _) hLe (hRe _ _) hu
  refine ⟨R,hRd,hRm,hRp,hR0,hRe,hId,hComp,?_⟩
  intro i
  have hPi : P (i-p)=P i := per_congr hPer (i:=i) (j:=i-p) ⟨-1,by ring⟩
  have hE : ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[p] (P i (R i p u))=P i u := by
    intro u hu
    simpa [hPi] using hRe i p u hu
  let f := (criticalIter d c)^[p]
  have hRder := (hRd i p |>.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hPder := ((hP i).diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hPd : HasDerivAt (P i) (deriv (P i) 0) (R i p 0) := by rw [hR0];exact hPder
  have hfd := (hasDerivAt_orbitPoint d c (P i 0) p)
  have hF : HasDerivAt f (cycleMultiplier d c (P i 0) p) (P i (R i p 0)) := by rw [hR0];exact hfd
  have hD := (hF.comp 0 (hPd.comp 0 hRder)).congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with u hu using (hE u hu).symm)
  have hDer := hD.unique hPder
  have hPne := (hP i).deriv_ne (0:ℂ) (mem_ball_self one_pos)
  apply mul_left_cancel₀ hPne
  linear_combination hDer

end GeneralMultibrot.UnboundedActualBasedFamily
