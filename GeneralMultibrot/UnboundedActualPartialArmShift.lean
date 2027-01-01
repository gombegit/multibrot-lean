/- Exact partial-period degree and based internal-arm inverse shift
from real coherent all-degree center phase charts. No formal phase
index or arm shift is assumed at intermediate returns. -/
module
public import GeneralMultibrot.ActualBasedRayTransfer
public import GeneralMultibrot.UnboundedActualRotatedBasedReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualBasedReturn
open GeneralMultibrot.ActualBasedRayTransfer
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.UnboundedActualPartialArmShift
set_option maxHeartbeats 2200000

lemma phase_tail {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c):
    ∀ (k j:ℕ),1≤j→j+k≤p→∀ u∈closedBall (0:ℂ) 1,
      (criticalIter d c)^[k] (G.H j u)=G.H (j+k) u:=by
  intro k
  induction k with
  | zero=>intro j _ _ u _;simp
  | succ k ih=>
    intro j hj hjp u hu
    rw [iterate_succ_apply',ih j hj (by omega) u hu]
    rw [G.step (j+k) ⟨by omega,by omega⟩ u hu]
    rfl

lemma phase_initial {d p:ℕ} {c:ℂ} (hd:2≤d) (G:MarkedPhaseFamily d p c)
    {k:ℕ} (hk:0<k) (hkp:k≤p) {u:ℂ} (hu:u∈closedBall (0:ℂ) 1):
    (criticalIter d c)^[k] (G.H 0 u)=G.H k (u^d):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hu':u^d∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.mpr (by
    rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hu))
  rw [iterate_succ_apply,G.critical u hu,phase_tail G m 1 le_rfl (by omega) _ hu']
  congr 2;omega

/-- The exact partial return exponent is d if and only if the
actual critical phase is crossed; with m≤p there is at most one crossing. -/
def partialExponent (d p j m:ℕ):ℕ:=
  if (0<m∧j=0)∨p<j+m then d else 1

theorem actual_partial_phase_power {d p:ℕ} {c:ℂ} (hd:2≤d) (hp:0<p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    (u:ℂ) (hu:u∈closedBall (0:ℂ) 1):
    (criticalIter d c)^[m] (G.H j u)=G.H ((j+m)%p) (u^(partialExponent d p j m)):=by
  by_cases hm0:m=0
  · subst m;simp [partialExponent,Nat.mod_eq_of_lt hj,not_lt.mpr hj.le]
  have hmPos:0<m:=Nat.pos_of_ne_zero hm0
  by_cases hj0:j=0
  · subst j
    rw [phase_initial hd G hmPos hm hu]
    simp only [partialExponent,hmPos,true_and,true_or,if_true,zero_add]
    rcases lt_or_eq_of_le hm with h|h
    · rw [Nat.mod_eq_of_lt h]
    · rw [h,Nat.mod_self,G.periodic]
  · have hjPos:1≤j:=by omega
    rcases le_or_gt (j+m) p with h|h
    · rw [phase_tail G m j hjPos h u hu]
      simp only [partialExponent,hj0,and_false,false_or,not_lt.mpr h,if_false,pow_one]
      rcases lt_or_eq_of_le h with h|h
      · rw [Nat.mod_eq_of_lt h]
      · rw [h,Nat.mod_self,G.periodic]
    · have hk:p-j≤m:=by omega
      obtain ⟨k,hk'⟩:=Nat.exists_eq_add_of_le hk
      have hk0:0<k:=by omega
      have hkp:k<p:=by omega
      have hemi:j+(p-j)=p:=by omega
      have hMod:(j+m)%p=k:=by
        rw [show j+m=p+k by omega,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_eq_of_lt hkp,Nat.mod_eq_of_lt hkp]
      have heq:(criticalIter d c)^[m] (G.H j u)=(criticalIter d c)^[k] ((criticalIter d c)^[p-j] (G.H j u)):=by
        rw [←iterate_add_apply];congr 1;omega
      rw [heq,phase_tail G (p-j) j hjPos hemi.le u hu,hemi,G.periodic]
      rw [phase_initial hd G hk0 hkp.le hu]
      rw [partialExponent,if_pos (Or.inr h),hMod]

/-- Actual based inverse shift and exact physical internal arm
rescaling for any partial return with specified source/target chart
marks. The equation holds on the full closed logarithmic half-plane. -/
theorem actual_partial_arm_inverse_shift {d p:ℕ} {c:ℂ} (hd:2≤d) (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    {P Q A B:ℂ→ℂ}
    (hP:Univ (centerMarks d c)ᶜ P) (hQ:Univ (centerMarks d c)ᶜ Q)
    (hP0:P 0=G.H j 1) (hQ0:Q 0=G.H ((j+m)%p) 1)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,P (A y)=G.H j (exp (-y))) (hA0:A 0=0)
    (hBc:ContinuousOn B H) (hBm:∀ y∈H,‖B y‖<1)
    (hBe:∀ y∈H,Q (B y)=G.H ((j+m)%p) (exp (-y))) (hB0:B 0=0):
    ∃ R:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1)∧MapsTo R (ball 0 1) (ball 0 1)∧R 0=0∧
      (∀ z∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (R z))=Q z)∧
      (∀ y∈H,R (B y)=A (y/(partialExponent d p j m:ℂ)))∧
      deriv ((criticalIter d c)^[m]) (P 0)*(deriv P 0*deriv R 0)=deriv Q 0:=by
  let e:=partialExponent d p j m
  have he:0<e:=by dsimp [e,partialExponent];split_ifs <;> omega
  have hbase:(criticalIter d c)^[m] (P 0)=Q 0:=by
    rw [hP0,hQ0,actual_partial_phase_power hd hc.periodic.1 G hj hm _ (by simp [mem_closedBall_zero_iff]),one_pow]
  obtain ⟨R,hRd,hRm,hR0,hRe⟩:=actual_based_inverse_shift hd c m hP hQ hbase
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hydiv:MapsTo (fun y:ℂ=>y/(e:ℂ)) H H:=fun y hy=>by
    change 0≤(y/(e:ℂ)).re
    rw [div_natCast_re];exact div_nonneg hy heR.le
  have hF:∀ y∈H,(criticalIter d c)^[m] (P (A (y/(e:ℂ))))=Q (B y):=by
    intro y hy
    rw [hAe _ (hydiv hy),hBe _ hy]
    rw [actual_partial_phase_power hd hc.periodic.1 G hj hm _ (mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le (hydiv hy)).2)]
    change G.H ((j+m)%p) ((exp (-(y/(e:ℂ))))^e)=G.H ((j+m)%p) (exp (-y))
    rw [←exp_nat_mul]
    congr 2
    field_simp [Nat.cast_ne_zero.mpr he.ne']
  let f:= (criticalIter d c)^[m]
  have hRA:∀ y∈H,‖R (B y)‖<1:=fun y hy=>mem_ball1.mp (hRm (mem_ball1.mpr (hBm _ hy)))
  have hC1:ContinuousOn (fun y=>R (B y)) H:=hRd.continuousOn.comp hBc (fun y hy=>mem_ball1.mpr (hBm _ hy))
  have hC2:ContinuousOn (fun y=>A (y/(e:ℂ))) H:=hAc.comp (by fun_prop) hydiv
  have hbaseEq:R (B 0)=A (0/(e:ℂ)):=by rw [hB0,hR0,zero_div,hA0]
  have hPhysical:∀ y∈H,P (R (B y))=P (A (y/(e:ℂ))):=
    lift_eq Hconvex.isPreconnected (q:=f)
      (hP.diff.continuousOn.comp hC1 (fun y hy=>mem_ball1.mpr (hRA _ hy)))
      (hP.diff.continuousOn.comp hC2 (fun y hy=>mem_ball1.mpr (hAm _ (hydiv hy))))
      (fun y hy=>local_iterate_inj_of_avoids_marks hd c m (by
        change (criticalIter d c)^[m] (P (R (B y)))∉centerMarks d c
        rw [hRe _ (mem_ball1.mpr (hBm _ hy))]
        exact hQ.maps (mem_ball1.mpr (hBm _ hy))))
      (fun y hy=>by
        change (criticalIter d c)^[m] (P (R (B y)))=(criticalIter d c)^[m] (P (A (y/(e:ℂ))))
        rw [hRe _ (mem_ball1.mpr (hBm _ hy)),hF y hy])
      wire_zero (congrArg P hbaseEq)
  have hEq:=lift_eq Hconvex.isPreconnected (q:=P) hC1 hC2
    (fun y hy=>hP.inj_near (hRA y hy)) hPhysical wire_zero hbaseEq
  have h1:HasDerivAt R (deriv R 0) 0:=(hRd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h2:HasDerivAt P (deriv P 0) (R 0):=by rw [hR0];exact (hP.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h3:HasDerivAt f (deriv f (P 0)) (P (R 0)):=by
    rw [hR0]
    exact ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c m).differentiableAt).hasDerivAt
  have hD:=h3.comp 0 (h2.comp 0 h1)
  have hD':HasDerivAt Q (deriv f (P 0)*(deriv P 0*deriv R 0)) 0:=hD.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with u hu using (hRe u hu).symm)
  exact ⟨R,hRd,hRm,hR0,hRe,hEq,hD'.unique (hQ.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt⟩

end GeneralMultibrot.UnboundedActualPartialArmShift
