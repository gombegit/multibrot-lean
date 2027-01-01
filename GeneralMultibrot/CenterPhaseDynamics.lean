/-
SPDX-License-Identifier: Apache-2.0
Coherent full marked chart family around every actual unicritical
center cycle, including exact degree-d critical first step.
-/
module
public import GeneralMultibrot.CenterPhaseCoherence

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinJordan
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseCoherence
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPhaseDynamics
noncomputable section
set_option maxHeartbeats 4000000

/-- Two continuous functions on a closed disk agreeing on the open disk
agree on the entire closure. No boundary injectivity is assumed. -/
theorem eqOn_closedBall_of_eqOn_ball {f g : ℂ→ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : EqOn f g (ball 0 1)) : EqOn f g (closedBall 0 1) := by
  intro x hx
  have hcl : x∈closure (ball (0:ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  letI : NeBot (𝓝[ball (0:ℂ) 1] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hs : ball (0:ℂ) 1∈𝓝[ball (0:ℂ) 1] x := self_mem_nhdsWithin
  have he : f=ᶠ[𝓝[ball (0:ℂ) 1] x] g := mem_of_superset hs h
  exact tendsto_nhds_unique ((hf x hx).mono ball_subset_closedBall) (((hg x hx).mono ball_subset_closedBall).congr' he.symm)

/-- Actual coherent closed-disk charts at finite cycle indices.
These are maps on the real physical Fatou closures, not a symbolic
cycle; the exact forward map is z^d at index zero and identity at all
remaining phase transitions. Index p identifies the critical phase. -/
structure MarkedPhaseFamily (d p : ℕ) (c : ℂ) where
  H : ℕ→ℂ→ℂ
  chart : ∀ j≤p,∃ C : ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[j] 0))
    ((criticalIter d c)^[j] 0),H j=C.H
  periodic : H p=H 0
  critical : ∀ u∈closedBall (0:ℂ) 1,criticalIter d c (H 0 u)=H 1 (u^d)
  step : ∀ j∈Ico 1 p,∀ u∈closedBall (0:ℂ) 1,criticalIter d c (H j u)=H (j+1) u

/-- Simultaneous exact degree-d physical phase chart family from the
verified internal center chart and noncritical backward sheet lift. -/
theorem actual_marked_phase_family {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    Nonempty (MarkedPhaseFamily d p c) := by
  classical
  let F := criticalIter d c
  have hp := hc.periodic.1
  have hPer : F^[p] 0=0 := hc.periodic.2
  have hExact : ∀ j,0<j→j<p→F^[j] 0≠0 := by
    intro j hj hjp he
    have hh := IsPeriodicPt.minimalPeriod_le hj (show IsPeriodicPt F j 0 from he)
    rw [hc.2] at hh
    exact not_le_of_gt hjp hh
  obtain ⟨B⟩ := actual_internal_center_chart hd hp hPer hExact
  obtain ⟨H0,hH0,hEq0,hB0,hJ0⟩ := actual_center_fatou_jordan hd hc B
  let C0 : ClosedPhaseChart (fatouComponent d c 0) 0 :=
    ⟨H0,hH0,B.holo.congr hEq0,B.bij.congr hEq0.symm,hB0,(hEq0 (mem_ball_self one_pos)).trans B.zero⟩
  obtain ⟨H,hHp,hHchart,hHstep⟩ := coherent_noncritical_charts hd hp hPer hExact C0
  let P := Function.update H 0 H0
  have hP0 : P 0=H0 := Function.update_self _ _ _
  have hPS : ∀ j>0,P j=H j := fun j hj=>Function.update_of_ne hj.ne' _ _
  have hPchart : ∀ j≤p,∃ C : ClosedPhaseChart (fatouComponent d c (F^[j] 0)) (F^[j] 0),P j=C.H := by
    intro j hj
    rcases eq_or_lt_of_le (Nat.zero_le j) with h|h
    · subst j;exact ⟨C0,hP0⟩
    · obtain ⟨C,hC⟩ := hHchart j ⟨h,hj⟩
      exact ⟨C,(hPS j h).trans hC⟩
  have hPper : P p=P 0 := (hPS p hp).trans (hHp.trans hP0.symm)
  have hPstep : ∀ j∈Ico 1 p,∀ u∈closedBall (0:ℂ) 1,F (P j u)=P (j+1) u := by
    intro j hj u hu
    rw [hPS j (zero_lt_one.trans_le hj.1),hPS (j+1) (by omega)]
    exact hHstep j hj u hu
  have hIter : ∀ n a : ℕ,0<a→a+n≤p→∀ u∈closedBall (0:ℂ) 1,F^[n] (P a u)=P (a+n) u := by
    intro n
    induction n with
    | zero => intro a _ _ u hu;simp
    | succ n ih =>
      intro a ha han u hu
      rw [iterate_succ_apply',ih a ha (by omega) u hu,hPstep (a+n) ⟨by omega,by omega⟩ u hu,show a+n+1=a+(n+1) by omega]
  have hRet : ∀ u∈ball (0:ℂ) 1,F^[p] (P 0 u)=P 0 (u^d) := by
    intro u hu
    have hu' : u^d∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
      (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu) (by omega))
    rw [hP0,hEq0 hu,hEq0 hu']
    exact B.equation u hu
  obtain ⟨C1,hC1⟩ := hPchart 1 hp
  have hCritical : EqOn (F∘P 0) (fun u=>P 1 (u^d)) (ball 0 1) := by
    intro u hu
    have hu' : u^d∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
      (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu) (by omega))
    have hQu : F (P 0 u)∈fatouComponent d c (F^[1] 0) := by
      have hmem : P 0 u∈fatouComponent d c 0 := by rw [hP0];exact C0.bijInner.mapsTo hu
      have he := mem_image_of_mem F hmem
      rw [image_fatouComponent hd (show (0:ℂ)∈interior (filledJuliaSet d c) from center_orbit_interior hd hp hPer 0)] at he
      simpa using he
    have hQv : P 1 (u^d)∈fatouComponent d c (F^[1] 0) := by rw [hC1];exact C1.bijInner.mapsTo hu'
    have h1 : F^[1] 0∈interior (filledJuliaSet d c) := center_orbit_interior hd hp hPer 1
    have hAvoid : ∀ i<p-1,0∉fatouComponent d c (F^[i] (F^[1] 0)) := by
      intro i hi
      rw [←iterate_add_apply]
      exact center_phase_noncritical hd hp hPer hExact (show 0 < i+1 by omega) (show i+1 < p by omega)
    apply (noncritical_iterates_bijOn hd h1 (p-1) hAvoid).injOn hQu hQv
    change F^[p-1] (F (P 0 u))=F^[p-1] (P 1 (u^d))
    rw [←iterate_succ_apply,show (p-1).succ=p by omega,hRet u hu,hIter (p-1) 1 one_pos (by omega) (u^d) (ball_subset_closedBall hu'),show 1+(p-1)=p by omega,hPper]
  have hFcont : Continuous F := by unfold F criticalIter;fun_prop
  have hPay : ContinuousOn (F∘P 0) (closedBall 0 1) := by rw [hP0];exact hFcont.comp_continuousOn hH0
  have hP1cont : ContinuousOn (P 1) (closedBall 0 1) := by rw [hC1];exact C1.cont
  have hArg : MapsTo (fun u : ℂ=>u^d) (closedBall 0 1) (closedBall 0 1) := by
    intro u hu
    rw [mem_closedBall_zero_iff,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hu)
  have hPay' : ContinuousOn (fun u=>P 1 (u^d)) (closedBall 0 1) := hP1cont.comp (by fun_prop : Continuous (fun u : ℂ=>u^d)).continuousOn hArg
  exact ⟨⟨P,hPchart,hPper,eqOn_closedBall_of_eqOn_ball hPay hPay' hCritical,hPstep⟩⟩

end
end GeneralMultibrot.CenterPhaseDynamics
