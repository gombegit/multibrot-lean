module

public import GeneralMultibrot.MisiurewiczFilledInterior

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.NonrecurrentRamification

set_option maxHeartbeats 1000000

/-- The true local order of the actual unicritical map is d at zero,
and one at every other point. -/
theorem one_step_order {d : ℕ} (hd : 2≤d) (c z : ℂ) :
    analyticOrderAt (fun w=>criticalIter d c w-criticalIter d c z) z=
      if z=0 then (d:ℕ∞) else 1 := by
  by_cases hz : z=0
  · subst z
    rw [if_pos rfl]
    have he : (fun w : ℂ=>criticalIter d c w-criticalIter d c 0)=fun w=>w^d := by
      funext w
      unfold criticalIter
      rw [zero_pow (by omega : d≠0),zero_add,add_sub_cancel_right]
    rw [he,show (fun w : ℂ=>w^d)=(id:ℂ→ℂ)^d from rfl]
    simp [analyticOrderAt_pow analyticAt_id]
  · rw [if_neg hz]
    have han : AnalyticAt ℂ (criticalIter d c) z :=
      (differentiable_criticalIter d c).analyticAt z
    have hder : deriv (criticalIter d c) z≠0 := by
      rw [(hasDerivAt_criticalIter d c z).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hz)
    exact han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder

/-- If the critical point never returns to itself, every true iterate
can encounter it at most once along any finite orbit segment.
The actual local order of that iterate is therefore always 1 or d. -/
theorem actual_iterate_order_of_nonrecurrent_critical {d : ℕ} (hd : 2≤d)
    {c : ℂ} (h0 : ∀ k : ℕ,0 < k → orbitPoint d c 0 k≠0)
    (z : ℂ) (n : ℕ) :
    analyticOrderAt (fun w=>orbitPoint d c w n-orbitPoint d c z n) z =
      if ∃ j < n,orbitPoint d c z j=0 then (d:ℕ∞) else 1 := by
  induction n with
  | zero=>
    simp only [orbitPoint_zero,Nat.not_lt_zero, false_and, not_false_eq_true, exists_false,if_false]
    exact analyticOrderAt_id_sub_const_self
  | succ n ih=>
    let F : ℂ → ℂ := fun w=>orbitPoint d c w n
    let H : ℂ → ℂ := fun w=>criticalIter d c w-criticalIter d c (F z)
    have hF : AnalyticAt ℂ F z := (differentiable_iterate d c n).analyticAt z
    have hH : AnalyticAt ℂ H (F z) := ((differentiable_criticalIter d c).analyticAt _).sub analyticAt_const
    have hcomp : (fun w=>orbitPoint d c w (n+1)-orbitPoint d c z (n+1))=H∘F := by
      funext w
      simp [H,F,orbitPoint_succ,criticalIter,Function.comp_def]
    rw [hcomp,hH.analyticOrderAt_comp hF,one_step_order hd,show (fun w=>F w-F z)=
      (fun w=>orbitPoint d c w n-orbitPoint d c z n) from rfl,ih]
    change (if orbitPoint d c z n=0 then (d:ℕ∞) else 1)*
      (if ∃ j < n,orbitPoint d c z j=0 then (d:ℕ∞) else 1)=_
    by_cases hn : orbitPoint d c z n=0
    · have hno : ¬∃ j < n,orbitPoint d c z j=0 := by
        rintro ⟨j,hj,hj0⟩
        have he : orbitPoint d c 0 (n-j)=0 := by
          calc
            orbitPoint d c 0 (n-j)=orbitPoint d c (orbitPoint d c z j) (n-j) :=
              congrArg (fun v=>orbitPoint d c v (n-j)) hj0.symm
            _=orbitPoint d c z n := by rw [← orbitPoint_add,Nat.sub_add_cancel hj.le]
            _=0 := hn
        exact h0 _ (by omega) he
      rw [if_pos hn,if_neg hno,if_pos ⟨n,by omega,hn⟩,mul_one]
    · have he : (∃ j < n+1,orbitPoint d c z j=0)↔(∃ j < n,orbitPoint d c z j=0) := by
        constructor
        · rintro ⟨j,hj,he⟩
          have hne : j≠n := fun h=>hn (h ▸ he)
          exact ⟨j,by omega,he⟩
        · rintro ⟨j,hj,he⟩
          exact ⟨j,by omega,he⟩
      by_cases hpre : ∃ j < n,orbitPoint d c z j=0
      · rw [if_neg hn,one_mul,if_pos hpre,if_pos (he.mpr hpre)]
      · rw [if_neg hn,one_mul,if_neg hpre,if_neg (fun h=>hpre (he.mp h))]

end GeneralMultibrot.NonrecurrentRamification
