/-
Private GeneralMultibrot research development.
Physical local order of the actual iterate before completing one
critical center period; e=1 or d, never a hidden binary assumption.
-/
module
public import GeneralMultibrot.NonrecurrentRamification

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedCenterPartialOrder
theorem actual_iterate_order_before_center_period {d : ℕ} (hd : 2≤d)
    {c : ℂ} {p : ℕ} (hc : IsCenter d c p)
    (z : ℂ) (n : ℕ) (hn : n≤p) :
    analyticOrderAt (fun w=>orbitPoint d c w n-orbitPoint d c z n) z =
      if ∃ j < n,orbitPoint d c z j=0 then (d:ℕ∞) else 1 := by
  induction n with
  | zero=>
    simp only [orbitPoint_zero,Nat.not_lt_zero, false_and, not_false_eq_true, exists_false,if_false]
    exact analyticOrderAt_id_sub_const_self
  | succ n ih=>
    have ihn := ih (by omega)
    let F : ℂ → ℂ := fun w=>orbitPoint d c w n
    let H : ℂ → ℂ := fun w=>criticalIter d c w-criticalIter d c (F z)
    have hF : AnalyticAt ℂ F z := (differentiable_iterate d c n).analyticAt z
    have hH : AnalyticAt ℂ H (F z) := ((differentiable_criticalIter d c).analyticAt _).sub analyticAt_const
    have hcomp : (fun w=>orbitPoint d c w (n+1)-orbitPoint d c z (n+1))=H∘F := by
      funext w
      simp [H,F,orbitPoint_succ,criticalIter,Function.comp_def]
    rw [hcomp,hH.analyticOrderAt_comp hF,NonrecurrentRamification.one_step_order hd,show (fun w=>F w-F z)=
      (fun w=>orbitPoint d c w n-orbitPoint d c z n) from rfl,ihn]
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
        have hper : IsPeriodicPt (criticalIter d c) (n-j) 0 := he
        have hle := hper.minimalPeriod_le (by omega : 0<n-j)
        rw [hc.2] at hle
        omega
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


/-- Every actual marked point of a superattracting period-p cycle
passes through the critical point exactly once in one full return. -/
theorem actual_center_phase_full_order {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    analyticOrderAt (fun w=>orbitPoint d c w p-orbitPoint d c (orbitPoint d c 0 i) p)
      (orbitPoint d c 0 i)=(d:ℕ∞) := by
  rw [actual_iterate_order_before_center_period hd hc _ _ le_rfl]
  let j := if i%p=0 then 0 else p-i%p
  have hj : j<p := by
    unfold j
    split <;> have hp := hc.1 <;> omega
  have hjdiv : p∣j+i := by
    have hi := Nat.mod_add_div i p
    by_cases h : i%p=0
    · have he : p∣i := Nat.dvd_of_mod_eq_zero h
      simpa [j,h] using he
    · refine ⟨i/p+1,?_⟩
      have hm := Nat.mod_lt i hc.1
      simp only [j,h,if_false,Nat.mul_add,Nat.mul_one]
      omega
  have hperiod : IsPeriodicPt (criticalIter d c) (j+i) 0 := by
    apply Function.isPeriodicPt_iff_minimalPeriod_dvd.2
    rwa [hc.2]
  have hhit : orbitPoint d c (orbitPoint d c 0 i) j=0 := by rw [←orbitPoint_add];exact hperiod
  rw [if_pos ⟨j,hj,hhit⟩]

/-- Exact multiplicativity of physical local orders along a decomposed
return at a center, with product d and no assumed branching model. -/
theorem actual_center_phase_partial_order_product {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : IsCenter d c p) (i m : ℕ) (hm : m≤p) :
    let z := orbitPoint d c 0 i
    let w := orbitPoint d c z m
    analyticOrderAt (fun t=>orbitPoint d c t m-w) z *
      analyticOrderAt (fun t=>orbitPoint d c t (p-m)-orbitPoint d c w (p-m)) w=(d:ℕ∞) := by
  dsimp only
  let z := orbitPoint d c 0 i
  let F := fun t=>orbitPoint d c t m
  let G := fun t=>orbitPoint d c t (p-m)-orbitPoint d c (F z) (p-m)
  have hF : AnalyticAt ℂ F z := (differentiable_iterate d c m).analyticAt _
  have hG : AnalyticAt ℂ G (F z) := ((differentiable_iterate d c (p-m)).analyticAt _).sub analyticAt_const
  have he : G∘F=fun t=>orbitPoint d c t p-orbitPoint d c z p := by
    funext t
    unfold G F
    simp only [Function.comp_apply,←orbitPoint_add,Nat.sub_add_cancel hm]
  have hh := hG.analyticOrderAt_comp hF
  rw [he,actual_center_phase_full_order hd hc i] at hh
  change analyticOrderAt (fun t=>F t-F z) z*analyticOrderAt G (F z)=_
  exact (mul_comm _ _).trans hh.symm

end GeneralMultibrot.UnboundedCenterPartialOrder
