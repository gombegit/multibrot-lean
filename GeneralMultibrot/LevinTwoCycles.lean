/-
Actual uniqueness of every nonzero, non-parabolic nonrepelling cycle for the
unicritical degree-d family, via a weighted union of two Levin differentials.
Minimal periods are used throughout, not arbitrary iterate periods.
-/
module

public import GeneralMultibrot.LevinStrictGeneral

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot.Levin
open GeneralMultibrot.LevinFlux

/-- The actual finite cycle successor is a permutation of its phase labels. -/
theorem cycleNext_injective {d p : ℕ} {c z : ℂ} (hz : ExactPeriodicPoint d c z p) :
    Injective (cycleNext hz) := by
  intro i j he
  apply orbitPoint_fin_injective hz
  apply criticalIter_inj_on_periodicPoints (hz.periodic.iterate i) (hz.periodic.iterate j)
  rw [cycleNext_step hz i,cycleNext_step hz j,he]

/-- A complete logarithmic sum over all actual phase derivatives. -/
theorem cycle_factor_log_sum {d p : ℕ} {c z : ℂ} (hd : 2≤d)
    (hm : cycleMultiplier d c z p≠0) :
    ∑ i : Fin p,Real.log ‖factor d (orbitPoint d c z i)‖ =
      Real.log ‖cycleMultiplier d c z p‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>Real.log ‖factor d (orbitPoint d c z i)‖)]
  rw [← Real.log_prod (fun i hi=>norm_ne_zero_iff.mpr
    (factor_ne_zero hd (fun he=>hm ((cycleMultiplier_eq_zero_iff hd c z p).2
      ⟨i,Finset.mem_range.1 hi,he⟩))))]
  rw [cycleMultiplier,Complex.norm_prod]
  rfl

/-- Periodic Levin coefficients with nonzero total residue for every actual nonzero,
non-unit nonrepelling cycle. Strict transversality supplies the residue nonvanishing. -/
theorem exists_poleCoeff_nonzero_residue {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (hm1 : cycleMultiplier d c z p≠1) (hm : ‖cycleMultiplier d c z p‖≤1) :
    ∃ A : ℂ,poleCoeff d c z A p=A ∧
      (∑ i∈Finset.range p,poleCoeff d c z A i)≠0 := by
  obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hdc := nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hψ0 hψ hfix hm0 hm1 hm
  obtain ⟨A,hA⟩ := exists_periodic_poleCoeff hd c z hm0 hm1
  refine ⟨A,hA,?_⟩
  have hsum := poleCoeff_sum_eq_multiplier_logderiv hd (A:=A) hψ hfix (by rwa [hψ0]) (by rwa [hψ0])
  rw [hψ0] at hsum
  rw [hsum]
  exact div_ne_zero hdc hm0

/-- Two disjoint actual nonzero/non-unit nonrepelling exact cycles cannot coexist. -/
theorem no_two_disjoint_nonrepelling_nonparabolic_cycles {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmz1 : cycleMultiplier d c z p≠1)
    (hmy0 : cycleMultiplier d c y q≠0) (hmy1 : cycleMultiplier d c y q≠1)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1)
    (hdis : Disjoint (cyclePoleSet d p c z) (cyclePoleSet d q c y)) : False := by
  classical
  obtain ⟨A,hA,hRA⟩ := exists_poleCoeff_nonzero_residue hd hz hmz0 hmz1 hmz
  obtain ⟨B,hB,hRB⟩ := exists_poleCoeff_nonzero_residue hd hy hmy0 hmy1 hmy
  let Rz := ∑ i∈Finset.range p,poleCoeff d c z A i
  let Ry := ∑ i∈Finset.range q,poleCoeff d c y B i
  let b : Fin p ⊕ Fin q → ℂ := Sum.elim (fun i=>orbitPoint d c z i) (fun j=>orbitPoint d c y j)
  let a : Fin p ⊕ Fin q → ℂ := Sum.elim (fun i=>poleCoeff d c z A i) (fun j=>poleCoeff d c y B j)
  let β : Fin p ⊕ Fin q → ℂ := Sum.elim (fun _=>Ry) (fun _=>-Rz)
  have hbinj : Injective b := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (orbitPoint_fin_injective hz hij)
      | inr j => exact False.elim (Set.disjoint_left.1 hdis
          (show b (Sum.inl i)∈cyclePoleSet d p c z from ⟨i,rfl⟩)
          (show b (Sum.inl i)∈cyclePoleSet d q c y from ⟨j,hij.symm⟩))
    | inr i =>
      cases j with
      | inl j => exact False.elim (Set.disjoint_left.1 hdis
          (show b (Sum.inr i)∈cyclePoleSet d p c z from ⟨j,hij.symm⟩)
          (show b (Sum.inr i)∈cyclePoleSet d q c y from ⟨i,rfl⟩))
      | inr j => exact congrArg Sum.inr (orbitPoint_fin_injective hy hij)
  have hres : (∑ i,β i*a i)=0 := by
    rw [Fintype.sum_sum_type]
    simp only [β,a,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i : ℕ=>poleCoeff d c z A i),
      Fin.sum_univ_eq_sum_range (fun i : ℕ=>poleCoeff d c y B i)]
    change Ry*Rz+(-Rz)*Ry=0
    ring
  have hmomentz := poleCoeff_first_moment hd hz.periodic hmz0 hA
  have hmomenty := poleCoeff_first_moment hd hy.periodic hmy0 hB
  have hsumz : (∑ i : Fin p,(1+poleCoeff d c z A i*orbitPoint d c z i)) =
      (p:ℂ)+(∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z A i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1+poleCoeff d c z A i*orbitPoint d c z i)]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have hsumy : (∑ i : Fin q,(1+poleCoeff d c y B i*orbitPoint d c y i)) =
      (q:ℂ)+(∑ i∈Finset.range q,orbitPoint d c y i*poleCoeff d c y B i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1+poleCoeff d c y B i*orbitPoint d c y i)]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have hd1 : (d:ℂ)-1≠0 := by
    rw [← show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmoment : (∑ i,β i*(1+a i*b i))=0 := by
    apply mul_left_cancel₀ hd1
    rw [mul_zero] 
    rw [Fintype.sum_sum_type]
    simp only [β,a,b,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,← Finset.mul_sum,hsumz,hsumy]
    change ((d:ℂ)-1)*(Ry*((p:ℂ)+(∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z A i))+
      (-Rz)*((q:ℂ)+(∑ i∈Finset.range q,orbitPoint d c y i*poleCoeff d c y B i)))=0
    linear_combination Ry*hmomentz-Rz*hmomenty
  let D : FluxData (Fin p ⊕ Fin q) :=
    ⟨b,a,β,hbinj,hres,hmoment⟩
  let σ : Fin p ⊕ Fin q→Fin p ⊕ Fin q := Sum.elim (fun i=>Sum.inl (cycleNext hz i))
    (fun j=>Sum.inr (cycleNext hy j))
  have hσ : Injective σ := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (cycleNext_injective hz (Sum.inl.inj he))
      | inr j =>
          change Sum.inl (cycleNext hz i) = Sum.inr (cycleNext hy j) at he
          cases he
    | inr i =>
      cases j with
      | inl j =>
          change Sum.inr (cycleNext hy i) = Sum.inl (cycleNext hz j) at he
          cases he
      | inr j => exact congrArg Sum.inr (cycleNext_injective hy (Sum.inr.inj he))
  have hstep (i : Fin p ⊕ Fin q) : criticalIter d c (D.b i)=D.b (σ i) := by
    cases i with
    | inl i => exact cycleNext_step hz i
    | inr i => exact cycleNext_step hy i
  have hb0 (i : Fin p ⊕ Fin q) : D.b i≠0 := by
    cases i with
    | inl i => exact fun he=>hmz0 ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,i.isLt,he⟩)
    | inr i => exact fun he=>hmy0 ((cycleMultiplier_eq_zero_iff hd c y q).2 ⟨i,i.isLt,he⟩)
  have hQeq : D.Q = fun w=>Ry*cycleQ d p c z A w+(-Rz)*cycleQ d q c y B w := by
    funext w
    change (∑ i,β i*(1/(w-b i)^2+a i/(w-b i)))=_
    rw [Fintype.sum_sum_type]
    simp only [β,a,b,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1/(w-orbitPoint d c z i)^2+
        poleCoeff d c z A i/(w-orbitPoint d c z i)),cycleQ]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    · congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1/(w-orbitPoint d c y i)^2+
        poleCoeff d c y B i/(w-orbitPoint d c y i)),cycleQ]
      exact Finset.sum_congr rfl (fun i _=>by ring)
  have hInv (w : ℂ) (hwc : w≠c) (hwb : w∉range D.b) : push d c D.Q w=D.Q w := by
    have h1 (i : ℕ) (hi : i<p) : w≠orbitPoint d c z i := fun he=>hwb ⟨Sum.inl ⟨i,hi⟩,he.symm⟩
    have h2 (i : ℕ) (hi : i<q) : w≠orbitPoint d c y i := fun he=>hwb ⟨Sum.inr ⟨i,hi⟩,he.symm⟩
    rw [hQeq,push_add,push_const_mul,push_const_mul,
      push_cycleQ hd hz.periodic hmz0 hA hwc h1,push_cycleQ hd hy.periodic hmy0 hB hwc h2]
    change Ry*(cycleQ d p c z A w-Rz*(1/(w-c)))+
      (-Rz)*(cycleQ d q c y B w-Ry*(1/(w-c)))=_
    ring
  have hpositive := weighted_log_derivative_sum_strict_pos D hd hσ hstep hb0
    (Sum.inl ⟨0,hz.1⟩) hRB hInv
  have hcalc : (∑ i,‖D.β i‖*Real.log ‖factor d (D.b i)‖) =
      ‖Ry‖*Real.log ‖cycleMultiplier d c z p‖+‖Rz‖*Real.log ‖cycleMultiplier d c y q‖ := by
    change (∑ i,‖β i‖*Real.log ‖factor d (b i)‖)=_
    rw [Fintype.sum_sum_type]
    simp only [β,b,Sum.elim_inl,Sum.elim_inr,norm_neg]
    rw [← Finset.mul_sum,← Finset.mul_sum,cycle_factor_log_sum hd hmz0,cycle_factor_log_sum hd hmy0]
  rw [hcalc] at hpositive
  exact (not_lt_of_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (Real.log_nonpos (norm_nonneg _) hmz))
    (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (Real.log_nonpos (norm_nonneg _) hmy)))) hpositive

/-- There is at most one actual nonzero/non-unit nonrepelling cycle. In particular, its
minimal period cannot vary by choosing another phase of the cycle. -/
theorem nonrepelling_nonparabolic_cycles_same_orbit {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmz1 : cycleMultiplier d c z p≠1)
    (hmy0 : cycleMultiplier d c y q≠0) (hmy1 : cycleMultiplier d c y q≠1)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) :
    ∃ i : ℕ,orbitPoint d c z i=y := by
  have hn : ¬Disjoint (cyclePoleSet d p c z) (cyclePoleSet d q c y) :=
    no_two_disjoint_nonrepelling_nonparabolic_cycles hd hz hy hmz0 hmz1 hmy0 hmy1 hmz hmy
  obtain ⟨w,⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩ := Set.not_disjoint_iff_nonempty_inter.mp hn
  have hij : orbitPoint d c z i=orbitPoint d c y j := hi.trans hj.symm
  let k := q*(j.val+1)-j.val
  have hj' : j.val≤q*(j.val+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hy.1)
  have hk : k+j.val=q*(j.val+1) := Nat.sub_add_cancel hj'
  have hqa : (criticalIter d c)^[q] y=y := hy.periodic.2
  refine ⟨k+i.val,?_⟩
  calc
    orbitPoint d c z (k+i.val) = orbitPoint d c (orbitPoint d c z i) k := orbitPoint_add _ _ _ _ _
    _ = orbitPoint d c (orbitPoint d c y j) k := by rw [hij]
    _ = orbitPoint d c y (k+j.val) := (orbitPoint_add _ _ _ _ _).symm
    _ = orbitPoint d c y (q*(j.val+1)) := by rw [hk]
    _ = y := by simpa only [orbitPoint,Function.iterate_mul] using Function.iterate_fixed hqa (j.val+1)

theorem nonrepelling_nonparabolic_minimal_period_unique {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmz1 : cycleMultiplier d c z p≠1)
    (hmy0 : cycleMultiplier d c y q≠0) (hmy1 : cycleMultiplier d c y q≠1)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) : p=q := by
  obtain ⟨i,hi⟩ := nonrepelling_nonparabolic_cycles_same_orbit hd hz hy hmz0 hmz1 hmy0 hmy1 hmz hmy
  have hper : z∈periodicPts (criticalIter d c) := mk_mem_periodicPts hz.1 hz.periodic.2
  have h := minimalPeriod_apply_iterate hper i
  change minimalPeriod (criticalIter d c) (orbitPoint d c z i)=minimalPeriod (criticalIter d c) z at h
  rw [hi,hy.2,hz.2] at h
  exact h.symm

end GeneralMultibrot.Levin
