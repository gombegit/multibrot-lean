/-
Full actual uniqueness obstruction for nonzero nonrepelling cycles,
including genuine multiplier-one parabolic cycles, in arbitrary unicritical degree.
-/
module

public import GeneralMultibrot.LevinParabolic

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot.LevinMixed
open GeneralMultibrot.Levin GeneralMultibrot.LevinMixedFlux

structure CycleWeights (d p : ℕ) (c z : ℂ) where
  β : ℂ
  γ : Fin p→ℂ

noncomputable def CycleWeights.R {d p : ℕ} {c z : ℂ} (W : CycleWeights d p c z) : ℂ :=
  ∑ i,W.γ i

noncomputable def CycleWeights.Q {d p : ℕ} {c z : ℂ} (W : CycleWeights d p c z) (w : ℂ) : ℂ :=
  ∑ i : Fin p,(W.β/(w-orbitPoint d c z i)^2+W.γ i/(w-orbitPoint d c z i))

/-- An actual nonzero, nonrepelling cycle supplies a rational differential with
a nonzero residue obstruction. At multiplier one, the poles are pure simple poles. -/
theorem exists_cycleWeights {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (hm : ‖cycleMultiplier d c z p‖≤1) :
    ∃ W : CycleWeights d p c z,
      W.R≠0 ∧
      (W.β≠0∨W.γ ⟨0,hz.1⟩≠0) ∧
      ((d:ℂ)-1)*(∑ i : Fin p,(W.β+W.γ i*orbitPoint d c z i))=(d:ℂ)*c*W.R ∧
      (∀ w : ℂ,w≠c→(∀ i<p,w≠orbitPoint d c z i)→
        push d c W.Q w=W.Q w-W.R*(1/(w-c))) := by
  classical
  by_cases hm1 : cycleMultiplier d c z p=1
  · let W : CycleWeights d p c z := ⟨0,fun i=>parCoeff d c z i⟩
    have hR : W.R=∑ i∈Finset.range p,parCoeff d c z i := by
      change (∑ i : Fin p,parCoeff d c z i)=_
      exact Fin.sum_univ_eq_sum_range (parCoeff d c z) p
    have hQ : W.Q=parQ d p c z := by
      funext w
      change (∑ i : Fin p,(0/(w-orbitPoint d c z i)^2+
        parCoeff d c z i/(w-orbitPoint d c z i)))=_
      simp only [zero_div,zero_add]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>parCoeff d c z i/(w-orbitPoint d c z i)),parQ]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    refine ⟨W,by rw [hR]; exact parabolic_residue_ne_zero hd hz hm1,
      Or.inr (show parCoeff d c z 0≠0 by simp),?_,?_⟩
    · rw [hR]
      change ((d:ℂ)-1)*(∑ i : Fin p,(0+parCoeff d c z i*orbitPoint d c z i))=_
      simp only [zero_add]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>parCoeff d c z i*orbitPoint d c z i)]
      rw [show (∑ i∈Finset.range p,parCoeff d c z i*orbitPoint d c z i)=
        (∑ i∈Finset.range p,orbitPoint d c z i*parCoeff d c z i) from
          Finset.sum_congr rfl (fun i _=>mul_comm _ _)]
      exact parCoeff_first_moment hd hz.periodic hm1
    · intro w hwc hwb
      rw [hQ,hR]
      exact push_parQ hd hz.periodic hm1 hwc hwb
  · obtain ⟨A,hA,hRA⟩ := exists_poleCoeff_nonzero_residue hd hz hm0 hm1 hm
    let W : CycleWeights d p c z := ⟨1,fun i=>poleCoeff d c z A i⟩
    have hR : W.R=∑ i∈Finset.range p,poleCoeff d c z A i := by
      change (∑ i : Fin p,poleCoeff d c z A i)=_
      exact Fin.sum_univ_eq_sum_range (poleCoeff d c z A) p
    have hQ : W.Q=cycleQ d p c z A := by
      funext w
      change (∑ i : Fin p,(1/(w-orbitPoint d c z i)^2+
        poleCoeff d c z A i/(w-orbitPoint d c z i)))=_
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1/(w-orbitPoint d c z i)^2+
        poleCoeff d c z A i/(w-orbitPoint d c z i)),cycleQ]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    refine ⟨W,by rwa [hR],Or.inl one_ne_zero,?_,?_⟩
    · rw [hR]
      change ((d:ℂ)-1)*(∑ i : Fin p,(1+poleCoeff d c z A i*orbitPoint d c z i))=_
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>1+poleCoeff d c z A i*orbitPoint d c z i)]
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      rw [show (∑ i∈Finset.range p,poleCoeff d c z A i*orbitPoint d c z i)=
        (∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z A i) from
          Finset.sum_congr rfl (fun i _=>mul_comm _ _)]
      have hmoment := poleCoeff_first_moment hd hz.periodic hm0 hA
      linear_combination hmoment
    · intro w hwc hwb
      rw [hQ,hR]
      exact push_cycleQ hd hz.periodic hm0 hA hwc hwb

/-- Two disjoint exact, nonzero nonrepelling cycles of any multipliers are impossible. -/
theorem no_two_disjoint_nonrepelling_nonzero_cycles {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmy0 : cycleMultiplier d c y q≠0)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1)
    (hdis : Disjoint (cyclePoleSet d p c z) (cyclePoleSet d q c y)) : False := by
  classical
  obtain ⟨Z,hRz,hNz,hMz,hQz⟩ := exists_cycleWeights hd hz hmz0 hmz
  obtain ⟨Y,hRy,hNy,hMy,hQy⟩ := exists_cycleWeights hd hy hmy0 hmy
  let b : Fin p ⊕ Fin q → ℂ := Sum.elim (fun i=>orbitPoint d c z i) (fun j=>orbitPoint d c y j)
  let γ : Fin p ⊕ Fin q → ℂ := Sum.elim (fun i=>Y.R*Z.γ i) (fun j=>(-Z.R)*Y.γ j)
  let β : Fin p ⊕ Fin q → ℂ := Sum.elim (fun _=>Y.R*Z.β) (fun _=>(-Z.R)*Y.β)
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
  have hres : (∑ i,γ i)=0 := by
    rw [Fintype.sum_sum_type]
    simp only [γ,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    change Y.R*Z.R+(-Z.R)*Y.R=0
    ring
  have hd1 : (d:ℂ)-1≠0 := by
    rw [← show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmoment : (∑ i,(β i+γ i*b i))=0 := by
    apply mul_left_cancel₀ hd1
    rw [mul_zero,Fintype.sum_sum_type]
    simp only [β,γ,b,Sum.elim_inl,Sum.elim_inr]
    have hZ : (∑ i : Fin p,(Y.R*Z.β+Y.R*Z.γ i*orbitPoint d c z i))=
      Y.R*(∑ i : Fin p,(Z.β+Z.γ i*orbitPoint d c z i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    have hY : (∑ i : Fin q,((-Z.R)*Y.β+(-Z.R)*Y.γ i*orbitPoint d c y i))=
      (-Z.R)*(∑ i : Fin q,(Y.β+Y.γ i*orbitPoint d c y i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    rw [hZ,hY]
    linear_combination Y.R*hMz-Z.R*hMy
  let D : MixedFluxData (Fin p ⊕ Fin q) := ⟨b,γ,β,hbinj,hres,hmoment⟩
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
  have hQeq : D.Q = fun w=>Y.R*Z.Q w+(-Z.R)*Y.Q w := by
    funext w
    change (∑ i,(β i/(w-b i)^2+γ i/(w-b i)))=_
    rw [Fintype.sum_sum_type]
    simp only [β,γ,b,Sum.elim_inl,Sum.elim_inr]
    unfold CycleWeights.Q
    rw [Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _=>by ring)
  have hInv (w : ℂ) (hwc : w≠c) (hwb : w∉range D.b) : push d c D.Q w=D.Q w := by
    have h1 (i : ℕ) (hi : i<p) : w≠orbitPoint d c z i := fun he=>hwb ⟨Sum.inl ⟨i,hi⟩,he.symm⟩
    have h2 (i : ℕ) (hi : i<q) : w≠orbitPoint d c y i := fun he=>hwb ⟨Sum.inr ⟨i,hi⟩,he.symm⟩
    rw [hQeq,push_add,push_const_mul,push_const_mul,hQz w hwc h1,hQy w hwc h2]
    ring
  have hprincipal : D.β (Sum.inl ⟨0,hz.1⟩)≠0∨D.γ (Sum.inl ⟨0,hz.1⟩)≠0 := by
    rcases hNz with h|h
    · exact Or.inl (mul_ne_zero hRy h)
    · exact Or.inr (mul_ne_zero hRy h)
  have hpositive := mixed_log_derivative_sum_strict_pos D hd hσ hstep hb0
    (Sum.inl ⟨0,hz.1⟩) hprincipal hInv
  have hcalc : (∑ i,‖D.β i‖*Real.log ‖factor d (D.b i)‖) =
      ‖Y.R*Z.β‖*Real.log ‖cycleMultiplier d c z p‖+
        ‖(-Z.R)*Y.β‖*Real.log ‖cycleMultiplier d c y q‖ := by
    change (∑ i,‖β i‖*Real.log ‖factor d (b i)‖)=_
    rw [Fintype.sum_sum_type]
    simp only [β,b,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,← Finset.mul_sum,cycle_factor_log_sum hd hmz0,cycle_factor_log_sum hd hmy0]
  rw [hcalc] at hpositive
  exact (not_lt_of_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (Real.log_nonpos (norm_nonneg _) hmz))
    (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (Real.log_nonpos (norm_nonneg _) hmy)))) hpositive
/-- There is at most one actual nonzero nonrepelling cycle. In particular, its
minimal period cannot vary by choosing another phase of the cycle. -/
theorem nonrepelling_nonzero_cycles_same_orbit {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmy0 : cycleMultiplier d c y q≠0)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) :
    ∃ i : ℕ,orbitPoint d c z i=y := by
  have hn : ¬Disjoint (cyclePoleSet d p c z) (cyclePoleSet d q c y) :=
    no_two_disjoint_nonrepelling_nonzero_cycles hd hz hy hmz0 hmy0 hmz hmy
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

theorem nonrepelling_nonzero_minimal_period_unique {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz0 : cycleMultiplier d c z p≠0) (hmy0 : cycleMultiplier d c y q≠0)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) : p=q := by
  obtain ⟨i,hi⟩ := nonrepelling_nonzero_cycles_same_orbit hd hz hy hmz0 hmy0 hmz hmy
  have hper : z∈periodicPts (criticalIter d c) := mk_mem_periodicPts hz.1 hz.periodic.2
  have h := minimalPeriod_apply_iterate hper i
  change minimalPeriod (criticalIter d c) (orbitPoint d c z i)=minimalPeriod (criticalIter d c) z at h
  rw [hi,hy.2,hz.2] at h
  exact h.symm


end GeneralMultibrot.LevinMixed
