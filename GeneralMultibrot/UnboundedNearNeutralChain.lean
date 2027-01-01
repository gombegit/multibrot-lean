/-
Private GeneralMultibrot research development.
Actual all-degree Levin chain defect, generalizing the quadratic
Proposition A.3 chain estimate. Adapted in structure from Kaarel
Kurik, mandelbrot-mlc, MLC/PropositionA3.lean pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The genuine degree-d one-step inequality replaces the quadratic
two-preimage equality. The actual mass integral upper bound was
proved independently in UnboundedNearNeutralMass.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralMass
public import GeneralMultibrot.ProperExterior

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex MeasureTheory
open scoped BigOperators Real ENNReal
namespace GeneralMultibrot.UnboundedNearNeutralChain
open GeneralMultibrot.Levin GeneralMultibrot.LevinFlux UnboundedNearNeutralMass

/-- One actual degree-d pushforward term is the selected preimage;
the norm of the sum of every other term is bounded by its summed
norm. For d>2 this is an inequality, not the quadratic equality. -/
theorem selected_preimage_defect {d : ℕ} (hd : 2≤d) {c w : ℂ} (_hw : w≠0) {Q : ℂ→ℂ}
    (hInv : push d c Q (criticalIter d c w)=Q (criticalIter d c w)) :
    ‖Q (criticalIter d c w)-Q w/(factor d w)^2‖+‖Q w/(factor d w)^2‖-
      ‖Q (criticalIter d c w)‖≤theta d c Q (criticalIter d c w) := by
  classical
  let y := criticalIter d c w
  let M := powerRoots d (y-c)
  have hm : w∈M := by
    change w∈powerRoots d (y-c)
    rw [mem_powerRoots_iff (by omega : 0<d)]
    unfold y criticalIter
    ring
  let N := M.erase w
  have hsplit : M=w::ₘN := (Multiset.cons_erase hm).symm
  let A := fun u : ℂ=>Q u/(factor d u)^2
  have hpush : push d c Q y=A w+(N.map A).sum := by
    change (M.map A).sum=A w+(N.map A).sum
    rw [hsplit,Multiset.map_cons,Multiset.sum_cons]
  have hDensity : pushDensity d c (fun u=>‖Q u‖) y=‖A w‖+(N.map (fun u=>‖A u‖)).sum := by
    change (M.map (fun u=>‖Q u‖/‖factor d u‖^2)).sum=_
    rw [hsplit,Multiset.map_cons,Multiset.sum_cons]
    simp only [A,norm_div,norm_pow]
  have hq : Q y=A w+(N.map A).sum := hInv.symm.trans hpush
  have htail := norm_multiset_sum_le (N.map A)
  simp only [Multiset.map_map,Function.comp_apply] at htail
  change ‖Q y-A w‖+‖A w‖-‖Q y‖≤theta d c Q y
  unfold theta
  rw [hDensity,hq,add_sub_cancel_left]
  linarith

/-- The selected-term inequality transports through the genuine
derivative of the actual forward branch. -/
theorem selected_preimage_pullback_defect {d : ℕ} (hd : 2≤d) {c w e f : ℂ}
    (hw : w≠0) {Q : ℂ→ℂ} (hInv : push d c Q (criticalIter d c w)=Q (criticalIter d c w))
    (hF : f=factor d w*e) :
    ‖Q (criticalIter d c w)*f^2-Q w*e^2‖+‖Q w*e^2‖-‖Q (criticalIter d c w)*f^2‖ ≤
      ‖f‖^2*theta d c Q (criticalIter d c w) := by
  have hfac := factor_ne_zero hd hw
  have ha : Q w*e^2=(Q w/(factor d w)^2)*f^2 := by
    rw [hF];field_simp
  have he := selected_preimage_defect hd hw hInv
  rw [ha,← sub_mul,norm_mul,norm_mul,norm_mul,norm_pow]
  have hmul := mul_le_mul_of_nonneg_right he (sq_nonneg ‖f‖)
  nlinarith

/-- Integrable nonnegative defect mass is controlled by the
multiplicity of a finite collection of measurable regions. -/
theorem sum_defect_integrals_le {I : Type*} (s : Finset I) (E : I→Set ℂ)
    (hE : ∀ j∈s,MeasurableSet (E j)) {g : ℂ→ℝ} (hg : Integrable g)
    (hgn : ∀ᵐ z : ℂ,0≤g z) {ν : ℝ}
    (hν : ∀ z : ℂ,∑ j∈s,(E j).indicator (fun _=> (1:ℝ)) z≤ν) :
    (∑ j∈s,∫ z in E j,g z)≤ν*(∫ z,g z) := by
  classical
  have hI : ∀ j∈s,Integrable ((E j).indicator g) := fun j hj=>hg.indicator (hE j hj)
  have hs : Integrable (fun z=>∑ j∈s,(E j).indicator g z) := integrable_finsetSum s hI
  have hbound : ∀ᵐ z : ℂ,(∑ j∈s,(E j).indicator g z)≤ν*g z := by
    filter_upwards [hgn] with z hz
    have he : ∀ j, (E j).indicator g z = ((E j).indicator (fun _=> (1:ℝ)) z)*g z := by
      intro j
      by_cases h : z∈E j
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    simp only [he,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hν z) hz
  calc
    _=∑ j∈s,∫ z,(E j).indicator g z := Finset.sum_congr rfl fun j hj=>(integral_indicator (hE j hj)).symm
    _=∫ z,∑ j∈s,(E j).indicator g z := (integral_finsetSum s hI).symm
    _≤∫ z,ν*g z := integral_mono_ae hs (hg.const_mul _) hbound
    _=ν*(∫ z,g z) := integral_const_mul _ _

/-- Pullback of the actual invariant cycle rational differential
by the true j-step iterate through Φ. -/
def pulledCycle {d p : ℕ} {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    (A : InvariantCycleData d p c z) (Φ : ℂ→ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  (A.fluxData hz).Q (orbitPoint d c (Φ x) j)*
    deriv (fun w=>orbitPoint d c (Φ w) j) x^2

/-- Genuine all-degree chain defect with explicit overlap
multiplicity. This is the near-neutral mass-transfer inequality
(A.11) for actual polynomial iterates, with no geometric
approximation or additional integral assumption. -/
theorem actual_cycle_chain_defect {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) {m : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {Φ : ℂ→ℂ} (hΦ : DifferentiableOn ℂ Φ V)
    (hinj : InjOn (fun x=>orbitPoint d c (Φ x) m) V)
    (hpole : ∀ x∈V,orbitPoint d c (Φ x) m∉range (A.fluxData hz).b)
    {ν : ℕ} (hν : ∀ z' : ℂ,
      ∑ j∈Finset.Icc 1 m,((fun x=>orbitPoint d c (Φ x) j) '' V).indicator (fun _=> (1:ℝ)) z'≤ν) :
    ∃ G : ℂ→ℝ,IntegrableOn G V ∧ ∫ x in V,G x≤ν*(2*Real.pi*Real.log ‖cycleMultiplier d c z p‖) ∧
      ∀ x∈V,0≤G x ∧ ∀ i k : ℕ,i≤k→k≤m→
        ‖pulledCycle hz A Φ k x-pulledCycle hz A Φ i x‖+‖pulledCycle hz A Φ i x‖-
          ‖pulledCycle hz A Φ k x‖≤G x := by
  let D := A.fluxData hz
  let f := criticalIter d c
  let F : ℕ→ℂ→ℂ := fun j x=>orbitPoint d c (Φ x) j
  let θ := theta d c D.Q
  have hθn : ∀ᵐ x : ℂ,0≤θ x := actual_theta_nonneg_ae hz A
  obtain ⟨hθ,hθmass⟩ := actual_invariant_cycle_total_defect_bound hd hz hm0 A
  have dF : ∀ j,∀ x∈V,DifferentiableAt ℂ (F j) x := fun j x hx=>
    (hasDerivAt_orbitPoint d c (Φ x) j).differentiableAt.comp x (hΦ.differentiableAt (hV.mem_nhds hx))
  have hcomp : ∀ j≤m,∀ x,F m x=orbitPoint d c (F j x) (m-j) := by
    intro j hj x
    unfold F
    rw [← orbitPoint_add,Nat.sub_add_cancel hj]
  have hstep : ∀ j,F (j+1)=f ∘ F j := by
    intro j;funext x;exact orbitPoint_succ d c (Φ x) j
  have finj : ∀ j≤m,InjOn (F j) V := fun j hj x hx y hy h=>by
    apply hinj hx hy
    change F m x=F m y
    rw [hcomp j hj,hcomp j hj,h]
  have dne : ∀ j≤m,∀ x∈V,deriv (F j) x≠0 := fun j hj x hx=>
    ProperExterior.deriv_ne_zero_of_injOn hV (fun y hy=>(dF j y hy).differentiableWithinAt) (finj j hj) hx
  have hd1 : ∀ j,∀ x∈V,deriv (F (j+1)) x=factor d (F j x)*deriv (F j) x := by
    intro j x hx
    rw [hstep j]
    exact ((hasDerivAt_criticalIter d c (F j x)).comp x (dF j x hx).hasDerivAt).deriv
  have hne : ∀ j<m,∀ x∈V,F j x≠0 := by
    intro j hj x hx hzero
    have h := dne (j+1) (by omega) x hx
    apply h
    rw [hd1 j x hx,hzero]
    unfold factor
    rw [zero_pow (by omega : d-1≠0),mul_zero,zero_mul]
  have hPoleStep : ∀ y∈range D.b,f y∈range D.b := by
    rintro y ⟨i,rfl⟩
    exact ⟨cycleNext hz i,(cycleNext_step hz i).symm⟩
  have hPoleIter : ∀ k : ℕ,∀ y∈range D.b,orbitPoint d c y k∈range D.b := by
    intro k
    induction k with
    | zero => intro y hy;simpa only [orbitPoint_zero] using hy
    | succ k ih =>
      intro y hy;rw [orbitPoint_succ];exact hPoleStep _ (ih y hy)
  have hp : ∀ j≤m,∀ x∈V,F j x∉range D.b := by
    intro j hj x hx he
    apply hpole x hx
    change F m x∈range D.b
    rw [hcomp j hj x]
    exact hPoleIter (m-j) (F j x) he
  have hInv : ∀ y : ℂ,y≠c→y∉range D.b→push d c D.Q y=D.Q y := by
    intro y hy hpol
    change push d c (A.fluxData hz).Q y=(A.fluxData hz).Q y
    rw [A.flux_Q_eq hz]
    exact A.pushInvariant y hy (fun i hi h=>hpol ⟨⟨i,hi⟩,h.symm⟩)
  have hNotC : ∀ j<m,∀ x∈V,F (j+1) x≠c := by
    intro j hj x hx he
    have hf : f (F j x)=c := by rw [← show F (j+1) x=f (F j x) from congrFun (hstep j) x];exact he
    unfold f criticalIter at hf
    have hpow : (F j x)^d=0 := by linear_combination hf
    exact (pow_ne_zero d (hne j hj x hx)) hpow
  let T : ℕ→ℂ→ℝ := fun j x=>‖deriv (F j) x‖^2*θ (F j x)
  have hTn : ∀ j,1≤j→j≤m→∀ x∈V,0≤T j x := by
    intro j hj hjm x hx
    obtain ⟨i,rfl⟩ : ∃ i,j=i+1 := ⟨j-1,by omega⟩
    refine mul_nonneg (sq_nonneg _) ?_
    unfold θ theta
    have h := hInv (F (i+1) x) (hNotC i (by omega) x hx) (hp (i+1) hjm x hx)
    rw [← h]
    exact sub_nonneg.2 (norm_push_le_pushDensity d c _ D.Q)
  have hfd : ∀ j,∀ x∈V,HasFDerivWithinAt (F j)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (F j) x)).restrictScalars ℝ) V x :=
    fun j x hx=>((dF j x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hVm : MeasurableSet V := hV.measurableSet
  have hint : ∀ j≤m,IntegrableOn (T j) V := by
    intro j hj
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hVm (hfd j)
      (finj j hj) θ).1 hθ.integrableOn
    simpa only [abs_det_complex_mul,smul_eq_mul] using h
  have heq : ∀ j≤m,∫ x in V,T j x=∫ y in F j '' V,θ y := by
    intro j hj
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVm (hfd j) (finj j hj)]
    simp only [abs_det_complex_mul,smul_eq_mul,T]
  have key : ∀ x∈V,∀ k≤m,∀ i≤k,
      ‖pulledCycle hz A Φ k x-pulledCycle hz A Φ i x‖+‖pulledCycle hz A Φ i x‖-
        ‖pulledCycle hz A Φ k x‖≤∑ j∈Finset.Ioc i k,T j x := by
    intro x hx k hk i hik
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hik ih =>
      have ih := ih (by omega)
      have hcomp' : f (F k x)=F (k+1) x := (congrFun (hstep k) x).symm
      have hInv' : push d c D.Q (f (F k x))=D.Q (f (F k x)) := by
        rw [hcomp']
        exact hInv _ (hNotC k (by omega) x hx) (hp (k+1) hk x hx)
      have st := selected_preimage_pullback_defect hd (hne k (by omega) x hx)
        hInv' (hd1 k x hx)
      change ‖D.Q (f (F k x))*deriv (F (k+1)) x^2-D.Q (F k x)*deriv (F k) x^2‖+
        ‖D.Q (F k x)*deriv (F k) x^2‖-‖D.Q (f (F k x))*deriv (F (k+1)) x^2‖≤
        ‖deriv (F (k+1)) x‖^2*θ (f (F k x)) at st
      rw [hcomp'] at st
      have st' : ‖pulledCycle hz A Φ (k+1) x-pulledCycle hz A Φ k x‖≤
          ‖pulledCycle hz A Φ (k+1) x‖-‖pulledCycle hz A Φ k x‖+T (k+1) x := by
        change ‖D.Q (F (k+1) x)*deriv (F (k+1)) x^2-D.Q (F k x)*deriv (F k) x^2‖≤
          ‖D.Q (F (k+1) x)*deriv (F (k+1)) x^2‖-‖D.Q (F k x)*deriv (F k) x^2‖+_
        linarith
      have tri : ‖pulledCycle hz A Φ (k+1) x-pulledCycle hz A Φ i x‖≤
          ‖pulledCycle hz A Φ (k+1) x-pulledCycle hz A Φ k x‖+
          ‖pulledCycle hz A Φ k x-pulledCycle hz A Φ i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [Finset.sum_Ioc_succ_top (by omega)]
      linarith
  refine ⟨fun x=>∑ j∈Finset.Icc 1 m,T j x,
    integrable_finsetSum _ fun j hj=>hint j (Finset.mem_Icc.1 hj).2,?_,fun x hx=>⟨?_,?_⟩⟩
  · rw [integral_finsetSum _ fun j hj=>hint j (Finset.mem_Icc.1 hj).2,
      Finset.sum_congr rfl fun j hj=>heq j (Finset.mem_Icc.1 hj).2]
    have hm : ∀ j∈Finset.Icc 1 m,MeasurableSet (F j '' V) := fun j hj=>
      hVm.image_of_continuousOn_injOn (fun x hx=>(dF j x hx).continuousAt.continuousWithinAt)
        (finj j (Finset.mem_Icc.1 hj).2)
    exact (sum_defect_integrals_le (Finset.Icc 1 m) (fun j=>F j '' V) hm hθ hθn hν).trans
      (mul_le_mul_of_nonneg_left hθmass (Nat.cast_nonneg ν))
  · exact Finset.sum_nonneg fun j hj=>hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx
  · intro i k hik hk
    refine (key x hx k hk i hik).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _=>
      hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx)
    intro j hj
    have := Finset.mem_Ioc.1 hj
    exact Finset.mem_Icc.2 ⟨by omega,by omega⟩

end GeneralMultibrot.UnboundedNearNeutralChain
