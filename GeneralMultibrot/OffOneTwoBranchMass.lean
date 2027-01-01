/-
Mass control for two genuinely different inverse branches of the
actual unicritical iterate. The full forward defect sum is recorded
so the first merge of the two branches can use both distinct terms.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralChain
public import GeneralMultibrot.OffOneInitialBranch

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex MeasureTheory
open scoped BigOperators Real ENNReal
namespace GeneralMultibrot.UnboundedNearNeutralChain
open GeneralMultibrot.Levin GeneralMultibrot.LevinFlux UnboundedNearNeutralMass
set_option maxHeartbeats 2000000
theorem actual_cycle_chain_defect_explicit {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) {m : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {Φ : ℂ→ℂ} (hΦ : DifferentiableOn ℂ Φ V)
    (hinj : InjOn (fun x=>orbitPoint d c (Φ x) m) V)
    (hpole : ∀ x∈V,orbitPoint d c (Φ x) m∉range (A.fluxData hz).b)
    {ν : ℕ} (hν : ∀ z' : ℂ,
      ∑ j∈Finset.Icc 1 m,((fun x=>orbitPoint d c (Φ x) j) '' V).indicator (fun _=> (1:ℝ)) z'≤ν) :
    ∃ G : ℂ→ℝ,IntegrableOn G V ∧ ∫ x in V,G x≤ν*(2*Real.pi*Real.log ‖cycleMultiplier d c z p‖) ∧
      ∀ x∈V,0≤G x ∧
      (∀ j,1≤j→j≤m→‖deriv (fun y=>orbitPoint d c (Φ y) j) x‖^2*theta d c (A.fluxData hz).Q (orbitPoint d c (Φ x) j)≤G x) ∧
      ∀ i k : ℕ,i≤k→k≤m→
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
    integrable_finsetSum _ fun j hj=>hint j (Finset.mem_Icc.1 hj).2,?_,fun x hx=>⟨?_,?_,?_⟩⟩
  · rw [integral_finsetSum _ fun j hj=>hint j (Finset.mem_Icc.1 hj).2,
      Finset.sum_congr rfl fun j hj=>heq j (Finset.mem_Icc.1 hj).2]
    have hm : ∀ j∈Finset.Icc 1 m,MeasurableSet (F j '' V) := fun j hj=>
      hVm.image_of_continuousOn_injOn (fun x hx=>(dF j x hx).continuousAt.continuousWithinAt)
        (finj j (Finset.mem_Icc.1 hj).2)
    exact (sum_defect_integrals_le (Finset.Icc 1 m) (fun j=>F j '' V) hm hθ hθn hν).trans
      (mul_le_mul_of_nonneg_left hθmass (Nat.cast_nonneg ν))
  · exact Finset.sum_nonneg fun j hj=>hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx
  · intro j hj hjm
    exact Finset.single_le_sum (fun k hk=>hTn k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2 x hx) (Finset.mem_Icc.2 ⟨hj,hjm⟩)
  · intro i k hik hk
    refine (key x hx k hk i hik).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _=>
      hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx)
    intro j hj
    have := Finset.mem_Ioc.1 hj
    exact Finset.mem_Icc.2 ⟨by omega,by omega⟩


/-- At the first merge, two distinct actual preimages can be charged
only once to the output mass, plus the true pushforward defect. -/
theorem two_selected_preimage_mass {d : ℕ} (hd : 2≤d) {c u v : ℂ} (hne : u≠v)
    (he : criticalIter d c u=criticalIter d c v) {Q : ℂ→ℂ} :
    ‖Q u/(factor d u)^2‖+‖Q v/(factor d v)^2‖ ≤
      ‖Q (criticalIter d c u)‖+theta d c Q (criticalIter d c u) := by
  classical
  let y := criticalIter d c u
  let M := powerRoots d (y-c)
  have hu : u∈M := by
    change u∈powerRoots d (y-c)
    rw [mem_powerRoots_iff (by omega : 0<d)]
    unfold y criticalIter
    ring
  have hv : v∈M := by
    change v∈powerRoots d (y-c)
    rw [mem_powerRoots_iff (by omega : 0<d)]
    unfold y
    rw [he]
    unfold criticalIter
    ring
  have hv' : v∈M.erase u := (Multiset.mem_erase_of_ne hne.symm).2 hv
  let N := (M.erase u).erase v
  have hsplit : M=u::ₘv::ₘN := by
    rw [show M=u::ₘ(M.erase u) from (Multiset.cons_erase hu).symm,
      show M.erase u=v::ₘN from (Multiset.cons_erase hv').symm]
  let B := fun w : ℂ=>‖Q w‖/‖factor d w‖^2
  have hD : pushDensity d c (fun w=>‖Q w‖) y=B u+B v+(N.map B).sum := by
    change (M.map B).sum=_
    rw [hsplit,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    ring
  have hn : 0≤(N.map B).sum := Multiset.sum_nonneg fun i hi => by
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.1 hi
    dsimp [B];positivity
  change ‖Q u/(factor d u)^2‖+‖Q v/(factor d v)^2‖≤‖Q y‖+theta d c Q y
  unfold theta
  rw [hD]
  simp only [B,norm_div,norm_pow] at hn ⊢
  linarith

/-- Two distinct actual inverse branches have at most one copy of
the terminal mass, up to an integrable sum of actual orbit defects. -/
theorem actual_two_cycle_chain_mass {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) {m : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {Φ Ψ : ℂ→ℂ} (hΦ : DifferentiableOn ℂ Φ V) (hΨ : DifferentiableOn ℂ Ψ V)
    (hEq : ∀ x∈V,orbitPoint d c (Φ x) m=orbitPoint d c (Ψ x) m)
    (hinj : InjOn (fun x=>orbitPoint d c (Φ x) m) V)
    (hpole : ∀ x∈V,orbitPoint d c (Φ x) m∉range (A.fluxData hz).b)
    {ν₁ ν₂ : ℕ} (hν₁ : ∀ z' : ℂ,
      ∑ j∈Finset.Icc 1 m,((fun x=>orbitPoint d c (Φ x) j) '' V).indicator (fun _=> (1:ℝ)) z'≤ν₁)
    (hν₂ : ∀ z' : ℂ,
      ∑ j∈Finset.Icc 1 m,((fun x=>orbitPoint d c (Ψ x) j) '' V).indicator (fun _=> (1:ℝ)) z'≤ν₂) :
    ∃ G : ℂ→ℝ,IntegrableOn G V ∧
      ∫ x in V,G x≤(3*ν₁+ν₂)*(2*Real.pi*Real.log ‖cycleMultiplier d c z p‖) ∧
      ∀ x∈V,0≤G x ∧ (Φ x≠Ψ x→
        ‖pulledCycle hz A Φ 0 x‖+‖pulledCycle hz A Ψ 0 x‖-
          ‖pulledCycle hz A Φ m x‖≤G x) := by
  classical
  have hinj₂ : InjOn (fun x=>orbitPoint d c (Ψ x) m) V := fun x hx y hy he=>
    hinj hx hy ((hEq x hx).trans (he.trans (hEq y hy).symm))
  have hpole₂ : ∀ x∈V,orbitPoint d c (Ψ x) m∉range (A.fluxData hz).b := fun x hx=>by
    rw [←hEq x hx];exact hpole x hx
  obtain ⟨G₁,hI₁,hM₁,hG₁⟩ := actual_cycle_chain_defect_explicit hd hz hm0 A hV hΦ hinj hpole hν₁
  obtain ⟨G₂,hI₂,hM₂,hG₂⟩ := actual_cycle_chain_defect_explicit hd hz hm0 A hV hΨ hinj₂ hpole₂ hν₂
  let F₁ := fun j x=>orbitPoint d c (Φ x) j
  let F₂ := fun j x=>orbitPoint d c (Ψ x) j
  let Q := (A.fluxData hz).Q
  let G := fun x=>3*G₁ x+G₂ x
  refine ⟨G,(hI₁.const_mul 3).add hI₂,?_,?_⟩
  · dsimp only [G]
    rw [integral_add (hI₁.const_mul 3) hI₂,integral_const_mul]
    nlinarith
  · intro x hx
    refine ⟨by dsimp [G];linarith [(hG₁ x hx).1,(hG₂ x hx).1],?_⟩
    intro hne
    have hex : ∃ j,F₁ j x=F₂ j x := ⟨m,hEq x hx⟩
    let j := Nat.find hex
    have hj : j≤m := Nat.find_min' hex (hEq x hx)
    have hje : F₁ j x=F₂ j x := Nat.find_spec hex
    have hjpos : 0<j := by
      by_contra! he
      have hjz : j=0 := by omega
      rw [hjz] at hje
      exact hne hje
    let i := j-1
    have hij : i+1=j := Nat.sub_add_cancel hjpos
    have hi : i<j := by omega
    have hdiff : F₁ i x≠F₂ i x := Nat.find_min hex hi
    have hDF₁ : ∀ k,DifferentiableAt ℂ (F₁ k) x := fun k=>
      (hasDerivAt_orbitPoint d c (Φ x) k).differentiableAt.comp x (hΦ.differentiableAt (hV.mem_nhds hx))
    have hDF₂ : ∀ k,DifferentiableAt ℂ (F₂ k) x := fun k=>
      (hasDerivAt_orbitPoint d c (Ψ x) k).differentiableAt.comp x (hΨ.differentiableAt (hV.mem_nhds hx))
    have hF₁ : ∀ k≤m,InjOn (F₁ k) V := by
      intro k hk u hu v hv hev
      apply hinj hu hv
      change F₁ m u=F₁ m v
      have hcomp : ∀ w,F₁ m w=orbitPoint d c (F₁ k w) (m-k) := by
        intro w;dsimp [F₁];rw [←orbitPoint_add,Nat.sub_add_cancel hk]
      rw [hcomp,hcomp,hev]
    have hF₂ : ∀ k≤m,InjOn (F₂ k) V := by
      intro k hk u hu v hv hev
      apply hinj₂ hu hv
      change F₂ m u=F₂ m v
      have hcomp : ∀ w,F₂ m w=orbitPoint d c (F₂ k w) (m-k) := by
        intro w;dsimp [F₂];rw [←orbitPoint_add,Nat.sub_add_cancel hk]
      rw [hcomp,hcomp,hev]
    have hnon₁ : ∀ k≤m,deriv (F₁ k) x≠0 := fun k hk=>
      ProperExterior.deriv_ne_zero_of_injOn hV
        (fun w hw=>(hasDerivAt_orbitPoint d c (Φ w) k).differentiableAt.comp w (hΦ.differentiableAt (hV.mem_nhds hw)) |>.differentiableWithinAt)
        (hF₁ k hk) hx
    have hnon₂ : ∀ k≤m,deriv (F₂ k) x≠0 := fun k hk=>
      ProperExterior.deriv_ne_zero_of_injOn hV
        (fun w hw=>(hasDerivAt_orbitPoint d c (Ψ w) k).differentiableAt.comp w (hΨ.differentiableAt (hV.mem_nhds hw)) |>.differentiableWithinAt)
        (hF₂ k hk) hx
    -- The same terminal map implies identical derivatives at the
    -- first common phase, by the genuine inverse derivative of the tail.
    have hcomp₁ : F₁ m=(fun w=>orbitPoint d c (F₁ j w) (m-j)) := by
      funext w;dsimp [F₁];rw [←orbitPoint_add,Nat.sub_add_cancel hj]
    have hcomp₂ : F₂ m=(fun w=>orbitPoint d c (F₂ j w) (m-j)) := by
      funext w;dsimp [F₂];rw [←orbitPoint_add,Nat.sub_add_cancel hj]
    have htail₁ : deriv (F₁ m) x=deriv (orbitPoint d c · (m-j)) (F₁ j x)*deriv (F₁ j) x := by
      rw [hcomp₁]
      exact ((hasDerivAt_orbitPoint d c (F₁ j x) (m-j)).differentiableAt.hasDerivAt.comp x (hDF₁ j).hasDerivAt).deriv
    have htail₂ : deriv (F₂ m) x=deriv (orbitPoint d c · (m-j)) (F₂ j x)*deriv (F₂ j) x := by
      rw [hcomp₂]
      exact ((hasDerivAt_orbitPoint d c (F₂ j x) (m-j)).differentiableAt.hasDerivAt.comp x (hDF₂ j).hasDerivAt).deriv
    have hder : deriv (F₁ m) x=deriv (F₂ m) x :=
      (show F₁ m=ᶠ[𝓝 x] F₂ m from by filter_upwards [hV.mem_nhds hx] with w hw using hEq w hw).deriv_eq
    have htd : deriv (orbitPoint d c · (m-j)) (F₁ j x)≠0 :=
      fun he=>hnon₁ m le_rfl (by rw [htail₁,he,zero_mul])
    have hmerge : deriv (F₁ j) x=deriv (F₂ j) x := by
      rw [htail₁,htail₂,←hje] at hder
      exact mul_left_cancel₀ htd hder
    have hs₁ : ∀ w,F₁ j w=criticalIter d c (F₁ i w) := fun w=>by
      dsimp [F₁];rw [←hij,orbitPoint_succ];rfl
    have hs₂ : ∀ w,F₂ j w=criticalIter d c (F₂ i w) := fun w=>by
      dsimp [F₂];rw [←hij,orbitPoint_succ];rfl
    have hstep₁ : deriv (F₁ j) x=factor d (F₁ i x)*deriv (F₁ i) x := by
      rw [funext hs₁]
      exact ((hasDerivAt_criticalIter d c (F₁ i x)).comp x (hDF₁ i).hasDerivAt).deriv
    have hstep₂ : deriv (F₂ j) x=factor d (F₂ i x)*deriv (F₂ i) x := by
      rw [funext hs₂]
      exact ((hasDerivAt_criticalIter d c (F₂ i x)).comp x (hDF₂ i).hasDerivAt).deriv
    have hf₁ : factor d (F₁ i x)≠0 := fun h=>hnon₁ j hj (by rw [hstep₁,h,zero_mul])
    have hf₂ : factor d (F₂ i x)≠0 := fun h=>hnon₂ j hj (by rw [hstep₂,h,zero_mul])
    have htwo := two_selected_preimage_mass hd hdiff
      ((hs₁ x).symm.trans (hje.trans (hs₂ x))) (Q:=Q)
    have ha₁ : Q (F₁ i x)*deriv (F₁ i) x^2 =
      (Q (F₁ i x)/(factor d (F₁ i x))^2)*deriv (F₁ j) x^2 := by rw [hstep₁];field_simp
    have ha₂ : Q (F₂ i x)*deriv (F₂ i) x^2 =
      (Q (F₂ i x)/(factor d (F₂ i x))^2)*deriv (F₁ j) x^2 := by
      rw [hmerge,hstep₂];field_simp
    have hm : ‖pulledCycle hz A Φ i x‖+‖pulledCycle hz A Ψ i x‖≤
        ‖pulledCycle hz A Φ j x‖+G₁ x := by
      change ‖Q (F₁ i x)*deriv (F₁ i) x^2‖+‖Q (F₂ i x)*deriv (F₂ i) x^2‖≤
        ‖Q (F₁ j x)*deriv (F₁ j) x^2‖+G₁ x
      rw [ha₁,ha₂,norm_mul,norm_mul,norm_mul,norm_pow,←add_mul]
      have hG := (hG₁ x hx).2.1 j hjpos hj
      change ‖deriv (F₁ j) x‖^2*theta d c Q (F₁ j x)≤G₁ x at hG
      rw [←hs₁ x] at htwo
      have hmul := mul_le_mul_of_nonneg_right htwo (sq_nonneg ‖deriv (F₁ j) x‖)
      nlinarith
    have h0i₁ := (hG₁ x hx).2.2 0 i (by omega) (hi.le.trans hj)
    have h0i₂ := (hG₂ x hx).2.2 0 i (by omega) (hi.le.trans hj)
    have hjm := (hG₁ x hx).2.2 j m hj le_rfl
    -- Use the two partial chain costs plus terminal phase cost.
    -- The first branch is charged three times; each constant is still
    -- independent of the period.
    dsimp [G]
    linarith [norm_nonneg (pulledCycle hz A Φ i x-pulledCycle hz A Φ 0 x),
      norm_nonneg (pulledCycle hz A Ψ i x-pulledCycle hz A Ψ 0 x),
      norm_nonneg (pulledCycle hz A Φ m x-pulledCycle hz A Φ j x)]

end GeneralMultibrot.UnboundedNearNeutralChain
