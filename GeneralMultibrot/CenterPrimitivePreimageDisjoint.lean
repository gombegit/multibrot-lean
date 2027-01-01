/-
SPDX-License-Identifier: Apache-2.0
All-level disjointness of genuine Fatou preimage closures at
primitive centers, derived from genuine marked coordinate charts
and the single critical point.
-/
module
public import GeneralMultibrot.CenterPrimitiveLevelHull

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterComponentDynamics
open GeneralMultibrot.PrimitiveRegulatedCore
open scoped Classical

namespace GeneralMultibrot.CenterPrimitivePreimageDisjoint
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
include hd hc M

/-- Different actual Fatou components with the same image have disjoint
closures. The only candidate ramification point is inside its actual
open Fatou component, hence cannot identify two closed sheets. -/
theorem same_image_closure_disjoint {V W : Set ℂ} (hV : Comp K V)
    (hW : Comp K W) (hne : V≠W) (hEq : F '' V=F '' W) :
    Disjoint (closure V) (closure W) := by
  have hV0 : 0∉V := by
    intro h
    obtain ⟨w,hw,he⟩ : F 0∈F '' W := hEq ▸ mem_image_of_mem F h
    have hw0 : w=0 := by
      simp only [criticalIter,zero_pow (by omega : d≠0),zero_add] at he
      exact eq_zero_of_pow_eq_zero (add_eq_right.mp he)
    exact hne (hV.eq_of hW ⟨0,h,hw0 ▸ hw⟩)
  have hW0 : 0∉W := by
    intro h
    obtain ⟨w,hw,he⟩ : F 0∈F '' V := hEq.symm ▸ mem_image_of_mem F h
    have hw0 : w=0 := by
      simp only [criticalIter,zero_pow (by omega : d≠0),zero_add] at he
      exact eq_zero_of_pow_eq_zero (add_eq_right.mp he)
    exact hne (hV.eq_of hW ⟨0,hw0 ▸ hw,h⟩)
  apply Set.disjoint_left.2
  intro x hxV hxW
  have hx0 : x≠0 := by
    rintro rfl
    exact hV0 (hV.mem_of_int hxV (zInt hd hc 0))
  have hS := fatou_comp_image hd hV
  have hF : Continuous F := by unfold criticalIter;fun_prop
  have hfxV : F x∈closure (F '' V) := image_closure_subset_closure_image hF (mem_image_of_mem F hxV)
  have hE : M.φ V x=M.φ W x := by
    have h1 := M.forwardPow V hV x hxV
    have h2 := M.forwardPow W hW x hxW
    rw [if_neg hV0,pow_one,hEq] at h1
    rw [if_neg hW0,pow_one] at h2
    exact h1.symm.trans h2
  let a := M.φ V x
  have ha : a∈closedBall (0:ℂ) 1 := by
    rw [←M.cont.im V hV]
    exact mem_image_of_mem (M.φ V) hxV
  have hCv : IsCompact (closure V) := M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)
  have hCw : IsCompact (closure W) := M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hW)
  obtain ⟨ψv,hψv,hψvInv⟩ := exists_inv hCv (M.cont.cont V hV) (M.cont.inj V hV)
  obtain ⟨ψw,hψw,hψwInv⟩ := exists_inv hCw (M.cont.cont W hW) (M.cont.inj W hW)
  rw [M.cont.im V hV] at hψv
  rw [M.cont.im W hW] at hψw
  have hAtv : ψv a=x := hψvInv x hxV
  have hAtw : ψw a=x := by dsimp [a];rw [hE,hψwInv x hxW]
  let q : ℝ→ℂ := fun t=>(t:ℂ)*a
  have hq : Continuous q := by dsimp [q];fun_prop
  have hq1 : q 1=a := by simp [q]
  have hqS : MapsTo q (Icc 0 1) (closedBall 0 1) := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ha ⊢
    change ‖(t:ℂ)*a‖≤1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ha ht.1).trans (by simpa using ht.2)
  have hvcont : ContinuousOn (ψv∘q) (Icc 0 1) := hψv.comp hq.continuousOn hqS
  have hwcont : ContinuousOn (ψw∘q) (Icc 0 1) := hψw.comp hq.continuousOn hqS
  have hvt : Tendsto (ψv∘q) (𝓝[<] (1:ℝ)) (𝓝 x) := by
    have h := (hvcont 1 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (by norm_num : (0:ℝ)<1))
    change Tendsto (ψv∘q) (𝓝[<] (1:ℝ)) (𝓝 ((ψv∘q) 1)) at h
    simpa only [Function.comp_apply,hq1,hAtv] using h
  have hwt : Tendsto (ψw∘q) (𝓝[<] (1:ℝ)) (𝓝 x) := by
    have h := (hwcont 1 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (by norm_num : (0:ℝ)<1))
    change Tendsto (ψw∘q) (𝓝[<] (1:ℝ)) (𝓝 ((ψw∘q) 1)) at h
    simpa only [Function.comp_apply,hq1,hAtw] using h
  have hFa : AnalyticAt ℂ F x := by unfold criticalIter;fun_prop
  have hFd : deriv F x≠0 := by
    rw [(hasDerivAt_criticalIter d c x).deriv]
    exact mul_ne_zero (by exact_mod_cast (by omega : d≠0)) (pow_ne_zero _ hx0)
  let I := hFa.hasStrictDerivAt.localInverse F (deriv F x) x hFd
  have hInj : {z | I (F z)=z}∈𝓝 x := hFa.hasStrictDerivAt.eventually_left_inverse hFd
  have h1 : ∀ᶠ t in 𝓝[<] (1:ℝ), I (F (ψv (q t)))=ψv (q t) := hvt.eventually hInj
  have h2 : ∀ᶠ t in 𝓝[<] (1:ℝ), I (F (ψw (q t)))=ψw (q t) := hwt.eventually hInj
  have hIcc : ∀ᶠ t in 𝓝[<] (1:ℝ), t∈Icc (0:ℝ) 1 := Icc_mem_nhdsLT (by norm_num)
  obtain ⟨t,htv,htw,htI,htL⟩ := (h1.and (h2.and (hIcc.and (eventually_mem_nhdsWithin (s:=Iio (1:ℝ)))))).exists
  have htB : q t∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at ha
    change ‖(t:ℂ)*a‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg htI.1]
    have hlt : t<1 := htL
    exact (mul_le_mul_of_nonneg_left ha htI.1).trans_lt (by simpa using hlt)
  obtain ⟨v,hv,hvq⟩ : q t∈M.φ V '' V := (M.cont.im' V hV).symm ▸ htB
  obtain ⟨w,hw,hwq⟩ : q t∈M.φ W '' W := (M.cont.im' W hW).symm ▸ htB
  have hev : ψv (q t)=v := by rw [←hvq,hψvInv v (subset_closure hv)]
  have hew : ψw (q t)=w := by rw [←hwq,hψwInv w (subset_closure hw)]
  have h1v := M.forwardPow V hV v (subset_closure hv)
  have h2w := M.forwardPow W hW w (subset_closure hw)
  rw [if_neg hV0,pow_one,hvq] at h1v
  rw [if_neg hW0,pow_one,hwq,←hEq] at h2w
  have hFw : F w∈closure (F '' V) := by
    rw [hEq]
    exact subset_closure (mem_image_of_mem F hw)
  have hFvw := M.cont.inj _ hS (subset_closure (mem_image_of_mem F hv)) hFw (h1v.trans h2w.symm)
  change I (F (ψv (q t)))=ψv (q t) at htv
  change I (F (ψw (q t)))=ψw (q t) at htw
  rw [hev] at htv
  rw [hew] at htw
  have hveqw : v=w := by rw [←htv,←htw,hFvw]
  exact hne (hV.eq_of hW ⟨v,hv,hveqw ▸ hw⟩)

/-- Actual disjointness at every finite inverse generation, provided the
center's periodic phase closures were pairwise disjoint (primitive). -/
theorem prephase_closures_pairwise
    (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
    (m : ℕ) : (prePhases d p c m).Pairwise (fun V W=>Disjoint (closure V) (closure W)) := by
  induction m with
  | zero =>
    intro V hV W hW hne
    obtain ⟨hVC,i,hi⟩ := hV
    obtain ⟨hWC,j,hj⟩ := hW
    simp only [iterate_zero,image_id] at hi hj
    subst V;subst W
    exact hDisj i i.isLt j j.isLt (fun he=>hne (congrArg (U d c) he))
  | succ m ih =>
    intro V hV W hW hne
    obtain ⟨hVC,i,hi⟩ := hV
    obtain ⟨hWC,j,hj⟩ := hW
    have hV' : F '' V∈prePhases d p c m := by
      refine ⟨fatou_comp_image hd hVC,i,?_⟩
      rw [←image_comp,←iterate_succ]
      exact hi
    have hW' : F '' W∈prePhases d p c m := by
      refine ⟨fatou_comp_image hd hWC,j,?_⟩
      rw [←image_comp,←iterate_succ]
      exact hj
    by_cases h : F '' V=F '' W
    · exact same_image_closure_disjoint hd hc M hVC hWC hne h
    · have h' := ih hV' hW' h
      have hF : Continuous F := by unfold criticalIter;fun_prop
      exact Set.disjoint_left.2 fun x hxV hxW=>Set.disjoint_left.mp h'
        (image_closure_subset_closure_image hF (mem_image_of_mem F hxV))
        (image_closure_subset_closure_image hF (mem_image_of_mem F hxW))

end
end GeneralMultibrot.CenterPrimitivePreimageDisjoint
