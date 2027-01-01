/- Actual parabolic Fatou component has a critical point in its
cycle, proved by relative interior disks and bounded inverse branches.
No parabolic Fatou-classification result is assumed. -/
module

public import GeneralMultibrot.ParabolicPetal

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParabolicPetal GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.ParabolicCriticalBasin
set_option maxHeartbeats 750000

theorem actual_iterate_openMap {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) :
    IsOpenMap ((criticalIter d c)^[n]) := by
  induction n with
  | zero => intro s hs; simpa using hs
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (criticalIter_isOpenMap hd c).comp ih

/-- On a noncritical component itinerary, the genuine iterate
bijection has an actual holomorphic inverse. -/
theorem exists_inverse_component_iterate {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : z∈interior (filledJuliaSet d c)) (n : ℕ)
    (havoid : ∀ i<n,0∉fatouComponent d c ((criticalIter d c)^[i] z)) :
    let U := fatouComponent d c z
    let V := fatouComponent d c ((criticalIter d c)^[n] z)
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G V ∧ MapsTo G V U ∧ LeftInvOn G ((criticalIter d c)^[n]) U := by
  intro U V
  let F := (criticalIter d c)^[n]
  have hB : BijOn F U V := noncritical_iterates_bijOn hd hz n havoid
  let G := invFunOn F U
  have hL : LeftInvOn G F U := hB.injOn.leftInvOn_invFunOn
  have hR : RightInvOn G F V := hB.surjOn.rightInvOn_invFunOn
  have hMap : MapsTo G V U := hB.surjOn.mapsTo_invFunOn
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hVo : IsOpen V := fatouComponent_isOpen _ _ _
  have hc : ContinuousOn G V := by
    rw [← hB.image_eq]
    exact ((actual_iterate_openMap hd c n).domRestrict hUo).continuousOn_image_of_leftInvOn hL
  refine ⟨G,fun v hv=>?_,hMap,hL⟩
  have hmult : cycleMultiplier d c (G v) n≠0 := by
    intro hm
    obtain ⟨i,hi,he⟩ := (cycleMultiplier_eq_zero_iff hd c (G v) n).mp hm
    have hI := iterate_image_fatouComponent hd hz i
    apply havoid i hi
    rw [← hI]
    exact ⟨G v,hMap hv,he⟩
  have hD : HasDerivAt G (cycleMultiplier d c (G v) n)⁻¹ v :=
    HasDerivAt.of_local_left_inverse (hc.continuousAt (hVo.mem_nhds hv))
      (hasDerivAt_orbitPoint d c (G v) n) hmult
      ((show ∀ᶠ u in 𝓝 v,u∈V from hVo.mem_nhds hv).mono hR)
  exact hD.differentiableAt.differentiableWithinAt

/-- The component containing a parabolic petal is periodic, and
its periodic cycle contains the unique critical point. -/
theorem actual_parabolic_component_captures_critical {d q : ℕ} (hd : 2≤d)
    {c b : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1) :
    ∃ z∈interior (filledJuliaSet d c),
      (criticalIter d c)^[q] '' fatouComponent d c z=fatouComponent d c z ∧
      (∃ i<q,(0:ℂ)∈fatouComponent d c ((criticalIter d c)^[i] z)) ∧
      (∃ P : Set ℂ,IsOpen P ∧ z∈P ∧ P⊆fatouComponent d c z ∧
        ∀ w∈P,Tendsto (fun j : ℕ=>((criticalIter d c)^[q])^[j] w) atTop (𝓝 b)) := by
  obtain ⟨z,η,P,hη,hzP,hzne,hPo,hPI,hPmap,hPconv,hFz,hdisk,hdispl,hnear⟩ :=
    actual_parabolic_petal_disks hd hq hfix hμ
  let f := criticalIter d c
  let F := f^[q]
  let U := fatouComponent d c z
  have hzI := hPI hzP
  have hzU : z∈U := mem_connectedComponentIn hzI
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hUK : U⊆filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  have hBall (y : ℂ) (hy : y∈U) {ρ : ℝ} (hρ : 0<ρ) (h : ball y ρ⊆P) : ball y ρ⊆U := by
    have hY : y∈connectedComponentIn (interior (filledJuliaSet d c)) z := hy
    rw [show U=fatouComponent d c y from connectedComponentIn_eq hY]
    exact isPreconnected_ball.subset_connectedComponentIn (mem_ball_self hρ) (h.trans hPI)
  have hFU : F z∈U := by
    have hb := (hdisk 0).2
    have hr : 0<η*‖z-b‖ := mul_pos hη (norm_pos_iff.mpr (sub_ne_zero.mpr hzne))
    exact hBall z hzU hr hb hnear
  have hper : F '' U=U := (iterate_image_fatouComponent hd hzI q).trans
    (connectedComponentIn_eq hFU).symm
  have hFmaps : MapsTo F U U := by
    intro w hw
    rw [← hper]
    exact ⟨w,hw,rfl⟩
  have hmem (j : ℕ) : F^[j] z∈U := hFmaps.iterate j hzU
  have hUimg (j : ℕ) : F^[j] '' U=U := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ',image_comp,ih,hper]
  have hcomp (j : ℕ) : fatouComponent d c (f^[q*j] z)=U := by
    rw [Function.iterate_mul]
    exact (connectedComponentIn_eq (hmem j)).symm
  have hcap : ∃ i<q,(0:ℂ)∈fatouComponent d c (f^[i] z) := by
    by_contra! hnone
    have havoid (n : ℕ) : (0:ℂ)∉fatouComponent d c (f^[n] z) := by
      let m := n/q
      let i := n%q
      have hi : i<q := Nat.mod_lt _ hq
      have hn : n=i+q*m := (Nat.mod_add_div n q).symm
      rw [hn,Function.iterate_add_apply]
      have he := iterate_image_fatouComponent hd hzI (q*m)
      have hzI' : f^[q*m] z∈interior (filledJuliaSet d c) :=
        (connectedComponentIn_subset _ _) (by rw [Function.iterate_mul]; exact hmem m)
      have he' := iterate_image_fatouComponent hd hzI' i
      rw [hcomp m,iterate_image_fatouComponent hd hzI i] at he'
      rw [← he']
      exact hnone i hi
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_filledJuliaSet hd c).isBounded
    have hsmall : ∀ᶠ j : ℕ in atTop,
        ‖F (F^[j] z)-F^[j] z‖/‖F^[j] z-b‖<η := hdispl.eventually_lt_const hη
    have hineq : ∀ᶠ j : ℕ in atTop,
        ‖F z-z‖ ≤ (2*M/η)*(‖F (F^[j] z)-F^[j] z‖/‖F^[j] z-b‖) := by
      filter_upwards [hsmall] with j hj
      obtain ⟨G,hG,hGmap,hGleft⟩ := exists_inverse_component_iterate hd hzI (q*j)
        (fun i _=>havoid i)
      rw [hcomp j] at hG hGmap
      rw [Function.iterate_mul] at hGleft
      let y := F^[j] z
      have hyne : y≠b := (hdisk j).1
      have hyN : 0<‖y-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
      have hr : 0<η*‖y-b‖ := mul_pos hη hyN
      have hball : ball y (η*‖y-b‖)⊆U := hBall y (hmem j) hr (hdisk j).2
      have hFy : F y∈ball y (η*‖y-b‖) := by
        apply mem_ball_iff_norm.mpr
        exact (div_lt_iff₀ hyN).mp hj
      have h := RayNormalFamily.osc (hG.mono hball) (C:=M)
        (fun a ha=>hM _ (hUK (hGmap (hball ha)))) hFy
      have hyG : G y=z := hGleft hzU
      have hFyG : G (F y)=F z := by
        rw [show F y=F^[j] (F z) by
          exact (Function.iterate_succ_apply' F j z).symm.trans (Function.iterate_succ_apply F j z)]
        exact hGleft hFU
      rw [hyG,hFyG] at h
      convert h using 1; dsimp [y]; ring
    have hzero : Tendsto (fun j : ℕ=>(2*M/η)*(‖F (F^[j] z)-F^[j] z‖/‖F^[j] z-b‖))
        atTop (𝓝 0) := by
      simpa using hdispl.const_mul (2*M/η)
    have he := ge_of_tendsto hzero hineq
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hFz)).not_ge he
  refine ⟨z,hzI,hper,hcap,P∩U,hPo.inter hUo,⟨hzP,hzU⟩,inter_subset_right,?_⟩
  exact fun w hw=>hPconv w hw.1


/-- Holomorphic normality propagates convergence on the attracting
petal to every point of its actual periodic component. -/
theorem petal_convergence_on_component {d q : ℕ} (hd : 2≤d) {c b z : ℂ}
    (hz : z∈interior (filledJuliaSet d c))
    {P : Set ℂ} (hPo : IsOpen P) (hzP : z∈P)
    (hP : P⊆fatouComponent d c z)
    (hconv : ∀ w∈P,Tendsto (fun j : ℕ=>((criticalIter d c)^[q])^[j] w) atTop (𝓝 b)) :
    ∀ w∈fatouComponent d c z,Tendsto (fun j : ℕ=>((criticalIter d c)^[q])^[j] w) atTop (𝓝 b) := by
  let U := fatouComponent d c z
  let F := (criticalIter d c)^[q]
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hUK : U⊆filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  have hFmap : MapsTo F (filledJuliaSet d c) (filledJuliaSet d c) := by
    intro w hw
    apply (mem_filledJuliaSet_iff_green hd).mpr
    rw [show F w=(criticalIter d c)^[q] w from rfl,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd hw,mul_zero]
  have hdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate q
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_filledJuliaSet hd c).isBounded
  intro w hw
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨g,hg,hgl⟩ := RayNormalFamily.montel (𝒰:=𝒰) (F:=fun j : ℕ=>F^[j]) hUo
    (fun x hx=>by
      obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hUo x hx
      exact ⟨r,hr,M,Eventually.of_forall fun j=>⟨(hdiff.iterate j).differentiableOn,
        fun a ha=>hM _ (hFmap.iterate j (hUK (hrU ha)))⟩⟩)
  have he : ∀ x∈P,g x=b := fun x hx=>tendsto_nhds_unique (hgl.tendsto_at (hP hx))
    ((hconv x hx).mono_left h𝒰)
  have hevent : g=ᶠ[𝓝 z] (fun _=>b) :=
    (show ∀ᶠ x in 𝓝 z,x∈P from hPo.mem_nhds hzP).mono he
  have hall := (hg.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_connectedComponentIn (mem_connectedComponentIn hz) hevent
  have h := hgl.tendsto_at hw
  rwa [hall hw] at h

/-- Fatou's parabolic critical capture in the actual unicritical
family: some positive critical-orbit subsequence converges to the
given parabolic point, and the actual critical value is in a
periodic Fatou component of the same return depth. -/
theorem actual_parabolic_critical_capture {d q : ℕ} (hd : 2≤d) {c b : ℂ}
    (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b) (hμ : cycleMultiplier d c b q=1) :
    (0:ℂ)∈interior (filledJuliaSet d c) ∧ c∈interior (filledJuliaSet d c) ∧
    (criticalIter d c)^[q] '' fatouComponent d c c=fatouComponent d c c ∧
    ∃ j : ℕ,0<j ∧ Tendsto (fun k : ℕ=>criticalOrbit d c (q*k+j)) atTop (𝓝 b) := by
  obtain ⟨z,hzI,hper,⟨i,hi,h0⟩,P,hPo,hzP,hP,hconv⟩ :=
    actual_parabolic_component_captures_critical hd hq hfix hμ
  let f := criticalIter d c
  let U := fatouComponent d c z
  have hUI : U⊆interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  have h0I : (0:ℂ)∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ h0
  have hcI : c∈interior (filledJuliaSet d c) := by
    rw [← preimage_interior_filled hd c] at h0I
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using h0I
  obtain ⟨a,ha,hea⟩ : (0:ℂ)∈f^[i] '' U := by
    rw [iterate_image_fatouComponent hd hzI i]
    exact h0
  have hmain : f^[q-i] 0∈U := by
    rw [← hea,← Function.iterate_add_apply,Nat.sub_add_cancel hi.le]
    change f^[q] a∈fatouComponent d c z
    rw [← hper]
    exact ⟨a,ha,rfl⟩
  have hconvU := petal_convergence_on_component hd hzI hPo hzP hP hconv
  have hlimit := hconvU _ hmain
  have him : f^[i+1] '' U=fatouComponent d c c := by
    rw [Function.iterate_succ',image_comp]
    have heq : f^[i] '' U=fatouComponent d c 0 :=
      (iterate_image_fatouComponent hd hzI i).trans (connectedComponentIn_eq h0)
    rw [heq,image_fatouComponent hd h0I]
    simp [criticalIter,zero_pow (show d≠0 by omega)]
  have hcritPer : f^[q] '' fatouComponent d c c=fatouComponent d c c := by
    rw [← him,← image_comp,← Function.iterate_add,add_comm,Function.iterate_add,image_comp,hper]
  refine ⟨h0I,hcI,hcritPer,q-i,by omega,?_⟩
  refine hlimit.congr fun k=>?_
  simp only [criticalOrbit,← Function.iterate_mul,← Function.iterate_add_apply,f]

end GeneralMultibrot.ParabolicCriticalBasin
