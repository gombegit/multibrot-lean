/-
SPDX-License-Identifier: Apache-2.0
Actual internal conformal charts and center phase distinctness for
degree-d superattracting critical cycles. The actual Fatou component
is used, with its verified connected complement and polynomial image.
-/
module
public import GeneralMultibrot.PrimitiveHullExterior
public import GeneralMultibrot.ActualPeriodicParameterLanding
public import GeneralMultibrot.FatouComponentCover
public import GeneralMultibrot.CriticalFatouSheet
public import GeneralMultibrot.ProperExterior
public import GeneralMultibrot.LittleCycleDynamics

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.CenterBasinChart

noncomputable section

/-- Actual normalization and both holomorphic directions of a
Riemann map of the true interior Fatou component. -/
structure BasinDisc (U : Set ℂ) (z₀ : ℂ) where
  φ : ℂ→ℂ
  ψ : ℂ→ℂ
  normφ : TauCeti.IsNormalizedRiemannMapOn φ U z₀
  ψholo : DifferentiableOn ℂ ψ (ball 0 1)
  ψbij : BijOn ψ (ball 0 1) U
  inv : InvOn φ ψ (ball 0 1) U
  ψ0 : ψ 0=z₀

/-- The true Fatou component is bounded and simply connected.
All topological inputs are actual verified full-component theorems. -/
theorem fatou_basin_disc {d : ℕ} (hd : 2≤d) (c z : ℂ)
    (hz : z∈interior (filledJuliaSet d c)) :
    Nonempty (BasinDisc (fatouComponent d c z) z) := by
  let U := fatouComponent d c z
  have hUo : IsOpen U := fatouComponent_isOpen d c z
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr hz
  have hUb : Bornology.IsBounded U := (isCompact_filledJuliaSet hd c).isBounded.subset
    ((connectedComponentIn_subset _ _).trans interior_subset)
  have hUcb : ¬ Bornology.IsBounded Uᶜ := fun h=>NormedSpace.unbounded_univ ℝ ℂ
    (by simpa using h.union hUb)
  have hFull := fatouComponent_compl_preconnected hd c z
  have hSC := TauCeti.isSimplyConnected_of_filledHull_subset hUo hUc (TauCeti.filledHull_eq_self hFull hUcb).le
  have hUproper : U≠univ := by
    intro he;exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  have hzU : z∈U := mem_connectedComponentIn hz
  obtain ⟨φ,hφ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hUo hSC hUproper hzU
  let ψ := Function.invFunOn φ U
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hφ.differentiableOn hUo hφ.injOn
    rwa [hφ.image_eq] at h
  have hψb : BijOn ψ (ball 0 1) U := hφ.bijOn.symm hφ.bijOn.invOn_invFunOn.symm
  have hInv : InvOn φ ψ (ball 0 1) U := hφ.bijOn.invOn_invFunOn.symm
  have hψ0 : ψ 0=z := hφ.injOn (hψb.mapsTo (mem_ball_self one_pos)) hzU
    (by rw [hφ.map_base];exact hφ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  exact ⟨⟨φ,ψ,hφ,hψ,hψb,hInv,hψ0⟩⟩

/-- At an actual superattracting center, the whole positive orbit lies
inside the filled set, independent of the primitive hypothesis. -/
theorem center_orbit_interior {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0) :
    ∀ j,criticalOrbit d c j∈interior (filledJuliaSet d c) := by
  have hmult : cycleMultiplier d c 0 p=0 := (cycleMultiplier_eq_zero_iff hd c 0 p).mpr
    ⟨0,hp,by simp⟩
  have h0 : (0:ℂ)∈interior (filledJuliaSet d c) :=
    attracting_point_interior_filled hd ⟨hp,hPer⟩ (by rw [hmult,norm_zero];norm_num)
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    change (criticalIter d c)^[j+1] 0∈interior (filledJuliaSet d c)
    rw [iterate_succ_apply']
    change criticalOrbit d c j∈criticalIter d c ⁻¹' interior (filledJuliaSet d c)
    rwa [preimage_interior_filled hd c]

/-- A holomorphic selfmap of the unit disk fixing zero with derivative
zero cannot fix any other disk point. The equality case of Schwarz
is checked, not stated as a new dynamical uniqueness premise. -/
theorem disk_superattracting_fixed_unique {h : ℂ→ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hMap : MapsTo h (ball 0 1) (ball 0 1))
    (h0 : h 0=0) (hd : deriv h 0=0) {z : ℂ} (hz : z∈ball 0 1) (hfix : h z=z) :
    z=0 := by
  by_contra hz0
  have hm : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    rw [h0]
    exact hMap.mono_right ball_subset_closedBall
  have hEq : ‖dslope h 0 z‖=(1:ℝ)/1 := by rw [dslope_of_ne _ hz0,slope_def_field,h0,hfix,sub_zero,div_self hz0,norm_one,div_self one_ne_zero]
  have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hh hm hz hEq
  have hDer : HasDerivAt (fun w : ℂ=>h 0+(w-0) • dslope h 0 z) (dslope h 0 z) 0 := by
    simpa [smul_eq_mul] using ((hasDerivAt_id (0:ℂ)).mul_const (dslope h 0 z)).const_add (h 0)
  have hE : h=ᶠ[𝓝 (0:ℂ)] (fun w : ℂ=>h 0+(w-0) • dslope h 0 z) :=
    isOpen_ball.eventually_mem (mem_ball_self one_pos) |>.mono he
  have hD' := (hDer.congr_of_eventuallyEq hE).deriv
  rw [←hD',hd,norm_zero] at hEq
  norm_num at hEq

/-- The actual critical immediate basin contains no other point fixed
by its superattracting return. This is obtained from its genuine
Riemann chart and the derivative-zero disk map. -/
theorem center_return_fixed_unique {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    {z : ℂ} (hz : z∈fatouComponent d c 0) (hFix : (criticalIter d c)^[p] z=z) :
    z=0 := by
  have h0 := center_orbit_interior hd hp hPer 0
  simp only [criticalOrbit_zero] at h0
  let U := fatouComponent d c 0
  obtain ⟨G⟩ := fatou_basin_disc hd c 0 h0
  let F := (criticalIter d c)^[p]
  have hPer' : F 0=0 := hPer
  have hFix' : F z=z := hFix
  have hF : MapsTo F U U := by
    intro w hw
    have he := mem_image_of_mem F hw
    change F w∈(criticalIter d c)^[p] '' fatouComponent d c 0 at he
    rw [iterate_image_fatouComponent hd h0 p,hPer] at he
    exact he
  let h := G.φ∘F∘G.ψ
  have hh : DifferentiableOn ℂ h (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
    (hF.comp G.ψbij.mapsTo)
  have hMap : MapsTo h (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hh0 : h 0=0 := by
    change G.φ (F (G.ψ 0))=0
    rw [G.ψ0,hPer',G.normφ.map_base]
  have hFder : deriv F 0=0 := by
    rw [deriv_iterate_eq_cycleMultiplier]
    exact (cycleMultiplier_eq_zero_iff hd c 0 p).mpr ⟨0,hp,by simp⟩
  have hDer : deriv h 0=0 := by
    have hψd := (G.ψholo.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have hFd : HasDerivAt F 0 (G.ψ 0) := by
      have hFz := ((iterate_holo d c p) (0:ℂ)).hasDerivAt
      change HasDerivAt F (deriv F 0) 0 at hFz
      rw [hFder] at hFz
      simpa [G.ψ0] using hFz
    have hφd : HasDerivAt G.φ (deriv G.φ 0) (F (G.ψ 0)) := by
      rw [G.ψ0,hPer']
      exact (G.normφ.differentiableOn.differentiableAt
        ((fatouComponent_isOpen d c 0).mem_nhds G.normφ.base_mem)).hasDerivAt
    simpa [h] using (hφd.comp 0 (hFd.comp 0 hψd)).deriv
  have hzh : G.φ z∈ball 0 1 := G.normφ.mapsTo hz
  have hfixed : h (G.φ z)=G.φ z := by
    change G.φ (F (G.ψ (G.φ z)))=G.φ z
    rw [G.inv.2 hz,hFix']
  have he := disk_superattracting_fixed_unique hh hMap hh0 hDer hzh hfixed
  exact G.normφ.injOn hz G.normφ.base_mem (he.trans G.normφ.map_base.symm)


/-- No positive phase before the exact critical period belongs to
the same actual Fatou component as zero. -/
theorem center_phase_noncritical {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0)
    {j : ℕ} (hj : 0<j) (hjp : j<p) :
    0∉fatouComponent d c ((criticalIter d c)^[j] 0) := by
  intro h
  have hInt := center_orbit_interior hd hp hPer j
  have hphase : (criticalIter d c)^[j] 0∈fatouComponent d c ((criticalIter d c)^[j] 0) :=
    mem_connectedComponentIn hInt
  have hComp : fatouComponent d c 0=fatouComponent d c ((criticalIter d c)^[j] 0) :=
    (connectedComponentIn_eq h).symm
  have hFix : (criticalIter d c)^[p] ((criticalIter d c)^[j] 0)=(criticalIter d c)^[j] 0 := by
    rw [←iterate_add_apply,add_comm,iterate_add_apply,hPer]
  exact hExact j hj hjp (center_return_fixed_unique hd hp hPer (hComp.symm ▸ hphase) hFix)

/-- The actual critical return to the critical Fatou component has
just one preimage of the center in the component. All other phases
are noncritical and their true iterate maps are injective. -/
theorem center_return_zero_unique {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0)
    {z : ℂ} (hz : z∈fatouComponent d c 0) (he : (criticalIter d c)^[p] z=0) :
    z=0 := by
  let F := criticalIter d c
  have h0 := center_orbit_interior hd hp hPer 0
  have h1 := center_orbit_interior hd hp hPer 1
  simp only [criticalOrbit_zero] at h0
  change F 0∈interior (filledJuliaSet d c) at h1
  have hAvoid : ∀ i<p-1,0∉fatouComponent d c (F^[i] (F 0)) := by
    intro i hi
    rw [←iterate_succ_apply]
    exact center_phase_noncritical hd hp hPer hExact (by omega) (by omega)
  have hBij := noncritical_iterates_bijOn hd h1 (p-1) hAvoid
  have hFz : F z∈fatouComponent d c (F 0) := by
    rw [←image_fatouComponent hd h0]
    exact mem_image_of_mem F hz
  have hF0 : F 0∈fatouComponent d c (F 0) := mem_connectedComponentIn h1
  have heq : F^[p-1] (F z)=F^[p-1] (F 0) := by
    rw [←iterate_succ_apply,←iterate_succ_apply,show (p-1).succ=p by omega]
    exact he.trans hPer.symm
  have hFz0 := hBij.injOn hFz hF0 heq
  change z^d+c=0^d+c at hFz0
  rw [zero_pow (by omega : d≠0)] at hFz0
  exact eq_zero_of_pow_eq_zero (add_right_cancel hFz0)

/-- The return's actual ramification at zero has exact order d.
Its first unicritical step is z^d+c, and the remaining orbit avoids
zero until the marked return. -/
theorem center_return_order {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0) :
    analyticOrderAt ((criticalIter d c)^[p]) 0=(d:ℕ∞) := by
  let F := criticalIter d c
  let R := F^[p-1]
  let S := fun w : ℂ=>R (w+c)
  let V := fun w : ℂ=>w^d
  have hRder : deriv R c≠0 := by
    change deriv ((criticalIter d c)^[p-1]) c≠0
    rw [deriv_iterate_eq_cycleMultiplier]
    intro hn
    obtain ⟨j,hj,hz⟩ := (cycleMultiplier_eq_zero_iff hd c c (p-1)).mp hn
    have he : F^[j] c=F^[j+1] 0 := by rw [iterate_succ_apply];simp [F,criticalIter,zero_pow (by omega : d≠0)]
    exact hExact (j+1) (by omega) (by omega) (he ▸ hz)
  have hS0 : S 0=0 := by
    change F^[p-1] (0+c)=0
    rw [zero_add,show c=F 0 by simp [F,criticalIter,zero_pow (by omega : d≠0)],←iterate_succ_apply,
      show (p-1).succ=p by omega]
    exact hPer
  have hSa : AnalyticAt ℂ S 0 := ((iterate_holo d c (p-1)).comp (differentiable_id.add_const c)).analyticAt _
  have hSder : deriv S 0≠0 := by
    have hR' : HasDerivAt R (deriv R c) ((fun w : ℂ=>w+c) 0) := by
      simpa [R] using ((iterate_holo d c (p-1)) c).hasDerivAt
    have hAdd : HasDerivAt (fun w : ℂ=>w+c) 1 0 := by
      simpa only [id_eq] using ((hasDerivAt_id (0:ℂ)).add_const c)
    have h := hR'.comp 0 hAdd
    have h' : HasDerivAt S (deriv R c) 0 := by
      change HasDerivAt (R∘fun w : ℂ=>w+c) (deriv R c) 0
      simpa only [mul_one] using h
    rw [h'.deriv]
    exact hRder
  have hSOrd := hSa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hS0 hSder
  have hV : AnalyticAt ℂ V 0 := analyticAt_id.pow d
  have hF : F^[p]=S∘V := by
    funext w
    rw [←show (p-1).succ=p by omega,iterate_succ_apply]
    rfl
  have hV0 : V 0=0 := zero_pow (by omega : d≠0)
  have hSa' : AnalyticAt ℂ S (V 0) := by rwa [hV0]
  rw [show (criticalIter d c)^[p]=S∘V from hF,hSa'.analyticOrderAt_comp hV,hV0,hSOrd,one_mul]
  rw [show (fun x : ℂ=>V x-0)=V by funext x;rw [sub_zero]]
  change analyticOrderAt ((id:ℂ→ℂ)^d) 0=(d:ℕ∞)
  simp [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]

/-- The actual center-basin return in a normalized conformal chart
has only the origin as zero and exact analytic order d there. -/
theorem chart_return_order {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0)
    (G : BasinDisc (fatouComponent d c 0) 0) :
    let h := G.φ ∘ ((criticalIter d c)^[p]) ∘ G.ψ
    DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0=0 ∧
      analyticOrderAt h 0=(d:ℕ∞) ∧
      ∀ z∈ball (0:ℂ) 1,h z=0→z=0 := by
  dsimp only
  let U := fatouComponent d c 0
  let F := (criticalIter d c)^[p]
  have h0 : (0:ℂ)∈interior (filledJuliaSet d c) := by simpa using center_orbit_interior hd hp hPer 0
  have hF : MapsTo F U U := by
    intro w hw
    have he := mem_image_of_mem F hw
    change F w∈(criticalIter d c)^[p] '' fatouComponent d c 0 at he
    rw [iterate_image_fatouComponent hd h0 p,hPer] at he
    exact he
  let h := G.φ∘F∘G.ψ
  have hh : DifferentiableOn ℂ h (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
    (hF.comp G.ψbij.mapsTo)
  have hMap : MapsTo h (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hh0 : h 0=0 := by
    change G.φ (F (G.ψ 0))=0
    rw [G.ψ0,show F 0=0 from hPer,G.normφ.map_base]
  refine ⟨hh,hMap,hh0,?_ ,?_⟩
  · have hψ := G.ψholo.analyticAt (ball_mem_nhds _ one_pos)
    have hφ := G.normφ.differentiableOn.analyticAt
      ((fatouComponent_isOpen d c 0).mem_nhds G.normφ.base_mem)
    have hφder := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn
      (fatouComponent_isOpen d c 0) G.normφ.differentiableOn G.normφ.injOn G.normφ.base_mem
    have hψder := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
      G.ψholo G.ψbij.injOn (mem_ball_self one_pos)
    have hF' : AnalyticAt ℂ F 0 := (iterate_holo d c p).analyticAt _
    have hFa : AnalyticAt ℂ F (G.ψ 0) := by rwa [G.ψ0]
    have hFψ : AnalyticAt ℂ (F∘G.ψ) 0 := hFa.comp hψ
    have hFψ0 : (F∘G.ψ) 0=0 := by simp [G.ψ0,show F 0=0 from hPer]
    have hEq := (show AnalyticAt ℂ G.φ ((F∘G.ψ) 0) by rwa [hFψ0]).analyticOrderAt_comp hFψ
    change analyticOrderAt (G.φ∘(F∘G.ψ)) 0=(d:ℕ∞)
    rw [hEq,hFψ0,hφ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero G.normφ.map_base hφder,
      one_mul,show (fun z : ℂ=>(F∘G.ψ) z-0)=F∘G.ψ by funext z; simp]
    have hOrder := (show AnalyticAt ℂ F (G.ψ 0) by rwa [G.ψ0]).analyticOrderAt_comp hψ
    rw [hOrder,hψ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hψder,G.ψ0,mul_one]
    exact center_return_order hd hp hPer hExact
  · intro z hz hzero
    have hFz : F (G.ψ z)∈U := hF (G.ψbij.mapsTo hz)
    have he : F (G.ψ z)=0 := G.normφ.injOn hFz G.normφ.base_mem
      (hzero.trans G.normφ.map_base.symm)
    have hψz : G.ψ z=0 := center_return_zero_unique hd hp hPer hExact (G.ψbij.mapsTo hz) he
    exact G.ψbij.injOn hz (mem_ball_self one_pos) (hψz.trans G.ψ0.symm)


/-- Interior of the actual filled set is fully invariant under all
actual polynomial iterates. -/
theorem iterate_preimage_interior {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) :
    (criticalIter d c)^[n] ⁻¹' interior (filledJuliaSet d c)=interior (filledJuliaSet d c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext z
    rw [mem_preimage,iterate_succ_apply']
    change (criticalIter d c)^[n] z∈criticalIter d c ⁻¹' interior (filledJuliaSet d c) ↔ _
    rw [preimage_interior_filled hd c,←mem_preimage,ih]

/-- The actual conjugated center return is proper in the disk:
the preimage of any closed strictly smaller-radius disk lies in a
compactly smaller-radius disk. This follows from the verified
actual filled-interior invariance and component closure separation. -/
theorem chart_return_proper_radius {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (G : BasinDisc (fatouComponent d c 0) 0)
    {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ s<1,∀ z∈ball (0:ℂ) 1,
      ‖G.φ ((criticalIter d c)^[p] (G.ψ z))‖≤r→‖z‖≤s := by
  let U := fatouComponent d c 0
  let F := (criticalIter d c)^[p]
  have h0 : (0:ℂ)∈interior (filledJuliaSet d c) := by simpa using center_orbit_interior hd hp hPer 0
  have hF : MapsTo F U U := by
    intro w hw
    have he := mem_image_of_mem F hw
    change F w∈(criticalIter d c)^[p] '' fatouComponent d c 0 at he
    rw [iterate_image_fatouComponent hd h0 p,hPer] at he
    exact he
  have hUc : IsCompact (closure U) := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure
    (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c))
  have hUsub : U⊆interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  let K := G.ψ '' closedBall (0:ℂ) r
  have hK : IsCompact K := (isCompact_closedBall 0 r).image_of_continuousOn
    (G.ψholo.continuousOn.mono (closedBall_subset_ball hr'))
  have hKU : K⊆U := image_subset_iff.mpr (G.ψbij.mapsTo.mono (closedBall_subset_ball hr') subset_rfl)
  let C := closure U∩F⁻¹' K
  have hCc : IsCompact C := hUc.inter_right (hK.isClosed.preimage (iterate_holo d c p).continuous)
  have hCU : C⊆U := by
    intro z hz
    have hFz : F z∈interior (filledJuliaSet d c) := hUsub (hKU hz.2)
    have hzI : z∈interior (filledJuliaSet d c) := by
      change z∈(criticalIter d c)^[p] ⁻¹' interior (filledJuliaSet d c) at hFz
      rwa [iterate_preimage_interior hd c] at hFz
    have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
      simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl (0:ℂ)
    exact (hcl hz.1).resolve_right (fun h=>h hzI)
  have hCc' : IsCompact ((norm ∘ G.φ) '' C) := hCc.image_of_continuousOn
    ((G.normφ.differentiableOn.continuousOn.mono hCU).norm)
  have hC0 : (0:ℂ)∈C := by
    refine ⟨subset_closure G.normφ.base_mem,?_⟩
    change F 0∈K
    rw [show F 0=0 from hPer]
    exact ⟨0,mem_closedBall_self hr.le,G.ψ0⟩
  obtain ⟨s,⟨w,hw,rfl⟩,hs⟩ := hCc'.exists_isGreatest ⟨0,⟨0,hC0,by simp [G.normφ.map_base]⟩⟩
  refine ⟨_,mem_ball_zero_iff.mp (G.normφ.mapsTo (hCU hw)),fun z hz hzr=>?_⟩
  have hψz : G.ψ z∈U := G.ψbij.mapsTo hz
  have hFz : F (G.ψ z)∈U := hF hψz
  have hzC : G.ψ z∈C := by
    refine ⟨subset_closure hψz,?_⟩
    change F (G.ψ z)∈G.ψ '' closedBall 0 r
    exact ⟨G.φ (F (G.ψ z)),mem_closedBall_zero_iff.mpr hzr,G.inv.2 hFz⟩
  have hle := hs (mem_image_of_mem (norm ∘ G.φ) hzC)
  change ‖G.φ (G.ψ z)‖≤_ at hle
  rwa [G.inv.1 hz] at hle


/-- A genuinely proper holomorphic disk map with its only zero at
the origin, of order d, is a rotation times z^d. This is proved via
the analytic removable factor and two maximum modulus inequalities,
not accepted as a finite Blaschke-product classification. -/
theorem proper_disk_single_zero_power {h : ℂ→ℂ} {d : ℕ} (hd : 0<d)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hMap : MapsTo h (ball 0 1) (ball 0 1))
    (hOrder : analyticOrderAt h 0=(d:ℕ∞))
    (hZero : ∀ z∈ball (0:ℂ) 1,h z=0→z=0)
    (hProper : ∀ r : ℝ,0<r→ r<1→∃ s<1,∀ z∈ball (0:ℂ) 1,‖h z‖≤r→‖z‖≤s) :
    ∃ μ : ℂ,‖μ‖=1∧∀ z∈ball (0:ℂ) 1,h z=μ*z^d := by
  classical
  have hA := hh.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
  obtain ⟨g,hgA,hg0,hgEq⟩ := hA.analyticOrderAt_eq_natCast.mp hOrder
  let q := fun z : ℂ=>if z=0 then g 0 else h z/z^d
  have hq0 : q 0=g 0 := by simp [q]
  have hqNear : q=ᶠ[𝓝 (0:ℂ)] g := by
    filter_upwards [hgEq] with z hz
    by_cases h : z=0
    · simp [h,q]
    · simp only [q,ite_eq_right h]
      rw [hz,sub_zero,smul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  have hq : DifferentiableOn ℂ q (ball 0 1) := by
    intro z hz
    by_cases hz0 : z=0
    · subst z
      exact (hgA.differentiableAt.congr_of_eventuallyEq hqNear).differentiableWithinAt
    · have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).div
        ((differentiable_id.pow d).differentiableAt) (pow_ne_zero _ hz0)
      have he : q=ᶠ[𝓝 z] fun w=>h w/w^d := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [q,hw]
      exact (h1.congr_of_eventuallyEq he).differentiableWithinAt
  have hFactor : ∀ z∈ball (0:ℂ) 1,h z=z^d*q z := by
    have h0 : h 0=0 := by
      have he := hgEq.self_of_nhds
      simpa [zero_pow hd.ne'] using he
    intro z hz
    by_cases h : z=0
    · simp [h,h0,zero_pow hd.ne']
    · simp [q,h,mul_div_cancel₀ _ (pow_ne_zero _ h)]
  have hqne : ∀ z∈ball (0:ℂ) 1,q z≠0 := by
    intro z hz
    by_cases h : z=0
    · simpa [h,hq0] using hg0
    · intro hqz
      exact h (hZero z hz (by rw [hFactor z hz,hqz,mul_zero]))
  have hqUpper : ∀ z∈ball (0:ℂ) 1,‖q z‖≤1 := by
    intro z hz
    by_contra! hn
    have hcont : Continuous (fun r : ℝ=>r^d*‖q z‖) := (continuous_id.pow d).mul continuous_const
    have hbig : ∀ᶠ r : ℝ in 𝓝 1,1<r^d*‖q z‖ :=
      hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hn))
    obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hbig
    let r := 1-(min e (1-‖z‖))/2
    have hz1 := mem_ball_zero_iff.mp hz
    have hm : 0<min e (1-‖z‖) := lt_min he (sub_pos.mpr hz1)
    have hr1 : r<1 := by dsimp [r];linarith
    have hrz : ‖z‖<r := by dsimp [r];linarith [min_le_right e (1-‖z‖)]
    have hr : 0<r := (norm_nonneg _).trans_lt hrz
    have hrE : r∈ball (1:ℝ) e := by
      rw [mem_ball,Real.dist_eq,abs_of_neg (by linarith)]
      dsimp [r];linarith [min_le_left e (1-‖z‖)]
    have hLarge : 1<r^d*‖q z‖ := hE hrE
    have hqc : DiffContOnCl ℂ q (ball 0 r) :=
      (hq.mono (by rw [closure_ball _ hr.ne'];exact closedBall_subset_ball hr1)).diffContOnCl
    have hSphere (w : ℂ) (hw : w∈frontier (ball 0 r)) : ‖q w‖≤1/r^d := by
      rw [frontier_ball (0:ℂ) hr.ne',mem_sphere_iff_norm,sub_zero] at hw
      have hw1 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (hw ▸ hr1)
      have he := (mem_ball_zero_iff.mp (hMap hw1)).le
      rw [hFactor w hw1,norm_mul,norm_pow,hw] at he
      exact (le_div_iff₀ (pow_pos hr _)).mpr (by simpa [mul_comm] using he)
    have hBound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hqc hSphere
      (subset_closure (mem_ball_zero_iff.mpr hrz))
    rw [le_div_iff₀ (pow_pos hr _)] at hBound
    nlinarith
  have hqLower : ∀ z∈ball (0:ℂ) 1,1≤‖q z‖ := by
    intro z hz
    by_contra! hn
    obtain ⟨a,haz,ha1⟩ := exists_between hn
    have ha : 0<a := (norm_nonneg _).trans_lt haz
    obtain ⟨s,hs,hsProper⟩ := hProper a ha ha1
    obtain ⟨r,hr,hr1⟩ := exists_between (max_lt hs (mem_ball_zero_iff.mp hz))
    have hrz := (le_max_right s ‖z‖).trans_lt hr
    have hrs := (le_max_left s ‖z‖).trans_lt hr
    have hr0 : 0<r := (norm_nonneg _).trans_lt hrz
    have hRecip : DifferentiableOn ℂ (fun w=> (q w)⁻¹) (ball 0 1) := hq.inv hqne
    have hqc : DiffContOnCl ℂ (fun w=>(q w)⁻¹) (ball 0 r) :=
      (hRecip.mono (by rw [closure_ball _ hr0.ne'];exact closedBall_subset_ball hr1)).diffContOnCl
    have hSphere (w : ℂ) (hw : w∈frontier (ball 0 r)) : ‖(q w)⁻¹‖≤1/a := by
      rw [frontier_ball (0:ℂ) hr0.ne',mem_sphere_iff_norm,sub_zero] at hw
      have hw1 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (hw ▸ hr1)
      have hLarge : a<‖h w‖ := by
        by_contra! h
        exact not_lt_of_ge (hw ▸ hsProper w hw1 h) hrs
      rw [hFactor w hw1,norm_mul,norm_pow,hw] at hLarge
      have hPow : r^d≤1 := pow_le_one₀ hr0.le hr1.le
      have hle : a≤‖q w‖ := hLarge.le.trans
        (mul_le_of_le_one_left (norm_nonneg _) hPow)
      rw [norm_inv,one_div]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hqne w hw1)) ha).mpr hle
    have hBound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hqc hSphere
      (subset_closure (mem_ball_zero_iff.mpr hrz))
    rw [norm_inv,one_div] at hBound
    exact not_lt_of_ge ((inv_le_inv₀ (norm_pos_iff.mpr (hqne z hz)) ha).mp hBound) haz
  have hqNorm (z : ℂ) (hz : z∈ball 0 1) : ‖q z‖=1 := le_antisymm (hqUpper z hz) (hqLower z hz)
  have hMax : IsLocalMax (norm∘q) 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    change ‖q z‖≤‖q 0‖
    rw [hqNorm z hz,hqNorm 0 (mem_ball_self one_pos)]
  have hEvent : ∀ᶠ z in 𝓝 (0:ℂ),z∈ball (0:ℂ) 1 := ball_mem_nhds _ one_pos
  have hLocal := Complex.eventually_eq_of_isLocalMax_norm
    (hEvent.mono fun z hz=>hq.differentiableAt (isOpen_ball.mem_nhds hz)) hMax
  have hConst : EqOn q (fun _ : ℂ=>q 0) (ball 0 1) :=
    (hq.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) hLocal
  exact ⟨q 0,hqNorm 0 (mem_ball_self one_pos),fun z hz=>by rw [hFactor z hz,hConst hz,mul_comm]⟩

/-- The actual internal Böttcher chart of a superattracting center,
not a chart chosen on an abstract model or an assumed Jordan disk. -/
structure InternalCenterChart (d p : ℕ) (c : ℂ) where
  ψ : ℂ→ℂ
  holo : DifferentiableOn ℂ ψ (ball 0 1)
  bij : BijOn ψ (ball 0 1) (fatouComponent d c 0)
  zero : ψ 0=0
  equation : ∀ z∈ball (0 : ℂ) 1,(criticalIter d c)^[p] (ψ z)=ψ (z^d)

/-- At every exact unicritical center of every degree, its genuine
critical Fatou component admits a conformal Böttcher chart. -/
theorem actual_internal_center_chart {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0) :
    Nonempty (InternalCenterChart d p c) := by
  have h0 : (0:ℂ)∈interior (filledJuliaSet d c) := by
    simpa using center_orbit_interior hd hp hPer 0
  obtain ⟨G⟩ := fatou_basin_disc hd c 0 h0
  obtain ⟨hh,hMap,_,hOrder,hZero⟩ := chart_return_order hd hp hPer hExact G
  obtain ⟨μ,hμ,hPow⟩ := proper_disk_single_zero_power (by omega : 0<d)
    hh hMap hOrder hZero (fun r hr hr1=>chart_return_proper_radius hd hp hPer G hr hr1)
  obtain ⟨ζ,hζ⟩ := criticalIter_surjective (d-1) (by omega) 0 μ⁻¹
  have hζpow : ζ^(d-1)=μ⁻¹ := by simpa [criticalIter] using hζ
  have hζnorm : ‖ζ‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega : d-1≠0)).mp
    rw [←norm_pow,hζpow,norm_inv,hμ,inv_one]
  have hζne : ζ≠0 := by intro he; simp [he] at hζnorm
  have hζμ : μ*ζ^d=ζ := by
    rw [show d=d-1+1 by omega,pow_succ,hζpow,←mul_assoc,mul_inv_cancel₀]
    · simp
    · intro he;simp [he] at hμ
  have hRot : BijOn (fun z : ℂ=>ζ*z) (ball 0 1) (ball 0 1) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      simpa [mem_ball_zero_iff,norm_mul,hζnorm] using hz
    · intro z _ w _ h
      exact mul_left_cancel₀ hζne h
    · intro w hw
      refine ⟨ζ⁻¹*w,?_,?_⟩
      · simpa [mem_ball_zero_iff,norm_mul,norm_inv,hζnorm] using hw
      · change ζ*(ζ⁻¹*w)=w
        rw [←mul_assoc,mul_inv_cancel₀ hζne,one_mul]
  let ψ := fun z : ℂ=>G.ψ (ζ*z)
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := G.ψholo.comp
    (show DifferentiableOn ℂ (fun z : ℂ=>ζ*z) (ball 0 1) from
      ((differentiable_const ζ : Differentiable ℂ (fun _ : ℂ=>ζ)).mul differentiable_id).differentiableOn) hRot.mapsTo
  have hψBij : BijOn ψ (ball 0 1) (fatouComponent d c 0) := G.ψbij.comp hRot
  refine ⟨⟨ψ,hψ,hψBij,by simp [ψ,G.ψ0],?_⟩⟩
  intro z hz
  have hzζ := hRot.mapsTo hz
  have hzd : z^d∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
    (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by omega))
  have hzζd := hRot.mapsTo hzd
  have hFz : (criticalIter d c)^[p] (G.ψ (ζ*z))∈fatouComponent d c 0 := by
    have he := mem_image_of_mem ((criticalIter d c)^[p]) (G.ψbij.mapsTo hzζ)
    rw [iterate_image_fatouComponent hd h0 p,hPer] at he
    exact he
  apply G.normφ.injOn hFz (G.ψbij.mapsTo hzζd)
  change (G.φ ∘ ((criticalIter d c)^[p]) ∘ G.ψ) (ζ*z)=G.φ (G.ψ (ζ*z^d))
  rw [hPow _ hzζ,G.inv.1 hzζd,mul_pow,←mul_assoc,hζμ]


end
end GeneralMultibrot.CenterBasinChart
