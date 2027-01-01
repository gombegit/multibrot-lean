/- The genuine connected slit of the characteristic center sector.
The component is selected by one actual accessible nonroot boundary
point; no global local connectivity or unproved slit-connectedness
is used. It contains the full internal slit radial family and the
entire corresponding actual exterior angular strip. -/
module
public import GeneralMultibrot.UnboundedSatelliteCapIncidence
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingSlit
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics CenterContactClassification
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualDynamicalRaySectors ActualDynamicalSectorSeparation
open ActualRayStripPullback ActualOrbitPortraitUnlink ActualDynamicalBoettcher DynamicalRays
open ActualSectorSimplyConnected FatouComponentCover RepellingAccessibility CenterInternalFixedMarks
open UnboundedActualCenterWind (centerMarks)
set_option maxHeartbeats 3000000

/-- Actual connected simply connected domain of the center sibling
inverse branches. The supplied sector incidence is already derived for
actual satellite centers by `actual_satellite_sector_incidence`.
Taking a component instead of presuming all of U₀ minus the arm is
connected avoids any additional slit-plane postulate. -/
theorem actual_sibling_slit {d n : ℕ} (hd : 2≤d) (hn : 2≤n) {c : ℂ}
    (hc : IsCenter d c n) (G : MarkedPhaseFamily d n c) {A B:ℝ}
    (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hSector:phaseFatou d c 1⊆connectedComponentIn
      (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hOnly:∀ z∈centerMarks d c,z∈connectedComponentIn
      (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(A+B)/2))→z=c) :
    ∃ Ω:Set ℂ,IsOpen Ω ∧ IsSimplyConnected Ω ∧ Disjoint Ω (centerMarks d c) ∧
      (∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,G.H 1 ((r:ℂ)*phaseAngle t)∈Ω) ∧
      exteriorSector hd c A B⊆Ω ∧
      (∃ x:ℂ, Ω=connectedComponentIn
        ((actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))∪
          ((fun r:ℝ=>G.H 1 (r:ℂ)) '' Icc 0 1))ᶜ x) ∧ Ω⊆connectedComponentIn (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ (physicalStrip hd c (1,(A+B)/2)) := by
  let K := filledJuliaSet d c
  let q := G.H 1 1
  let L := actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U₀ := connectedComponentIn Lᶜ (physicalStrip hd c (1,(A+B)/2))
  let Γ := (fun r : ℝ=>G.H 1 (r:ℂ)) '' Icc 0 1
  let Cut := L∪Γ
  let U := phaseFatou d c 1
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hCcont : ContinuousOn (G.H 1) (closedBall 0 1) := hC.symm ▸ C.cont
  have hCI : BijOn (G.H 1) (ball 0 1) U := hC.symm ▸ C.bijInner
  have hCC : BijOn (G.H 1) (closedBall 0 1) (closure U) := hC.symm ▸ C.bijClosed
  have hBase : G.H 1 0=c := by rw [hC];rw [C.base];change criticalIter d c 0=c;simp [criticalIter,zero_pow (show d≠0 by omega)]
  have hUo : IsOpen U := fatouComponent_isOpen d c _
  have hUclK : closure U⊆K := closure_minimal (connectedComponentIn_subset _ _ |>.trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hΓK : Γ⊆K := by
    rintro _ ⟨r,hr,rfl⟩
    exact hUclK (hCC.mapsTo (mem_closedBall_zero_iff.2 (by rw [Complex.norm_real,Real.norm_of_nonneg hr.1];exact hr.2)))
  have hΓComp : IsCompact Γ := isCompact_Icc.image_of_continuousOn (hCcont.comp Complex.continuous_ofReal.continuousOn fun r hr=>mem_closedBall_zero_iff.2 (by rw [Complex.norm_real,Real.norm_of_nonneg hr.1];exact hr.2))
  have hΓcon : IsPreconnected Γ := isPreconnected_Icc.image _ (hCcont.comp Complex.continuous_ofReal.continuousOn fun r hr=>mem_closedBall_zero_iff.2 (by rw [Complex.norm_real,Real.norm_of_nonneg hr.1];exact hr.2))
  have hqΓ : q∈Γ := ⟨1,by simp,by simp [q]⟩
  have hqA : q∈actualClosedRay hd c A q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hqB : q∈actualClosedRay hd c B q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hLine := actual_closed_pair_line hd hc.mem_multibrotSet hA hB
  have hLcon : IsPreconnected L := (isPreconnected_Ici.image _ (completedRay_continuous hd hc.mem_multibrotSet hA).continuousOn).union q hqA hqB (isPreconnected_Ici.image _ (completedRay_continuous hd hc.mem_multibrotSet hB).continuousOn)
  have hCutclosed : IsClosed Cut := hLine.1.union hΓComp.isClosed
  have hCutcon : IsConnected Cut := ⟨⟨q,Or.inr hqΓ⟩,hLcon.union q (Or.inl hqA) hqΓ hΓcon⟩
  -- Every radial point of the slit basin, including its nonroot boundary, avoids the cut.
  have hInner : ∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,G.H 1 ((r:ℂ)*phaseAngle t)∈U₀∩Cutᶜ := by
    intro r hr t ht
    have hj : ‖(r:ℂ)*phaseAngle t‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,norm_phaseAngle,mul_one]
    have hZ : (r:ℂ)*phaseAngle t∈closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff,hj];exact hr.2
    have hY := hCC.mapsTo hZ
    have hyK := hUclK hY
    have hne : phaseAngle t≠1 := by
      intro he
      obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 (show phaseAngle t=phaseAngle 0 by simpa [phaseAngle] using he)
      have hM0 : (0:ℤ)<m := by exact_mod_cast (show (0:ℝ)<m by linarith [ht.1])
      have hM1 : m<1 := by exact_mod_cast (show (m:ℝ)<1 by linarith [ht.2])
      omega
    have hNoΓ : G.H 1 ((r:ℂ)*phaseAngle t)∉Γ := by
      rintro ⟨s,hs,he⟩
      have huEq := hCC.injOn (mem_closedBall_zero_iff.2 (by rw [Complex.norm_real,Real.norm_of_nonneg hs.1];exact hs.2)) hZ he
      have hh := congrArg norm huEq
      rw [Complex.norm_real,Real.norm_of_nonneg hs.1,hj] at hh
      subst s
      have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr.1.ne'
      exact hne (mul_left_cancel₀ hr0 (by simpa using huEq.symm))
    have hyNoL : G.H 1 ((r:ℂ)*phaseAngle t)∉L := by
      intro hyL
      have he : G.H 1 ((r:ℂ)*phaseAngle t)∈({q}:Set ℂ) := hLine.2 ▸ (⟨hyK,hyL⟩:G.H 1 ((r:ℂ)*phaseAngle t)∈K∩L)
      exact hNoΓ ((mem_singleton_iff.1 he).symm ▸ hqΓ)
    have hyCl := closure_mono hSector hY
    exact ⟨(CutTopology.closure_comp hLine.1 _ hyCl).resolve_right hyNoL,fun h=>h.elim hyNoL hNoΓ⟩
  -- A single accessible periodic boundary point links the slit interior strip to the exterior strip.
  let t₀ : ℝ := 1/((d:ℝ)^2-1)
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have ht₀ : t₀∈Ioo (0:ℝ) 1 := by
    dsimp [t₀]
    have hh : 1<(d:ℝ)^2-1 := by nlinarith
    exact ⟨by positivity,(div_lt_one (by linarith)).2 hh⟩
  let u := phaseAngle t₀
  let x := G.H 1 u
  have huN : ‖u‖=1 := norm_phaseAngle _
  have huf : u^(d^2)=u := by
    dsimp [u]
    rw [←phaseAngle_pow,Nat.cast_pow,show ((d:ℝ)^2)*t₀=t₀+1 by dsimp [t₀];field_simp [show (d:ℝ)^2-1≠0 by nlinarith];ring]
    simpa using phaseAngle_add_int t₀ 1
  have hu : u∈closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 huN.le
  have hxUcl := hCC.mapsTo hu
  have hxNo : x∉U := by
    intro hx
    obtain ⟨w,hw,he⟩:=hCI.surjOn hx
    have hEq:=hCC.injOn (ball_subset_closedBall hw) hu he
    exact not_lt_of_ge huN.ge (hEq ▸ mem_ball_zero_iff.1 hw)
  have hxJ : x∈frontier K := by
    refine ⟨closure_mono interior_subset (closure_mono (connectedComponentIn_subset _ _) hxUcl),?_⟩
    intro hxInt
    have hclosed : IsClosed (interior K)ᶜ := isOpen_interior.isClosed_compl
    have hh := CutTopology.closure_comp hclosed ((criticalIter d c)^[1] 0)
    have hxUcl' : x∈closure (connectedComponentIn (interior K)ᶜᶜ ((criticalIter d c)^[1] 0)) := by simpa [U,phaseFatou,fatouComponent,K] using hxUcl
    exact hxNo (by simpa [U,phaseFatou,fatouComponent,K] using (hh hxUcl').resolve_right (by simpa using hxInt))
  have hFx : orbitPoint d c x (n*2)=x := by
    change (criticalIter d c)^[n*2] (G.H 1 u)=G.H 1 u
    rw [Function.iterate_mul,show (2:ℕ)=1+1 by omega,Function.iterate_succ_apply',Function.iterate_one,
      actual_marked_phase_return hc.periodic.1 G 1 (by omega) u hu]
    have hu' : u^d∈closedBall (0:ℂ) 1 := by rw [mem_closedBall_zero_iff,norm_pow,huN,one_pow]
    rw [actual_marked_phase_return hc.periodic.1 G 1 (by omega) _ hu',←pow_mul,←pow_two,huf]
  let g:=minimalPeriod (criticalIter d c) x
  have hg : ExactPeriodicPoint d c x g := periodicPoint_minimalPeriod ⟨by positivity,hFx⟩
  have hRep:=center_periodic_julia_repelling hd hc hxJ hg
  obtain ⟨v,hv,_,hLand⟩:=repelling_periodic_ray_accessible hd hg.1 (globalChart d hd) hc.mem_multibrotSet hg.periodic.2 hRep
  obtain ⟨θ,hθ⟩:=exists_real_angle hv
  have hθLand : Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 x) := by
    simpa [physicalStrip_eq_angle_ray,hθ] using hLand
  have hx := hInner 1 (by simp) t₀ ht₀
  have hxCut : x∉Cut := by simpa [x,u] using hx.2
  have hxU₀ : x∈U₀ := by simpa [x,u] using hx.1
  let Ω := connectedComponentIn Cutᶜ x
  have hΩo : IsOpen Ω := hCutclosed.isOpen_compl.connectedComponentIn
  have hxΩ : x∈Ω := mem_connectedComponentIn hxCut
  have hΩcon : IsConnected Ω := ⟨⟨x,hxΩ⟩,isPreconnected_connectedComponentIn⟩
  have hΩf : IsPreconnected Ωᶜ := CutTopology.compl_comp_preconn hCutclosed hCutcon x
  have hΩunb : ¬Bornology.IsBounded Ωᶜ := fun h=>actual_completed_ray_unbounded hd hc.mem_multibrotSet hA (h.subset (fun z hz hzΩ=>connectedComponentIn_subset _ _ hzΩ (Or.inl (Or.inl hz))))
  have hΩsimply : IsSimplyConnected Ω:=TauCeti.isSimplyConnected_of_filledHull_subset hΩo hΩcon (TauCeti.filledHull_eq_self hΩf hΩunb).le
  have hΩU₀ : Ω⊆U₀ := by
    have hsub : Ω⊆Lᶜ := fun z hz hL=>connectedComponentIn_subset _ _ hz (Or.inl hL)
    have hh := isPreconnected_connectedComponentIn.subset_connectedComponentIn hxΩ hsub
    rw [←connectedComponentIn_eq hxU₀] at hh
    exact hh
  have hMark : Disjoint Ω (centerMarks d c) := by
    refine Set.disjoint_left.2 fun z hz hm=>?_
    have he := hOnly z hm (hΩU₀ hz)
    have hcΓ:c∈Γ:=⟨0,by simp,by simpa using hBase⟩
    exact connectedComponentIn_subset _ _ hz (Or.inr (he.symm ▸ hcΓ))
  let E := (fun p : ℝ×ℝ=>G.H 1 ((p.1:ℂ)*phaseAngle p.2)) '' (Ioc 0 1 ×ˢ Ioo 0 1)
  have hEc : IsPreconnected E := (isPreconnected_Ioc.prod isPreconnected_Ioo).image _ (hCcont.comp (by unfold phaseAngle;fun_prop) (fun p hp=>mem_closedBall_zero_iff.2 (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.1.le,norm_phaseAngle,mul_one];exact hp.1.2)))
  have hEx : x∈E := ⟨(1,t₀),⟨by simp,ht₀⟩,by simp [x,u]⟩
  have hEC : E⊆Cutᶜ := by rintro _ ⟨p,hp,rfl⟩;exact (hInner _ hp.1 _ hp.2).2
  have hEO := hEc.subset_connectedComponentIn hEx hEC
  obtain ⟨t,htΩ,ht⟩ := ((hθLand.eventually (hΩo.mem_nhds hxΩ)).and self_mem_nhdsWithin).exists
  let y:=physicalStrip hd c (t,θ)
  have hyU₀:=hΩU₀ htΩ
  have hyG : 0<greenPotential d c y := by rw [physicalStrip_green hd hc.mem_multibrotSet ht];exact ht
  have hyNoL:y∉L:=fun h=>connectedComponentIn_subset _ _ htΩ (Or.inl h)
  obtain hExt|hOpp:=exterior_point_on_one_side hd hc.mem_multibrotSet hAB hB1 hA hB hyG hyNoL
  · have hECut : exteriorSector hd c A B⊆Cutᶜ := by
      intro z hz he
      rcases he with h|h
      · exact (exteriorSector_avoid_pair hd hc.mem_multibrotSet hAB hB1 hA hB).1 hz h
      · rcases hz with ⟨p,hp,rfl⟩
        have hg:=greenPotential_zero_of_mem_filled hd (hΓK h)
        rw [physicalStrip_green hd hc.mem_multibrotSet hp.1] at hg
        exact hp.1.ne' hg
    have hh := (exteriorSector_preconnected hd hc.mem_multibrotSet A B).subset_connectedComponentIn hExt hECut
    rw [←connectedComponentIn_eq htΩ] at hh
    exact ⟨Ω,hΩo,hΩsimply,hMark,fun r hr t ht=>hEO ⟨(r,t),⟨hr,ht⟩,rfl⟩,hh,⟨x,rfl⟩,hΩU₀⟩
  · obtain ⟨_,_,hDis,_,_,hW⟩:=dynamical_ray_pair_two_components hd hc.mem_multibrotSet hAB hB1 hA hB
    exact False.elim ((Set.disjoint_left.1 hDis) hyU₀ (hW hOpp))

end GeneralMultibrot.UnboundedActualSiblingSlit
