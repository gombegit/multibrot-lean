/- At an arbitrary fixed actual center, every external ray incident
to the critical Fatou disk has a uniform short radial-plus-exterior
reference path relative to the finite physical cycle marks. No
satellite contact, prior Chain, or NF profile is required. -/
module
public import GeneralMultibrot.ActualFixedBaseUniformShort
public import GeneralMultibrot.ActualFixedBaseClosedRay
public import GeneralMultibrot.ActualNFParentShort
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval Real
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.SatelliteActualReferencePath
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2400000

/-- The base constant may depend on the fixed starting center, but
not on a later denominator, the angle, the requested depth, or the
choice of normalized actual closed basin chart. -/
theorem actual_fixed_base_parent_short {d p:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c p):
    ∃K:ℝ,1≤K∧∀(θ:ℝ)(x:ℂ),x∈frontier (fatouComponent d c 0)→
      θ∈landingAngles d hd c x→∀s:ℝ,0≤s→ParentPhysicalShort d hd p c θ s K:=by
  classical
  let W:=cycleMarkSet d c 0 p
  have hWf:W.Finite:=cycleMarkSet_finite d c 0 p
  have hWne:W.Nonempty:=⟨0,⟨⟨0,hc.1⟩,by simp [orbitPoint]⟩⟩
  have hW:IsClosed W:=hWf.isClosed
  obtain ⟨G⟩:=actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩:=G.chart 0 (Nat.zero_le _)
  have hJ:JordanChart C.H:=⟨C.cont,C.bijClosed.injOn,C.holo⟩
  let S:=sphere (0:ℂ) 1
  letI : CompactSpace S:=isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  letI : Nonempty S:=⟨⟨1,by simp [S]⟩⟩
  let Fi:S×unitInterval→ℂ:=fun q=>C.H (rd (1/2) q.1 q.2)
  have hFi:Continuous Fi:=C.cont.comp_continuous
    (show Continuous (fun q:S×unitInterval=>rd (1/2) q.1 q.2) by unfold rd;fun_prop)
    (fun q=>rd_mem (by norm_num) (by norm_num) (mem_sphere_zero_iff_norm.1 q.1.property) q.2)
  have hFiAvoid:∀q,Fi q∉W:=by
    intro q he
    let v:=rd (1/2) (q.1:ℂ) q.2
    have hv:v∈closedBall (0:ℂ) 1:=rd_mem (by norm_num) (by norm_num) (mem_sphere_zero_iff_norm.1 q.1.property) q.2
    have hn:1/2≤‖v‖:=(rd_norm (by norm_num) (by norm_num) (mem_sphere_zero_iff_norm.1 q.1.property) q.2.property).1
    have he0:C.H v=0:=center_mark_closure_unique hd hc he (C.bijClosed.mapsTo hv)
    have hz:C.H 0=0:=C.base
    have hv0:v=0:=C.bijClosed.injOn hv (mem_closedBall_self (by norm_num)) (he0.trans hz.symm)
    rw [hv0,norm_zero] at hn
    linarith
  obtain ⟨Ki,hKi,hInner⟩:=compact_family_uniform_short hW hWne Fi hFi hFiAvoid
  obtain ⟨F,hF,hPos,hFront,hLand⟩:=actual_center_closed_ray_family hd hc
  have hFAvoid:∀q:S×unitInterval,F q∉W:=by
    rintro ⟨u,h⟩ hMark
    obtain ⟨i,hi⟩:=hMark
    have hInt:orbitPoint d c 0 i∈interior (filledJuliaSet d c):=center_orbit_interior hd hc.1 hc.periodic.2 i
    have hFint:F (u,h)∈interior (filledJuliaSet d c):=hi ▸ hInt
    by_cases hh:0<(h:ℝ)
    · rw [hPos u h hh] at hFint
      exact ray_not_mem_filledJulia hd (globalChart d hd) hc.mem_multibrotSet
        (mem_sphere_zero_iff_norm.1 u.property) hh (interior_subset hFint)
    · have he:h=0:=Subtype.ext (le_antisymm (le_of_not_gt hh) h.2.1)
      rw [he] at hFint
      exact (hFront u).2 hFint
  let Fo:(S×unitInterval)×unitInterval→ℂ:=fun q=>F (q.1.1,mulHeight q.1.2 q.2)
  have hFo:Continuous Fo:=hF.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_mulHeight (continuous_snd.comp continuous_fst) continuous_snd))
  have hFoAvoid:∀q,Fo q∉W:=fun q=>hFAvoid (q.1.1,mulHeight q.1.2 q.2)
  obtain ⟨Ko,hKo,hOuter⟩:=compact_family_uniform_short hW hWne Fo hFo hFoAvoid
  let K:=Ki+Ko+1
  have hK:1≤K:=by unfold K;linarith only [hKi,hKo]
  refine ⟨K,hK,?_⟩
  intro θ x hx hθ s hs B
  have hUo:IsOpen (fatouComponent d c 0):=fatouComponent_isOpen d c 0
  obtain ⟨v,hv,hev⟩:=C.bijClosed.surjOn (show x∈closure (fatouComponent d c 0) from hx.1)
  have hvN:‖v‖=1:=by
    apply le_antisymm (mem_closedBall_zero_iff.1 hv)
    apply le_of_not_gt
    intro hlt
    have hmem:=C.bijInner.mapsTo (mem_ball_zero_iff.2 hlt)
    rw [hev] at hmem
    exact hx.2 (by rwa [hUo.interior_eq])
  let vin:S:=⟨v,mem_sphere_zero_iff_norm.2 hvN⟩
  have hInShort:=hInner vin (hJ.rad (q:=1/2) (by norm_num) (by norm_num) hvN) (fun t=>rfl)
  let u:S:=⟨phaseAngle θ,mem_sphere_zero_iff_norm.2 (norm_phaseAngle θ)⟩
  let hval:ℝ:=(d:ℝ)^(-s)
  have hh:0<hval:=Real.rpow_pos_of_pos (by exact_mod_cast (show 0<d by omega)) _
  have hh1:hval≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤d by omega)) (by linarith)
  let h:unitInterval:=⟨hval,hh.le,hh1⟩
  have hLandEq:F (u,0)=x:=tendsto_nhds_unique (hLand u) hθ
  obtain ⟨R,hRdepth,hRlog⟩:=actual_reference_ray_exists hd hc.mem_multibrotSet hθ s
  let R₀:Path (C.H v) (dynamicalDepthPoint d hd c θ s):=R.cast hev rfl
  have hR₀(t:unitInterval):R₀ t=Fo ((u,h),t):=by
    by_cases ht:0<(t:ℝ)
    · change R t=F (u,mulHeight h t)
      rw [hPos u (mulHeight h t) (mul_pos hh ht),hRlog t ht]
      exact (actual_rayPt_logRay hd (norm_phaseAngle θ) c _).symm
    · have ht0:t=0:=Subtype.ext (le_antisymm (le_of_not_gt ht) t.2.1)
      subst t
      change R₀ 0=F (u,mulHeight h 0)
      have h0:mulHeight h 0=0:=Subtype.ext (by simp [mulHeight])
      rw [R₀.source,h0,hLandEq,hev]
  have hOutShort:=hOuter (u,h) R₀ hR₀
  have hShort:=hInShort.trans hOutShort hKi hKo
  have hBD:BijOn B.Ψ (ball 0 1) (fatouComponent d c 0):=B.ψbij.congr B.eqOpen.symm
  have hB0:B.Ψ 0=0:=closedDisc_zero B
  obtain ⟨v',hv',R',hR',hShort'⟩:=actual_reference_radial_transfer hJ B.jordan C.bijInner hBD
    (C.base.trans hB0.symm) hvN R₀ hShort
  refine ⟨v',hv',_,R',?_,?_,hShort'.mono (by unfold K;linarith)⟩
  · intro t ht
    exact (hR' t).trans (hRlog t ht)
  · intro t
    rw [hR' t,hR₀ t]
    exact hFoAvoid _

end GeneralMultibrot.ActualMotionQuasisymmetry
