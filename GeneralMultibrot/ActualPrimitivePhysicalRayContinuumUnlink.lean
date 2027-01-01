/- Actual physical ray arms from disjoint compact connected pieces
of the same filled Julia set cannot have alternating phases. The
single positive equipotential is a true Jordan disk; its arbitrary
Schoenflies chart is calibrated by circle alternation. No assumption
that either Julia continuum itself is path connected. -/
module
public import GeneralMultibrot.ActualPrimitiveDisjointContinuumCrosscuts
public import GeneralMultibrot.ActualPrimitiveCircleAlternationTransport
public import GeneralMultibrot.ActualJordanRadialRetraction
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualJordanRadialRetraction
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveDisjointContinuumCrosscuts GeneralMultibrot.ActualPrimitiveCircleAlternationTransport
open GeneralMultibrot.ActualRayStripPullback (physicalStrip)
namespace GeneralMultibrot.ActualPrimitivePhysicalRayContinuumUnlink
set_option maxHeartbeats 4000000

private def armSet {d:ℕ}(hd:2≤d)(c:ℂ)(A:ℝ)(x:ℂ):Set ℂ:=
  completedRay hd c A x ''Icc (0:ℝ) 1

private theorem armSets_disjoint {d:ℕ}(hd:2≤d){c x y:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c y)
    (hxy:x≠y)(hAB:phaseAngle A≠phaseAngle B):
    Disjoint (armSet hd c A x) (armSet hd c B y):=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by
    simpa only [physicalStrip_eq_angle_ray, landingAngles, mem_ofPred_eq] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by
    simpa only [physicalStrip_eq_angle_ray, landingAngles, mem_ofPred_eq] using hB
  apply disjoint_left.2
  rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
  have hst:s=t:=by
    rw[←completedRay_green hd hc hAL s hs.1,←completedRay_green hd hc hBL t ht.1,hsz,htz]
  subst t
  have he:=hsz.trans htz.symm
  rcases hs.1.eq_or_lt with h|h
  · have hs0:s=0:=h.symm
    exact hxy (by simpa[hs0,completedRay,extendLanding] using he)
  · simp only[completedRay,extendLanding,ite_eq_left h,physicalStrip_eq_angle_ray] at he
    have hΦ:=congrArg (globalPhi d hd c) he
    rw[ray_phi hd (globalChart d hd) hc (norm_phaseAngle A) h,
      ray_phi hd (globalChart d hd) hc (norm_phaseAngle B) h] at hΦ
    exact hAB (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne') hΦ)

private theorem armSet_avoids_other_filled {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {B:ℝ}(hB:B∈landingAngles d hd c y){L:Set ℂ}(hL:L⊆filledJuliaSet d c)(hy:y∉L):
    Disjoint L (armSet hd c B y):=by
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by
    simpa only [physicalStrip_eq_angle_ray, landingAngles, mem_ofPred_eq] using hB
  apply disjoint_left.2
  rintro z hz ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · exact hy (by simpa[h.symm,completedRay,extendLanding] using hz)
  · have e:=greenPotential_zero_of_mem_filled hd (hL hz)
    rw[completedRay_green hd hc hBL t ht.1] at e
    exact h.ne' e

theorem actual_physical_disjoint_continua_ray_unlink {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d){K L:Set ℂ}(hK:IsPreconnected K)(hL:IsPreconnected L)
    (hLc:IsCompact L)(hKG:K⊆filledJuliaSet d c)(hLG:L⊆filledJuliaSet d c)(hDis:Disjoint K L)
    {x₀ x₁ y₀ y₁:ℂ}(hx₀:x₀∈K)(hx₁:x₁∈K)(hy₀:y₀∈L)(hy₁:y₁∈L)
    {a b u v:ℝ}(hab:a<b)(hbu:b<u)(huv:u<v)(hv1:v<a+1)
    (ha:a∈landingAngles d hd c x₀)(hb:b∈landingAngles d hd c y₀)
    (hu:u∈landingAngles d hd c x₁)(hv:v∈landingAngles d hd c y₁):False:=by
  let A:=armSet hd c a x₀
  let B:=armSet hd c b y₀
  let C:=armSet hd c u x₁
  let D:=armSet hd c v y₁
  have hPhase {i j:ℝ}(hlt:i<j)(h1:j < i+1):phaseAngle i≠phaseAngle j:=by
    intro he
    obtain ⟨k,hk⟩:=GeneralMultibrot.ActualCoLandingPeriod.phaseAngle_eq_iff.1 he
    have hk0:(-1:ℝ)<k:=by linarith
    have hk1:(k:ℝ)<0:=by linarith
    have h₀:(-1:ℤ)<k:=by exact_mod_cast hk0
    have h₁:k<0:=by exact_mod_cast hk1
    omega
  have hxy {x y:ℂ}(hx:x∈K)(hy:y∈L):x≠y:=fun he=>disjoint_left.1 hDis hx (he.symm ▸ hy)
  have hSupport:Disjoint ((K∪A)∪C) ((L∪B)∪D):=by
    rw[disjoint_union_left,disjoint_union_left]
    constructor
    · constructor
      · rw[disjoint_union_right,disjoint_union_right]
        exact ⟨⟨hDis,armSet_avoids_other_filled hd hc hb hKG (fun h=>disjoint_left.1 hDis h hy₀)⟩,
          armSet_avoids_other_filled hd hc hv hKG (fun h=>disjoint_left.1 hDis h hy₁)⟩
      · rw[disjoint_union_right,disjoint_union_right]
        exact ⟨⟨(armSet_avoids_other_filled hd hc ha hLG (fun h=>disjoint_left.1 hDis hx₀ h)).symm,
          armSets_disjoint hd hc ha hb (hxy hx₀ hy₀) (hPhase hab (by linarith))⟩,
          armSets_disjoint hd hc ha hv (hxy hx₀ hy₁) (hPhase (hab.trans (hbu.trans huv)) hv1)⟩
    · rw[disjoint_union_right,disjoint_union_right]
      exact ⟨⟨(armSet_avoids_other_filled hd hc hu hLG (fun h=>disjoint_left.1 hDis hx₁ h)).symm,
        armSets_disjoint hd hc hu hb (hxy hx₁ hy₀) (hPhase hbu (by linarith)).symm⟩,
        armSets_disjoint hd hc hu hv (hxy hx₁ hy₁) (hPhase huv (by linarith))⟩
  let U:={z:ℂ|greenPotential d c z<1}
  obtain ⟨E⟩:=disk_coordinates_exists (actual_green_cap_jordan hd hc one_pos)
  change DiskCoordinates U at E
  let H (w:ℂ):ℂ:=E.e.symm (rayPt (fun q=>globalChi d hd q.1 q.2) c w 1)
  have hH:ContinuousOn H (sphere (0:ℂ) 1):=by
    apply E.e.symm.continuous.comp_continuousOn
    apply (globalChart d hd).chi_cont.comp
      (show ContinuousOn (fun w:ℂ=>(c,(Real.exp (1:ℝ):ℂ)*w)) (sphere (0:ℂ) 1) from by fun_prop)
    intro w hw
    exact ray_target hd hc (mem_sphere_zero_iff_norm.1 hw) one_pos
  have hHi:InjOn H (sphere (0:ℂ) 1):=by
    intro w hw z hz he
    have hEq:=congrArg (globalPhi d hd c) (E.e.symm.injective he)
    rw[ray_phi hd (globalChart d hd) hc (mem_sphere_zero_iff_norm.1 hw) one_pos,
      ray_phi hd (globalChart d hd) hc (mem_sphere_zero_iff_norm.1 hz) one_pos] at hEq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hEq
  have hHs:MapsTo H (sphere (0:ℂ) 1) (sphere 0 1):=by
    intro w hw
    apply mem_sphere_zero_iff_norm.2
    apply (E.circle_iff _).1
    rw[actual_green_frontier_level hd hc one_pos]
    exact ray_green hd (globalChart d hd) hc (mem_sphere_zero_iff_norm.1 hw) one_pos
  obtain ⟨a',b',u',v',ha',hb',hu',hv',hab',hau',hav',hb1',hu1',hv1',hOrd⟩:=
    actual_circle_alternation_transport hab hbu huv hv1 H hH hHi hHs
  let P (w:ℝ)(x:ℂ)(h:w∈landingAngles d hd c x):Path (H (phaseAngle w)) (E.e.symm x):=
    let hL:Tendsto (fun t=>physicalStrip hd c (t,w)) (𝓝[>]0) (𝓝 x):=by
      simpa only [physicalStrip_eq_angle_ray, landingAngles, mem_ofPred_eq] using h
    ⟨⟨fun t:I=>E.e.symm (completedRay hd c w x (1-(t:ℝ))),
      E.e.symm.continuous.comp ((completedRay_continuous hd hc hL).comp (by fun_prop))⟩,
      by simp[H,completedRay,extendLanding,physicalStrip_eq_angle_ray],
      by simp[completedRay,extendLanding]⟩
  have hPRange(w:ℝ)(x:ℂ)(h:w∈landingAngles d hd c x):
      range (P w x h)⊆ball (0:ℂ) 1∪{H (phaseAngle w)}:=by
    rintro _ ⟨t,rfl⟩
    by_cases ht:t=0
    · rw[ht,(P w x h).source];exact Or.inr rfl
    · have ht0:0<(t:ℝ):=lt_of_le_of_ne t.2.1 (fun he=>ht (Subtype.ext he.symm))
      apply Or.inl
      apply mem_ball_zero_iff.2
      apply (E.inside_iff _).1
      change greenPotential d c (completedRay hd c w x (1-(t:ℝ)))<1
      have hL:Tendsto (fun s=>physicalStrip hd c (s,w)) (𝓝[>]0) (𝓝 x):=by
        simpa only [physicalStrip_eq_angle_ray, landingAngles, mem_ofPred_eq] using h
      rw[completedRay_green hd hc hL _ (sub_nonneg.mpr t.2.2)]
      linarith
  have hPIm(w:ℝ)(x:ℂ)(h:w∈landingAngles d hd c x):
      range (P w x h)⊆E.e.symm ''armSet hd c w x:=by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨1-(t:ℝ),⟨sub_nonneg.mpr t.2.2,by linarith[t.2.1]⟩,rfl⟩,rfl⟩
  let K':=E.e.symm ''K
  let L':=E.e.symm ''L
  let A':= (P a x₀ ha).cast ha' rfl
  let B':= (P b y₀ hb).cast hb' rfl
  let C':= (P u x₁ hu).cast hu' rfl
  let D':= (P v y₁ hv).cast hv' rfl
  have hA':range A'⊆ball (0:ℂ) 1∪{phaseAngle a'}:=by
    change range (P a x₀ ha)⊆_;rw[ha'];exact hPRange a x₀ ha
  have hB':range B'⊆ball (0:ℂ) 1∪{phaseAngle b'}:=by
    change range (P b y₀ hb)⊆_;rw[hb'];exact hPRange b y₀ hb
  have hC':range C'⊆ball (0:ℂ) 1∪{phaseAngle u'}:=by
    change range (P u x₁ hu)⊆_;rw[hu'];exact hPRange u x₁ hu
  have hD':range D'⊆ball (0:ℂ) 1∪{phaseAngle v'}:=by
    change range (P v y₁ hv)⊆_;rw[hv'];exact hPRange v y₁ hv
  have hD'':Disjoint ((K'∪range A')∪range C') ((L'∪range B')∪range D'):=by
    apply (disjoint_image_of_injective E.e.symm.injective hSupport).mono
    · rw[image_union,image_union]
      exact union_subset_union (union_subset_union subset_rfl (hPIm a x₀ ha)) (hPIm u x₁ hu)
    · rw[image_union,image_union]
      exact union_subset_union (union_subset_union subset_rfl (hPIm b y₀ hb)) (hPIm v y₁ hv)
  have hKB':K'⊆ball (0:ℂ) 1:=by
    rintro z ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.2 ((E.inside_iff x).1 (by
      change greenPotential d c x<1
      rw[greenPotential_zero_of_mem_filled hd (hKG hx)];norm_num))
  have hLB':L'⊆ball (0:ℂ) 1:=by
    rintro z ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.2 ((E.inside_iff x).1 (by
      change greenPotential d c x<1
      rw[greenPotential_zero_of_mem_filled hd (hLG hx)];norm_num))
  have hK':IsPreconnected K':=hK.image _ E.e.symm.continuous.continuousOn
  have hL':IsPreconnected L':=hL.image _ E.e.symm.continuous.continuousOn
  have hLc':IsCompact L':=hLc.image E.e.symm.continuous
  rcases hOrd with h|h
  · exact actual_disjoint_continua_no_alternating_arms hab' h.1 h.2 hv1' hK' hL' hLc'
      (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hx₁) (mem_image_of_mem _ hy₀)
      (mem_image_of_mem _ hy₁) hKB' hLB' A' C' B' D' hA' hC' hB' hD' hD''
  · apply actual_disjoint_continua_no_alternating_arms hav' h.1 h.2 hb1' hK' hL' hLc'
      (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hx₁) (mem_image_of_mem _ hy₁)
      (mem_image_of_mem _ hy₀) hKB' hLB' A' C' D' B' hA' hC' hD' hB'
    rwa[show (L'∪range D')∪range B'=(L'∪range B')∪range D' by ext; simp only [mem_union]; tauto]

end GeneralMultibrot.ActualPrimitivePhysicalRayContinuumUnlink
