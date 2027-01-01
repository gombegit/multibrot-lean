/- The genuine inverse branch at a fixed star excluding the critical
value preserves that star. All d regular preimages are distinguished
by actual full ray phases; no quadratic sign symmetry is used. -/
module
public import GeneralMultibrot.ActualRepellingFixedStar
public import GeneralMultibrot.ActualReturnDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualPuzzlePreperiodicStars GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualFixedStarInverse
set_option maxHeartbeats 1800000

lemma fixedRay_segment_preconnected {d:ℕ}(hd:2≤d){c b u:ℂ}(hc:c∈multibrotSet d)
    (hu:u∈actualLandedPhases d hd c b){t:ℝ}(ht:0 < t):
    IsPreconnected ({b}∪rayPt (fun p=>globalChi d hd p.1 p.2) c u '' Ioc 0 t):=by
  let L:=rayPt (fun p=>globalChi d hd p.1 p.2) c u '' Ioc 0 t
  have hL:IsPreconnected L:=isPreconnected_Ioc.image _ ((continuousOn_ray hd (globalChart d hd) hc hu.1).mono fun _ h=>h.1)
  have hb:b∈closure L:=mem_closure_of_tendsto hu.2 (by filter_upwards [Ioc_mem_nhdsGT ht] with s hs using mem_image_of_mem _ hs)
  apply hL.subset_closure subset_union_right
  rintro w (he|hw)
  · exact (mem_singleton_iff.1 he).symm ▸ hb
  · exact subset_closure hw

/-- Every retained fixed ray segment below the physical Green cap
lies in the actual fixed-star component. -/
theorem fixedRay_segment_in_star {d:ℕ}(hd:2≤d){c b u:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ)
    (hu:u∈actualLandedPhases d hd c b){t:ℝ}(ht:0 < t)(hHeight:t<R/(d:ℝ)^n):
    {b}∪rayPt (fun p=>globalChi d hd p.1 p.2) c u '' Ioc 0 t⊆fixedStar hd c b R n:=by
  have hB:b∈fixedStar hd c b R n:=(fixedStar_props hd hc hb hR n).1
  have hPre:=fixedRay_segment_preconnected hd hc.1 hu ht
  refine hPre.subset_connectedComponentIn ?_ ?_
  · exact Or.inl (mem_singleton _)
  rintro _ (h|⟨s,hs,rfl⟩)
  · exact (mem_singleton_iff.1 h).symm ▸ connectedComponentIn_subset _ _ hB
  · refine ⟨?_,?_⟩
    · change greenPotential d c (rayPt (fun p=>globalChi d hd p.1 p.2) c u s)<R/(d:ℝ)^n
      rw [ray_green hd (globalChart d hd) hc.1 hu.1 hs.1]
      exact hs.2.trans_lt hHeight
    · rintro ⟨v,hv,⟨p,hp,he⟩|hLand⟩
      · have heP:=congrArg (actualExternalPhase hd c) he
        rw [actualExternalPhase_ray hd hc.1 hv.1.1 hp,actualExternalPhase_ray hd hc.1 hu.1 hs.1] at heP
        exact hv.2 (heP.symm ▸ hu)
      · have hK:= (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc.1 hv.1.1 hLand)
        exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hu.1 hs.1 hK

/-- Exact genuine inverse branch at the repelling fixed mark. The
source component is actual and the inverse preserves the entire star. -/
theorem actual_fixedStar_inverse {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ)
    (hEscape:c∉fixedStar hd c b R n):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G (fixedStar hd c b R n)∧
      (∀w∈fixedStar hd c b R n,criticalIter d c (G w)=w)∧G b=b∧
      MapsTo G (fixedStar hd c b R n) (fixedStar hd c b R n)∧
      ∀w∈fixedStar hd c b R (n+1),G (criticalIter d c w)=w:=by
  classical
  let Θ:=actualLandedPhases d hd c b
  let V:=fixedStar hd c b R n
  let F:=criticalIter d c
  let U:=connectedComponentIn (F ⁻¹' V) b
  obtain ⟨hbV,hVo,hVc,hVb,hVf⟩:=fixedStar_props hd hc hb hR n
  have hFix:F b=b:=hb.periodic.2
  have hFb:F b∈V:=hFix.symm ▸ hbV
  have hB:BijOn F U V:=noncritical_component_bijective hd c hVo hVc hVb hVf hEscape hFb
  have hFd:Differentiable ℂ F:=by
    simpa only [F,iterate_one] using (show Differentiable ℂ ((criticalIter d c)^[1]) from iterate_holo d c 1)
  have hUo:IsOpen U:=(hVo.preimage hFd.continuous).connectedComponentIn
  let G:=invFunOn F U
  have hFh:DifferentiableOn ℂ F U:=hFd.differentiableOn
  have hGh:DifferentiableOn ℂ G V:=by
    have h:=DifferentiableOn.invFunOn hFh hUo hB.injOn
    rwa [hB.image_eq] at h
  have hInv:=hB.invOn_invFunOn
  have hbU:b∈U:=mem_connectedComponentIn hFb
  have hGb:G b=b:=(congrArg G hFix).symm.trans (hInv.1 hbU)
  have hGU:MapsTo G V U:=(hB.symm hInv.symm).mapsTo
  have hGLeft:∀w∈V,F (G w)=w:=hInv.2
  have hStep:fixedStar hd c b R (n+1)⊆U:=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (fixedStar_props hd hc hb hR (n+1)).1 (fixedStar_map hd hc hb hR n)
  refine ⟨G,hGh,hGLeft,hGb,?_,fun w hw=>hInv.1 (hStep hw)⟩
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hGRegion:G '' V⊆starRegion hd c b R n:=by
    rintro _ ⟨w,hw,rfl⟩
    have hVR:=connectedComponentIn_subset _ _ hw
    have hGHeight:greenPotential d c (G w)<R/(d:ℝ)^n:=by
      have h:greenPotential d c w<R/(d:ℝ)^n:=hVR.1
      rw [←hGLeft w hw] at h
      change greenPotential d c (criticalIter d c (G w))<R/(d:ℝ)^n at h
      rw [greenPotential_step d hd] at h
      have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
      exact lt_of_le_of_lt (le_mul_of_one_le_left (greenPotential_nonneg d hd c _) hdR) h
    refine ⟨hGHeight,?_⟩
    rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · have huN:‖u‖=1:=hu.1.1
      have hvN:‖u^d‖=1:=by simp [norm_pow,huN]
      have hvP:u^d∈pulledPhases d n Θ:=by
        refine ⟨hvN,?_⟩
        change (u^d)^(d^n)∈Θ
        simpa only [←pow_mul,Nat.mul_comm] using hFwd hu.1.2
      have hdt:0<(d:ℝ)*t:=by
        exact mul_pos (by exact_mod_cast (show 0<d by omega)) ht
      have hwRay:rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*t)=w:=by
        rw [←map_ray hd (globalChart d hd) hc.1 huN ht,he]
        exact hGLeft w hw
      by_cases hvA:u^d∈Θ
      · obtain ⟨e,heP⟩:=actual_preimage_full_phases_equiv hd (n:=1) hc hb.periodic.2 hb.periodic.2
        let v:phases d hd c b:=e.symm ⟨u^d,hvA⟩
        have hv:v.val∈Θ:=v.2
        have hvEq:v.val^d=u^d:=by
          have h:=heP v
          rw [Equiv.apply_symm_apply] at h
          simpa only [pow_one] using h.symm
        have htH:(d:ℝ)*t<R/(d:ℝ)^n:=by
          have hh:greenPotential d c w<R/(d:ℝ)^n:=hVR.1
          rw [←hwRay,ray_green hd (globalChart d hd) hc.1 hvN hdt] at hh
          exact hh
        let L:={b}∪rayPt (fun p=>globalChi d hd p.1 p.2) c v.val '' Ioc 0 t
        have hL:IsPreconnected L:=fixedRay_segment_preconnected hd hc.1 hv ht
        have hLV:L⊆F ⁻¹' V:=by
          rintro _ (h|⟨s,hs,rfl⟩)
          · exact (mem_singleton_iff.1 h).symm ▸ hFb
          · change criticalIter d c (rayPt (fun p=>globalChi d hd p.1 p.2) c v.val s)∈V
            rw [map_ray hd (globalChart d hd) hc.1 hv.1 hs.1,hvEq]
            have hDs:0<(d:ℝ)*s:=mul_pos (by exact_mod_cast (show 0<d by omega)) hs.1
            exact fixedRay_segment_in_star hd hc hb hR n hvA hdt htH
              (Or.inr ⟨(d:ℝ)*s,⟨hDs,mul_le_mul_of_nonneg_left hs.2 (by positivity)⟩,rfl⟩)
        have hLU:L⊆U:=hL.subset_connectedComponentIn (Or.inl rfl) hLV
        have hvU:rayPt (fun p=>globalChi d hd p.1 p.2) c v.val t∈U:=hLU (Or.inr ⟨t,⟨ht,le_rfl⟩,rfl⟩)
        have heG:G w=rayPt (fun p=>globalChi d hd p.1 p.2) c v.val t:=hB.injOn (hGU hw) hvU (by
          rw [hGLeft w hw]
          change w=criticalIter d c (rayPt (fun p=>globalChi d hd p.1 p.2) c v.val t)
          rw [map_ray hd (globalChart d hd) hc.1 hv.1 ht,hvEq,hwRay])
        have heU:=congrArg (actualExternalPhase hd c) (he.trans heG)
        rw [actualExternalPhase_ray hd hc.1 huN ht,actualExternalPhase_ray hd hc.1 hv.1 ht] at heU
        exact hu.2 (heU.symm ▸ hv)
      · exact hVR.2 ⟨u^d,⟨hvP,hvA⟩,Or.inl ⟨(d:ℝ)*t,hdt,hwRay⟩⟩
    · have huN:‖u‖=1:=hu.1.1
      have hvN:‖u^d‖=1:=by simp [norm_pow,huN]
      have hvP:u^d∈pulledPhases d n Θ:=by
        refine ⟨hvN,?_⟩
        change (u^d)^(d^n)∈Θ
        simpa only [←pow_mul,Nat.mul_comm] using hFwd hu.1.2
      have hwL:=image_ray_lands hd (globalChart d hd) hc.1 huN 1 hLand
      rw [pow_one,orbitPoint,iterate_one] at hwL
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d)) (𝓝[>]0) (𝓝 (F (G w))) at hwL
      rw [hGLeft w hw] at hwL
      by_cases hvA:u^d∈Θ
      · have hEq:w=b:=tendsto_nhds_unique hwL hvA.2
        rw [hEq,hGb] at hLand
        exact hu.2 ⟨huN,hLand⟩
      · exact hVR.2 ⟨u^d,⟨hvP,hvA⟩,Or.inr hwL⟩
  have hGc:IsPreconnected (G '' V):=hVc.image _ hGh.continuousOn
  have hbG:b∈G '' V:=⟨b,hbV,hGb⟩
  exact fun w hw=>hGc.subset_connectedComponentIn hbG hGRegion (mem_image_of_mem _ hw)

end GeneralMultibrot.ActualFixedStarInverse
