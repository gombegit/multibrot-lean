/- Finiteness of the genuine orbit puzzle pieces at each fixed depth.
Use finite real samples of the actual pulled phase set and the true
canonical graph component sample theorem; no symbolic puzzle model. -/
module
public import GeneralMultibrot.ActualFiniteAngleSamples
public import GeneralMultibrot.ActualNonreturnValueBranches
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualNonreturnValueBranches
open GeneralMultibrot.ActualFiniteAngleSamples GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualRelativeFirstKingdom
namespace GeneralMultibrot.ActualFiniteOrbitPieceFamily
set_option maxHeartbeats 1900000

/-- The two genuine canonical samples are in the same component if
the interpolating real angles meet none of the actual cut phases. -/
theorem actual_canonical_phase_interval_same {d k:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (u:Fin k→ℂ)(hu:∀i,‖u i‖=1)
    (hL:∀i,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>]0) (𝓝 z))
    {x y:ℝ}(hAvoid:∀t∈uIcc x y,phaseAngle t∉range u):
    canonicalPiece (fun p=>globalChi d hd p.1 p.2) u (phaseAngle x) c=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u (phaseAngle y) c:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let ray:ℝ→ℂ:=fun t=>rayPt χ c (phaseAngle t) (1/2)
  let G:=canonicalGraph χ u c
  let L:=ray '' uIcc x y
  have hPhase:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hRayC:ContinuousOn ray (uIcc x y):=by
    change ContinuousOn (χ∘fun t:ℝ=>(c,(Real.exp (1/2:ℝ):ℂ)*phaseAngle t)) _
    exact (globalChart d hd).chi_cont.comp ((continuous_const.prodMk (continuous_const.mul hPhase)).continuousOn)
      (fun t _=>ray_target hd hc (norm_phaseAngle t) (by norm_num))
  have hLc:IsPreconnected L:=isPreconnected_uIcc.image _ hRayC
  have hOff:L⊆Gᶜ:=by
    rintro _ ⟨t,ht,rfl⟩
    have hPu:ray t∈puzzleRegion hd c (range u) 1:=by
      refine ⟨?_,?_⟩
      · change greenPotential d c (rayPt χ c (phaseAngle t) (1/2))<1
        rw [ray_green hd (globalChart d hd) hc (norm_phaseAngle t) (by norm_num)];norm_num
      · rintro ⟨v,⟨i,rfl⟩,⟨s,hs,he⟩|hLand⟩
        · have heP:=congrArg (actualExternalPhase hd c) he
          change actualExternalPhase hd c (rayPt χ c (u i) s)=actualExternalPhase hd c (rayPt χ c (phaseAngle t) (1/2)) at heP
          rw [actualExternalPhase_ray hd hc (hu i) hs,actualExternalPhase_ray hd hc (norm_phaseAngle t) (by norm_num)] at heP
          exact hAvoid t ht ⟨i,heP⟩
        · have hK:ray t∈filledJuliaSet d c:=(isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (hu i) hLand)
          exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle t) (by norm_num) hK
    rw [puzzleRegion_eq_slit_range hd u hL,slit_eq_underLevel_compl_graph hd hc hu one_pos,heightGraph_one] at hPu
    exact hPu.2
  have hxL:ray x∈L:=mem_image_of_mem _ left_mem_uIcc
  have hyL:ray y∈L:=mem_image_of_mem _ right_mem_uIcc
  have hyC:ray y∈connectedComponentIn Gᶜ (ray x):=hLc.subset_connectedComponentIn hxL hOff hyL
  exact connectedComponentIn_eq hyC

/-- All physical orbit puzzle pieces of one fixed depth form a finite
family, so one true nondegenerate ring can recur infinitely often. -/
theorem actual_finite_orbitPiece_family {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ):
    (range (orbitPiece hd c b R n)).Finite:=by
  classical
  let Θ:=actualLandedPhases d hd c b
  obtain ⟨u₀,hu₀,⟨q,hq,hqP⟩,hland⟩:=repelling_periodic_ray_accessible hd one_pos (globalChart d hd) hc.1 hb.periodic.2 (hc.2.1 b 1 hb.periodic)
  have hΘEv:Θ⊆eventualPhaseSet d 0 q:=by
    intro v hv
    have he:=periodic_anchor_forces_every_landing_phase hd hc.1 hb (norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 b 1 hb.periodic)).ne')) hq hu₀ hv.1 hland hv.2 hqP
    exact ⟨hv.1,by simpa using he⟩
  let A:=pulledPhases d n Θ
  have hA:A.Finite:=pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)
  letI:Fintype A:=hA.fintype
  let k:=Fintype.card A
  let e:A≃Fin k:=Fintype.equivFin A
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=A:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv
      exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hu:∀i,u i∈eventualPhaseSet d n q:=fun i=>(pulledPhases_eventual hΘEv) ((e.symm i).2)
  have hU:∀i,‖u i‖=1:=fun i=>(hu i).1
  have hL:∀i,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u i)) (𝓝[>]0) (𝓝 z):=
    fun i=>pulled_initial_portrait_lands hd hc.1 ((e.symm i).2)
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let P:ℕ→Set ℂ:=orbitPiece hd c b R n
  let C:ℕ→Set ℂ:=fun j=>connectedComponentIn (canonicalGraph χ u c)ᶜ (criticalOrbit d c j)
  obtain ⟨B,hB,hSam⟩:=finite_phase_interval_samples hA
  have hCfinite:(range C).Finite:=((hB.image (fun t=>canonicalPiece χ u (phaseAngle t) c))).subset (by
    rintro _ ⟨j,rfl⟩
    have hzK:=criticalOrbit_in_filled_of_connected hd hc.1 j
    have hzOff:=actual_criticalOrbit_off_canonicalGraph hd hq hc hu j
    obtain ⟨s,hs,hsU,hzS⟩:=actual_canonical_puzzle_component_has_sample hd hq hc hu hzK hzOff
    have hsA:s∉A:=by rw [←hRange];rintro ⟨i,hi⟩;exact hsU i hi.symm
    obtain ⟨x,hx,y,hy,hArc⟩:=hSam s hs hsA
    have hArc':∀t∈uIcc x y,phaseAngle t∉range u:=by rw [hRange];exact hArc
    have hSame:=actual_canonical_phase_interval_same hd hc.1 u hU hL hArc'
    rw [hx] at hSame
    have hEq:canonicalPiece χ u s c=C j:=connectedComponentIn_eq hzS
    exact ⟨y,hy,hSame.symm.trans hEq⟩)
  have hInc(i j:ℕ):criticalOrbit d c j∈P i↔criticalOrbit d c j∈C i:=by
    simpa only [P,C,orbitPiece,hRange,A] using actual_critical_piece_region_eq_canonical hd hq hc hu hL
      (by positivity:0<R/(d:ℝ)^n) i j
  let f:range P→Set ℂ:=fun S=>C (Classical.choose S.2)
  have hFsub:range f⊆range C:=by rintro _ ⟨S,rfl⟩;exact mem_range_self _
  have hFfin:(range f).Finite:=hCfinite.subset hFsub
  have hFi:Injective f:=by
    intro S T hEq
    have hS:P (Classical.choose S.2)=S.val:=Classical.choose_spec S.2
    have hT:P (Classical.choose T.2)=T.val:=Classical.choose_spec T.2
    let i:=Classical.choose S.2
    let j:=Classical.choose T.2
    have hEq':C i=C j:=hEq
    have hj:criticalOrbit d c j∈C j:=mem_connectedComponentIn (actual_criticalOrbit_off_canonicalGraph hd hq hc hu j)
    have hej:criticalOrbit d c j∈P i:=(hInc i j).2 (hEq'.symm ▸ hj)
    have he:P i=P j:=connectedComponentIn_eq hej
    apply Subtype.ext
    exact hS.symm.trans (he.trans hT)
  haveI:Finite (range f):=hFfin.to_subtype
  let f' : ↥(range P) → ↥(range f) := fun S => ⟨f S,mem_range_self S⟩
  haveI : Finite (range P) := Finite.of_injective f' (fun a b he=>hFi (congrArg Subtype.val he))
  exact finite_coe_iff.mp inferInstance

end GeneralMultibrot.ActualFiniteOrbitPieceFamily
