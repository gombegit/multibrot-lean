/-
The finite-cut arguments used in the local connectivity proof are
specialized here to rational ray pairs in a normalized exterior chart.
The normalized-chart hypothesis is explicit in the narrow-copy argument.
These declarations use new namespaces and preserve the original lemmas.

Adapted from gombegit/multibrot-lean at
d6ba5c29f938a60ec77c20205be10fa5ef6a473f.
The base license and third-party attribution apply.
-/
module
public import GeneralMultibrot.FullFiberCanonicalPair
public import GeneralMultibrot.ActualFiniteCutPeriodicLamination
public import GeneralMultibrot.ActualFiniteCutRationalLamination
public import GeneralMultibrot.ActualFiniteCutCriticalItinerary
public import GeneralMultibrot.ActualFinitePuzzleFaceCorrespondence
public import GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary
public import GeneralMultibrot.ActualParameterPuzzleNest
public import GeneralMultibrot.ActualPairedSatellitePortraitLink
public import GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualStageFromPhysicalReturnStrong
public import GeneralMultibrot.ActualStageFromPhysicalReturn
public import GeneralMultibrot.ActualPrimitiveRecognizedTrackedCopy

@[expose] public section
noncomputable section

namespace GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualFiniteCutRationalLamination.lean, actual_eventual_lamination_of_indistinguishable. -/
theorem actual_eventual_lamination_of_indistinguishable {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {u v:ℂ} (hu:u∈eventualPhaseSet d m n) (hv:v∈eventualPhaseSet d m n)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:CanonicalPairEquivalent d a b):
    ActualColand d hd a u v↔ActualColand d hd b u v:=by
  let F:=eventualForbidden d hd m n
  let U:=motionDomain d hd m n
  let W:=connectedComponentIn Fᶜ a
  have hFa:a∉F:=eventualForbidden_avoids_repelling hd hn ha
  have hFb:b∉F:=eventualForbidden_avoids_repelling hd hn hb
  have haU:a∈U:=hFa
  have hbU:b∈U:=hFb
  have haW:a∈W:=mem_connectedComponentIn hFa
  have hbW:b∈W:=eventualForbidden_same_component hd hn
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData d hd)
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd)
    ha hb (hCut hd _ (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd))
  have hWU:W⊆U:=connectedComponentIn_subset _ _
  let V:Set U:=Subtype.val ⁻¹' W
  have hV:IsPreconnected V:=by
    rw [←Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.mpr hWU]
    exact isPreconnected_connectedComponentIn
  obtain ⟨Y,hYc,hYS,hYL⟩:=exists_actual_eventual_landing_motion hd hn hu
  obtain ⟨Z,hZc,hZS,hZL⟩:=exists_actual_eventual_landing_motion hd hn hv
  have hEq(c:U)(hc:(c:ℂ)∈multibrotSet d):
      ActualColand d hd c u v↔Y c=Z c:=by
    constructor
    · rintro ⟨z,hU,hV⟩
      exact (tendsto_nhds_unique (hYL c hc) hU).trans (tendsto_nhds_unique hV (hZL c hc))
    · intro h
      exact ⟨Y c,hYL c hc,h.symm ▸ hZL c hc⟩
  rw [hEq ⟨a,haU⟩ ha.1,hEq ⟨b,hbU⟩ hb.1]
  exact actual_eventual_colanding_invariant_on_preconnected_domain hYc hZc hYS hZS hV haW hbW

end GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination

namespace GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutCriticalItinerary
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualEventualMarkedProfiles GeneralMultibrot.ActualEventualProfileIncidence
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualFiniteCutCriticalItinerary.lean, actual_critical_piece_position_of_indistinguishable. -/
theorem actual_critical_piece_position_of_indistinguishable {d m n k j:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    {s:ℂ} (hs:‖s‖=1) (hSu:∀i,s≠u i)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:CanonicalPairEquivalent d a b):
    criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      criticalOrbit d b j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
  classical
  let B:=j+m+n
  let F:=eventualForbidden d hd B n
  let U:=motionDomain d hd B n
  let T:U→ℝ:=fun c=>1+2*((d:ℝ)^j*greenPotential d c 0)
  have hTC:Continuous T:=by
    exact continuous_const.add (continuous_const.mul (continuous_const.mul ((continuous_parameterPotential d hd).comp continuous_subtype_val)))
  have hLe(c:U):greenPotential d c 0≤(d:ℝ)^j*greenPotential d c 0:=
    le_mul_of_one_le_left (greenPotential_nonneg d hd c 0) (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega)))
  have hTH(c:U):greenPotential d c 0<T c:=by
    have he:=hLe c
    have hg:=greenPotential_nonneg d hd c 0
    dsimp [T];linarith
  have hHalf(c:U):greenPotential d c 0<T c/2:=by have he:=hLe c;dsimp [T];linarith
  have hTj(c:U):greenPotential d c (criticalOrbit d c j)<T c:=by
    rw [greenPotential_criticalOrbit d hd]
    have hN:0≤(d:ℝ)^j*greenPotential d c 0:=mul_nonneg (pow_nonneg (by positivity:(0:ℝ)≤d) _) (greenPotential_nonneg d hd c 0)
    dsimp [T];linarith
  have hOne(c:U)(hc:(c:ℂ)∈multibrotSet d):T c=1:=by simp [T,greenPotential_zero_of_mem hd hc]
  let P:∀i:Fin k,MarkedProfile d m n B hd (u i) T:=fun i=>
    Classical.choice (actual_marked_eventual_profile hd hn (by dsimp [B];omega) (hu i) hTC hTH)
  let W:=connectedComponentIn Fᶜ a
  have haU:a∈U:=eventualForbidden_avoids_repelling hd hn ha
  have hbU:b∈U:=eventualForbidden_avoids_repelling hd hn hb
  have haW:a∈W:=mem_connectedComponentIn haU
  have hbW:b∈W:=eventualForbidden_same_component hd hn
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData d hd)
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd)
    ha hb (hCut hd _ (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd))
  have hWU:W⊆U:=connectedComponentIn_subset _ _
  let V:Set U:=Subtype.val ⁻¹' W
  have hV:IsPreconnected V:=by
    rw [←Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.mpr hWU]
    exact isPreconnected_connectedComponentIn
  letI:PreconnectedSpace V:=Subtype.preconnectedSpace hV
  let aa:V:=⟨⟨a,haU⟩,haW⟩
  let bb:V:=⟨⟨b,hbU⟩,hbW⟩
  let G:V × RayGraphIndex k→ℂ:=fun p=>movingPuzzleGraph hd P (p.1.val,p.2)
  have hG:Continuous G:=(movingPuzzleGraph_continuous hd hTC hTH P).comp (by fun_prop)
  have hRel'(c c':V)(x y:RayGraphIndex k)(he:G (c,x)=G (c,y)):G (c',x)=G (c',y):=
    movingPuzzleGraph_identifications hd hn (by dsimp [B];omega) hTH hu hInj P hV c.2 c'.2 he
  let f:V→ℂ:=fun c=>rayPt (fun p=>globalChi d hd p.1 p.2) c.val s (T c.val/2)
  let g:V→ℂ:=fun c=>criticalOrbit d (c.val:ℂ) j
  have hf:Continuous f:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs (hHalf c.val))
  have hg:Continuous g:=(continuous_criticalOrbit d j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hfA:∀c x,G (c,x)≠f c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs hSu c.val x
  have hgA:∀c x,G (c,x)≠g c:=fun c x=>movingPuzzleGraph_avoids_critical hd hn (le_rfl: j+m+n≤B) hTH hTj hu P c.val x
  have hPiece(c:V)(hc:(c.val:ℂ)∈multibrotSet d):
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (c.val:ℂ)=
      connectedComponentIn (range fun x=>G (c,x))ᶜ (f c):=by
    have he:=movingPuzzleGraph_eq_canonical hd P c.val hc (hOne c.val hc)
    unfold canonicalPiece canonicalGraph
    rw [←he]
    change connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ
      (rayPt _ (c.val:ℂ) s (1/2))=connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ (f c)
    simp only [f,hOne c.val hc]
  rw [show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (aa.val:ℂ) from rfl,
    hPiece aa ha.1,
    show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (bb.val:ℂ) from rfl,
    hPiece bb hb.1]
  change g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa) ↔
    g bb∈connectedComponentIn (range fun x=>G (bb,x))ᶜ (f bb)
  constructor
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=bb) hn aa h
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=aa) hn bb h

end GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutCriticalItinerary

namespace GeneralMultibrot.FullFiberSpecialized.ActualMarkedEndpointPuzzleItinerary
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualEventualMarkedProfiles GeneralMultibrot.ActualEventualProfileIncidence
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutCriticalItinerary GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualMarkedEndpointPuzzleItinerary.lean, actual_marked_endpoint_piece_position_of_indistinguishable. -/
theorem actual_marked_endpoint_piece_position_of_indistinguishable {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    {s v:ℂ} (hs:‖s‖=1) (hv:v∈eventualPhaseSet d m n) (hSu:∀i,s≠u i)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:CanonicalPairEquivalent d a b)
    (hAvoid:∀i,¬ActualColand d hd a (u i) v):
    landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
  classical
  let B:=m+n
  let F:=eventualForbidden d hd B n
  let U:=motionDomain d hd B n
  let T:U→ℝ:=fun c=>1+2*greenPotential d c 0
  have hTC:Continuous T:=by
    exact continuous_const.add (continuous_const.mul ((continuous_parameterPotential d hd).comp continuous_subtype_val))
  have hTH(c:U):greenPotential d c 0<T c:=by
    have hg:=greenPotential_nonneg d hd c 0
    dsimp [T];linarith
  have hHalf(c:U):greenPotential d c 0<T c/2:=by dsimp [T];linarith
  have hOne(c:U)(hc:(c:ℂ)∈multibrotSet d):T c=1:=by simp [T,greenPotential_zero_of_mem hd hc]
  let P:∀i:Fin k,MarkedProfile d m n B hd (u i) T:=fun i=>
    Classical.choice (actual_marked_eventual_profile hd hn (by dsimp [B];omega) (hu i) hTC hTH)
  let Q:MarkedProfile d m n B hd v T:=Classical.choice (actual_marked_eventual_profile hd hn (by dsimp [B];omega) hv hTC hTH)
  let W:=connectedComponentIn Fᶜ a
  have haU:a∈U:=eventualForbidden_avoids_repelling hd hn ha
  have hbU:b∈U:=eventualForbidden_avoids_repelling hd hn hb
  have haW:a∈W:=mem_connectedComponentIn haU
  have hbW:b∈W:=eventualForbidden_same_component hd hn
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData d hd)
    (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd)
    ha hb (hCut hd _ (GeneralMultibrot.PreperiodicParameterLanding.canonicalExteriorData_eq d hd))
  have hWU:W⊆U:=connectedComponentIn_subset _ _
  let V:Set U:=Subtype.val ⁻¹' W
  have hV:IsPreconnected V:=by
    rw [←Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.mpr hWU]
    exact isPreconnected_connectedComponentIn
  letI:PreconnectedSpace V:=Subtype.preconnectedSpace hV
  let aa:V:=⟨⟨a,haU⟩,haW⟩
  let bb:V:=⟨⟨b,hbU⟩,hbW⟩
  let G:V × RayGraphIndex k→ℂ:=fun p=>movingPuzzleGraph hd P (p.1.val,p.2)
  have hG:Continuous G:=(movingPuzzleGraph_continuous hd hTC hTH P).comp (by fun_prop)
  have hRel'(c c':V)(x y:RayGraphIndex k)(he:G (c,x)=G (c,y)):G (c',x)=G (c',y):=
    movingPuzzleGraph_identifications hd hn (by dsimp [B];omega) hTH hu hInj P hV c.2 c'.2 he
  let f:V→ℂ:=fun c=>rayPt (fun p=>globalChi d hd p.1 p.2) c.val s (T c.val/2)
  let g:V→ℂ:=fun c=>Q.X (1,c.val)
  have hf:Continuous f:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs (hHalf c.val))
  have hg:Continuous g:=(markedEndpoint_continuous hd Q).comp continuous_subtype_val
  have hfA:∀c x,G (c,x)≠f c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs hSu c.val x
  have hgA:∀c x,G (c,x)≠g c:=by
    intro c x he
    have hT:0<T c.val:=(greenPotential_nonneg d hd c.val 0).trans_lt (hTH c.val)
    have hg0:greenPotential d c.val (g c)=0:=by
      simpa [g] using Q.green (1,c.val) ⟨by simp,mem_univ _⟩
    have hHt:=movingPuzzleGraph_green hd hTH P c.val x
    change greenPotential d c.val (G (c,x))=T c.val*labelHeight x at hHt
    rw [he,hg0] at hHt
    have hx0:labelHeight x=0:=(mul_eq_zero.mp hHt.symm).resolve_left hT.ne'
    cases x with
    | inl w=>norm_num [labelHeight] at hx0
    | inr k=>
      change (k.2:ℝ)=0 at hx0
      change (P k.1).X (1-(k.2:ℝ),c.val)=Q.X (1,c.val) at he
      rw [hx0,sub_zero] at he
      have hMove:=(actual_eventual_colanding_invariant_on_preconnected_domain
        (markedEndpoint_continuous hd (P k.1)) (markedEndpoint_continuous hd Q)
        (P k.1).endpoint Q.endpoint hV c.2 aa.2).1 he
      exact hAvoid k.1 ⟨g aa,by simpa [g,hMove] using (P k.1).lands aa.val ha.1,
        Q.lands aa.val ha.1⟩
  have hPiece(c:V)(hc:(c.val:ℂ)∈multibrotSet d):
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (c.val:ℂ)=
      connectedComponentIn (range fun x=>G (c,x))ᶜ (f c):=by
    have he:=movingPuzzleGraph_eq_canonical hd P c.val hc (hOne c.val hc)
    unfold canonicalPiece canonicalGraph
    rw [←he]
    change connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ
      (rayPt _ (c.val:ℂ) s (1/2))=connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ (f c)
    simp only [f,hOne c.val hc]
  rw [show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (aa.val:ℂ) from rfl,
    hPiece aa ha.1,
    show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (bb.val:ℂ) from rfl,
    hPiece bb hb.1]
  have haG:g aa=landingPoint (fun p=>globalChi d hd p.1 p.2) a v:=(landingPoint_eq (Q.lands aa.val ha.1)).symm
  have hbG:g bb=landingPoint (fun p=>globalChi d hd p.1 p.2) b v:=(landingPoint_eq (Q.lands bb.val hb.1)).symm
  rw [←haG,←hbG]
  change g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa) ↔
    g bb∈connectedComponentIn (range fun x=>G (bb,x))ᶜ (f bb)
  constructor
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=bb) hn aa h
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=aa) hn bb h

end GeneralMultibrot.FullFiberSpecialized.ActualMarkedEndpointPuzzleItinerary

namespace GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualCommonInitialPortrait
open GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualParameterPuzzleNest.lean, actual_indistinguishable_parameter_piece_mem. -/
theorem actual_indistinguishable_parameter_piece_mem {d m q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m q){R:ℝ}(hR:0<R)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:CanonicalPairEquivalent d a b):
    b∈connectedComponentIn (parameterPuzzleRegion E A R) a:=by
  exact parameterPuzzleRegion_same_component hd hq E hE hA hR ha hb (hCut hd E hE)

end GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest

namespace GeneralMultibrot.FullFiberSpecialized.ActualNarrowPuzzlePhaseTransport
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualNarrowPuzzlePhaseTransport.lean, actual_narrow_critical_orbit_common. -/
theorem actual_narrow_critical_orbit_common {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:CanonicalPairEquivalent d a b)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (j:ℕ):
    criticalOrbit d a j∈narrowPuzzle hd a n A B ↔
      criticalOrbit d b j∈narrowPuzzle hd b n A B:=by
  classical
  let P:=narrowPhases d n A B
  have hP:P.Finite:=pulledPhases_finite hd ((finite_singleton (phaseAngle B)).insert (phaseAngle A))
  letI:Fintype P:=hP.fintype
  let k:=Fintype.card P
  let e:P≃Fin k:=Fintype.equivFin P
  let u:Fin k→ℂ:=fun i=>e.symm i
  have hRange:range u=P:=by
    ext v
    constructor
    · rintro ⟨i,rfl⟩;exact (e.symm i).2
    · intro hv;exact ⟨e ⟨v,hv⟩,by simp [u]⟩
  have hQ:({phaseAngle A,phaseAngle B}:Set ℂ)⊆eventualPhaseSet d 0 n:=by
    intro v hv
    rcases mem_insert_iff.1 hv with rfl|hv
    · exact ⟨norm_phaseAngle _,by simpa using hAP⟩
    · rw [mem_singleton_iff.1 hv];exact ⟨norm_phaseAngle _,by simpa using hBP⟩
  have hU(i:Fin k):u i∈eventualPhaseSet d n n:=pulledPhases_eventual hQ (e.symm i).2
  have hInj:Injective u:=Subtype.val_injective.comp e.symm.injective
  have hLa(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i)) (𝓝[>] 0) (𝓝 w):=
    by
      obtain ⟨Y,_,_,hYL⟩:=exists_actual_eventual_landing_motion hd hn (hU i)
      let aa:motionDomain d hd n n:=⟨a,eventualForbidden_avoids_repelling hd hn ha⟩
      exact ⟨Y aa,hYL aa ha.1⟩
  have hLb(i:Fin k):∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i)) (𝓝[>] 0) (𝓝 w):=
    by
      obtain ⟨Y,_,_,hYL⟩:=exists_actual_eventual_landing_motion hd hn (hU i)
      let bb:motionDomain d hd n n:=⟨b,eventualForbidden_avoids_repelling hd hn hb⟩
      exact ⟨Y bb,hYL bb hb.1⟩
  let s:=phaseAngle (narrowAngle d n A B)
  have hSNe(i:Fin k):s≠u i:=by
    intro he
    apply actual_narrow_sample_off_pulled_phases hd hAB hB1 hAP
    change s∈narrowPhases d n A B
    rw [he];exact (e.symm i).2
  exact (actual_narrow_piece_iff_canonical hd ha.1 hAB hB1 hAP u hRange hLa (criticalOrbit_in_filled_of_connected hd ha.1 j)).trans
    ((GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutCriticalItinerary.actual_critical_piece_position_of_indistinguishable hd hn hU hInj (norm_phaseAngle _) hSNe ha hb hCut).trans
      (actual_narrow_piece_iff_canonical hd hb.1 hAB hB1 hAP u hRange hLb (criticalOrbit_in_filled_of_connected hd hb.1 j)).symm)

end GeneralMultibrot.FullFiberSpecialized.ActualNarrowPuzzlePhaseTransport

namespace GeneralMultibrot.FullFiberSpecialized.ActualNarrowCopyLocus
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualPairedSatellitePortraitLink GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualNarrowCopyLocus.lean, actual_paired_narrow_copy_mem. -/
theorem actual_paired_narrow_copy_mem {d n:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){a b r:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:CanonicalPairEquivalent d a b)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hrP:r∈parabolicReturnParameters d n)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hOrb:∀k:ℕ,criticalOrbit d a (n*k+1)∈narrowPuzzle hd a n A B):
    a∈actualNarrowCopy hd E n A B r ∧ b∈actualNarrowCopy hd E n A B r:=by
  let G:=Cut E A B r
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have haOff:a∉G:=connectedComponentIn_subset _ _ haW
  have hbOff:b∉G:=by
    intro h
    have he:b∈multibrotSet d∩G:=⟨hb.1,h⟩
    rw [hLine.2] at he
    rw [mem_singleton_iff.1 he] at hb
    obtain ⟨w,hw,hμ⟩:=hrP
    have hs:=hb.2.1 w n hw
    rw [hμ,norm_one] at hs
    exact (lt_irrefl _ hs)
  have hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
    change b∈connectedComponentIn Gᶜ _
    have haW':a∈connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2)):=haW
    rw [connectedComponentIn_eq haW']
    exact normalized_periodic_pair_side hd E hE hAB hB1 hrA hrB hCut haOff hbOff
  refine ⟨⟨ha.1,Or.inr ⟨haW,fun k=>subset_closure (hOrb k)⟩⟩,⟨hb.1,Or.inr ⟨hbW,?_⟩⟩⟩
  intro k
  exact subset_closure ((GeneralMultibrot.FullFiberSpecialized.ActualNarrowPuzzlePhaseTransport.actual_narrow_critical_orbit_common hd hn ha hb hCut hAB hB1 hAP hBP (n*k+1)).1 (hOrb k))

end GeneralMultibrot.FullFiberSpecialized.ActualNarrowCopyLocus

namespace GeneralMultibrot.FullFiberSpecialized.ActualStageFromPhysicalReturnStrong
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualPairedSatellitePortraitLink GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualStageFromPhysicalReturnStrong
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualStageFromPhysicalReturnStrong.lean, actual_paired_satellite_stage_from_physical_return_with_parent_closure. -/
theorem actual_paired_satellite_stage_from_physical_return_with_parent_closure {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)
    (L:LittleReturn d a (p*q))(hU:L.U=connectedComponentIn (((criticalIter d a)^[p*q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ i : ℕ, 0 < i → i < p*q → (criticalIter d a)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hxK:x∈littleFill L)
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd a x)(hφ:φ∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle φ)
    (hPer:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p*q≤j):
    ∃ u:ℂ,∃ S:Stage hd E a p q,Link d p q u S.center∧S.r∈closure (connectedComponentIn (hyperbolicLocus d) u)∧b∈S.copy∧
      ∃ i<p,S.x=orbitPoint d a x i∧
        S.x∈criticalIter d a '' littleFill L:=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hx.periodic
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRepN,hcU,hSm,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd ha.1 hx hRep hn hθ hφ hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hx i
  have hyNe:y≠0:=by
    intro h
    have hμ0:(cycleMultiplier d a y p)=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hx.1,by simpa using h⟩
    have hm:=ha.2.1 y p hy.periodic
    rw [hμ0,norm_zero] at hm;linarith
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
    (fun α β hα hβ hlt h1=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hlt h1)).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hyC:y∈criticalIter d a '' littleFill L:=actual_global_characteristic_mark_in_little_value_phase
    hd ha.1 hx hn L hU hVb hVf hSkip h0 hxK hi hA hB hcU hAvoid
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd hn ha L hU hVc hVb hVf hSkip h0 hyC
    hAB hB1 hA hB hAP hFix hcU
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hn hA hB hAP hBP hFix hRepN hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,hn,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p*q,hn,hBP⟩,hrB⟩
  obtain ⟨u,v,z,hLink,hz,hPrim,hru,hrv,_,_,_⟩:=
    actual_satellite_portrait_parameter_link hd hq E hE ha hy hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  obtain ⟨haC,hbC⟩:=GeneralMultibrot.FullFiberSpecialized.ActualNarrowCopyLocus.actual_paired_narrow_copy_mem hd hn E hE ha hb hCut hAB hB1 hAP hBP hrP hAL hBL haW hRec.2
  let S:Stage hd E a p q:=
    ⟨y,A,B,r,z,v,hq,ha.1,hy,ha.2.1 y p hy.periodic,hAB,hShort,hA,hB,hAP,hBP,hAM,
      hSm,(fun j α hα=>(hEx j α hα).1),hAL,hBL,haW,hAll,hz,hPrim,hLink.hb,hrv,haC⟩
  exact ⟨u,S,hLink,hru,hbC,i,hi,rfl,hyC⟩

end GeneralMultibrot.FullFiberSpecialized.ActualStageFromPhysicalReturnStrong

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveRecognizedTrackedCopy
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy GeneralMultibrot.ActualPrimitivePortraitCenter
open GeneralMultibrot.ActualPrimitiveNarrowConnected GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 4200000

/- Original: GeneralMultibrot/ActualPrimitiveRecognizedTrackedCopy.lean, actual_recognized_tracked_primitive_copy. -/
theorem actual_recognized_tracked_primitive_copy {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀z,E.chart z=parameterPhi d hd z)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:CanonicalPairEquivalent d a b)
    (T:TrackedReturn d hd a p){x:ℂ}(hx:x∈littleFill T.L)(hxP:ExactPeriodicPoint d a x p)
    {θ θ':ℝ}(hθ:θ∈landingAngles d hd a x)(hθ':θ'∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle θ')(hPer:(phaseAngle θ)^(d^p)=phaseAngle θ):
    Nonempty (ActualRecognizedTrackedPrimitiveCopy (p:=p) hd a b):=by
  classical
  have hp0:0<p:=by omega
  have hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p≤j:=by
    intro j hj hfix
    have e:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle θ) j hθ
    rw[hfix] at e
    have hJ:orbitPoint d a x j=x:=tendsto_nhds_unique e hθ
    obtain ⟨q,hq⟩:=(show IsPeriodicPt (criticalIter d a) j x from hJ).minimalPeriod_dvd
    rw[hxP.2] at hq
    exact Nat.le_of_dvd hj ⟨q,hq⟩
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hxP.periodic
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep',hcU,hSm,hEx,hNo⟩:=
    actual_repelling_characteristic_sector hd ha.1 hxP hRep hp0 hθ hθ' hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hxP i
  have hyNe:y≠0:=by
    intro he
    have hμ0:cycleMultiplier d a y p=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hp0,by simpa using he⟩
    rw[hμ0,norm_zero] at hRep'
    linarith
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
      (fun α β hα hβ hl hr=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hl hr)).trans_le
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hyC:y∈criticalIter d a ''littleFill T.L:=actual_global_characteristic_mark_in_little_value_phase
    hd ha.1 hxP hp0 T.L T.hU T.hVb T.hVf T.hSkip T.h0 hx hi hA hB hcU hNo
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd hp0 ha T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hyC
    hAB hB1 hA hB hAP hFix hcU
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hp0 hA hB hAP hBP hFix hRep' hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p,hp0,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p,hp0,hBP⟩,hrB⟩
  have haNo:a∉parabolicReturnParameters d p:=by
    intro h
    obtain ⟨z,hz,hμ⟩:=h
    have e:=ha.2.1 z p hz
    rw[hμ,norm_one] at e
    exact (lt_irrefl _ e)
  obtain ⟨center,hCenter,_,_,hCenterMem,_⟩:=actual_primitive_portrait_parameter_center hd hp E hE
    ha.1 hy haNo hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  obtain ⟨haC,hbC⟩:=GeneralMultibrot.FullFiberSpecialized.ActualNarrowCopyLocus.actual_paired_narrow_copy_mem hd hp0 E hE ha hb hCut hAB hB1 hAP hBP hrP hAL hBL haW hRec.2
  have hRoot:∃N:ℕ,0<N∧∃z:ℂ,orbitPoint d r z N=z∧cycleMultiplier d r z N=1:=by
    obtain ⟨z,hz,hμ⟩:=hrP
    exact ⟨p,hp0,z,hz.2,hμ⟩
  obtain ⟨hN,hNc⟩:=actual_primitive_narrow_copy_connected hd E hE ha.1 hy hRep' hAB hB1 hA hB hAP hBP hAM hSm
    (fun j α hα=>(hEx j α hα).1) hAL hBL haW hAll hRoot
  let W:PrimitiveCopyMember (p:=p) hd center:=
    ⟨E,hE,a,y,r,ha.1,hy,hRep',A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hSm,
      (fun j α hα=>(hEx j α hα).1),hAL,hBL,hrP,haW,hAll,hCenterMem⟩
  exact ⟨⟨center,hCenter,W,haC,hbC,hN,hNc⟩⟩

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveRecognizedTrackedCopy
