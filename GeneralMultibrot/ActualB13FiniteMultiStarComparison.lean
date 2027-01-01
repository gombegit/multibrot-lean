/- One genuine finite-depth physical comparison, before and
after finite marked-point corrections. It maps the full actual
chosen ray envelope and its puzzle regions, not the limiting
compact flowers. Parameter-side membership is derived from
the actual rational finite-cut indistinguishable pair. -/
module
public import GeneralMultibrot.ActualB13FiniteRayMotion
public import GeneralMultibrot.ActualB13FiniteCellPointCorrection
public import GeneralMultibrot.ActualMultiStarTransportPieces
public import GeneralMultibrot.ActualAKLSMotionAnalyticQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualMultiStarTransportPieces GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterTransportPieces
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSMotionAnalyticQC GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5200000

theorem actual_finite_multistar_before_point_correction {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b){R:ℝ}(hR:0<R)(n:ℕ):
    let A:=dividingPhases d hd a Q
    let V:=fun c:ℂ=>puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d n A) H∧
      H '' V a=V b∧
      ∀k:ℕ,0<k→H '' connectedComponentIn (V a) (criticalOrbit d a k)=
        connectedComponentIn (V b) (criticalOrbit d b k):=by
  intro A V
  have hA:A⊆eventualPhaseSet d 0 Q:=fun _ h=>h.1
  have hF:MapsTo (fun u:ℂ=>u^d) A A:=dividing_forward hd hQ ha
  let U:=fun j:ℕ=>parameterPiece E A (R/(d:ℝ)) a j
  have hUpos:0<R/(d:ℝ):=by positivity
  have hUb(j:ℕ):b∈U j:=
    actual_indistinguishable_parameter_piece_mem hd hQ E hE (pulledPhases_eventual hA)
      (show 0<(R/(d:ℝ))/(d:ℝ)^j by positivity) ha hb hCut
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF hUpos a
  have haUj(j:ℕ):a∈U j:=(actual_parameterPiece_geometry hd hQ E hE hA hUpos ha j).1
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hQ E hE ha hA hF hR
  obtain ⟨D,M,hGraph,hDyn,hMY,hRay,hHigh⟩:=hMotion n
  let H:=M.H (D.ψ b)
  obtain ⟨β,hβ,_⟩:=actual_slod_motion_analytic_QC M (mem_ball_zero_iff.1 (D.ψb.mapsTo (hUb n)))
  have hHigh'(u:ℂ)(hu:‖u‖=1)(t:ℝ)(ht:R≤t):
      H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=hHigh u hu t ht b (hUb n)
  have hExt:ExteriorMark d hd a b R H:=by
    intro z hz
    have hG:0<greenPotential d a z:=hR.trans hz
    obtain ⟨u,hu,hzRay⟩:=ActualFinitePuzzleSampleCompleteness.exists_actual_ray_of_positive_green hd ha.1 hG
    have hMap:H z=rayPt (fun p=>globalChi d hd p.1 p.2) b u (greenPotential d a z):=by
      exact (congrArg H hzRay.symm).trans (hHigh' u hu _ hz.le)
    refine ⟨?_,?_⟩
    · rw[hMap,ray_green hd (globalChart d hd) hb.1 hu hG]
      exact hG
    · have he:=congrArg (globalPhi d hd a) hzRay
      rw[ray_phi hd (globalChart d hd) ha.1 hu hG] at he
      rw[hMap,ray_phi hd (globalChart d hd) hb.1 hu hG,←he]
  have hBase:exactRayMark d hd a b A H:=by
    intro u hu t ht
    simpa only[UnbrokenPeriodicProfile.actualPeriodicRay,dif_pos hb.1,H] using hRay u hu t ht b (hUb n)
  have hGa(j:ℕ):multiPulledGraph hd A Q R Y.Y a j=
      (puzzleRegion hd a (pulledPhases d j A) (R/(d:ℝ)^j))ᶜ:=
    actual_multi_pulled_graph_base_eq hd ha.1 hA (fun u hu=>Y.land u hu a (haUj 0)) j
  have hGb(j:ℕ):multiPulledGraph hd A Q R Y.Y b j=
      (puzzleRegion hd b (pulledPhases d j A) (R/(d:ℝ)^j))ᶜ:=
    actual_multi_pulled_graph_base_eq hd hb.1 hA (fun u hu=>Y.land u hu b (hUb 0)) j
  have hConj:∀z∈completeRaySet hd a (pulledPhases d (n+1) A),
      criticalIter d b (H z)=H (criticalIter d a z):=by
    intro z hz
    apply hDyn z _ b (hUb n)
    rw[hGa]
    exact fun hp=>hp.2 hz
  have hAllRay:=actual_finite_graph_motion_exact_rays hd ha.1 hb.1 hF H.isHomeomorph hR hExt hBase hConj n (by omega)
  have hV:H '' V a=V b:=by
    have h:=hGraph n (by omega) b (hUb n)
    change H '' multiPulledGraph hd A Q R Y.Y a n=multiPulledGraph hd A Q R Y.Y b n at h
    rw[hGa,hGb,H.image_compl] at h
    exact compl_injective h
  refine ⟨H,β,hβ,hHigh',hAllRay,hV,?_⟩
  intro k hk
  let l:=k-1
  have hTransport:=actual_multistar_transport_component hd hQ E hE ha hA hF hR Y.periodic Y.land
    D M n l (hMono (by omega:n≤n+l)) (hGraph n (by omega))
  have hPre:=hTransport (hUb (n+l))
  have hExp:(criticalIter d b)^[l] b=criticalOrbit d b k:=by
    calc
      (criticalIter d b)^[l] b=(criticalIter d b)^[l] (criticalOrbit d b 1):=
        congrArg _ (criticalOrbit_one_of_pos (by omega:0<d) b).symm
      _=criticalOrbit d b k:=by simp only[criticalOrbit,←iterate_add_apply,show l+1=k by dsimp[l];omega]
  have hPre':H.symm (criticalOrbit d b k)∈connectedComponentIn (V a) (criticalOrbit d a k):=by
    simpa only[transportValue,H,hExp,multiOrbitPiece,multiPiece,multiRegion,A,V,show l+1=k by dsimp[l];omega] using hPre
  have hkV:criticalOrbit d a k∈V a:=multi_critical_orbit_mem_region hd hQ ha hR n k
  rw[H.image_connectedComponentIn hkV,hV]
  have hM:criticalOrbit d b k∈connectedComponentIn (V b) (H (criticalOrbit d a k)):=by
    have h:criticalOrbit d b k∈H '' connectedComponentIn (V a) (criticalOrbit d a k):=
      ⟨_,hPre',H.apply_symm_apply _⟩
    rwa[H.image_connectedComponentIn hkV,hV] at h
  exact connectedComponentIn_eq hM

/-- Once the actual finite orbit points are separated by their
genuine cells (as in the true tower), one QC correction fixes the
entire marked ray graph and preserves every such cell. -/
theorem actual_finite_multistar_QC_comparison_of_separate_pieces {d Q N:ℕ}(hd:2≤d)(hQ:0<Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b){R:ℝ}(hR:0<R)(n:ℕ)
    (hDis:Pairwise (Disjoint on fun i:Fin N=>multiOrbitPiece hd a Q R n (i.val+1))):
    let A:=dividingPhases d hd a Q
    let V:=fun c:ℂ=>puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d n A) H∧
      (∀i:Fin N,H (criticalOrbit d a (i.val+1))=criticalOrbit d b (i.val+1))∧
      H '' V a=V b∧
      ∀i:Fin N,H '' connectedComponentIn (V a) (criticalOrbit d a (i.val+1))=
        connectedComponentIn (V b) (criticalOrbit d b (i.val+1)):=by
  intro A V
  obtain ⟨H,β,hβ,hHigh,hRay,hV,hCells⟩:=actual_finite_multistar_before_point_correction hd hQ E hE ha hb hCut hR n
  let U:=fun i:Fin N=>connectedComponentIn (V b) (criticalOrbit d b (i.val+1))
  let P:=fun i:Fin N=>connectedComponentIn (V a) (criticalOrbit d a (i.val+1))
  let x:=fun i:Fin N=>H (criticalOrbit d a (i.val+1))
  let y:=fun i:Fin N=>criticalOrbit d b (i.val+1)
  have hU:∀i,U i=H '' P i:=fun i=>(hCells (i.val+1) (by omega)).symm
  have hx(i:Fin N):x i∈U i:=by
    rw[hU];exact mem_image_of_mem _ (multiOrbitPiece_mem hd hQ ha hR n (i.val+1))
  have hy(i:Fin N):y i∈U i:=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x i,hx i⟩)
  have hV':H '' V a=V b:=hV
  have hVo:IsOpen (V b):=by
    rw[←hV']
    exact H.isOpenMap _ (multiRegion_open_bounded hd hQ ha.1 R n).1
  have hUo(i:Fin N):IsOpen (U i):=hVo.connectedComponentIn
  have hUc(i:Fin N):IsConnected (U i):=⟨⟨x i,hx i⟩,isPreconnected_connectedComponentIn⟩
  have hUd:Pairwise (Disjoint on U):=by
    intro i j hij
    change Disjoint (U i) (U j)
    rw[hU i,hU j]
    exact disjoint_image_of_injective H.injective (hDis hij)
  obtain ⟨G,βG,hG,hGmark,hFix,hPres⟩:=actual_QC_disjoint_cell_point_correction U x y hUo hUc hUd hx hy
  let J:=hG.1.1.homeomorph G
  obtain ⟨βF,hβF⟩:=qc_comp hG hβ
  let F:=H.trans J
  have hFixOutside:∀z∉V b,G z=z:=fun z hz=>hFix z (fun he=>by obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact hz (connectedComponentIn_subset _ _ hi))
  have hVG:J '' V b=V b:=actual_homeomorph_image_of_fixed_complement J _ hFixOutside
  refine ⟨F,βF,hβF,?_,?_,hGmark,?_,?_⟩
  · intro u hu t ht
    change G (H (rayPt _ a u t))=_
    rw[hHigh u hu t ht]
    apply hFixOutside
    intro hz
    have hT:=ray_green hd (globalChart d hd) hb.1 hu (hR.trans_le ht)
    have hD:1≤(d:ℝ)^n:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    have ht':R/(d:ℝ)^n≤t:=(div_le_self hR.le hD).trans ht
    exact not_le_of_gt hz.1 (hT.symm ▸ ht')
  · intro u hu t ht
    change G (H (rayPt _ a u t))=_
    rw[hRay u hu t ht]
    apply hFixOutside
    exact fun hz=>hz.2 ⟨u,hu,Or.inl ⟨t,ht,rfl⟩⟩
  · change (J∘H) '' V a=V b
    rw[Set.image_comp,hV',hVG]
  · intro i
    change (J∘H) '' P i=U i
    rw[Set.image_comp,←hU i]
    exact hPres i

end GeneralMultibrot.ActualNormalizedFilledEnd
