/- A finite physical comparison marks exactly the chosen positive
original orbit times, in particular multiples of a retained return
period. Unrelated original finite times need not be separated.
The actual finite point correction remains in the genuine disjoint
physical puzzle components. -/
module
public import GeneralMultibrot.ActualB13FiniteMultiStarComparison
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

theorem actual_finite_multistar_QC_comparison_of_selected_times {d Q N:ℕ}(hd:2≤d)(hQ:0<Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b){R:ℝ}(hR:0<R)(n:ℕ)
    (k:Fin N→ℕ)(hk:∀i,0<k i)
    (hDis:Pairwise (Disjoint on fun i:Fin N=>multiOrbitPiece hd a Q R n (k i))):
    let A:=dividingPhases d hd a Q
    let V:=fun c:ℂ=>puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d n A) H∧
      (∀i:Fin N,H (criticalOrbit d a (k i))=criticalOrbit d b (k i))∧
      H '' V a=V b∧
      ∀i:Fin N,H '' connectedComponentIn (V a) (criticalOrbit d a (k i))=
        connectedComponentIn (V b) (criticalOrbit d b (k i)):=by
  intro A V
  obtain ⟨H,β,hβ,hHigh,hRay,hV,hCells⟩:=actual_finite_multistar_before_point_correction hd hQ E hE ha hb hCut hR n
  change H '' V a=V b at hV
  let U:=fun i:Fin N=>connectedComponentIn (V b) (criticalOrbit d b (k i))
  let P:=fun i:Fin N=>connectedComponentIn (V a) (criticalOrbit d a (k i))
  let x:=fun i:Fin N=>H (criticalOrbit d a (k i))
  let y:=fun i:Fin N=>criticalOrbit d b (k i)
  have hU:∀i,U i=H '' P i:=fun i=>(hCells (k i) (hk i)).symm
  have hx(i:Fin N):x i∈U i:=by
    rw[hU];exact mem_image_of_mem _ (multiOrbitPiece_mem hd hQ ha hR n (k i))
  have hy(i:Fin N):y i∈U i:=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x i,hx i⟩)
  have hVo:IsOpen (V b):=by
    rw[←hV]
    exact H.isOpenMap _ (multiRegion_open_bounded hd hQ ha.1 R n).1
  have hUo(i:Fin N):IsOpen (U i):=hVo.connectedComponentIn
  have hUc(i:Fin N):IsConnected (U i):=⟨⟨x i,hx i⟩,isPreconnected_connectedComponentIn⟩
  have hUd:Pairwise (Disjoint on U):=by
    intro i j hij
    change Disjoint (U i) (U j)
    rw [hU i,hU j]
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
    rw [show (J∘H) '' V a=J '' (H '' V a) from (image_image J H (V a)).symm,hV,hVG]
  · intro i
    change (J∘H) '' P i=U i
    rw [show (J∘H) '' P i=J '' (H '' P i) from (image_image J H (P i)).symm,←hU i]
    exact hPres i

end GeneralMultibrot.ActualNormalizedFilledEnd
