/- Enlarge the ORIGINAL actual dividing ray grid to include the
entire finite preperiodic rank family. Both the depth and
angular period can be enlarged simultaneously while preserving
all earlier actual separating cells. -/
module
public import GeneralMultibrot.ActualDividingPeriodicPhases
public import GeneralMultibrot.ActualPrimitiveNestCutAvoidance
public import GeneralMultibrot.ActualMultiNonreturnValueBranches
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_preperiodic_rank_phase_in_pulled_dividing_grid {d m q:ℕ}(hd:2≤d)(hq:0<q)
    {c x y:ℂ}(hc:c∈RepellingInfinite d){u:ℂ}(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x))
    (hF:orbitPoint d c x m=y)
    (hTwo:(actualLandedPhases d hd c y).Nontrivial)
    (hPer:u^(d^(m+q))=u^(d^m)):
    u∈pulledPhases d m (dividingPhases d hd c q):=by
  refine ⟨hu,?_⟩
  have hLand':Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^m))) (𝓝[>]0) (𝓝 y):=by
    have H:=image_ray_lands hd (globalChart d hd) hc.1 hu m hLand
    rwa[hF] at H
  have hP:(u^(d^m))^(d^q)=u^(d^m):=by rw[←pow_mul,←pow_add,hPer]
  exact ⟨⟨by simp[hu],by simpa using hP⟩,y,⟨by simp[hu],hLand'⟩,hTwo⟩

theorem actual_common_larger_rank_grid {d Q₀ D₀:ℕ}(hd:2≤d)(hQ₀:0<Q₀)
    {c:ℂ}(hc:c∈RepellingInfinite d){ι:Type*}[Fintype ι]
    (u:ι→ℂ)(m q:ι→ℕ)(hq:∀i,0<q i)
    (hOld:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd c (q i))):
    ∃Q D:ℕ,0<Q∧Q₀∣Q∧D₀≤D∧
      (∀i,q i∣Q∧m i≤D∧u i∈pulledPhases d D (dividingPhases d hd c Q))∧
      pulledPhases d D₀ (dividingPhases d hd c Q₀)⊆pulledPhases d D (dividingPhases d hd c Q):=by
  classical
  let Q:=Q₀*∏i:ι,q i
  let D:=D₀+∑i:ι,m i
  have hQ:0<Q:=Nat.mul_pos hQ₀ (Finset.prod_pos (fun i _=>hq i))
  have hQdiv:Q₀∣Q:=dvd_mul_right _ _
  have hD:D₀≤D:=Nat.le_add_right _ _
  refine ⟨Q,D,hQ,hQdiv,hD,?_,pulled_dividing_mono hd hc hQ hD hQdiv⟩
  intro i
  have hqi:q i∣Q:=dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) _
  have hmi:m i≤D:=(Finset.single_le_sum (f:=m) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)
  exact ⟨hqi,hmi,pulled_dividing_mono hd hc hQ hmi hqi (hOld i)⟩

theorem actual_larger_grid_preserves_marked_separation {d Q Q' D D' N:ℕ}
    (hd:2≤d){c:ℂ}(hc:c∈RepellingInfinite d)(hQ':0<Q')(hQ:Q∣Q')(hD:D≤D')
    {R:ℝ}(hR:0<R)(k:Fin N→ℕ)
    (hDis:Pairwise (Disjoint on fun i:Fin N=>multiOrbitPiece hd c Q R D (k i))):
    Pairwise (Disjoint on fun i:Fin N=>multiOrbitPiece hd c Q' R D' (k i)):=by
  have hPhase:=pulled_dividing_mono hd hc hQ' hD hQ
  have hHeight:R/(d:ℝ)^D'≤R/(d:ℝ)^D:=by
    have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact div_le_div_of_nonneg_left hR.le (pow_pos (by positivity:0<(d:ℝ)) _) (pow_le_pow_right₀ hdR hD)
  have hSub:puzzleRegion hd c (pulledPhases d D' (dividingPhases d hd c Q')) (R/(d:ℝ)^D')⊆
      puzzleRegion hd c (pulledPhases d D (dividingPhases d hd c Q)) (R/(d:ℝ)^D):=by
    intro z hz
    refine ⟨hz.1.trans_le hHeight,?_⟩
    intro he
    obtain ⟨u,hu,hU⟩:=he
    exact hz.2 ⟨u,hPhase hu,hU⟩
  intro i j hij
  have hMono (t:Fin N):multiOrbitPiece hd c Q' R D' (k t)⊆multiOrbitPiece hd c Q R D (k t):=by
    unfold multiOrbitPiece multiPiece multiRegion
    exact connectedComponentIn_mono (criticalOrbit d c (k t)) hSub
  exact (hDis hij).mono (hMono i) (hMono j)

end GeneralMultibrot.ActualNormalizedFilledEnd
