/-
Actual KL pairwise disjoint closed buffer domains. The earlier
true puzzle cut shield prevents boundary-only collisions and the
repeated induced clock argument prevents overlap of interiors.
-/
module
public import GeneralMultibrot.ActualKLBufferClockDisjoint

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLBufferClockDisjoint GeneralMultibrot.ActualKLTravelTimes
open GeneralMultibrot.ActualKLRelativeTravelTimes GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLStrictBufferPacking
set_option maxHeartbeats 6000000

/-- With actual earlier central-child data and a sufficiently
large relative return time, a small window in that clock cannot
contain overlapping actual orbit buffers of a deeper target. -/
theorem actual_kl_buffer_pair_interior_disjoint {d e l D r T i j m:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l≤D) (he:D+r≤e) (hr:0 < r)
    (hFirst:∀v:ℕ,0 < v→v < r→criticalOrbit d c v∉centralPiece hd c b R D)
    (hij:i < j) (hj:j≤T)
    (hRet:criticalOrbit d c T∈centralPiece hd c b R e)
    (hLarge:m<visits d c (centralPiece hd c b R l) 0 r)
    (hWindow:visits d c (centralPiece hd c b R l) (criticalOrbit d c i) (j-i)≤m):
    Disjoint ((criticalIter d c)^[i] '' centralPiece hd c b R (e+T))
      ((criticalIter d c)^[j] '' centralPiece hd c b R (e+T)):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let B:=Y l
  let L:=j-i
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  by_contra hDis
  obtain ⟨hIn,hSame⟩:=actual_overlap_forces_repeated_buffer_clock hd hc hb hR (by omega:l≤e)
    hij hj hRet (not_disjoint_iff_nonempty_inter.1 hDis)
  have hz:criticalOrbit d c (T-L)∈Y (D+r):=hAnti he hIn
  have hEnd:criticalOrbit d c T∈Y (D+r):=hAnti he hRet
  have hL:0 < L:=by dsimp [L];omega
  have hGe:r≤L:=by
    by_contra! hlt
    have hNo:=actual_child_no_earlier_self_intersection (m:=D) hd hc hb hR hL hlt
      (fun h=>hFirst L hL hlt (hAnti (by omega) h))
    have hImg:f^[L] (criticalOrbit d c (T-L))=criticalOrbit d c T:=by
      change f^[L] (f^[T-L] 0)=f^[T] 0
      rw [←iterate_add_apply,show L+(T-L)=T by dsimp [L];omega]
    exact disjoint_left.1 hNo ⟨_,hz,hImg⟩ hEnd
  have hExact:visits d c B (criticalOrbit d c (T-L)) r=visits d c B 0 r:=
    actual_central_piece_visit_count hd hc hb hR (by omega) hz
  have hLower:visits d c B 0 r≤visits d c B (criticalOrbit d c (T-L)) L:=
    hExact ▸ visits_mono d c B (criticalOrbit d c (T-L)) hGe
  change visits d c B (criticalOrbit d c i) L≤m at hWindow
  change m<visits d c B 0 r at hLarge
  change visits d c B (criticalOrbit d c i) L=visits d c B (criticalOrbit d c (T-L)) L at hSame
  omega

/-- In the same situation, the closed physical buffers are
disjoint. True preceding-cut shielding gives this improvement;
it is not inferred from disjoint interiors alone. -/
theorem actual_kl_buffer_pair_closed_disjoint {d e0 l D r T i j m:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l≤D) (he:D+r≤e0+1) (hr:0 < r)
    (hFirst:∀v:ℕ,0 < v→v < r→criticalOrbit d c v∉centralPiece hd c b R D)
    (hShield:Disjoint (closure (centralPiece hd c b R (e0+1)))
      (completeRaySet hd c (pulledPhases d e0 (actualLandedPhases d hd c b))))
    (hij:i < j) (hj:j≤T)
    (hRet:criticalOrbit d c T∈centralPiece hd c b R (e0+1))
    (hLarge:m<visits d c (centralPiece hd c b R l) 0 r)
    (hWindow:visits d c (centralPiece hd c b R l) (criticalOrbit d c i) (j-i)≤m):
    Disjoint (closure ((criticalIter d c)^[i] '' centralPiece hd c b R (e0+1+T)))
      (closure ((criticalIter d c)^[j] '' centralPiece hd c b R (e0+1+T))):=by
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  let Y:=centralPiece hd c b R
  let P:=Y (e0+1+T)
  let B(v:ℕ):=puzzleRegion hd c (pulledPhases d v Θ) (R/(d:ℝ)^v)
  let Q(v:ℕ):=connectedComponentIn (f^[T-v] ⁻¹' Y (e0+1)) (criticalOrbit d c v)
  have hV:=actual_central_piece_base_properties (l:=e0+1) hd hc hb hR
  have hEqP:connectedComponentIn (f^[T] ⁻¹' Y (e0+1)) 0=P:=
    actual_inverse_central_piece_at_depth hd hc hb 0 hRet
  have hImg(v:ℕ)(hv:v≤T):f^[v] '' P=Q v:=by
    rw [←hEqP]
    exact phase_image_component hd c hv hV.1 hV.2.2.1 hRet
  have hQEq(v:ℕ)(hv:v≤T):Q v=connectedComponentIn (B (e0+1+T-v)) (criticalOrbit d c v):=by
    have hH:f^[T-v] (criticalOrbit d c v)∈Y (e0+1):=by
      change f^[T-v] (f^[v] 0)∈Y (e0+1)
      rw [←iterate_add_apply,Nat.sub_add_cancel hv]
      exact hRet
    have e:=actual_inverse_central_piece_at_depth hd hc hb (criticalOrbit d c v) hH
    simpa only [Q,B,show e0+1+(T-v)=e0+1+T-v by omega] using e
  have hDis:Disjoint (Q i) (Q j):=by
    rw [←hImg i (hij.le.trans hj),←hImg j hj]
    exact actual_kl_buffer_pair_interior_disjoint hd hc hb hR hl he hr hFirst hij hj hRet hLarge hWindow
  have hUAvoid:Disjoint (closure (Q i)) (completeRaySet hd c (pulledPhases d (e0+(T-i)) Θ)):=
    actual_pullback_closure_avoids_old_cut hd hc.1 Θ e0 (T-i) hShield (criticalOrbit d c i)
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hCutSub:completeRaySet hd c (pulledPhases d (e0+1+T-j) Θ)⊆
      completeRaySet hd c (pulledPhases d (e0+(T-i)) Θ):=by
    intro z hz
    obtain ⟨u,hu,hU⟩:=hz
    exact ⟨u,pulledPhases_mono_depth d hFwd (by omega) hu,hU⟩
  have hCap:R/(d:ℝ)^(e0+1+T-i)<R/(d:ℝ)^(e0+1+T-j):=
    div_lt_div_of_pos_left hR (by positivity) (pow_lt_pow_right₀ (by exact_mod_cast (show 1 < d by omega)) (by omega))
  have hBelow:closure (Q i)⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(e0+1+T-i)}:=by
    apply closure_minimal
    · intro z hz
      rw [hQEq i (by omega)] at hz
      exact (show greenPotential d c z < R/(d:ℝ)^(e0+1+T-i) from (connectedComponentIn_subset _ _ hz).1).le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hInB:closure (Q i)⊆B (e0+1+T-j):=fun z hz=>⟨(hBelow hz).trans_lt hCap,fun h=>disjoint_left.1 hUAvoid hz (hCutSub h)⟩
  have hFin:=actual_fixed_full_portrait_finite hd hc hb
  have hLand(u:ℂ)(hu:u∈pulledPhases d (e0+1+T-j) Θ):∃z:ℂ,Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen (B (e0+1+T-j)):=(actual_puzzle_region_open_bounded hd hc.1
    (pulledPhases_finite hd hFin) (fun _ hu=>hu.1) hLand _).1
  have hCl:closure (Q j)⊆Q j∪(B (e0+1+T-j))ᶜ:=by
    rw [hQEq j hj]
    simpa only [compl_compl] using CutTopology.closure_comp hBo.isClosed_compl (criticalOrbit d c j)
  have hOpenJ:IsOpen (Q j):=(hQEq j hj).symm ▸ hBo.connectedComponentIn
  change Disjoint (closure (f^[i] '' P)) (closure (f^[j] '' P))
  rw [hImg i (by omega),hImg j hj]
  apply disjoint_left.2
  intro z hzI hzJ
  have hz: z∈Q j:=(hCl hzJ).resolve_right (fun h=>h (hInB hzI))
  obtain ⟨w,hwJ,hwI⟩:=mem_closure_iff.1 hzI (Q j) hOpenJ hz
  exact disjoint_left.1 hDis hwI hwJ

end GeneralMultibrot.ActualKLStrictBufferPacking
