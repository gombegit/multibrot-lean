/- Characteristic return cap is a local peripheral curve around
the LITERAL selected next child, not around the whole parent.
The host W avoids every other positive postcritical point,
including those in different parent phases. Source only. -/
module
public import GeneralMultibrot.ActualB13CharacteristicCapJordanWinding
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualPhaseARawBandReservoirs
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
public import GeneralMultibrot.ActualB13ModelTowerOldCellSlit
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.UnboundedJordanIndex
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 5500000

theorem actual_phase_safe_host_minus_selected_avoids_posts
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {W:Set ℂ}(hW:W⊆phaseHost T n i)
    (hDis:∀k≠j,Disjoint W (phaseChild T n i k)):
    W\phaseChild T n i j⊆(positivePostcritical d c)ᶜ:=by
  intro z hz hp
  have hPos:positivePostcritical d c⊆⋃k:Fin (T.p (n+1)),T.K (n+1) k:=
    actual_positive_postcritical_in_flowers hd (T.p_pos (n+1))
      (show 0<T.q (n+1) by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega)
      (T.L (n+2)) (T.G (n+2))
  obtain ⟨k,hk⟩:=mem_iUnion.1 (hPos hp)
  obtain ⟨i',j',he⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) k
  have he':T.child n i' j'=k:=he
  have hzChild:z∈phaseChild T n i' j':=by unfold phaseChild; rw [he']; exact hk
  have hGeo:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n)
    (show (0:ℝ)<1 by norm_num) (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1))
    (T.cell n) (T.cell (n+1)) (T.nest n)
  have hi':i'=i:=by
    by_contra hn
    have hzK:=T.child_subset hc n i' j' hzChild
    exact disjoint_left.1 ((T.cell n).disjoint hn)
      ((hGeo i').2.2.2.2.2.2 hzK) (hW hz.1)
  subst i'
  by_cases h:j'=j
  · exact hz.2 (h ▸ hzChild)
  · exact disjoint_left.1 (hDis j' h) hz.1 hzChild

/-- Every point of a literal characteristic cap of height h<1
is in the physical low ray-band together with its true divider.
No missing endpoint or appeal to a local landing theorem. -/
theorem actual_characteristic_cap_in_low_band {d:ℕ}(hd:2≤d){c a:ℂ}
    {A B h:ℝ}(hAB:A<B)(hh:0<h)(hh₁:h<1):
    MapsTo (fun t:ℝ=>capLoop hd c A B h a (3*t)) I₁
      (insert a (physicalRayBand hd c 1 A B)):=by
  intro t ht
  by_cases e:t=0
  · simp[e,capLoop,completedRay,extendLanding]
  by_cases e':t=1
  · norm_num [e',capLoop,completedRay,extendLanding]
  have ht0:0<t:=lt_of_le_of_ne ht.1 (Ne.symm e)
  have ht1:t<1:=lt_of_le_of_ne ht.2 e'
  by_cases hL:3*t≤1
  · have hp:0<h*(3*t):=mul_pos hh (by positivity)
    simp only[capLoop,if_pos hL,completedRay,extendLanding,if_pos hp,mem_insert_iff]
    exact Or.inr ⟨(h*(3*t),A),⟨⟨hp,(mul_le_of_le_one_right hh.le hL).trans_lt hh₁⟩,
      ⟨le_rfl,hAB.le⟩⟩,rfl⟩
  · by_cases hM:3*t≤2
    · simp only[capLoop,if_neg hL,if_pos hM,mem_insert_iff]
      exact Or.inr ⟨(h,A+(3*t-1)*(B-A)),⟨⟨hh,hh₁⟩,
        ⟨by nlinarith[not_le.1 hL,hAB],by nlinarith[hM,hAB]⟩⟩,rfl⟩
    · have hp:0<h*(3-3*t):=mul_pos hh (by linarith)
      simp only[capLoop,if_neg hL,if_neg hM,completedRay,extendLanding,if_pos hp,mem_insert_iff]
      exact Or.inr ⟨(h*(3-3*t),B),⟨⟨hp,(mul_le_of_le_one_right hh.le (by linarith[not_le.1 hM])).trans_lt hh₁⟩,
        ⟨hAB.le,le_rfl⟩⟩,rfl⟩

/-- Actual value phase characteristic cap. The returned ring is
formed on W minus the literal next child, with signed one-turn
winding around EVERY point of the actual child continuum. -/
theorem actual_value_characteristic_cap_child_ring
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (hc:c∈RepellingInfinite d)(n:ℕ){h:ℝ}(hh:0<h)(hh₁:h<1):
    let i:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let a:ℂ:=(T.cell (n+1)).y
    let A:ℝ:=(T.cell (n+1)).A
    let B':ℝ:=(T.cell (n+1)).B
    let K:=phaseChild T n i j
    let J:=fun t:ℝ=>capLoop hd c A B' h a (3*t)
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧K⊆W∧
      phasePetal T n i j⊆W∧W⊆phaseHost T n i∧
      (∀k≠j,Disjoint W (phaseChild T n i k))∧
      W\K⊆(positivePostcritical d c)ᶜ∧FullPath (W\K) a a J∧
      ∃R:RingCoordinates W K,∃ε:ℂ,(ε=1∨ε= -1)∧∀z∈K,wind J z=ε:=by
  intro i j a A B' K J
  let Q:=phasePetal T n i j
  let S:=T.cell n
  let N:=T.cell (n+1)
  let Nnext:=T.cell (n+2)
  let Lold:=T.L n
  let Lmid:=T.L (n+1)
  obtain ⟨W,hWo,hWs,hWb,hQW,hBand,hWHost,hDis⟩:=
    actual_PhaseA_full_value_band_reservoir hd (T.qBound n).1 (T.qBound (n+1)).1 hc
      (T.yPeriod n) Lold Lmid (T.L (n+2))
      (T.G n) (T.G (n+1)) (T.G (n+2)) S N (T.nest n) (T.yPeriod (n+1)) Nnext (T.nest (n+1))
  have hGeo:=actual_PhaseA_all_phase_physical_petals hd (T.qBound n).1 (T.qBound (n+1)).1 hc
    (T.yPeriod n) Lold Lmid (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
    S N (T.nest n) (T.yPeriod (n+1)) Nnext (T.nest (n+1)) i
  have hPetal:=hGeo.2.1 j
  have hKGeo:=hGeo.2.2.1 j
  have hKQ:K⊆Q:=hKGeo.1
  have hKW:K⊆W:=hKQ.trans hQW
  have haQ:a∈Q\K:=hPetal.2.2.2.2.2
  have haW:a∈W\K:=⟨hQW haQ.1,haQ.2⟩
  have hPost:=actual_phase_safe_host_minus_selected_avoids_posts T hc n i j hWHost hDis
  obtain ⟨hAper,hAY⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n) Lold Lmid S N
  have hRel:=actual_relative_marked_children_geometry hd (T.qBound n).1 i.isLt hc hAper
    Lold Lmid (T.G n).Ueq (T.G n).Vconn (T.G n).Vbounded (T.G n).zero
    (T.G (n+1)).Ueq (T.G (n+1)).Vconn (T.G (n+1)).Vbounded (T.G (n+1)).Vfull (T.G (n+1)).skip
    (T.G (n+1)).zero (T.nest n) hAY N.gap.1 N.phaseFixed N.phaseMinimal
  have hA0:(criticalIter d c)^[i.val] N.y=a:=by simp[i,a,N]
  rw[hA0] at hRel
  obtain ⟨L,R',hGap,hInj,hCov,hSide⟩:=hRel.2.1
  have hcQ:c∈Q:=by
    refine ⟨0,(T.G (n+1)).zero,?_⟩
    simp[Q,phasePetal,i,j,criticalIter,zero_pow (by omega:0<d).ne']
  have hcNe:c≠a:=by
    have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hAper.1
      (by simpa only[orbitPoint,iterate_zero,id_eq] using hAper.periodic.2)
    have hC:criticalOrbit d c 1=c:=by
      change (0:ℂ)^d+c=c
      rw[zero_pow (by omega:0<d).ne',zero_add]
    rw[←hC]
    exact hNo 1
  have hSideEq:inside hd c a (L j) (R' j)=inside hd c a A B':=
    actual_shared_adjacent_gap_sectors_equal hd hc.1 (hGap j).1 (hGap j).2 N.gap N.gapWidth
      ⟨c,hSide j ⟨hcQ,hcNe⟩,N.valueIn⟩
  have hKinside:K⊆inside hd c a A B':=by
    intro z hz
    have hza:z≠a:=fun he=>haQ.2 (he ▸ hz)
    rw[←hSideEq]
    exact hSide j ⟨hKQ hz,hza⟩
  have hKF:K⊆filledJuliaSet d c:=
    actual_tower_terminal_flower_subset_filled T (n+1) (T.child n i j)
  have hAL:Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>]0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray]
    exact N.gap.1
  have hBL:Tendsto (fun u=>physicalStrip hd c (u,B')) (𝓝[>]0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray]
    exact N.gap.2.1
  have hPath:FullPath (W\K) a a J:=by
    refine ⟨((capLoop_continuous hd hc.1 hh hAL hBL).comp (show Continuous (fun t:ℝ=>3*t) by fun_prop)).continuousOn,?_,?_,?_⟩
    · intro t ht
      have hM:=actual_characteristic_cap_in_low_band (c:=c) (a:=a) hd N.gap.2.2.1 hh hh₁ ht
      rcases (mem_insert_iff.1 hM) with he|he
      · change J t = a at he
        rw [he]
        exact haW
      · have hOut:=actual_physical_ray_band_height hd hc.1 _ he
        exact ⟨hBand he,fun hz=>hOut.1.ne' (greenPotential_zero_of_mem_filled hd (hKF hz))⟩
    · norm_num[J,capLoop,completedRay,extendLanding]
    · norm_num[J,capLoop,completedRay,extendLanding]
  obtain ⟨Ring⟩:=actual_ring_coordinates_exists hWo hWs hWb hKGeo.2.1 hKGeo.2.2.1
    hKGeo.2.2.2.1 hKGeo.2.2.2.2 hKW
  have hInj:InjOn J (Ico (0:ℝ) 1):=by
    intro s hs t ht he
    have hinj:=capLoop_injective_Ico hd hc.1 hh N.gap.2.2.1 N.gapWidth hAL hBL
    have h:=hinj (show 3*s∈Ico (0:ℝ) 3 from ⟨by linarith[hs.1],by linarith[hs.2]⟩)
      (show 3*t∈Ico (0:ℝ) 3 from ⟨by linarith[ht.1],by linarith[ht.2]⟩) he
    linarith
  have hImage:J '' I₁=capJordan hd c A B' h a:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨3*t,⟨by linarith[ht.1],by linarith[ht.2]⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t/3,⟨by linarith[ht.1],by linarith[ht.2]⟩,by dsimp[J];rw[show 3*(t/3)=t by ring]⟩
  have hSector:=actual_truncated_sector_eq_cap_filledHull hd hc.1 hh N.gap.2.2.1 N.gapWidth hAL hBL
  obtain ⟨ε,hε,hWind⟩:=actual_jordan_inner_wind_unit hPath.1
    (hPath.2.2.1.trans hPath.2.2.2.symm) hInj
  refine ⟨W,hWo,hWs,hWb,hKW,hQW,hWHost,hDis,hPost,hPath,Ring,ε,hε,?_⟩
  intro z hz
  apply hWind
  rw[hImage,←hSector]
  exact ⟨hKinside hz,by rw [mem_setOf, greenPotential_zero_of_mem_filled hd (hKF hz)];exact hh⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
