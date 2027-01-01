/-
True β-side inverse branch for DL's obstacle chain in arbitrary
unicritical degree. Unlike the binary pairing, it is normalized
at the actual other fixed point. The actual inverse sector is
strictly inside the critical open gap, with a different landing.
-/
module
public import GeneralMultibrot.ActualDLSectorPullbacks
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualCharacteristicPath
public import GeneralMultibrot.ActualInverseFanSectorIncidence
public import GeneralMultibrot.ActualRawStripNesting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualCharacteristicPath
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualInverseFanSectorIncidence GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualDLBetaInverseSector
set_option maxHeartbeats 1700000

/-- The inverse cell fixed at β cannot be the sheet attached to the
original dividing point. The proof uses actual physical ray
incidence and noninjectivity of a degree-d critical gap, not the
false extreme-ray co-landing in higher degree. -/
theorem actual_beta_inverse_sector {d:ℕ}(hd:2≤d){c a b:ℂ}(hc:c∈multibrotSet d)
    (ha:criticalIter d c a=a)(hb:criticalIter d c b=b)(hac:a≠c)
    {C D:ℝ}(hGap:NextGap (landingAngles d hd c a) C D)(hD1:D<C+1)
    (hBig:1/(d:ℝ)<D-C)(hcD:c∉inside hd c a C D)(hbD:b∈inside hd c a C D):
    ∃(x:ℂ)(P Q:ℝ),P<Q∧Q<P+1∧Q-P=(D-C)/(d:ℝ)∧
      criticalIter d c x=a∧x≠a∧P∈landingAngles d hd c x∧Q∈landingAngles d hd c x∧
      b∈inside hd c x P Q∧inside hd c x P Q⊆inside hd c a C D∧
      BijOn (criticalIter d c) (inside hd c x P Q) (inside hd c a C D):=by
  let f:=criticalIter d c
  let T:=inside hd c a C D
  obtain ⟨x,k,hx,hP,hQ,hbU,hBij⟩:=actual_sector_pullback_at_point hd hc hGap.2.2.1 hD1
    hGap.1 hGap.2.1 hac hcD (show f b∈T from by change criticalIter d c b∈T;rw[hb];exact hbD)
  let P:ℝ:=(C+(k:ℝ))/d
  let Q:ℝ:=(D+(k:ℝ))/d
  let U:=inside hd c x P Q
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hLen:Q-P=(D-C)/(d:ℝ):=by dsimp[P,Q];ring
  have hPQ:P<Q:=by linarith [div_pos (sub_pos.mpr hGap.2.2.1) hdR]
  have hQ1:Q<P+1:=by
    have hh:(2:ℝ)≤d:=by exact_mod_cast hd
    have h:(D-C)/(d:ℝ)<1:=(div_lt_one hdR).2 (by linarith)
    linarith
  have hStar:=complete_star_avoids_adjacent_sector hd hc hGap hD1
  have hMapRay (θ:ℝ)(hθ:θ∈landingAngles d hd c a):MapsTo f (actualClosedRay hd c θ a) (star d hd c a):=by
    have h:=actual_completed_ray_maps (k:=1) (b:=a) hd hc θ
    have hR:=actual_ray_shift_lands (k:=1) hd hc hθ
    change (d:ℝ)^1*θ∈landingAngles d hd c (f a) at hR
    rw[show f a=a from ha] at hR
    exact (show MapsTo f (actualClosedRay hd c θ a) (actualClosedRay hd c ((d:ℝ)^1*θ) a)
      from by simpa only [iterate_one,ha] using h).mono_right (ray_sub_star hd hR)
  have hUcut:U⊆(cut hd c a C D)ᶜ:=by
    intro z hz hzG
    rcases hzG with h|h
    · exact disjoint_left.1 hStar (hMapRay C hGap.1 h) (hBij.mapsTo hz)
    · exact disjoint_left.1 hStar (hMapRay D hGap.2.1 h) (hBij.mapsTo hz)
  have hSub:U⊆T:=by
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hbU hUcut
    have he:T=connectedComponentIn (cut hd c a C D)ᶜ b:=connectedComponentIn_eq hbD
    rw[he];exact h
  have hCL:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hNe:x≠a:=by
    intro he
    have hP':P∈landingAngles d hd c a:=he ▸ hP
    have hQ':Q∈landingAngles d hd c a:=he ▸ hQ
    have hLine:=actual_closed_pair_line hd hc hCL hDL
    have hR:=actual_raw_sector_boundary_closure hd hc hPQ hQ1 (H:=2) (by norm_num) hPL hQL
    have hEnds(θ:ℝ)(hθ:θ∈landingAngles d hd c a)(hCl:physicalStrip hd c (1,θ)∈closure U):
        phaseAngle θ=phaseAngle C∨phaseAngle θ=phaseAngle D:=by
      have hClT:=closure_mono hSub hCl
      have hRay:physicalStrip hd c (1,θ)∈actualClosedRay hd c θ a:=
        ⟨1,by norm_num,by simp[completedRay,extendLanding]⟩
      have hNot:physicalStrip hd c (1,θ)∉T:=fun h=>disjoint_left.1 hStar (ray_sub_star hd hθ hRay) h
      have hzG:physicalStrip hd c (1,θ)∈cut hd c a C D:=(closure_comp hLine.1 _ hClT).resolve_left hNot
      rcases hzG with h|h
      · obtain ⟨l,hl⟩:=(mem_completedRay_iff_angle hd hc one_pos hCL).1 h
        exact Or.inl (phaseAngle_eq_iff.2 ⟨l,hl⟩)
      · obtain ⟨l,hl⟩:=(mem_completedRay_iff_angle hd hc one_pos hDL).1 h
        exact Or.inr (phaseAngle_eq_iff.2 ⟨l,hl⟩)
    have hPl:physicalStrip hd c (1,P)∈closure U:=closure_mono inter_subset_left (hR.2.1 1 (by norm_num))
    have hQl:physicalStrip hd c (1,Q)∈closure U:=closure_mono inter_subset_left (hR.2.2 1 (by norm_num))
    have hPhaseNe:=phaseAngle_ne_of_strict_turn hPQ hQ1
    have hPairs:cut hd c x P Q=cut hd c a C D:=by
      rw[he]
      rcases hEnds P hP' hPl with h|h <;> rcases hEnds Q hQ' hQl with h'|h'
      · exact (hPhaseNe (h.trans h'.symm)).elim
      · unfold cut;rw[closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,h,h']
      · unfold cut;rw[closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,h,h',union_comm]
      · exact (hPhaseNe (h.trans h'.symm)).elim
    have hUT:U=T:=by
      have h1:U=connectedComponentIn (cut hd c x P Q)ᶜ b:=connectedComponentIn_eq hbU
      have h2:T=connectedComponentIn (cut hd c a C D)ᶜ b:=connectedComponentIn_eq hbD
      rw[h1,h2,hPairs]
    have hInj:InjOn f T:=hUT ▸ hBij.injOn
    let θ:ℝ:=(C+D-1/d)/2
    have hθ:C<θ:=by dsimp[θ];linarith
    have hθ':θ+1/d<D:=by dsimp[θ];linarith
    have hPos:0<(1:ℝ)/d:=by positivity
    obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hGap.2.2.1 hD1 hCL hDL
    have hZ:physicalStrip hd c (1,θ)∈T:=hLeft ⟨(1,θ),⟨one_pos,hθ,by linarith⟩,rfl⟩
    have hZ':physicalStrip hd c (1,θ+1/d)∈T:=hLeft ⟨(1,θ+1/d),⟨one_pos,by linarith,hθ'⟩,rfl⟩
    have heq:f (physicalStrip hd c (1,θ))=f (physicalStrip hd c (1,θ+1/d)):=by
      change criticalIter d c _=criticalIter d c _
      rw[physicalStrip_map hd hc (q:=(1,θ)) one_pos,physicalStrip_map hd hc (q:=(1,θ+1/d)) one_pos]
      have he:(d:ℝ)*(θ+1/d)=(d:ℝ)*θ+1:=by field_simp <;> ring
      rw[he]
      simpa only [Int.cast_one] using (physical_turn hd c ((d:ℝ)*1) ((d:ℝ)*θ) (1:ℤ)).symm
    have hEq:=hInj hZ hZ' heq
    obtain ⟨l,hl⟩:=((physicalStrip_fibers hd hc one_pos one_pos).1 hEq).2
    have hl0:(0:ℝ)<(l:ℝ):=by linarith
    have hl1:(l:ℝ)<1:=by
      have h:1/(d:ℝ)<1:=(div_lt_one hdR).2 (by exact_mod_cast (show 1<d by omega))
      linarith
    have h0:(0:ℤ)<l:=by exact_mod_cast hl0
    have h1:l<1:=by exact_mod_cast hl1
    omega
  exact ⟨x,P,Q,hPQ,hQ1,hLen,hx,hNe,hP,hQ,hbU,hSub,hBij⟩

end GeneralMultibrot.ActualDLBetaInverseSector
