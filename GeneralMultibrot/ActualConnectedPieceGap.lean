/-
Private general-degree Multibrot.
Every nonempty connected physical filled-set piece avoiding a true
repelling dividing point lies in one actual consecutive ray sector.
A full star component meets exterior; its exterior angle has an actual
nearest predecessor and successor in the finite periodic phase lattice.
-/
module
public import GeneralMultibrot.ActualOldStarMarks
public import GeneralMultibrot.ActualOldCriticalGate
public import GeneralMultibrot.ActualFixedPortraitTransitive

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualConnectedPieceGap
set_option maxHeartbeats 1800000

/-- Any bounded interval of a real discrete angular lattice is finite. -/
theorem finite_angles_in_bounded_interval {Θ:Set ℝ} {D l r:ℝ} (hD:0<D)
    (hL:∀ x∈Θ,∃ k:ℤ,x=(k:ℝ)/D) :
    (Θ∩Icc l r).Finite := by
  let lo:ℤ:=⌊D*l⌋
  let hi:ℤ:=⌈D*r⌉
  refine ((Finset.finite_toSet (Finset.Icc lo hi)).image (fun k:ℤ=>(k:ℝ)/D)).subset ?_
  intro z hz
  obtain ⟨k,hk⟩:=hL z hz.1
  have hkz:(k:ℝ)=D*z:=by rw [hk];field_simp
  refine ⟨k,?_,hk.symm⟩
  rw [Finset.mem_coe,Finset.mem_Icc]
  have hLo:(lo:ℝ)≤k:=by rw [hkz];exact (Int.floor_le (D*l)).trans (mul_le_mul_of_nonneg_left hz.2.1 hD.le)
  have hHi:(k:ℝ)≤hi:=by rw [hkz];exact (mul_le_mul_of_nonneg_left hz.2.2 hD.le).trans (Int.le_ceil (D*r))
  exact ⟨by exact_mod_cast hLo,by exact_mod_cast hHi⟩

/-- Exterior angle not in a full periodic portrait lies in an actual
neighboring gap of length strictly less than one when there are at
least two distinct unit phases. -/
theorem angle_between_consecutive {Θ:Set ℝ} {D θ:ℝ} (hD:0<D)
    (hL:∀ x∈Θ,∃ k:ℤ,x=(k:ℝ)/D)
    (hShift:∀x∈Θ,∀j:ℤ,x+j∈Θ)
    {a0 b0:ℝ} (ha0:a0∈Θ) (hb0:b0∈Θ) (hne:phaseAngle a0≠phaseAngle b0)
    (hθ:θ∉Θ) :
    ∃ A B:ℝ,NextGap Θ A B ∧ B<A+1 ∧ θ∈Ioo A B := by
  let S:=Θ∩Icc (θ-1) θ
  let T:=Θ∩Icc θ (θ+1)
  have hSFin:S.Finite:=finite_angles_in_bounded_interval hD hL
  have hTFin:T.Finite:=finite_angles_in_bounded_interval hD hL
  obtain ⟨j,hj,hj'⟩:=normalize_angle_interval θ a0
  have hJ:a0+j∈Θ:=hShift a0 ha0 j
  have hjStrict:θ<a0+(j:ℝ):=lt_of_le_of_ne hj (fun he=>hθ (he.symm ▸ hJ))
  have hTn:T.Nonempty:=⟨a0+j,hJ,⟨hj,hj'.le⟩⟩
  have hS0:a0+j+(-1:ℤ)∈Θ:=hShift _ hJ (-1)
  have hSn:S.Nonempty:=⟨a0+j-1,by simpa only [Int.cast_neg,Int.cast_one,sub_eq_add_neg] using
    (show a0+(j:ℝ)+((-1:ℤ):ℝ)∈Θ from hS0),⟨by linarith,by linarith [hj']⟩⟩
  obtain ⟨A,hAS,hAmax⟩:=Set.exists_max_image S id hSFin hSn
  obtain ⟨B,hBT,hBmin⟩:=Set.exists_min_image T id hTFin hTn
  have hAθ:A<θ:=lt_of_le_of_ne hAS.2.2 (fun he=>hθ (he ▸ hAS.1))
  have hθB:θ<B:=lt_of_le_of_ne hBT.2.1 (fun he=>hθ (he.symm ▸ hBT.1))
  have hA1:A+1∈Θ:=by simpa using hShift A hAS.1 1
  have hA1θ:θ<A+1:=lt_of_le_of_ne (by linarith [hAS.2.1]) (fun he=>hθ (he.symm ▸ hA1))
  have hA1T:A+1∈T:=⟨hA1,hA1θ.le,by linarith [hAθ]⟩
  have hBA:B≤A+1:=hBmin _ hA1T
  have hGap:∀z∈Θ,z∉Ioo A B:=by
    intro z hz hzI
    rcases le_or_gt z θ with h|h
    · exact not_lt_of_ge (hAmax z ⟨hz,⟨hAS.2.1.trans hzI.1.le,h⟩⟩) hzI.1
    · exact not_lt_of_ge (hBmin z ⟨hz,⟨h.le,hzI.2.le.trans hBT.2.2⟩⟩) hzI.2
  have hB1:B<A+1:=by
    by_contra! he
    have hEq:B=A+1:=le_antisymm hBA he
    have hAll (z:ℝ) (hz:z∈Θ):phaseAngle z=phaseAngle A:=by
      obtain ⟨k,hk,hk'⟩:=normalize_angle_interval A z
      have hkT:z+k∈Θ:=hShift z hz k
      have hEq':z+k=A:=by
        by_contra h
        exact hGap (z+k) hkT ⟨lt_of_le_of_ne hk (Ne.symm h),by rw [hEq];exact hk'⟩
      rw [←phaseAngle_add_int z k,hEq']
    exact hne ((hAll a0 ha0).trans (hAll b0 hb0).symm)
  exact ⟨A,B,⟨hAS.1,hBT.1,hAθ.trans hθB,hBA,hGap⟩,hB1,⟨hAθ,hθB⟩⟩

/-- Any actual connected piece off a noncritical repelling periodic
point is in one physical adjacent gap of the complete portrait. The
finite lattice and complete star are derived from actual ray landing
and an actual periodic phase. -/
theorem actual_connected_piece_inside_adjacent_gap {d p m:ℕ} (hd:2≤d) (hm:0<m)
    {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0 b0:ℝ} (ha0:a0∈landingAngles d hd c b) (hb0:b0∈landingAngles d hd c b)
    (hne:phaseAngle a0≠phaseAngle b0) (hPer:(phaseAngle a0)^(d^m)=phaseAngle a0)
    {K:Set ℂ} (hK:IsPreconnected K) (hKn:K.Nonempty)
    (hKG:K⊆filledJuliaSet d c) (hbK:b∉K) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c b) A B ∧ B<A+1 ∧
      K⊆connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
        (physicalStrip hd c (1,(A+B)/2)) := by
  let Θ:=landingAngles d hd c b
  let G:=star d hd c b
  have hFin:=full_phases_finite_nonempty hd hc hp hμ
  have hLine:CutTopology.Line (filledJuliaSet d c) G b:=
    ⟨star_isClosed hd hc hFin.1,star_filled_inter hd hc hFin.2⟩
  have hKsub:K⊆Gᶜ:=by
    intro z hz hzG
    have h:z∈filledJuliaSet d c∩G:=⟨hKG hz,hzG⟩
    rw [hLine.2] at h
    exact hbK ((show z=b from h) ▸ hz)
  obtain ⟨k,hk⟩:=hKn
  let C:=connectedComponentIn Gᶜ k
  have hKC:K⊆C:=hK.subset_connectedComponentIn hk hKsub
  obtain ⟨z,hz,hzK⟩:=one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd c) hLine (hKsub hk)
  have hzG:0<greenPotential d c z:=greenPotential_pos_of_not_mem_filled hd hzK
  obtain ⟨w,hw,_,he⟩:=physicalStrip_onto hd hc hzG
  have hwΘ:w.2∉Θ:=by
    intro h
    apply connectedComponentIn_subset _ _ hz
    have he':z=rayPt (chi d hd) c (phaseAngle w.2) w.1:=he.symm.trans (physicalStrip_eq_angle_ray hd c w.2 w.1)
    exact mem_iUnion₂.2 ⟨phaseAngle w.2,⟨norm_phaseAngle _,h⟩,Or.inr ⟨w.1,hw,he'.symm⟩⟩
  let D:ℝ:=(d:ℝ)^m-1
  have hD:0<D:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne')
  have hμ0:cycleMultiplier d c b p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hLat:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/D:=by
    intro x hx
    have e:=periodic_anchor_forces_every_landing_phase hd hc hp hμ0 hm (norm_phaseAngle a0)
      (norm_phaseAngle x) ha0 hx hPer
    rw [←phaseAngle_pow] at e
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp e
    refine ⟨j,(eq_div_iff hD.ne').2 ?_⟩
    dsimp [D]
    push_cast at hj
    linear_combination hj
  obtain ⟨A,B,hGap,hB1,hW⟩:=angle_between_consecutive hD hLat
    (fun z hz j=>landingAngles_add_int hz j) ha0 hb0 hne hwΘ
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  let G':=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn (G')ᶜ (physicalStrip hd c (1,(A+B)/2))
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hGap.2.2.1 hB1 hAL hBL
  have hzU:z∈U:=hEU ⟨w,⟨hw,hW⟩,he⟩
  have hG':G'⊆G:=union_subset (ray_sub_star hd hGap.1) (ray_sub_star hd hGap.2.1)
  have hCsub:C⊆(G')ᶜ:=fun x hx h=>connectedComponentIn_subset _ _ hx (hG' h)
  have hCU:C⊆U:=by
    have he:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hz hCsub
    have e:U=connectedComponentIn (G')ᶜ z:=connectedComponentIn_eq hzU
    exact Eq.mpr (congrArg (fun Z:Set ℂ=>C⊆Z) e) he
  exact ⟨A,B,hGap,hB1,hKC.trans hCU⟩

end GeneralMultibrot.ActualConnectedPieceGap
