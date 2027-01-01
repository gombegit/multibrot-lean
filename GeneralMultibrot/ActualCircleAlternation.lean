/-
Private general-degree Multibrot. Exact angle alternation from two
separating pairs of ordinary closed boundary arcs. No assumed
orientation sign is needed for the alternating crosscut conclusion.
-/
module
public import GeneralMultibrot.ActualPhaseAStarIdealCalibration
public import GeneralMultibrot.ActualPhaseAdjacencyCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPhaseAdjacencyCore
noncomputable section
namespace GeneralMultibrot.ActualCircleAlternation
set_option maxHeartbeats 1300000

/-- Two unwrapped angular intervals give the entire punctured circle. -/
theorem actual_phase_circle_partition {a b:ℝ} (hab:a<b) (hb1:b<a+1) :
    let S:=phaseAngle '' Ioo a b
    let T:=phaseAngle '' Ioo b (a+1)
    IsPreconnected S∧IsPreconnected T∧S∪T=sphere (0:ℂ) 1\{phaseAngle a,phaseAngle b} := by
  dsimp only
  have hCont:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  refine ⟨isPreconnected_Ioo.image _ hCont.continuousOn,isPreconnected_Ioo.image _ hCont.continuousOn,?_⟩
  have hSafe {t:ℝ}(ht:a<t)(ht1:t<a+1)(htb:t≠b): phaseAngle t∈sphere (0:ℂ) 1\{phaseAngle a,phaseAngle b}:=by
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_phaseAngle _),?_⟩
    rintro (ha|hb)
    · exact phaseAngle_ne_of_strict_turn ht ht1 ha.symm
    · exact htb (phase_eq_of_normalized_turn ht.le ht1 hab.le hb1 hb)
  ext z;constructor
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact hSafe ht.1 (ht.2.trans hb1) ht.2.ne
    · exact hSafe (hab.trans ht.1) ht.2 ht.1.ne'
  · intro hz
    obtain ⟨t,ht⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 hz.1)
    obtain ⟨k,hk,hk1⟩:=normalize_angle_interval a t
    let u:=t+(k:ℝ)
    have hu:phaseAngle u=z:=(phaseAngle_add_int t k).trans ht
    have hua:a<u:=by
      apply lt_of_le_of_ne hk
      intro he
      exact hz.2 (Or.inl ((congrArg phaseAngle he).trans hu).symm)
    rcases lt_trichotomy u b with h|h|h
    · exact Or.inl ⟨u,⟨hua,h⟩,hu⟩
    · exact (hz.2 (Or.inr ((congrArg phaseAngle h).symm.trans hu).symm)).elim
    · exact Or.inr ⟨u,⟨h,hk1⟩,hu⟩

/-- Alternating normalized phases cannot be joined in the complement
of the other two. Equivalently, if that preconnected subset exists,
one member cannot lie between the other two in the cut circle. -/
theorem no_connected_alternating_phases {a b c d:ℝ}
    (hab:a<b) (hbc:b<c) (hcd:c<d) (hd1:d<a+1)
    {J:Set ℂ} (hJ:IsPreconnected J) (hJn:J⊆sphere (0:ℂ) 1)
    (ha:phaseAngle a∈J) (hc:phaseAngle c∈J)
    (hb:phaseAngle b∉J) (hd:phaseAngle d∉J) : False := by
  let S:=phaseAngle '' Ioo b d
  let T:=phaseAngle '' Ioo d (b+1)
  obtain ⟨hS,hT,hCov⟩:=actual_phase_circle_partition (hbc.trans hcd) (show d<b+1 by linarith)
  change IsPreconnected S at hS
  change IsPreconnected T at hT
  change S∪T=sphere (0:ℂ) 1\{phaseAngle b,phaseAngle d} at hCov
  have hJsub:J⊆S∪T:=by
    rw [hCov]
    intro z hz
    refine ⟨hJn hz,?_⟩
    rintro (he|he)
    · exact hb (he ▸ hz)
    · exact hd (he ▸ hz)
  have hcS:phaseAngle c∈S:=⟨c,⟨hbc,hcd⟩,rfl⟩
  have haT:phaseAngle a∈T:=⟨a+1,⟨hd1,by linarith⟩,by simpa only [Int.cast_one] using phaseAngle_add_int a (1:ℤ)⟩
  have hConn:IsPreconnected ((S∪J)∪T):=IsPreconnected.union _ (Or.inr ha) haT
    (IsPreconnected.union _ hcS hc hS hJ) hT
  have hEq:(S∪J)∪T=S∪T:=union_subset_iff.2 ⟨union_subset_iff.2 ⟨subset_union_left,hJsub⟩,subset_union_right⟩ |>.antisymm
    (union_subset (fun _ hz=>Or.inl (Or.inl hz)) (fun _ hz=>Or.inr hz))
  rw [hEq,hCov] at hConn
  exact TauCeti.not_isPreconnected_sphere_sdiff_pair (0:ℂ)
    (mem_sphere_zero_iff_norm.2 (norm_phaseAngle b)) (mem_sphere_zero_iff_norm.2 (norm_phaseAngle d))
    (phaseAngle_ne_of_strict_turn (hbc.trans hcd) (by linarith)) hConn

/-- For four distinct ideal points, two crossing physical side
partitions force alternating ordinary phase order (up to orientation). -/
theorem actual_alternating_from_two_separations {a b c d:ℂ}
    (ha:‖a‖=1) (hb:‖b‖=1) (hc:‖c‖=1) (hd:‖d‖=1)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    {J K:Set ℂ} (hJ:IsPreconnected J) (hK:IsPreconnected K)
    (hJn:J⊆sphere (0:ℂ) 1) (hKn:K⊆sphere (0:ℂ) 1)
    (haJ:a∈J) (hbJ:b∈J) (hcJ:c∉J) (hdJ:d∉J)
    (haK:a∈K) (hdK:d∈K) (hbK:b∉K) (hcK:c∉K) :
    ∃ A B C D:ℝ,phaseAngle A=a∧phaseAngle B=b∧phaseAngle C=c∧phaseAngle D=d∧
      A<B∧A<C∧A<D∧B<A+1∧C<A+1∧D<A+1∧
      ((B<C∧C<D)∨(D<C∧C<B)) := by
  obtain ⟨A,hA⟩:=exists_real_angle ha
  have hnorm {z:ℂ}(hz:‖z‖=1)(hne:a≠z):∃t:ℝ,A<t∧t<A+1∧phaseAngle t=z:=by
    obtain ⟨t,ht⟩:=exists_real_angle hz
    obtain ⟨k,hk,hk1⟩:=normalize_angle_interval A t
    have he:phaseAngle (t+(k:ℝ))=z:=(phaseAngle_add_int t k).trans ht
    exact ⟨_,lt_of_le_of_ne hk fun heq=>hne (hA.symm.trans ((congrArg phaseAngle heq).trans he)),hk1,he⟩
  obtain ⟨B,hAB,hB1,hB⟩:=hnorm hb hab
  obtain ⟨C,hAC,hC1,hC⟩:=hnorm hc hac
  obtain ⟨D,hAD,hD1,hD⟩:=hnorm hd had
  have hNeBC:B≠C:=fun he=>hbc (hB.symm.trans ((congrArg phaseAngle he).trans hC))
  have hNeBD:B≠D:=fun he=>hbd (hB.symm.trans ((congrArg phaseAngle he).trans hD))
  have hNeCD:C≠D:=fun he=>hcd (hC.symm.trans ((congrArg phaseAngle he).trans hD))
  have hNB:(C<B∧B<D)→False:=fun h=>no_connected_alternating_phases hAC h.1 h.2 hD1 hJ hJn
    (hA.symm ▸ haJ) (hB.symm ▸ hbJ) (fun he=>hcJ (hC ▸ he)) (fun he=>hdJ (hD ▸ he))
  have hNB':(D<B∧B<C)→False:=fun h=>no_connected_alternating_phases hAD h.1 h.2 hC1 hJ hJn
    (hA.symm ▸ haJ) (hB.symm ▸ hbJ) (fun he=>hdJ (hD ▸ he)) (fun he=>hcJ (hC ▸ he))
  have hND:(B<D∧D<C)→False:=fun h=>no_connected_alternating_phases hAB h.1 h.2 hC1 hK hKn
    (hA.symm ▸ haK) (hD.symm ▸ hdK) (fun he=>hbK (hB ▸ he)) (fun he=>hcK (hC ▸ he))
  have hND':(C<D∧D<B)→False:=fun h=>no_connected_alternating_phases hAC h.1 h.2 hB1 hK hKn
    (hA.symm ▸ haK) (hD.symm ▸ hdK) (fun he=>hcK (hC ▸ he)) (fun he=>hbK (hB ▸ he))
  refine ⟨A,B,C,D,hA,hB,hC,hD,hAB,hAC,hAD,hB1,hC1,hD1,?_⟩
  rcases lt_or_gt_of_ne hNeBC with h|h <;>
    rcases lt_or_gt_of_ne hNeCD with h'|h' <;>
    rcases lt_or_gt_of_ne hNeBD with hh|hh
  · exact Or.inl ⟨h,h'⟩
  · linarith
  · exact (hND ⟨hh,h'⟩).elim
  · exact (hNB' ⟨hh,h⟩).elim
  · exact (hNB ⟨h,hh⟩).elim
  · exact (hND' ⟨h',hh⟩).elim
  · linarith
  · exact Or.inr ⟨h',h⟩

end GeneralMultibrot.ActualCircleAlternation
