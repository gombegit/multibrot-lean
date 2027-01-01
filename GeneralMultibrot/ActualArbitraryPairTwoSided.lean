/-
Private general-degree Multibrot. Genuine filled material approaches
both sides of ANY distinct actual periodic cusp ray pair, when the
complete adjacent-gap material witnesses are established. The proof
uses nested actual sectors, not assumed cyclic order in an ordinary
external coordinate of the entire bush.
-/
module
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualRegularAttachmentSides

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualFiniteLandingPortrait
noncomputable section
namespace GeneralMultibrot.ActualArbitraryPairTwoSided
set_option maxHeartbeats 1600000

/-- An actual complete adjacent gap with endpoints nested in an
arbitrary genuine ray pair at the same vertex lies physically inside
that pair's sector. This is actual planar separation. -/
theorem actual_adjacent_gap_inside_arbitrary_pair {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hAP:A≤P) (hQB:Q≤B) : inside hd c b P Q⊆inside hd c b A B := by
  let S:=inside hd c b P Q
  let U:=inside hd c b A B
  have hAavoid:=ray_outside_sector_of_angle_exclusion hd hc hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 hA
    (fun k=>hPQ.2.2.2.2 _ (landingAngles_add_int hA k))
  have hBavoid:=ray_outside_sector_of_angle_exclusion hd hc hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 hB
    (fun k=>hPQ.2.2.2.2 _ (landingAngles_add_int hB k))
  have hSub:S⊆(cut hd c b A B)ᶜ:=by
    intro z hz hCut
    rcases hCut with h|h
    · exact disjoint_left.1 hAavoid h hz
    · exact disjoint_left.1 hBavoid h hz
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hPQ.1
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hPQ.2.1
  obtain ⟨_,_,_,_,hE,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,_,_,_,hE',_⟩:=dynamical_ray_pair_two_components hd hc hPQ.2.2.1 hQ1 hPL hQL
  let z:=physicalStrip hd c (1,(P+Q)/2)
  have hzU:z∈U:=hE ⟨(1,(P+Q)/2),⟨zero_lt_one,by constructor <;> linarith [hPQ.2.2.1]⟩,rfl⟩
  have hzS:z∈S:=hE' ⟨(1,(P+Q)/2),⟨zero_lt_one,by constructor <;> linarith [hPQ.2.2.1]⟩,rfl⟩
  have hEq:U=connectedComponentIn (cut hd c b A B)ᶜ z:=connectedComponentIn_eq hzU
  exact Eq.mpr (congrArg (fun W:Set ℂ=>S⊆W) hEq) (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzS hSub)

/-- Both true sides of any distinct actual ray pair have b in the
closure of the given filled-side material, if each complete next gap
has this inward approach and actual next marks exist. -/
theorem actual_arbitrary_pair_two_sided_from_adjacent {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {K:Set ℂ}
    (hNext:∀A∈landingAngles d hd c b,∃ B:ℝ,NextGap (landingAngles d hd c b) A B)
    (hAdj:∀A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→b∈closure (K∩inside hd c b A B))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B) := by
  have hSide {P Q:ℝ} (hPQ:P<Q) (hQ1:Q<P+1)
      (hP:P∈landingAngles d hd c b) (hQ:Q∈landingAngles d hd c b):b∈closure (K∩inside hd c b P Q):=by
    obtain ⟨R,hR⟩:=hNext P hP
    have hRQ:R≤Q:=by
      by_contra! h
      exact hR.2.2.2.2 Q hQ ⟨hPQ,h⟩
    exact closure_mono (inter_subset_inter_right K
      (actual_adjacent_gap_inside_arbitrary_pair hd hc hPQ hQ1 hP hQ hR (hRQ.trans_lt hQ1) le_rfl hRQ))
      (hAdj P R hR (hRQ.trans_lt hQ1))
  have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
  refine ⟨hSide hAB hB1 hA hB,?_⟩
  rw [←inside_swap]
  exact hSide hB1 (by linarith [hAB]:A+1<B+1) hB hA1

/-- A periodic anchor at a true repelling cusp vertex supplies actual
next angles throughout the complete ray set, so verified adjacent
gap approach gives both sides for every actual distinct pair. -/
theorem actual_periodic_vertex_any_pair_two_sided {d p N:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hμ:cycleMultiplier d c b p≠0) (hN:0<N)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b) (hPer:(phaseAngle a0)^(d^N)=phaseAngle a0)
    {K:Set ℂ}
    (hAdj:∀A B:ℝ,NextGap (landingAngles d hd c b) A B→B<A+1→b∈closure (K∩inside hd c b A B))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B) := by
  have hD:1<d^N:=one_lt_pow₀ (by omega:1<d) hN.ne'
  let den:ℝ:=((d^N:ℕ):ℝ)-1
  have hden:0<den:=by dsimp[den];exact sub_pos.mpr (by exact_mod_cast hD)
  have hLat:∀t∈landingAngles d hd c b,∃k:ℤ,t=(k:ℝ)/den:=by
    intro t ht
    have hT: (phaseAngle t)^(d^N)=phaseAngle t:=
      periodic_anchor_forces_every_landing_phase hd hc hp hμ hN (norm_phaseAngle a0) (norm_phaseAngle t) ha0 ht hPer
    have hE:phaseAngle (((d^N:ℕ):ℝ)*t)=phaseAngle t:=by rw [phaseAngle_pow,hT]
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hE
    refine ⟨k,(eq_div_iff hden.ne').2 ?_⟩
    dsimp [den];nlinarith [hk]
  have hSucc:∀t∈landingAngles d hd c b,∃u:ℝ,NextGap (landingAngles d hd c b) t u:=
    fun t ht=>nextGap_exists_lattice hden (fun t ht k=>landingAngles_add_int ht k) hLat ht
  exact actual_arbitrary_pair_two_sided_from_adjacent hd hc hSucc hAdj hAB hB1 hA hB

end GeneralMultibrot.ActualArbitraryPairTwoSided
