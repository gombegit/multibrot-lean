/-
Genuine ray sectors disjoint from a common compact obstacle cannot
cross or overlap when their attachment vertices differ. This is
the actual cut topology required for one-point attachment labels.
-/
module
public import GeneralMultibrot.ActualDLCompactInverseChain
public import GeneralMultibrot.ActualDLBetaAngularWindow
@[expose] public section
noncomputable section
open Set Topology Filter Complex Function
open GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualInverseSectorEveryVertex
namespace GeneralMultibrot.ActualDLDisjointAttachmentSectors
set_option maxHeartbeats 1500000

/-- Distinct physical cuts at vertices outside each other's chosen
sectors give genuinely disjoint open sides. -/
theorem actual_disjoint_open_sectors_at_distinct_vertices {d:ℕ}(hd:2≤d)
    {c x y:ℂ}(hc:c∈multibrotSet d)(hxy:x≠y){A B P Q:ℝ}
    (hAB:A<B)(hB1:B<A+1)(hPQ:P<Q)(hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y)(hQ:Q∈landingAngles d hd c y)
    (hy:y∉inside hd c x A B)(hx:x∉inside hd c y P Q):
    Disjoint (inside hd c x A B) (inside hd c y P Q):=by
  let U:=inside hd c x A B
  let V:=inside hd c y P Q
  let C:=cut hd c x A B
  let D:=cut hd c y P Q
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 y):=by simp only[physicalStrip_eq_angle_ray];exact hQ
  have hxC:x∈C:=Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hyD:y∈D:=Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hCD:Disjoint C D:=(star_disjoint hd hc hxy).mono
    (union_subset (ray_sub_star hd hA) (ray_sub_star hd hB))
    (union_subset (ray_sub_star hd hP) (ray_sub_star hd hQ))
  have hConD:IsPreconnected D:=
    (isPreconnected_Ici.image _ (completedRay_continuous hd hc hPL).continuousOn).union y
      ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
      ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
      (isPreconnected_Ici.image _ (completedRay_continuous hd hc hQL).continuousOn)
  have hCov:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hyO:y∈outside hd c x A B:=((hCov.2.2.2.1).symm ▸ (show y∈Cᶜ from fun h=>disjoint_left.1 hCD h hyD)).resolve_left hy
  have hDO:D⊆outside hd c x A B:=by
    have he:outside hd c x A B=connectedComponentIn Cᶜ y:=connectedComponentIn_eq hyO
    rw[he]
    exact hConD.subset_connectedComponentIn hyD (fun z hz hc'=>disjoint_left.1 hCD hc' hz)
  have hUD:U⊆Dᶜ:=fun z hz hzD=>disjoint_left.1 hCov.2.2.1 hz (hDO hzD)
  refine disjoint_left.2 ?_
  intro z hzU hzV
  have hUV:U⊆V:=by
    have he:V=connectedComponentIn Dᶜ z:=connectedComponentIn_eq hzV
    rw[he]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU hUD
  have hxCl:x∈closure U:=pair_landing_in_sector_closure hd hc hAB hB1 hA hB
  have hxV:x∈closure V:=closure_mono hUV hxCl
  have hLine:=actual_closed_pair_line hd hc hPL hQL
  exact (closure_comp hLine.1 _ hxV).elim hx (fun h=>disjoint_left.1 hCD hxC h)

/-- Each outside point has a locally unambiguous physical attachment
vertex. Different rays at the same vertex may still represent
different prime ends; no unwarranted equality of those is used. -/
theorem actual_attachment_vertex_locally_unique {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)
    (hAttach:∀z∈filledJuliaSet d c\K,∃x∈K,∃P Q:ℝ,P<Q∧Q<P+1∧
      P∈landingAngles d hd c x∧Q∈landingAngles d hd c x∧z∈inside hd c x P Q∧
      Disjoint K (inside hd c x P Q)):
    ∃b:ℂ→ℂ,∀z∈filledJuliaSet d c\K,b z∈K∧
      ∃O:Set ℂ,IsOpen O∧z∈O∧Disjoint O K∧
        (∀w∈O∩(filledJuliaSet d c\K),b w=b z):=by
  classical
  let b:ℂ→ℂ:=fun z=>if h:z∈filledJuliaSet d c\K then Classical.choose (hAttach z h) else 0
  refine ⟨b,?_⟩
  intro z hz
  let x:=b z
  have hX:=Classical.choose_spec (hAttach z hz)
  have hxe:x=Classical.choose (hAttach z hz):=by dsimp[x,b];rw[dif_pos hz]
  rw[←hxe] at hX
  obtain ⟨hx,P,Q,hPQ,hQ1,hP,hQ,hzU,hD⟩:=hX
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hQ
  refine ⟨hx,inside hd c x P Q,(dynamical_ray_pair_two_components hd hc hPQ hQ1 hPL hQL).1,hzU,hD.symm,?_⟩
  rintro w ⟨hw,hwK⟩
  let y:=b w
  have hY:=Classical.choose_spec (hAttach w hwK)
  have hye:y=Classical.choose (hAttach w hwK):=by dsimp[y,b];rw[dif_pos hwK]
  rw[←hye] at hY
  obtain ⟨hy,A,B,hAB,hB1,hA,hB,hwV,hD'⟩:=hY
  by_contra he
  have hSep:=actual_disjoint_open_sectors_at_distinct_vertices hd hc (Ne.symm he)
    hPQ hQ1 hAB hB1 hP hQ hA hB
    (fun h=>disjoint_left.1 hD hy h) (fun h=>disjoint_left.1 hD' hx h)
  exact disjoint_left.1 hSep hw hwV

end GeneralMultibrot.ActualDLDisjointAttachmentSectors
