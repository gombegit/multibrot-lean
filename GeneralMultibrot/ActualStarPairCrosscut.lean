/-
Private general-degree Multibrot. Actual pair of old star arms
becomes a simple proper crosscut of the common true Riemann disk,
with exact physical ray-cut image and no extraneous boundary point.
-/
module
public import GeneralMultibrot.ActualStarArmPaths

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualStarArmPaths
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualStarPairCrosscut
set_option maxHeartbeats 2200000

/-- Concatenation of two simple arcs with exactly their common
endpoint in their intersection is a simple arc. -/
theorem path_trans_injective_of_inter {u v w:ℂ} (α:Path u v) (β:Path v w)
    (hα:Injective α) (hβ:Injective β) (hInter:range α∩range β={v}) :
    Injective (α.trans β) := by
  intro s t he
  rw [Path.trans_apply,Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have h:=congrArg Subtype.val (hα he)
    exact Subtype.ext (by dsimp at h;linarith)
  · let a:I:=⟨2*(s:ℝ),(mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1,hs⟩⟩
    let b:I:=⟨2*(t:ℝ)-1,two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le,t.2.2⟩⟩
    have hv:α a=v:=mem_singleton_iff.1 (hInter ▸ (show α a∈range α∩range β from ⟨⟨a,rfl⟩,⟨b,he.symm⟩⟩))
    have ha:a=1:=hα (hv.trans α.target.symm)
    have hb:b=0:=hβ ((he.symm.trans hv).trans β.source.symm)
    have h1:=congrArg Subtype.val ha
    have h2:=congrArg Subtype.val hb
    exact Subtype.ext (by dsimp [a,b] at h1 h2;linarith)
  · let a:I:=⟨2*(t:ℝ),(mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,ht⟩⟩
    let b:I:=⟨2*(s:ℝ)-1,two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le,s.2.2⟩⟩
    have hv:α a=v:=mem_singleton_iff.1 (hInter ▸ (show α a∈range α∩range β from ⟨⟨a,rfl⟩,⟨b,he⟩⟩))
    have ha:a=1:=hα (hv.trans α.target.symm)
    have hb:b=0:=hβ ((he.trans hv).trans β.source.symm)
    have h1:=congrArg Subtype.val ha
    have h2:=congrArg Subtype.val hb
    exact Subtype.ext (by dsimp [a,b] at h1 h2;linarith)
  · have h:=congrArg Subtype.val (hβ he)
    exact Subtype.ext (by dsimp at h;linarith)

/-- Two genuine distinct old rays have just their shared landing
point in common. This includes their actual completed arms. -/
theorem actual_distinct_ray_pair_inter {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hne:phaseAngle A≠phaseAngle B) :
    actualClosedRay hd c A x∩actualClosedRay hd c B x={x} := by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  ext z;constructor
  · rintro ⟨⟨t,ht,rfl⟩,⟨s,hs,he⟩⟩
    have hG:=congrArg (greenPotential d c) he
    rw [completedRay_green hd hc hBL _ hs,completedRay_green hd hc hAL _ ht] at hG
    rcases ht.eq_or_lt with h|h
    · exact mem_singleton_iff.2 (by rw [←h];simp [completedRay,extendLanding])
    · have hs0:0<s:=hG.symm ▸ h
      rw [completedRay,extendLanding,if_pos hs0,completedRay,extendLanding,if_pos h] at he
      obtain ⟨_,n,hn⟩:=(physicalStrip_fibers hd hc hs0 h).1 he
      exact (hne (phaseAngle_eq_iff.2 ⟨n,hn⟩)).elim
  · intro hz
    have he:z=x:=hz
    subst z
    exact ⟨⟨0,le_rfl,by simp [completedRay,extendLanding]⟩,⟨0,le_rfl,by simp [completedRay,extendLanding]⟩⟩

/-- True complete old-ray crosscut in common normalized disk,
including exact range in the open disk of the two original rays. -/
theorem actual_disk_old_pair_crosscut {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) {H A B:ℝ} (hH:0<H)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hne:phaseAngle A≠phaseAngle B)
    {D:Set ℂ} (hD:IsOpen D) {ψ:ℂ→ℂ} (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (hStar:star d hd c x∩{z|greenPotential d c z<H}⊆D)
    (hDG:D⊆{z|greenPotential d c z<H})
    {q q':ℂ} (hq:‖q‖=1) (hq':‖q'‖=1) (hqq:q≠q')
    (hL:Tendsto (fun t:ℝ=>ψ (physicalStrip hd c (t,A))) (𝓝[<] H) (𝓝 q))
    (hL':Tendsto (fun t:ℝ=>ψ (physicalStrip hd c (t,B))) (𝓝[<] H) (𝓝 q')) :
    ∃γ:Path q q',Injective γ∧(∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1)∧
      range γ∩ball (0:ℂ) 1=ψ '' (D∩(actualClosedRay hd c A x∪actualClosedRay hd c B x)) := by
  obtain ⟨α,hα,hαF,hαB,hαR⟩:=actual_disk_old_arm_path hd hc hH hA hD hψ hStar hq hL
  obtain ⟨β,hβ,hβF,hβB,hβR⟩:=actual_disk_old_arm_path hd hc hH hB hD hψ hStar hq' hL'
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hDA:completedRay hd c A x '' Ico 0 H⊆D:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hA ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c A x t)<H
      rw [completedRay_green hd hc hAL _ ht.1]
      exact ht.2⟩
  have hDB:completedRay hd c B x '' Ico 0 H⊆D:=by
    rintro z ⟨t,ht,rfl⟩
    exact hStar ⟨ray_sub_star hd hB ⟨t,ht.1,rfl⟩,by
      change greenPotential d c (completedRay hd c B x t)<H
      rw [completedRay_green hd hc hBL _ ht.1]
      exact ht.2⟩
  have hZA:∀z∈range α,z∉ball (0:ℂ) 1→z=q:=by
    rintro z ⟨t,rfl⟩ hz
    rcases eq_or_ne t 0 with rfl|h0
    · exact (hz (α.source.symm ▸ mem_ball_self one_pos)).elim
    rcases eq_or_ne t 1 with rfl|h1
    · exact α.target
    exact (hz (hαB t ⟨lt_of_le_of_ne (unitInterval.nonneg _) h0.symm,lt_of_le_of_ne (unitInterval.le_one _) h1⟩).1).elim
  have hZB:∀z∈range β,z∉ball (0:ℂ) 1→z=q':=by
    rintro z ⟨t,rfl⟩ hz
    rcases eq_or_ne t 0 with rfl|h0
    · exact (hz (β.source.symm ▸ mem_ball_self one_pos)).elim
    rcases eq_or_ne t 1 with rfl|h1
    · exact β.target
    exact (hz (hβB t ⟨lt_of_le_of_ne (unitInterval.nonneg _) h0.symm,lt_of_le_of_ne (unitInterval.le_one _) h1⟩).1).elim
  have hInter:range α∩range β={0}:=by
    ext z
    constructor
    · intro hz
      by_cases hb:z∈ball (0:ℂ) 1
      · obtain ⟨u,hu,he⟩:=(hαR ▸ (show z∈range α∩ball (0:ℂ) 1 from ⟨hz.1,hb⟩))
        obtain ⟨v,hv,hv'⟩:=(hβR ▸ (show z∈range β∩ball (0:ℂ) 1 from ⟨hz.2,hb⟩))
        have hEq:u=v:=hψ.bijOn.injOn (hDA hu) (hDB hv) (he.trans hv'.symm)
        have huA:u∈actualClosedRay hd c A x:=by obtain ⟨t,ht,he⟩:=hu;exact ⟨t,ht.1,he⟩
        have huB:u∈actualClosedRay hd c B x:=by obtain ⟨t,ht,he⟩:=hv;exact ⟨t,ht.1,he.trans hEq.symm⟩
        have hX:u=x:=mem_singleton_iff.1 (actual_distinct_ray_pair_inter hd hc hA hB hne ▸ (show u∈actualClosedRay hd c A x∩actualClosedRay hd c B x from ⟨huA,huB⟩))
        exact mem_singleton_iff.2 (he.symm.trans ((congrArg ψ hX).trans hψ.map_base))
      · exact (hqq ((hZA _ hz.1 hb).symm.trans (hZB _ hz.2 hb))).elim
    · intro hz
      have he:z=0:=hz
      subst z
      exact ⟨⟨0,α.source⟩,⟨0,β.source⟩⟩
  let γ:=α.symm.trans β
  have hγInj:Injective γ:=path_trans_injective_of_inter α.symm β (hα.comp unitInterval.symm_bijective.injective) hβ (by rw [Path.symm_range,hInter])
  have hγR:range γ=range α∪range β:=by rw [show γ=α.symm.trans β from rfl,Path.trans_range,Path.symm_range]
  have hγB(t:I)(ht:t∈Ioo (0:I) 1):γ t∈ball (0:ℂ) 1:=by
    by_contra hn
    have h:=mem_range_self (f:=γ) t
    rw [hγR] at h
    rcases h with h|h
    · have e:=hγInj ((hZA _ h hn).trans γ.source.symm)
      exact ht.1.ne' e
    · have e:=hγInj ((hZB _ h hn).trans γ.target.symm)
      exact ht.2.ne e
  have hRays:D∩(actualClosedRay hd c A x∪actualClosedRay hd c B x)=
      (completedRay hd c A x '' Ico 0 H)∪(completedRay hd c B x '' Ico 0 H):=by
    ext z;constructor
    · rintro ⟨hz,hzA|hzB⟩
      · obtain ⟨t,ht,rfl⟩:=hzA
        have h:=hDG hz
        change greenPotential d c (completedRay hd c A x t)<H at h
        rw [completedRay_green hd hc hAL _ ht] at h
        exact Or.inl ⟨t,⟨ht,h⟩,rfl⟩
      · obtain ⟨t,ht,rfl⟩:=hzB
        have h:=hDG hz
        change greenPotential d c (completedRay hd c B x t)<H at h
        rw [completedRay_green hd hc hBL _ ht] at h
        exact Or.inr ⟨t,⟨ht,h⟩,rfl⟩
    · rintro (h|h)
      · obtain ⟨t,ht,rfl⟩:=h
        exact ⟨hDA ⟨t,ht,rfl⟩,Or.inl ⟨t,ht.1,rfl⟩⟩
      · obtain ⟨t,ht,rfl⟩:=h
        exact ⟨hDB ⟨t,ht,rfl⟩,Or.inr ⟨t,ht.1,rfl⟩⟩
  refine ⟨γ,hγInj,hγB,?_⟩
  rw [hγR,union_inter_distrib_right,hαR,hβR,hRays,image_union]

end GeneralMultibrot.ActualStarPairCrosscut
