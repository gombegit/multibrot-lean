/- The narrow characteristic sector contains the critical value, but
not the critical point. Use a genuine d-th root rotation of the same
physical rays and the strict shortest-gap width <1/d. The two sectors
are disjoint and rotation fixes zero. No local connectivity. -/
module
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualDLDisjointAttachmentSectors
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDLDisjointAttachmentSectors GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation
set_option maxHeartbeats 2500000

theorem actual_short_characteristic_sector_excludes_zero {d:ℕ}(hd:2≤d)
    {c y:ℂ}(hc:c∈multibrotSet d)(hy:y≠0){A B:ℝ}
    (hAB:A<B)(hWidth:B-A<1/(d:ℝ))
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y):
    (0:ℂ)∉gapSector hd c y A B:=by
  let t:ℝ:=1/(d:ℝ)
  let ζ:=phaseAngle t
  let y':ℂ:=ζ*y
  let R:ℂ→ℂ:=fun z=>ζ*z
  let U:=gapSector hd c y A B
  let V:=gapSector hd c y' (A+t) (B+t)
  let G:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let G':=actualClosedRay hd c (A+t) y'∪actualClosedRay hd c (B+t) y'
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have ht:0<t:=by dsimp[t];positivity
  have ht2:t≤1/2:=by dsimp[t];exact one_div_le_one_div_of_le (by positivity) hdR
  have ht1:t<1:=by linarith
  have hB1:B<A+1:=by change B-A<t at hWidth;linarith
  have hA':A+t∈landingAngles d hd c y':=by
    simpa only[t,Int.cast_one] using landingAngles_rotate hd hc hA (1:ℤ)
  have hB':B+t∈landingAngles d hd c y':=by
    simpa only[t,Int.cast_one] using landingAngles_rotate hd hc hB (1:ℤ)
  have hζ:ζ≠0:=norm_ne_zero_iff.mp (by rw[show ‖ζ‖=1 from norm_phaseAngle t];norm_num)
  have hζ1:ζ≠1:=by
    have he:=phaseAngle_ne_of_strict_turn (a:=0) (b:=t) ht (by simpa using ht1)
    simpa[ζ,phaseAngle] using Ne.symm he
  have hyy:y≠y':=by
    intro he
    have h:(1:ℂ)*y=ζ*y:=by simpa[y'] using he
    exact hζ1 (mul_right_cancel₀ hy h).symm
  have hAvoid':∀j:ℤ,A+t+j∉Ioo A B:=by
    intro j hj
    change B-A<t at hWidth
    by_cases hj0:0≤j
    · have hjR:0≤(j:ℝ):=by exact_mod_cast hj0
      linarith[hj.2]
    · have hj1:j≤-1:=by omega
      have hjR:(j:ℝ)≤-1:=by exact_mod_cast hj1
      linarith[hj.1]
  have hAvoid:∀j:ℤ,A+j∉Ioo (A+t) (B+t):=by
    intro j hj
    change B-A<t at hWidth
    by_cases hj0:j≤0
    · have hjR:(j:ℝ)≤0:=by exact_mod_cast hj0
      linarith[hj.1]
    · have hj1:1≤j:=by omega
      have hjR:1≤(j:ℝ):=by exact_mod_cast hj1
      linarith[hj.2]
  have hy'Cut:y'∈actualClosedRay hd c (A+t) y':=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hyCut:y∈actualClosedRay hd c A y:=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hy'U:y'∉U:=fun h=>disjoint_left.1
    (ray_outside_sector_of_angle_exclusion hd hc hAB hB1 hA hB hA' hAvoid') hy'Cut h
  have hyV:y∉V:=fun h=>disjoint_left.1
    (ray_outside_sector_of_angle_exclusion hd hc (show A+t<B+t by linarith) (show B+t<A+t+1 by linarith)
      hA' hB' hA hAvoid) hyCut h
  have hDis:Disjoint U V:=actual_disjoint_open_sectors_at_distinct_vertices hd hc hyy
    hAB hB1 (by linarith) (by linarith) hA hB hA' hB' hy'U hyV
  have hRot (θ s:ℝ)(hs:0<s):
      physicalStrip hd c (s,θ+t)=R (physicalStrip hd c (s,θ)):=by
    have hh:=physical_ray_rotation hd hc θ (1:ℤ) (Real.log s)
    simpa only[pr,Real.exp_log hs,Int.cast_one,t,R,ζ,physicalStrip_eq_angle_ray] using hh
  have hRayEq(θ:ℝ):R '' actualClosedRay hd c θ y=actualClosedRay hd c (θ+t) y':=by
    ext w;constructor
    · rintro ⟨v,⟨s,hs,rfl⟩,rfl⟩
      refine ⟨s,hs,?_⟩
      rcases hs.eq_or_lt with hs|hs
      · subst s;simp[completedRay,extendLanding,R,y']
      · simpa only[completedRay,extendLanding,if_pos hs] using hRot θ s hs
    · rintro ⟨s,hs,rfl⟩
      refine ⟨completedRay hd c θ y s,⟨s,hs,rfl⟩,?_⟩
      rcases hs.eq_or_lt with hs|hs
      · subst s;simp[completedRay,extendLanding,R,y']
      · simpa only[completedRay,extendLanding,if_pos hs] using (hRot θ s hs).symm
  have hGG:R '' G=G':=by dsimp[G,G'];rw[image_union,hRayEq,hRayEq]
  have hRCont:Continuous R:=continuous_const.mul continuous_id
  have hRI:Injective R:=fun _ _ h=>mul_left_cancel₀ hζ h
  have hRG:R '' U⊆(G')ᶜ:=by
    rintro _ ⟨u,hu,rfl⟩ h
    rw[←hGG] at h
    obtain ⟨w,hw,he⟩:=h
    have e:w=u:=hRI he
    exact connectedComponentIn_subset _ _ hu (e ▸ hw)
  have hAL:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>]0) (𝓝 y):=by simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_setOf_eq] using hA
  have hBL:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>]0) (𝓝 y):=by simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_setOf_eq] using hB
  let z:=physicalStrip hd c (1,(A+B)/2)
  have hzU:z∈U:=(dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL).2.2.2.2.1
    ⟨(1,(A+B)/2),⟨one_pos,by constructor <;> linarith⟩,rfl⟩
  have hzR:R z=physicalStrip hd c (1,((A+t)+(B+t))/2):=by
    rw[show ((A+t)+(B+t))/2=(A+B)/2+t by ring]
    exact (hRot _ _ one_pos).symm
  have hRV:R '' U⊆V:=by
    have h: R '' U⊆connectedComponentIn (G')ᶜ (R z):=
      (isPreconnected_connectedComponentIn.image R hRCont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem R hzU) hRG
    rw[hzR] at h
    exact h
  intro h0
  have h0V:(0:ℂ)∈V:=by
    have h:=hRV (mem_image_of_mem R h0)
    simpa[R] using h
  exact disjoint_left.1 hDis h0 h0V

end GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation
