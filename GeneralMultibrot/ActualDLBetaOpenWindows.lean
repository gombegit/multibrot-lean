/-
The calibrated ordinary beta-side angular windows are the same
nested physical closed filled slices as the genuine compact inverse
branch. This identifies the fan behind a chain mark with true
whole backward petals, not a schematic angle cylinder.
-/
module
public import GeneralMultibrot.ActualDLBetaChainMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLBetaChainMarks GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualDLBetaWindowTower GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualNestedRawStripMarks GeneralMultibrot.ActualInverseSectorExact
namespace GeneralMultibrot.ActualDLBetaOpenWindows
set_option maxHeartbeats 1800000

/-- Actual nested physical windows coincide with the true iterated
compact inverse branch. In particular their filled slices are not
only exterior angular windows. -/
theorem actual_beta_open_windows {d:ℕ}(hd:2≤d){c a b:ℂ}(hc:c∈multibrotSet d)
    (ha:criticalIter d c a=a)(hb:criticalIter d c b=b)(hab:a≠b)
    (hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)(hb0:(0:ℝ)∈landingAngles d hd c b)
    {C D:ℝ}(hG:NextGap (landingAngles d hd c a) C D)(hC0:C<0)(hD0:0<D)(hD1:D<C+1)
    (hbS:b∈inside hd c a C D)(hcS:c∉inside hd c a C D)
    {x:ℂ}{H:ℂ→ℂ}
    (hCx:C/(d:ℝ)∈landingAngles d hd c x)(hDx:D/(d:ℝ)∈landingAngles d hd c x)
    (hHx:H a=x)
    (hHU:BijOn H (closure (inside hd c a C D)∩filledJuliaSet d c)
      (closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c))
    (hInv:∀z∈closure (inside hd c a C D)∩filledJuliaSet d c,criticalIter d c (H z)=z)
    (hUsub:inside hd c x (C/d) (D/d)⊆inside hd c a C D)
    (haU:a∉closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c):
    let T:=closure (inside hd c a C D)∩filledJuliaSet d c
    let V:ℕ→Set ℂ:=fun t=>inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t)
    (∀t,V t⊆V 0)∧(∀t,0<t→V t⊆V 1):=by
  let f:=criticalIter d c
  let T:=closure (inside hd c a C D)∩filledJuliaSet d c
  let U:=closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c
  let V:ℕ→Set ℂ:=fun t=>inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t)
  let W:ℕ→Set ℂ:=fun t=>closure (V t)∩filledJuliaSet d c
  have hMark:=actual_beta_window_marks_equal_inverse_chain hd hc ha hb hab hReg hb0 hG hC0 hD0 hD1 hbS hcS hCx hDx hHx hHU hInv
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hUsub':U⊆T:=inter_subset_inter_left _ (closure_mono hUsub)
  have hHT:MapsTo H T T:=hHU.mapsTo.mono_right hUsub'
  have haT:a∈T:=by
    dsimp[T];rw[actual_closed_filled_sector hd hc hG.2.2.1 hD1 hG.1 hG.2.1];exact Or.inr (mem_singleton _)
  have hInvf:∀z∈T,f (H z)=z:=hInv
  have hHi:∀t,InjOn (H^[t]) T:=fun t=>hHU.injOn.iterate hHT t
  have hHTi(t:ℕ):H^[t] a∈T:=(hHT.iterate t) haT
  have hDiff(t:ℕ)(ht:1<t):H^[t] a≠x:=by
    intro he
    have hh: H (H^[t-1] a)=H a:=by
      rw[←iterate_succ_apply' H (t-1) a,show (t-1).succ=t by omega,he,hHx]
    have hCa:H^[t-1] a=a:=hHU.injOn (hHTi _) haT hh
    have hpos:0<t-1:=by omega
    have hMem:H^[t-1] a∈U:=by
      rw[show t-1=(t-2)+1 by omega,iterate_succ_apply' H (t-2) a]
      exact hHU.mapsTo (hHTi _)
    exact haU (hCa ▸ hMem)
  have hRange(t:ℕ):C/(d:ℝ)^t<D/(d:ℝ)^t∧D/(d:ℝ)^t<C/(d:ℝ)^t+1:=by
    refine ⟨(div_lt_div_iff_of_pos_right (pow_pos hdR _)).2 hG.2.2.1,?_⟩
    have hDC:D-C<1:=by linarith
    have he:(D-C)/(d:ℝ)^t<1:=(div_lt_one (pow_pos hdR _)).2 (hDC.trans_le (one_le_pow₀ hd1.le))
    rw[sub_div] at he;linarith
  have hV0:V 0=inside hd c a C D:=by simp[V]
  have hV1:V 1=inside hd c x (C/d) (D/d):=by simp[V,hHx]
  have hVsub(t:ℕ):V t⊆V 0:=by
    obtain ⟨w,_,_,hL,hR,_,hSub⟩:=actual_iterated_beta_window hd hc ha hb hab hReg hb0 hG hC0 hD0 hD1 hbS hcS t
    have he:H^[t] a=w:=tendsto_nhds_unique (hMark t).1 hL
    rw[hV0]
    change inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t)⊆inside hd c a C D
    rw[he];exact hSub
  have hVsub1(t:ℕ)(ht:0<t):V t⊆V 1:=by
    by_cases ht1:t=1
    · rw[ht1]
    have hne:=hDiff t (by omega)
    have hpow:(d:ℝ)<(d:ℝ)^t:=by simpa only[pow_one] using pow_lt_pow_right₀ hd1 (show 1<t by omega)
    have hL:C/(d:ℝ)<C/(d:ℝ)^t:=(div_lt_div_iff₀ hdR (pow_pos hdR _)).2 (mul_lt_mul_of_neg_left hpow hC0)
    have hR:D/(d:ℝ)^t<D/(d:ℝ):=(div_lt_div_iff₀ (pow_pos hdR _) hdR).2 (mul_lt_mul_of_pos_left hpow hD0)
    have hRangeC:C/(d:ℝ)^t∈Ioo (C/d) (D/d):=⟨hL,(div_neg_of_neg_of_pos hC0 (pow_pos hdR _)).trans (div_pos hD0 hdR)⟩
    have hPL:Tendsto (fun t=>physicalStrip hd c (t,C/d)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hCx
    have hQL:Tendsto (fun t=>physicalStrip hd c (t,D/d)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hDx
    have hPos:0<greenPotential d c (physicalStrip hd c (1,C/(d:ℝ)^t)):=by rw[physicalStrip_green hd hc one_pos];norm_num
    have hSample:physicalStrip hd c (1,C/(d:ℝ)^t)∈inside hd c x (C/d) (D/d):=
      (exterior_mem_sector_iff hd hc (by simpa using (hRange 1).1) (by simpa using (hRange 1).2) hPL hQL hPos).2
      ⟨(1,C/(d:ℝ)^t),⟨one_pos,hRangeC⟩,rfl⟩
    have hxIn:H^[t] a∈inside hd c x (C/d) (D/d):=
      (actual_distinct_ray_whole_in_sector hd hc hne.symm hCx hDx (hMark t).1
        ⟨physicalStrip hd c (1,C/(d:ℝ)^t),⟨1,by norm_num,by simp[completedRay,extendLanding]⟩,hSample⟩)
        ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    have hNo:x∉V t:=by
      have he:0<greenPotential d c (physicalStrip hd c (1,C/d)):=by rw[physicalStrip_green hd hc one_pos];norm_num
      have hL':Tendsto (fun s=>physicalStrip hd c (s,C/(d:ℝ)^t)) (𝓝[>] 0) (𝓝 (H^[t] a)):=by simp only[physicalStrip_eq_angle_ray];exact (hMark t).1
      have hR':Tendsto (fun s=>physicalStrip hd c (s,D/(d:ℝ)^t)) (𝓝[>] 0) (𝓝 (H^[t] a)):=by simp only[physicalStrip_eq_angle_ray];exact (hMark t).2.1
      intro hxV
      have hRin:=actual_distinct_ray_whole_in_sector hd hc hne (hMark t).1 (hMark t).2.1 hCx
        ⟨x,⟨0,le_rfl,by simp[completedRay,extendLanding]⟩,hxV⟩
      have hBad:physicalStrip hd c (1,C/d)∈V t:=hRin ⟨1,by norm_num,by simp[completedRay,extendLanding]⟩
      obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,heq⟩:=(exterior_mem_sector_iff hd hc (hRange t).1 (hRange t).2 hL' hR' he).1 hBad
      obtain ⟨l,hl⟩:=((physicalStrip_fibers hd hc one_pos hs).1 heq.symm).2
      change θ=C/d+(l:ℝ) at hl
      rw[hl] at hθ
      have hLI:(0:ℝ)<l:=by linarith[hθ.1]
      have hLI':(l:ℝ)<1:=by
        have hWidth:(D-C)/(d:ℝ)<1:=(div_lt_one hdR).2 (by
          have h2:(2:ℝ)≤d:=by exact_mod_cast hd
          linarith)
        rw[sub_div] at hWidth
        linarith[hθ.2]
      have hl0:0<l:=by exact_mod_cast hLI
      have hl1:l<1:=by exact_mod_cast hLI'
      omega
    rw[hV1]
    exact actual_nested_characteristic_sectors hd hc (by simpa using (hRange 1).1) (by simpa using (hRange 1).2)
      (hRange t).1 (hRange t).2 hCx hDx (hMark t).1 (hMark t).2.1 hxIn hNo
  exact ⟨hVsub,hVsub1⟩

end GeneralMultibrot.ActualDLBetaOpenWindows
