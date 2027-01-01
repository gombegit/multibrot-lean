/-
The actual compact inverse chain and the zero-angle physical window
tower have exactly the same landing marks. This rules out
using an unrelated preimage branch in the obstacle localization.
-/
module
public import GeneralMultibrot.ActualDLBetaWindowTower
public import GeneralMultibrot.ActualDLModelBetaChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLBetaWindowTower GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.CutTopology GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualDLBetaChainMarks
set_option maxHeartbeats 1600000

/-- Exact integer normalization of the actual critical-gap window
which contains a distinct fixed β-point with ray angle 0. -/
theorem actual_beta_gap_normalization {d:ℕ}(hd:2≤d){c a b:ℂ}(hc:c∈multibrotSet d)
    (hab:a≠b)(hb0:(0:ℝ)∈landingAngles d hd c b)
    {C D:ℝ}(hG:NextGap (landingAngles d hd c a) C D)(hD1:D<C+1)
    (hbS:b∈inside hd c a C D):
    ∃ k:ℤ,C+(k:ℝ)<0∧0<D+(k:ℝ)∧
      NextGap (landingAngles d hd c a) (C+k) (D+k)∧D+k<C+k+1∧
      inside hd c a (C+k) (D+k)=inside hd c a C D:=by
  have hR:=actual_distinct_ray_whole_in_sector hd hc hab hG.1 hG.2.1 hb0
    ⟨b,⟨0,le_rfl,by simp[completedRay,extendLanding]⟩,hbS⟩
  have hp:physicalStrip hd c (1,0)∈inside hd c a C D:=hR ⟨1,by norm_num,by simp[completedRay,extendLanding]⟩
  have hC:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hG.1
  have hD:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,he⟩:=(exterior_mem_sector_iff hd hc hG.2.2.1 hD1 hC hD
    (show 0<greenPotential d c (physicalStrip hd c (1,0)) by rw[physicalStrip_green hd hc one_pos];norm_num)).1 hp
  obtain ⟨k,hk⟩:=((physicalStrip_fibers hd hc one_pos hs).1 he.symm).2
  have hθk:θ=(k:ℝ):=by simpa using hk
  rw[hθk] at hθ
  refine ⟨-k,by push_cast;linarith[hθ.1],by push_cast;linarith[hθ.2],?_,by push_cast;linarith,?_⟩
  · exact nextGap_shift (fun x hx i=>landingAngles_add_int hx i) hG (-k)
  · change gapSector hd c a (C+(-k:ℤ)) (D+(-k:ℤ))=gapSector hd c a C D
    exact ActualFixedSectorComplements.gapSector_int_shift hd c a C D (-k)

/-- All physical backward marks of the beta-normalized compact
branch agree with the exact C/d^t,D/d^t zero-angle windows,
and those marked sectors contain the base beta point. -/
theorem actual_beta_window_marks_equal_inverse_chain {d:ℕ}(hd:2≤d){c a b:ℂ}(hc:c∈multibrotSet d)
    (ha:criticalIter d c a=a)(hb:criticalIter d c b=b)(hab:a≠b)
    (hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)(hb0:(0:ℝ)∈landingAngles d hd c b)
    {C D:ℝ}(hG:NextGap (landingAngles d hd c a) C D)(hC0:C<0)(hD0:0<D)(hD1:D<C+1)
    (hbS:b∈inside hd c a C D)(hcS:c∉inside hd c a C D)
    {x:ℂ}{H:ℂ→ℂ}
    (hCx:C/(d:ℝ)∈landingAngles d hd c x)(hDx:D/(d:ℝ)∈landingAngles d hd c x)
    (hHx:H a=x)
    (hHU:BijOn H (closure (inside hd c a C D)∩filledJuliaSet d c)
      (closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c))
    (hInv:∀z∈closure (inside hd c a C D)∩filledJuliaSet d c,criticalIter d c (H z)=z):
    ∀t:ℕ,C/(d:ℝ)^t∈landingAngles d hd c (H^[t] a)∧
      D/(d:ℝ)^t∈landingAngles d hd c (H^[t] a)∧
      b∈inside hd c (H^[t] a) (C/(d:ℝ)^t) (D/(d:ℝ)^t):=by
  classical
  let f:=criticalIter d c
  let T:=closure (inside hd c a C D)∩filledJuliaSet d c
  let U:=closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  let Y:ℕ→ℂ:=fun t=>Classical.choose (actual_iterated_beta_window hd hc ha hb hab hReg hb0 hG hC0 hD0 hD1 hbS hcS t)
  have hY(t:ℕ):f^[t] (Y t)=a∧Y t≠b∧
      C/(d:ℝ)^t∈landingAngles d hd c (Y t)∧D/(d:ℝ)^t∈landingAngles d hd c (Y t)∧
      b∈inside hd c (Y t) (C/(d:ℝ)^t) (D/(d:ℝ)^t)∧
      inside hd c (Y t) (C/(d:ℝ)^t) (D/(d:ℝ)^t)⊆inside hd c a C D:=
    Classical.choose_spec (actual_iterated_beta_window hd hc ha hb hab hReg hb0 hG hC0 hD0 hD1 hbS hcS t)
  have hYP(t:ℕ):C/(d:ℝ)^t<D/(d:ℝ)^t:=(div_lt_div_iff_of_pos_right (pow_pos hdR _)).2 hG.2.2.1
  have hYQ(t:ℕ):D/(d:ℝ)^t<C/(d:ℝ)^t+1:=by
    have hDC:D-C<1:=by linarith
    have he:(D-C)/(d:ℝ)^t<1:=(div_lt_one (pow_pos hdR _)).2 (hDC.trans_le (one_le_pow₀ hd1.le))
    rw[sub_div] at he
    linarith
  have hUniq {z w:ℂ}{s:ℝ}(hz:s∈landingAngles d hd c z)(hw:s∈landingAngles d hd c w):z=w:=
    tendsto_nhds_unique hz hw
  have hY0:Y 0=a:=by simpa only[iterate_zero,id_eq] using (hY 0).1
  have hY1:Y 1=x:=hUniq (by simpa only[pow_one] using (hY 1).2.2.1) hCx
  have hYY(t:ℕ):f (Y (t+1))=Y t:=by
    have hz:=actual_ray_shift_lands (k:=1) hd hc (hY (t+1)).2.2.1
    rw[iterate_one] at hz
    rw[show (d:ℝ)^1*(C/(d:ℝ)^(t+1))=C/(d:ℝ)^t by rw[pow_one,pow_succ];field_simp] at hz
    exact hUniq hz (hY t).2.2.1
  have hYT(t:ℕ):Y t∈T:=by
    have he:=actual_closed_filled_sector hd hc (hYP t) (hYQ t) (hY t).2.2.1 (hY t).2.2.2.1
    have hIn:Y t∈closure (inside hd c (Y t) (C/(d:ℝ)^t) (D/(d:ℝ)^t))∩filledJuliaSet d c:=
      he.symm ▸ Or.inr (mem_singleton _)
    exact ⟨closure_mono (hY t).2.2.2.2.2 hIn.1,hIn.2⟩
  have hYUx:x∈U:=by
    change x∈closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c
    exact (actual_closed_filled_sector hd hc (by simpa using hYP 1) (by simpa using hYQ 1) hCx hDx).symm ▸
      Or.inr (mem_singleton _)
  have hYU(t:ℕ)(ht:0<t):Y t∈U:=by
    by_cases ht1:t=1
    · simpa only[ht1,hY1] using hYUx
    by_cases he:Y t=x
    · exact he.symm ▸ hYUx
    have hRange:C/(d:ℝ)<C/(d:ℝ)^t∧C/(d:ℝ)^t<D/(d:ℝ):=by
      have hpow:(d:ℝ)<(d:ℝ)^t:=by
        have ht2:1<t:=by omega
        simpa only[pow_one] using (pow_lt_pow_right₀ hd1 ht2)
      constructor
      · exact (div_lt_div_iff₀ hdR (pow_pos hdR _)).2 (mul_lt_mul_of_neg_left hpow hC0)
      · exact (div_neg_of_neg_of_pos hC0 (pow_pos hdR _)).trans (div_pos hD0 hdR)
    have hPL:Tendsto (fun t=>physicalStrip hd c (t,C/d)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hCx
    have hQL:Tendsto (fun t=>physicalStrip hd c (t,D/d)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hDx
    have hR:physicalStrip hd c (1,C/(d:ℝ)^t)∈inside hd c x (C/d) (D/d):=
      (exterior_mem_sector_iff hd hc (by simpa using hYP 1) (by simpa using hYQ 1) hPL hQL
        (show 0<greenPotential d c (physicalStrip hd c (1,C/(d:ℝ)^t)) by rw[physicalStrip_green hd hc one_pos];norm_num)).2
        ⟨(1,C/(d:ℝ)^t),⟨one_pos,hRange⟩,rfl⟩
    have hWhole:=actual_distinct_ray_whole_in_sector hd hc (Ne.symm he) hCx hDx (hY t).2.2.1
      ⟨physicalStrip hd c (1,C/(d:ℝ)^t),⟨1,by norm_num,by simp[completedRay,extendLanding]⟩,hR⟩
    have hIn:Y t∈inside hd c x (C/d) (D/d):=hWhole ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    exact ⟨subset_closure hIn,(hYT t).2⟩
  have hEq(t:ℕ):H^[t] a=Y t:=by
    induction t with
    | zero=>simpa only[iterate_zero,id_eq] using hY0.symm
    | succ t ih=>
      rw[iterate_succ_apply',ih]
      have hHY:H (Y t)∈U:=hHU.mapsTo (hYT _)
      have hY':Y (t+1)∈U:=hYU _ (by omega)
      obtain ⟨w,hw,hew⟩:=hHU.surjOn hY'
      have he:w=Y t:=by
        have hh:f (H w)=w:=hInv w hw
        rw[←hh,hew,hYY]
      exact he ▸ hew
  intro t
  rw[hEq]
  exact ⟨(hY t).2.2.1,(hY t).2.2.2.1,(hY t).2.2.2.2.1⟩

end GeneralMultibrot.ActualDLBetaChainMarks
