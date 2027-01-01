/- Actual change of high base between two positive-height real
marks: attach the literal high log segment, preserving the
same lower real mark. If both end heights are above the true
normalization cutoff, paired transport is pointwise on that
segment and hence exact for the moved high-arm classes. -/
module
public import GeneralMultibrot.ActualB13ConnectorAttachedArm
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13TrueForwardAccessFromRayPt
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_high_arm_base_change {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H H' A₀ A₀' A:ℝ}(hH:0<H)(hH':0<H')(hA:A∈landingAngles d hd c y):
    Lnd (positivePostcritical d c)ᶜ
      (cat (actualDirectHighAccessBridge hd c A₀' A₀ H' H) (highPhysicalArm hd c y H A₀ A))
      (highPhysicalArm hd c y H' A₀' A):=by
  let L:ℝ→ℂ:=fun t=>((1-t)*H'+t*H:ℝ)+(2*Real.pi*((1-t)*A₀'+t*A₀):ℝ)*I
  let S:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let G:=highLogArm H A₀ A
  let b:ℂ:=(2*Real.pi*A:ℝ)*I
  have hb:b.re=0:=by simp[b,mul_re]
  have hL:Continuous L:=by dsimp[L];fun_prop
  have hLP:∀t∈I₁,0<(L t).re∧globalChi d hd c (exp (L t))=
    actualDirectHighAccessBridge hd c A₀' A₀ H' H t:=by
    intro t ht
    have hp:0<(1-t)*H'+t*H:=by
      by_cases e:t=0
      · simpa[e] using hH'
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hH'.le)
          (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm e)) hH)
    refine ⟨by simpa[L,add_re,mul_re] using hp,?_⟩
    simp only[L,actualDirectHighAccessBridge,directPhysicalStrip,rayPt,phaseAngle,exp_add,←ofReal_exp]
  have hL0:L 0=(H':ℂ)+(2*Real.pi*A₀':ℝ)*I:=by simp[L]
  have hL1:L 1=S+(0:ℤ)*(2*(Real.pi:ℂ)*I):=by simp[L,S]
  have hCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-b‖≤1*(G t).re:=by
    have HT:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1:=Ioo_mem_nhdsLT (by norm_num)
    filter_upwards[HT] with t ht
    have he:G t=(2*H*(1-t):ℝ)+b:=actual_highLogArm_tail H A₀ A ht.1.le
    rw[he,add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) (sub_nonneg.2 ht.2.le)),one_mul]
  have C:=actual_connector_attached_high_arm hd hc hH' hA (P:=highPhysicalArm hd c y H A₀ A) hL.continuousOn hLP hL0 hL1
    (actual_highLogArm_continuous H A₀ A).continuousOn
    (actual_highLogArm_zero H A₀ A) (actual_highLogArm_one H A₀ A)
    (fun t ht=>actual_highLogArm_pos hH ht.2) (fun _ _=>rfl) zero_le_one hCone
  simpa using C

theorem actual_paired_high_arm_base_change {d M:ℕ}(hd:2≤d){a b x y:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {R H H' A₀ A₀' A B:ℝ}(hR:0<R)(hH:R≤H)(hH':R≤H')
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd b y)
    (F:ℂ≃ₜℂ)(hF:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hClass:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ A) (highPhysicalArm hd b y H A₀ B)):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H' A₀' A) (highPhysicalArm hd b y H' A₀' B):=by
  have haM:=finitePostcritical_subset_positive d a M
  have hbM:=finitePostcritical_subset_positive d b M
  have hT:=actual_high_arm_base_change hd ha (A₀:=A₀) (A₀':=A₀') (hR.trans_le hH) (hR.trans_le hH') hA
  have hT':=actual_high_arm_base_change hd hb (A₀:=A₀) (A₀':=A₀') (hR.trans_le hH) (hR.trans_le hH') hB
  have h1:=(hT.mono (compl_subset_compl.2 haM)).comp F.continuous hF
  have h2:=hT'.mono (compl_subset_compl.2 hbM)
  let r:=actualDirectHighAccessBridge hd b A₀' A₀ H' H
  have hRp:=actual_direct_high_access_bridge_class (N:=M+1) hd hb (A:=A₀') (B:=A₀) (hR.trans_le hH') (hR.trans_le hH)
  have hRpath:FullPath (finitePostcritical d b M)ᶜ
      (directPhysicalStrip hd b (H',A₀')) (directPhysicalStrip hd b (H,A₀)) r:=
    ⟨hRp.1,fun t ht he=>by
      have hz:=hRp.2.1 ht
      let z:=r t
      have h:(criticalIter d b)^[0] z∈finitePostcritical d b (M+1):=by
        obtain ⟨j,hj,he'⟩:=he
        exact ⟨j,⟨hj.1,hj.2.trans (Nat.le_succ M)⟩,by simpa using he'⟩
      exact horizonPunctures_iff.1 hz 0 (Nat.succ_pos M) h,hRp.2.2.1,hRp.2.2.2⟩
  have hStart:r 1=(F∘highPhysicalArm hd a x H A₀ A) 0:=by
    rw[hRpath.2.2.2]
    change directPhysicalStrip hd b (H,A₀)=F (highPhysicalArm hd a x H A₀ A 0)
    rw[(actual_high_physical_arm_path hd ha (A₀:=A₀) (hR.trans_le hH) hA).2.2.1,hOuter H hH A₀]
  have h3:=hRpath.refl_class.cat hClass hStart
  have hEq:EqOn (F∘cat (actualDirectHighAccessBridge hd a A₀' A₀ H' H) (highPhysicalArm hd a x H A₀ A))
      (cat r (F∘highPhysicalArm hd a x H A₀ A)) I₁:=by
    intro t ht
    by_cases e:t≤1/2
    · simp only[Function.comp_def,ActualB13LandedPathClass.join,if_pos e,r,actualDirectHighAccessBridge]
      apply hOuter
      have hL:=mul_le_mul_of_nonneg_left hH' (show 0≤1-2*t by linarith)
      have hRr:=mul_le_mul_of_nonneg_left hH (show 0≤2*t by linarith[ht.1])
      nlinarith
    · simp only[Function.comp_def,ActualB13LandedPathClass.join,if_neg e]
  exact ((h1.congr hEq (fun _ _=>rfl)).symm).trans (h3.trans h2)

end GeneralMultibrot.ActualNormalizedFilledEnd
