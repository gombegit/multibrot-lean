/- The high characteristic ray-pair loop is conjugate by the
same high left arm to the literal LOW constant-height Jordan
cap used by the retained B8 native-turn construction. The two
cap parametrizations are compared in logarithmic exterior
coordinates with actual landing cones. -/
module
public import GeneralMultibrot.ActualB13ForwardRankHighArmExactGaps
public import GeneralMultibrot.ActualB13CharacteristicCapRetainedNativeTurn
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13ExactRankGapLoopFactorization
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4200000

def characteristicCapLog (A B h t:ℝ):ℂ:=
  (h*min 1 (min (3*t) (3*(1-t))):ℝ)+(2*Real.pi*directCapAngle A B t:ℝ)*I

lemma actual_characteristic_log_beg (A B h:ℝ){t:ℝ}(ht:t≤1/3):
    characteristicCapLog A B h t=(3*h*t:ℝ)+(2*Real.pi*A:ℝ)*I:=by
  rw[characteristicCapLog,(directCap_beg A B ht).1,
    min_eq_left (show 3*t≤3*(1-t) by linarith),
    min_eq_right (show 3*t≤1 by linarith)]
  congr 1 <;> push_cast <;> ring

lemma actual_characteristic_log_end (A B h:ℝ){t:ℝ}(ht:2/3≤t):
    characteristicCapLog A B h t=(3*h*(1-t):ℝ)+(2*Real.pi*B:ℝ)*I:=by
  rw[characteristicCapLog,(directCap_end A B ht).1,
    min_eq_right (show 3*(1-t)≤3*t by linarith),
    min_eq_right (show 3*(1-t)≤1 by linarith)]
  congr 1 <;> push_cast <;> ring

lemma actual_characteristic_log_mid (A B h:ℝ){t:ℝ}(hL:1/3≤t)(hR:t≤2/3):
    characteristicCapLog A B h t=(h:ℂ)+(2*Real.pi*(A+(3*t-1)*(B-A)):ℝ)*I:=by
  have hA:directCapAngle A B t=A+(3*t-1)*(B-A):=by
    rw[directCapAngle,min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  rw[characteristicCapLog,hA,min_eq_left (le_min (by linarith) (by linarith)),mul_one]

theorem actual_rank_cap_class_characteristic_low {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∉positivePostcritical d c)
    {A B r:ℝ}(hr:0<r)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a):
    Lnd (positivePostcritical d c)ᶜ (directPhysicalRankCap hd c a a A B 1)
      (fun t:ℝ=>capLoop hd c A B r a (3*t)):=by
  let G:=rankCapLog A B
  let W:=characteristicCapLog A B r
  let x:ℂ:=(2*Real.pi*A:ℝ)*I
  let y:ℂ:=(2*Real.pi*B:ℝ)*I
  have hx:x.re=0:=by simp[x,mul_re]
  have hy:y.re=0:=by simp[y,mul_re]
  have hGc:Continuous G:=by unfold G rankCapLog directCapAngle directCapPotential;fun_prop
  have hWc:Continuous W:=by unfold W characteristicCapLog directCapAngle;fun_prop
  have hG0:G 0=x:=by simp[G,rankCapLog,x,(directCap_beg A B (s:=0) (by norm_num)).1,
    (directCap_beg A B (s:=0) (by norm_num)).2]
  have hG1:G 1=y:=by simp[G,rankCapLog,y,(directCap_end A B (s:=1) (by norm_num)).1,
    (directCap_end A B (s:=1) (by norm_num)).2]
  have hW0:W 0=x:=by rw[show W 0=characteristicCapLog A B r 0 from rfl,actual_characteristic_log_beg A B r (by norm_num: (0:ℝ)≤1/3)];simp[x]
  have hW1:W 1=y:=by rw[show W 1=characteristicCapLog A B r 1 from rfl,actual_characteristic_log_end A B r (by norm_num: (2:ℝ)/3≤1)];simp[y]
  have hPos:∀t∈Ioo (0:ℝ) 1,0<(G t).re∧0<(W t).re:=by
    intro t ht
    refine ⟨by simpa[G,rankCapLog,add_re,mul_re] using (directCapPotential_mem ht).1,?_⟩
    have h:0<r*min 1 (min (3*t) (3*(1-t))):=
      mul_pos hr (lt_min one_pos (lt_min (by linarith[ht.1]) (by linarith[ht.2])))
    simpa[W,characteristicCapLog,add_re,mul_re] using h
  have hCone0:∀ᶠ t in 𝓝[>] (0:ℝ),‖G t-x‖≤1*(G t).re∧‖W t-x‖≤1*(W t).re:=by
    filter_upwards[Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/3)] with t ht
    have hG:G t=(t:ℂ)+x:=by simp[G,rankCapLog,x,(directCap_beg A B ht.2.le).1,(directCap_beg A B ht.2.le).2]
    have hW:W t=(3*r*t:ℝ)+x:=actual_characteristic_log_beg A B r ht.2.le
    rw[hG,hW]
    simp only [add_sub_cancel_right,add_re,one_mul,add_zero,hx,ofReal_re,norm_real,Real.norm_of_nonneg ht.1.le,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤3 by norm_num) hr.le) ht.1.le)]
    exact ⟨le_rfl,le_rfl⟩
  have hCone1:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-y‖≤1*(G t).re∧‖W t-y‖≤1*(W t).re:=by
    filter_upwards[Ioo_mem_nhdsLT (by norm_num:(2:ℝ)/3<1)] with t ht
    have hG:G t=((1-t:ℝ):ℂ)+y:=by simp[G,rankCapLog,y,(directCap_end A B ht.1.le).1,(directCap_end A B ht.1.le).2]
    have hW:W t=(3*r*(1-t):ℝ)+y:=actual_characteristic_log_end A B r ht.1.le
    rw[hG,hW]
    simp only [add_sub_cancel_right,add_re,one_mul,add_zero,hy,ofReal_re,norm_real,Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤3 by norm_num) hr.le) (sub_nonneg.2 ht.2.le))]
    exact ⟨le_rfl,le_rfl⟩
  have hClass:=actual_full_landed_exterior_log_class hd hc ha hx hy hA hB hGc.continuousOn hWc.continuousOn
    hG0 hW0 hG1 hW1 hPos zero_le_one zero_le_one hCone0 hCone1
  refine hClass.congr ?_ ?_
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|h0
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    rcases ht.2.eq_or_lt with rfl|h1
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    simp only[completedExteriorLogPath,directPhysicalRankCap,h0.ne',h1.ne,ite_false,one_mul]
    dsimp[G,rankCapLog,directPhysicalStrip,rayPt,phaseAngle]
    rw[exp_add,←ofReal_exp]
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|h0
    · simp[completedExteriorLogPath,capLoop,completedRay,extendLanding]
    rcases ht.2.eq_or_lt with rfl|h1
    · norm_num[completedExteriorLogPath,capLoop,completedRay,extendLanding]
    simp only[completedExteriorLogPath,h0.ne',h1.ne,ite_false]
    by_cases he:3*t≤1
    · have hP:0<r*(3*t):=mul_pos hr (by positivity)
      rw[show W t=(3*r*t:ℝ)+(2*Real.pi*A:ℝ)*I from actual_characteristic_log_beg A B r (by linarith),
        capLoop,if_pos he]
      simp only[completedRay,extendLanding,if_pos hP,physicalStrip_eq_angle_ray,exp_add,←ofReal_exp]
      change globalChi d hd c ((Real.exp (3*r*t):ℂ)*phaseAngle A)=
        globalChi d hd c ((Real.exp (r*(3*t)):ℂ)*phaseAngle A)
      congr 3 <;> ring
    · by_cases he':3*t≤2
      · rw[show W t=(r:ℂ)+(2*Real.pi*(A+(3*t-1)*(B-A)):ℝ)*I from
          actual_characteristic_log_mid A B r (by linarith) (by linarith),
          capLoop,if_neg he,if_pos he']
        simp[physicalStrip_eq_angle_ray,rayPt,phaseAngle,exp_add,←ofReal_exp]
      · have hP:0<r*(3-3*t):=mul_pos hr (by linarith)
        rw[show W t=(3*r*(1-t):ℝ)+(2*Real.pi*B:ℝ)*I from actual_characteristic_log_end A B r (by linarith),
          capLoop,if_neg he,if_neg he']
        simp only[completedRay,extendLanding,if_pos hP,physicalStrip_eq_angle_ray,exp_add,←ofReal_exp]
        change globalChi d hd c ((Real.exp (3*r*(1-t)):ℂ)*phaseAngle B)=
          globalChi d hd c ((Real.exp (r*(3-3*t)):ℂ)*phaseAngle B)
        congr 3 <;> ring

/-- The L_{A,B} appearing in actual_raw_gap_full_return_word is
the same ordered high-base conjugate of the low characteristic
cap, without erasing either exterior arm. -/
theorem actual_high_characteristic_loop_conjugate_low {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∉positivePostcritical d c)
    {H A₀ A B r:ℝ}(hH:0<H)(hr:0<r)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a):
    let R:=highPhysicalArm hd c a H A₀ A
    let S:=highPhysicalArm hd c a H A₀ B
    let J:=fun t:ℝ=>capLoop hd c A B r a (3*t)
    Lnd (positivePostcritical d c)ᶜ (join S (reversePath R))
      (join (join R J) (reversePath R)):=by
  intro R S J
  let O:=(positivePostcritical d c)ᶜ
  let p:=directPhysicalStrip hd c (H,A₀)
  have hR:FullPath O p a R:=actual_safe_high_arm_full hd hc hH hA ha
  have hS:FullPath O p a S:=actual_safe_high_arm_full hd hc hH hB ha
  have hC:=actual_high_arms_relative_cap hd hc ha hH (A₀:=A₀) hA hB
  have hJ:=hC.trans (actual_rank_cap_class_characteristic_low hd hc ha hr hA hB)
  have hL:=hR.refl_class.cat hJ (by rw[hR.2.2.2,join_zero,hR.reverse.2.2.1])
  have hCancel:=actual_reference_arm_cancel hR hS.asLanded
  have h:=hCancel.symm.trans hL
  exact h.cat hR.reverse.refl_class (hS.2.2.2.trans hR.reverse.2.2.1.symm)

end GeneralMultibrot.ActualNormalizedFilledEnd
