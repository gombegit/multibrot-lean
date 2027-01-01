/- Actual exterior high arms based at one common lifted mark
have their relative proper class equal to the genuine physical
rank cap. The real angles are literal, including any chosen
integer turns. No extra winding or LC premise enters. -/
module
public import GeneralMultibrot.ActualB13FullExteriorLogPathClass
public import GeneralMultibrot.ActualB13HybridCapTrueClass
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
@[expose] public section
noncomputable section
open Set Topology Filter Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1

def highLogArm (H A₀ A:ℝ)(t:ℝ):ℂ:=
  (H*min 1 (2*(1-t)):ℝ)+(2*Real.pi*(A₀+(A-A₀)*min 1 (2*t)):ℝ)*I

def highPhysicalArm {d:ℕ}(hd:2≤d)(c x:ℂ)(H A₀ A:ℝ)(t:ℝ):ℂ:=
  if t=1 then x else globalChi d hd c (exp (highLogArm H A₀ A t))

theorem actual_highLogArm_continuous (H A₀ A:ℝ):Continuous (highLogArm H A₀ A):=by
  unfold highLogArm
  fun_prop

theorem actual_highLogArm_zero (H A₀ A:ℝ):
    highLogArm H A₀ A 0=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I:=by
  norm_num[highLogArm]

theorem actual_highLogArm_one (H A₀ A:ℝ):
    highLogArm H A₀ A 1=(2*Real.pi*A:ℝ)*I:=by
  simp only[highLogArm,sub_self,mul_zero,min_eq_right (show (0:ℝ)≤1 by norm_num),ofReal_zero,zero_add]
  norm_num

theorem actual_highLogArm_pos {H A₀ A t:ℝ}(hH:0<H)(ht:t<1):
    0<(highLogArm H A₀ A t).re:=by
  have h:0<min (1:ℝ) (2*(1-t)):=lt_min zero_lt_one (by linarith)
  simpa[highLogArm,add_re,mul_re] using mul_pos hH h

theorem actual_highLogArm_tail (H A₀ A:ℝ){t:ℝ}(ht:1/2≤t):
    highLogArm H A₀ A t=(2*H*(1-t):ℝ)+(2*Real.pi*A:ℝ)*I:=by
  have h1:2*(1-t)≤1:=by linarith
  have h2:1≤2*t:=by linarith
  simp only[highLogArm,min_eq_right h1,min_eq_left h2,mul_one]
  congr 1 <;> push_cast <;> ring

theorem actual_high_arms_relative_cap {d:ℕ}(hd:2≤d){c x y:ℂ}(hc:c∈multibrotSet d)
    (hx:x∉positivePostcritical d c){H A₀ A B:ℝ}(hH:0<H)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c y):
    Lnd (positivePostcritical d c)ᶜ
      (ActualB13LandedPathClass.join (reversePath (highPhysicalArm hd c x H A₀ A)) (highPhysicalArm hd c y H A₀ B))
      (directPhysicalRankCap hd c x y A B 1):=by
  let P:=highLogArm H A₀ A
  let Q:=highLogArm H A₀ B
  let G:=ActualB13LandedPathClass.join (reversePath P) Q
  let W:=rankCapLog A B
  let a:ℂ:=(2*Real.pi*A:ℝ)*I
  let b:ℂ:=(2*Real.pi*B:ℝ)*I
  have ha:a.re=0:=by simp[a,mul_re]
  have hb:b.re=0:=by simp[b,mul_re]
  have hPc:Continuous P:=actual_highLogArm_continuous H A₀ A
  have hQc:Continuous Q:=actual_highLogArm_continuous H A₀ B
  have hCommon:P 0=Q 0:=by dsimp[P,Q];rw[actual_highLogArm_zero,actual_highLogArm_zero]
  have hGc:ContinuousOn G I₁:=by
    have hUnion:I₁=Icc 0 (1/2)∪Icc (1/2) 1:=by rw[Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw[hUnion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (hPc.comp (show Continuous (fun t:ℝ=>1-2*t) by fun_prop)).continuousOn.congr ?_
      intro t ht
      simp only[G,ActualB13LandedPathClass.join,if_pos ht.2,reversePath,Function.comp_def]
    · refine (hQc.comp (show Continuous (fun t:ℝ=>2*t-1) by fun_prop)).continuousOn.congr ?_
      intro t ht
      rcases ht.1.eq_or_lt with he|he
      · rw[←he]
        norm_num[G,ActualB13LandedPathClass.join,reversePath,Function.comp_def,hCommon]
      · simp only[G,ActualB13LandedPathClass.join,if_neg (not_le.2 he),Function.comp_def]
  have hG0:G 0=a:=by simpa[G,ActualB13LandedPathClass.join,reversePath,P,a] using actual_highLogArm_one H A₀ A
  have hG1:G 1=b:=by rw[show G 1=Q 1 from join_one _ _];exact actual_highLogArm_one H A₀ B
  have hWc:Continuous W:=by
    change Continuous (fun t:ℝ=>rankCapLog A B t)
    unfold rankCapLog directCapAngle directCapPotential
    fun_prop
  have hW0:W 0=a:=by
    dsimp[W,rankCapLog,a]
    rw[(directCap_beg A B (s:=0) (by norm_num)).1,(directCap_beg A B (s:=0) (by norm_num)).2]
    simp
  have hW1:W 1=b:=by
    dsimp[W,rankCapLog,b]
    rw[(directCap_end A B (s:=1) (by norm_num)).1,(directCap_end A B (s:=1) (by norm_num)).2]
    simp
  have hGpos:∀t∈Ioo (0:ℝ) 1,0<(G t).re∧0<(W t).re:=by
    intro t ht
    constructor
    · by_cases h:t≤1/2
      · simp only[G,ActualB13LandedPathClass.join,if_pos h,reversePath,P]
        exact actual_highLogArm_pos hH (by linarith[ht.1])
      · simp only[G,ActualB13LandedPathClass.join,if_neg h,Q]
        exact actual_highLogArm_pos hH (by linarith[ht.2])
    · simpa[W,rankCapLog,add_re,mul_re] using (directCapPotential_mem ht).1
  have hCone0:∀ᶠ t in 𝓝[>] (0:ℝ),‖G t-a‖≤1*(G t).re∧‖W t-a‖≤1*(W t).re:=by
    have ht:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (1/4):=Ioo_mem_nhdsGT (by norm_num)
    filter_upwards[ht] with t ht
    have ht1:t<1/2:=ht.2.trans (by norm_num)
    have ht2:t<1/3:=ht.2.trans (by norm_num)
    have hEq:G t=(4*H*t:ℝ)+a:=by
      simp only[G,ActualB13LandedPathClass.join,if_pos ht1.le,reversePath,P,actual_highLogArm_tail H A₀ A (show 1/2≤1-2*t by linarith[ht.2]),a]
      push_cast
      ring
    have hEq':W t=(t:ℂ)+a:=by simp only[W,rankCapLog,a,(directCap_beg A B ht2.le).1,(directCap_beg A B ht2.le).2]
    constructor
    · rw[hEq,add_sub_cancel_right,add_re,ha,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) ht.1.le),one_mul]
    · rw[hEq',add_sub_cancel_right,add_re,ha,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg ht.1.le,one_mul]
  have hCone1:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-b‖≤1*(G t).re∧‖W t-b‖≤1*(W t).re:=by
    have ht:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (3/4) 1:=Ioo_mem_nhdsLT (by norm_num)
    filter_upwards[ht] with t ht
    have ht1:1/2<t:=(by norm_num: (1:ℝ)/2<3/4).trans ht.1
    have ht2:2/3<t:=(by norm_num: (2:ℝ)/3<3/4).trans ht.1
    have hEq:G t=(4*H*(1-t):ℝ)+b:=by
      simp only[G,ActualB13LandedPathClass.join,if_neg (not_le.2 ht1),Q,actual_highLogArm_tail H A₀ B (show 1/2≤2*t-1 by linarith[ht.1]),b]
      push_cast
      ring
    have hEq':W t=((1-t:ℝ):ℂ)+b:=by simp only[W,rankCapLog,b,(directCap_end A B ht2.le).1,(directCap_end A B ht2.le).2]
    constructor
    · rw[hEq,add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ht.2.le)),one_mul]
    · rw[hEq',add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),one_mul]
  have Hc:=actual_full_landed_exterior_log_class hd hc hx ha hb hA hB hGc hWc.continuousOn hG0 hW0 hG1 hW1
    hGpos zero_le_one zero_le_one hCone0 hCone1
  refine Hc.congr ?_ ?_
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|h0
    · norm_num[completedExteriorLogPath,ActualB13LandedPathClass.join,reversePath,highPhysicalArm]
    rcases ht.2.eq_or_lt with rfl|h1
    · norm_num[completedExteriorLogPath,ActualB13LandedPathClass.join,reversePath,highPhysicalArm]
    by_cases he:t≤1/2
    · have hn:1-2*t≠1:=by linarith
      simp only[completedExteriorLogPath,h0.ne',h1.ne,ite_false,ActualB13LandedPathClass.join,if_pos he,reversePath,G,P,highPhysicalArm,hn]
    · have hn:2*t-1≠1:=by linarith
      simp only[completedExteriorLogPath,h0.ne',h1.ne,ite_false,ActualB13LandedPathClass.join,if_neg he,G,Q,highPhysicalArm,hn]
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|h0
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    rcases ht.2.eq_or_lt with rfl|h1
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    simp only[completedExteriorLogPath,directPhysicalRankCap,h0.ne',h1.ne,ite_false,one_mul]
    dsimp[W,rankCapLog,directPhysicalStrip,rayPt,phaseAngle]
    rw[exp_add,←ofReal_exp]

end GeneralMultibrot.ActualNormalizedFilledEnd
