/- Proper landed access classes determine their true peripheral
based meridian. The full homotopy is compact, so all sufficiently
late truncated endpoints share ONE mark-free punctured ball.
Conjugating circles are varied continuously through the actual
homotopy. This is not a claim that winding classifies multiple
punctures. -/
module
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

def joinedSquare (A B:ℝ×ℝ→ℂ)(z:ℝ×ℝ):ℂ:=
  if z.2≤1/2 then A (z.1,2*z.2) else B (z.1,2*z.2-1)

theorem joinedSquare_continuous {A B:ℝ×ℝ→ℂ}
    (hA:ContinuousOn A (I₁×ˢI₁))(hB:ContinuousOn B (I₁×ˢI₁))
    (hAB:∀s∈I₁,A (s,1)=B (s,0)):
    ContinuousOn (joinedSquare A B) (I₁×ˢI₁):=by
  have hSplit:I₁×ˢI₁=(I₁×ˢIcc 0 (1/2))∪(I₁×ˢIcc (1/2) 1):=by
    rw[←prod_union,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw[hSplit]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · have hm:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2)) (I₁×ˢIcc (0:ℝ) (1/2)) (I₁×ˢI₁):=by
      intro z hz
      exact ⟨hz.1,by linarith[hz.2.1],by linarith[hz.2.2]⟩
    have hc:ContinuousOn (fun z:ℝ×ℝ=>A (z.1,2*z.2)) (I₁×ˢIcc (0:ℝ) (1/2)):=
      hA.comp (by fun_prop) hm
    refine hc.congr ?_
    intro z hz
    exact if_pos hz.2.2
  · have hm:MapsTo (fun z:ℝ×ℝ=>(z.1,2*z.2-1)) (I₁×ˢIcc (1/2:ℝ) 1) (I₁×ˢI₁):=by
      intro z hz
      exact ⟨hz.1,by linarith[hz.2.1],by linarith[hz.2.2]⟩
    have hc:ContinuousOn (fun z:ℝ×ℝ=>B (z.1,2*z.2-1)) (I₁×ˢIcc (1/2:ℝ) 1):=
      hB.comp (by fun_prop) hm
    refine hc.congr ?_
    intro z hz
    by_cases he:z.2=1/2
    · simp only[joinedSquare,he,if_pos le_rfl]
      norm_num
      exact hAB _ hz.1
    · exact if_neg (not_le.2 (lt_of_le_of_ne hz.2.1 (Ne.symm he)))

theorem joinedSquare_maps {O:Set ℂ}{A B:ℝ×ℝ→ℂ}
    (hA:MapsTo A (I₁×ˢI₁) O)(hB:MapsTo B (I₁×ˢI₁) O):
    MapsTo (joinedSquare A B) (I₁×ˢI₁) O:=by
  intro z hz
  by_cases he:z.2≤1/2
  · simp only[joinedSquare,if_pos he]
    exact hA ⟨hz.1,⟨by linarith[hz.2.1],by linarith⟩⟩
  · simp only[joinedSquare,if_neg he]
    exact hB ⟨hz.1,⟨by linarith,by linarith[hz.2.2]⟩⟩

def accessMeridian (q:ℂ)(g:ℝ→ℂ)(u:ℝ):ℝ→ℂ:=
  ActualB13LandedPathClass.join (fun t=>g (u*t)) (ActualB13LandedPathClass.join (fun t=>q+(g u-q)*exp ((t:ℂ)*(2*π*I)))
    (fun t=>g (u*(1-t))))

theorem actual_landed_access_meridian_class {O:Set ℂ}{g h:ℝ→ℂ}{q:ℂ}
    (S:Lnd O g h)(hq:g 1=q)(hqOff:q∉O)
    {ε:ℝ}(hε:0<ε)(hBall:ball q ε\{q}⊆O):
    ∃u₀:ℝ,0<u₀∧u₀<1∧∀u∈Icc u₀ 1,u<1→
      Lnd O (accessMeridian q g u) (accessMeridian q h u):=by
  obtain ⟨A,hAc,hAm,hAe,hAf⟩:=S
  have hUC:UniformContinuousOn A (I₁×ˢI₁):=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hAc
  obtain ⟨δ,hδ,hClose⟩:=Metric.uniformContinuousOn_iff.1 hUC ε hε
  let u₀:=1-min (δ/2) (1/2)
  have hPos:0<u₀:=by dsimp[u₀];linarith[min_le_right (δ/2) (1/2)]
  have hLt:u₀<1:=by dsimp[u₀];linarith[lt_min (half_pos hδ) (show (0:ℝ)<1/2 by norm_num)]
  refine ⟨u₀,hPos,hLt,?_⟩
  intro u hu hu1
  have hu0:0<u:=hPos.trans_le hu.1
  have hAclose(s:ℝ)(hs:s∈I₁):A (s,u)∈ball q ε :=by
    have he:dist (s,u) (s,1)<δ:=by
      rw[dist_prod_same_left,Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hu.2)]
      dsimp[u₀] at hu
      linarith[min_le_left (δ/2) (1/2),hu.1]
    have h:=hClose (s,u) ⟨hs,hu0.le,hu.2⟩ (s,1) ⟨hs,by norm_num⟩ he
    rw[(hAf s hs).2,hq] at h
    exact h
  have hNe(s:ℝ)(hs:s∈I₁):A (s,u)≠q:=fun he=>hqOff (he ▸ hAm ⟨hs,hu0.le,hu1⟩)
  let P:ℝ×ℝ→ℂ:=fun z=>A (z.1,u*z.2)
  let C:ℝ×ℝ→ℂ:=fun z=>q+(A (z.1,u)-q)*exp ((z.2:ℂ)*(2*π*I))
  let R:ℝ×ℝ→ℂ:=fun z=>A (z.1,u*(1-z.2))
  have hPM:MapsTo (fun z:ℝ×ℝ=>(z.1,u*z.2)) (I₁×ˢI₁) (I₁×ˢI₁):=by
    intro z hz
    exact ⟨hz.1,mul_nonneg hu0.le hz.2.1,by nlinarith[mul_le_mul_of_nonneg_left hz.2.2 hu0.le,hu.2]⟩
  have hRM:MapsTo (fun z:ℝ×ℝ=>(z.1,u*(1-z.2))) (I₁×ˢI₁) (I₁×ˢI₁):=by
    intro z hz
    exact ⟨hz.1,mul_nonneg hu0.le (sub_nonneg.2 hz.2.2),
      by nlinarith[mul_le_mul_of_nonneg_left (show 1-z.2≤1 by linarith[hz.2.1]) hu0.le,hu.2]⟩
  have hPc:ContinuousOn P (I₁×ˢI₁):=hAc.comp (by fun_prop) hPM
  have hRc:ContinuousOn R (I₁×ˢI₁):=hAc.comp (by fun_prop) hRM
  have hCc:ContinuousOn C (I₁×ˢI₁):=by
    have hh:ContinuousOn (fun z:ℝ×ℝ=>A (z.1,u)) (I₁×ˢI₁):=
      hAc.comp (by fun_prop) (fun z hz=>⟨hz.1,hu0.le,hu.2⟩)
    exact continuousOn_const.add ((hh.sub continuousOn_const).mul (by fun_prop))
  have hPO:MapsTo P (I₁×ˢI₁) O:=fun z hz=>hAm ⟨hz.1,
    (hPM hz).2.1, (mul_le_mul_of_nonneg_left hz.2.2 hu0.le).trans_lt (by simpa only[mul_one] using hu1)⟩
  have hRO:MapsTo R (I₁×ˢI₁) O:=fun z hz=>hAm ⟨hz.1,
    (hRM hz).2.1,(mul_le_mul_of_nonneg_left (show 1-z.2≤1 by linarith[hz.2.1]) hu0.le).trans_lt (by simpa only[mul_one] using hu1)⟩
  have hCO:MapsTo C (I₁×ˢI₁) O:=by
    intro z hz
    apply hBall
    refine ⟨?_,?_⟩
    · rw[mem_ball,dist_eq_norm]
      have e:C z-q=(A (z.1,u)-q)*exp ((z.2:ℂ)*(2*π*I)):=by dsimp[C];ring
      rw[e,norm_mul,norm_exp]
      simpa[Complex.mul_re,Complex.mul_im,mem_ball,dist_eq_norm] using hAclose _ hz.1
    · change C z≠q
      intro he
      have e:(A (z.1,u)-q)*exp ((z.2:ℂ)*(2*π*I))=0:=by dsimp[C] at he;linear_combination he
      exact mul_ne_zero (sub_ne_zero.2 (hNe _ hz.1)) (exp_ne_zero _) e
  have hPC(s:ℝ)(hs:s∈I₁):P (s,1)=C (s,0):=by simp[P,C]
  have hCR(s:ℝ)(hs:s∈I₁):C (s,1)=R (s,0):=by simp[C,R,exp_two_pi_mul_I]
  let B:=joinedSquare P (joinedSquare C R)
  have hMid(s:ℝ)(hs:s∈I₁):P (s,1)=joinedSquare C R (s,0):=by simpa[joinedSquare] using hPC s hs
  refine ⟨B,joinedSquare_continuous hPc (joinedSquare_continuous hCc hRc hCR) hMid,
    (joinedSquare_maps hPO (joinedSquare_maps hCO hRO)).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    simp only[B,joinedSquare,accessMeridian,ActualB13LandedPathClass.join,P,C,R]
    by_cases he:t≤1/2
    · simp only[if_pos he]
      have hTime:u*(2*t)∈I₁:=⟨mul_nonneg hu0.le (by linarith[ht.1]),
        (mul_le_mul_of_nonneg_left (show 2*t≤1 by linarith) hu0.le).trans (by simpa only[mul_one] using hu.2)⟩
      exact hAe _ hTime
    · simp only[if_neg he]
      by_cases ht':2*t-1≤1/2
      · simp only[if_pos ht']
        have e:=hAe u ⟨hu0.le,hu.2⟩
        simp [e.1,e.2]
      · simp only[if_neg ht']
        have hTime:u*(1-(2*(2*t-1)-1))∈I₁:=
          ⟨mul_nonneg hu0.le (by linarith[ht.2]),
            (mul_le_mul_of_nonneg_left (show 1-(2*(2*t-1)-1)≤1 by linarith[lt_of_not_ge ht']) hu0.le).trans
              (by simpa only[mul_one] using hu.2)⟩
        exact hAe _ hTime
  · intro s hs
    norm_num [B,joinedSquare,accessMeridian,ActualB13LandedPathClass.join,P,R,(hAf s hs).1]

end GeneralMultibrot.ActualNormalizedFilledEnd
