/- Actual continuous homotopy from a genuine invariant
exterior access to the normalized straight ray, over the
ENTIRE compact cone of logarithmic directions. This handles the
landing endpoint without assuming a locally connected Julia set.
The positive-height endpoint runs along the literal equipotential
arc, so its class can be retained in the outer cap. -/
module
public import GeneralMultibrot.ActualB13UniformAngularLanding
public import GeneralMultibrot.ActualB13InvariantLogCone
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingAccessibility
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

/-- The interpolation is in the real logarithmic half-plane.
Its height remains exactly the original positive Green height. -/
def coneLogInterpolation (W:ℝ → ℂ)(s t:ℝ):ℂ:=
  ((1-s:ℝ):ℂ)*W t+(s:ℂ)*((W t).re:ℂ)

theorem coneLogInterpolation_re (W:ℝ → ℂ)(s t:ℝ):
    (coneLogInterpolation W s t).re=(W t).re:=by
  simp only[coneLogInterpolation,Complex.add_re,Complex.re_ofReal_mul,ofReal_re]
  ring

theorem actual_exterior_log_cone_homotopy {d:ℕ}(hd:2≤d){c u x:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x))
    {a C:ℝ}(ha:0<a)(hC:0≤C){W:ℝ → ℂ}
    (hW:ContinuousOn W (Ioc 0 a))(hLim:Tendsto W (𝓝[>]0) (𝓝 0))
    (hCone:∀t∈Ioc 0 a,0<(W t).re∧‖W t‖≤C*(W t).re):
    let H:=fun q:ℝ×ℝ=>if q.2=0 then x else
      globalChi d hd c (exp (coneLogInterpolation W q.1 q.2)*u)
    ContinuousOn H (Icc 0 1×ˢ Icc 0 a)∧
      (∀s∈Icc (0:ℝ) 1,H (s,0)=x)∧
      (∀s∈Icc (0:ℝ) 1,∀t∈Ioc (0:ℝ) a,greenPotential d c (H (s,t))=(W t).re∧
        H (s,t)∉positivePostcritical d c)∧
      (∀t∈Ioc (0:ℝ) a,H (0,t)=globalChi d hd c (exp (W t)*u)∧
        H (1,t)=rayPt (fun p=>globalChi d hd p.1 p.2) c u (W t).re):=by
  intro H
  let U:=Icc (0:ℝ) 1×ˢIcc 0 a
  let Upos:=Icc (0:ℝ) 1×ˢIoc 0 a
  let V:=fun q:ℝ×ℝ=>coneLogInterpolation W q.1 q.2
  let R:=fun q:ℝ×ℝ=>globalChi d hd c (exp (V q)*u)
  have hVre(s t:ℝ):(V (s,t)).re=(W t).re:=coneLogInterpolation_re W s t
  let D:=max C 1
  have hD:0≤D:=zero_le_one.trans (le_max_right _ _)
  have hVnorm(s:ℝ)(hs:s∈Icc 0 1)(t:ℝ)(ht:t∈Ioc 0 a):‖V (s,t)‖≤D*(W t).re:=by
    have hp:0<(W t).re:=(hCone t ht).1
    calc
      ‖V (s,t)‖≤‖((1-s:ℝ):ℂ)*W t‖+‖(s:ℂ)*((W t).re:ℂ)‖:=norm_add_le _ _
      _=(1-s)*‖W t‖+s*(W t).re:=by
        rw[norm_mul,norm_mul,norm_real,norm_real,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hs.2),
          Real.norm_of_nonneg hs.1,Real.norm_of_nonneg hp.le]
      _≤(1-s)*(D*(W t).re)+s*(D*(W t).re):=by
        exact add_le_add
          (mul_le_mul_of_nonneg_left ((hCone t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) (sub_nonneg.2 hs.2))
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le (le_max_right _ _)) hs.1)
      _=D*(W t).re:=by ring
  let K:Set ℂ:={z:ℂ|z.re=1∧‖z‖≤D}
  have hK:IsCompact K:=(isCompact_closedBall (0:ℂ) D).of_isClosed_subset
    ((isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz=>mem_closedBall_zero_iff.2 hz.2)
  have hKR:K⊆{z:ℂ|0<z.re}:=by intro z hz;change 0<z.re;rw[hz.1];norm_num
  have hUniform:=actual_angular_landing_uniform_compact hd hc hu hLand hK hKR
  have hWc:ContinuousOn (fun q:ℝ×ℝ=>W q.2) Upos:=hW.comp continuous_snd.continuousOn (fun _ h=>h.2)
  have hV:ContinuousOn V Upos:=by
    exact ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul hWc).add
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul
        (continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hWc)))
  have hDom(q:ℝ×ℝ)(hq:q∈Upos):(c,exp (V q)*u)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖exp (V q)*u‖
    rw[greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,hu,mul_one,norm_exp,
      Real.one_lt_exp_iff]
    exact hVre q.1 q.2 ▸ (hCone q.2 hq.2).1
  have hRc:ContinuousOn R Upos:=(globalChart d hd).chi_cont.comp
    (continuousOn_const.prodMk ((continuous_exp.comp_continuousOn hV).mul continuousOn_const)) hDom
  have hEq(q:ℝ×ℝ)(hq:q∈Upos):H q=R q:=if_neg (ne_of_gt hq.2.1)
  have hHC:ContinuousOn H Upos:=hRc.congr hEq
  have hCont:ContinuousOn H U:=by
    intro q hq
    by_cases h:q.2=0
    · have e:H q=x:=if_pos h
      rw[ContinuousWithinAt,e]
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hEu:=Metric.tendstoUniformlyOn_iff.1 hUniform ε hε
      obtain ⟨η,hη,hNear⟩:=mem_nhdsGT_iff_exists_Ioc_subset.1 hEu
      have hWt:=Complex.continuous_re.continuousAt.tendsto.comp hLim
      have hWt':Tendsto (fun t:ℝ=>(W t).re) (𝓝[>]0) (𝓝 0):=by simpa only[Function.comp_def,Complex.zero_re] using hWt
      obtain ⟨r,hr,hR⟩:=mem_nhdsGT_iff_exists_Ioc_subset.1 (hWt'.eventually (Iio_mem_nhds hη))
      have hSnd:Tendsto Prod.snd (𝓝[U] q) (𝓝 (0:ℝ)):=by
        rw[←h]
        exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards[self_mem_nhdsWithin,hSnd.eventually (Iio_mem_nhds hr)] with z hz hzR
      by_cases hz0:z.2=0
      · simp[H,hz0,hε]
      · have hzP:0<z.2:=lt_of_le_of_ne hz.2.1 (Ne.symm hz0)
        have hzU:z∈Upos:=⟨hz.1,hzP,hz.2.2⟩
        let t:ℝ:=(W z.2).re
        have ht:0<t:=(hCone z.2 hzU.2).1
        have htη:t≤η:=(show t<η from hR ⟨hzP,hzR.le⟩).le
        let w:=V z/(t:ℂ)
        have hwN:‖w‖≤D:=by
          dsimp[w]
          rw[norm_div,norm_real,Real.norm_of_nonneg ht.le]
          exact (div_le_iff₀ ht).2 (hVnorm z.1 hz.1 z.2 hzU.2)
        have hwR:w.re=1:=by
          rw[show w=((t:ℂ)⁻¹)*V z by dsimp[w];ring,←ofReal_inv,re_ofReal_mul,hVre]
          exact inv_mul_cancel₀ ht.ne'
        have hw:w∈K:=⟨hwR,hwN⟩
        have hMul:(t:ℂ)*w=V z:=by dsimp[w];field_simp [show (t:ℂ)≠0 by exact_mod_cast ht.ne']
        have hEval:=hNear ⟨ht,htη⟩ w hw
        rw[hMul] at hEval
        simpa only[hEq z hzU,R,dist_comm] using hEval
    · have hp:0<q.2:=lt_of_le_of_ne hq.2.1 (Ne.symm h)
      have hq':q∈Upos:=⟨hq.1,hp,hq.2.2⟩
      have h:=hHC q hq'
      have he:Upos=U∩{z:ℝ×ℝ|0<z.2}:=by
        ext z;constructor
        · intro hz;exact ⟨⟨hz.1,hz.2.1.le,hz.2.2⟩,hz.2.1⟩
        · rintro ⟨hz,hp⟩;exact ⟨hz.1,hp,hz.2.2⟩
      have hN:{z:ℝ×ℝ|0<z.2}∈𝓝 q:=(isOpen_lt continuous_const continuous_snd).mem_nhds hp
      rw[ContinuousWithinAt,he,nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)] at h
      exact h
  refine ⟨hCont,fun _ _=>if_pos rfl,?_,?_⟩
  · intro s hs t ht
    have he:H (s,t)=R (s,t):=hEq (s,t) ⟨hs,ht⟩
    have hG:= (globalChart d hd).phi_norm _ ((globalChart d hd).chi_maps _ (hDom (s,t) ⟨hs,ht⟩))
    have hPhi:=(globalChart d hd).phi_chi _ (hDom (s,t) ⟨hs,ht⟩)
    change ‖globalPhi d hd c (R (s,t))‖=Real.exp (greenPotential d c (R (s,t))) at hG
    change globalPhi d hd c (R (s,t))=exp (V (s,t))*u at hPhi
    rw[hPhi,norm_mul,hu,mul_one,norm_exp,Real.exp_eq_exp,hVre] at hG
    have hG':greenPotential d c (H (s,t))=(W t).re:=by rw[he];exact hG.symm
    exact ⟨hG',fun hBad=>((hCone t ht).1).ne' (hG'.symm.trans
      (greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc hBad)))⟩
  · intro t ht
    constructor
    · rw[hEq (0,t) ⟨⟨le_rfl,zero_le_one⟩,ht⟩]
      simp[R,V,coneLogInterpolation]
    · rw[hEq (1,t) ⟨⟨zero_le_one,le_rfl⟩,ht⟩]
      simp only[R,V,coneLogInterpolation,sub_self,ofReal_zero,zero_mul,ofReal_one,one_mul,zero_add,←ofReal_exp]
      rw[rayPt]

end GeneralMultibrot.ActualNormalizedFilledEnd
