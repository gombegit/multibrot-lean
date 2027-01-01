/- Actual uniform centered universal-cover injection on the base wire.
The outer radial points enter a compact positive cusp-height band;
inner radial points have an embedded hyperbolic disk by Lemma 6.5. -/
module
public import GeneralMultibrot.UnboundedActualCuspInjectivity
public import GeneralMultibrot.UnboundedActualFrameArmLength
public import GeneralMultibrot.UnboundedActualFrameInjectivity
public import GeneralMultibrot.UnboundedFrameAllPhaseSpacing
public import GeneralMultibrot.UnboundedPLYNetLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedActualArmCusp (tReal tReal_mem)
open GeneralMultibrot.UnboundedActualCuspPeriod
open GeneralMultibrot.UnboundedActualCuspCorrection (K)
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCuspInjectivity GeneralMultibrot.UnboundedActualFrameArmLength
open GeneralMultibrot.UnboundedActualFrameReturnControls GeneralMultibrot.UnboundedActualFrameInjectivity
open GeneralMultibrot.UnboundedFrameAllPhaseSpacing
open GeneralMultibrot.UnboundedPLYNetLoop (S₀)
namespace GeneralMultibrot.UnboundedActualBaseWireInj
set_option maxHeartbeats 2500000
variable [Deg:CuspDegree]

/-- Radial deficit changes by a bounded factor on a disk of fixed
hyperbolic radius. In particular, the quarter disk about a point
well inside D_a remains inside the larger D_{a/4}. -/
lemma mob_deficit_quarter {u v:ℂ} (hu:‖u‖<1) (hv:‖v‖<1/4):
    1-‖u‖≤4*(1-‖mob u v‖):=by
  have hv':‖v‖<1:=by linarith
  have hw:‖mob u v‖<1:=mem_ball1.1 (mapsTo_mob hu (mem_ball1.2 hv'))
  have hT:=dd_tri (a:=0) (b:=u) (c:=mob u v) (by simp) hu hw
  have he:dd u (mob u v)=dd 0 v:=by simpa only [mob_zero] using dd_mob_mob hu (by simp:‖(0:ℂ)‖<1) hv'
  rw [he] at hT
  have hE:Pick.E (mob u v)≤Pick.E u*Pick.E v:=by
    rw [←exp_dd_zero hw,←exp_dd_zero hu,←exp_dd_zero hv',←Real.exp_add]
    exact Real.exp_le_exp.2 hT
  have hV:Pick.E v≤2:=by rw [Pick.E,div_le_iff₀ (by linarith)];linarith
  have hE':Pick.E (mob u v)≤Pick.E u*2:=hE.trans (mul_le_mul_of_nonneg_left hV (Pick.E_pos hu).le)
  rw [Pick.E,Pick.E,mul_comm _ (2:ℝ),←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)] at hE'
  have hu0:=norm_nonneg u
  have hw0:=norm_nonneg (mob u v)
  have hh:1-‖u‖≤(1+‖mob u v‖)*(1-‖u‖):=by nlinarith [mul_nonneg hw0 (sub_nonneg.2 hu.le)]
  have hh':2*(1+‖u‖)*(1-‖mob u v‖)≤4*(1-‖mob u v‖):=by
    nlinarith [mul_nonneg (show 0≤1-‖u‖ by linarith) (show 0≤1-‖mob u v‖ by linarith)]
  linarith

/-- Exact relation of deficit to the true physical cusp height on
a Stolz cone: the height is comparable to y/(1−|u|). -/
lemma cusp_im_compare {η z:ℂ} {y B:ℝ} (hη:‖η‖=1) (hy:0<y) (hz:0<z.im) (hB:1≤B)
    (hcone:‖cay η y z-η‖≤B*(1-‖cay η y z‖)):
    y≤B^2*(1-‖cay η y z‖)*z.im ∧ z.im*(1-‖cay η y z‖)≤2*y:=by
  let u:=cay η y z
  let δ:=1-‖u‖
  let R:=‖η-u‖
  let W:=‖z+Complex.I*y‖
  obtain ⟨hW,hRW,hSq,hu⟩:=cay_add hη hy hz
  change 0<W at hW
  change R*W=2*y at hRW
  change (1-‖u‖^2)*W^2=4*y*z.im at hSq
  have hδ:0<δ:=by dsimp [δ];linarith
  have hR:0<R:=by
    rcases lt_or_ge 0 R with h|h
    · exact h
    · have h' : R=0:=le_antisymm h (norm_nonneg _)
      rw [h',zero_mul] at hRW
      linarith
  have hRlo:δ≤R:=by dsimp [δ,R];rw [←hη];exact norm_sub_norm_le _ _
  have hRhi:R≤B*δ:=by simpa [R,δ,u,norm_sub_rev] using hcone
  have hW':W=2*y/R:=by rw [eq_div_iff hR.ne'];nlinarith
  have hEq:z.im*R^2=y*(1-‖u‖^2):=by
    rw [hW'] at hSq
    field_simp [hR.ne'] at hSq
    linear_combination -(1/4:ℝ)*hSq
  have hRlo':δ^2≤R^2:=by gcongr
  have hRhi':R^2≤(B*δ)^2:=by gcongr
  have hSqlo:δ≤1-‖u‖^2:=by dsimp [δ];nlinarith [mul_nonneg (norm_nonneg u) (show 0≤1-‖u‖ by linarith)]
  have hSqhi:1-‖u‖^2≤2*δ:=by dsimp [δ];nlinarith
  change y≤B^2*δ*z.im∧z.im*δ≤2*y
  constructor
  · apply le_of_mul_le_mul_right ?_ hδ
    calc
      y*δ≤y*(1-‖u‖^2):=mul_le_mul_of_nonneg_left hSqlo hy.le
      _=z.im*R^2:=hEq.symm
      _≤z.im*(B*δ)^2:=mul_le_mul_of_nonneg_left hRhi' hz.le
      _=_:=by ring
  · apply le_of_mul_le_mul_right ?_ hδ
    calc
      (z.im*δ)*δ=z.im*δ^2:=by ring
      _≤z.im*R^2:=mul_le_mul_of_nonneg_left hRlo' hz.le
      _=y*(1-‖u‖^2):=hEq
      _≤y*(2*δ):=mul_le_mul_of_nonneg_left hSqhi hy.le
      _=_:=by ring

/-- Given the actual uniform frame, every point of its base wire
admits an embedded hyperbolic disk of fixed centered radius. The
actual phase period hypothesis is separately proved by the true
satellite contact and multiplier marking. -/
theorem actual_frame_base_wire_inj {C:ℝ} (hC:1≤C):
    ∃ Cb:ℝ,1≤Cb∧∀ (F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀ i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀ i,F.F i=G.H (idx F.n i))→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,∀ b∈S₀,∀ Q:ℂ→ℂ,Univ (centerMarks Deg.d c)ᶜ Q→
      Q 0=G.H (idx F.n i) b→InjOn Q (ball 0 (1/(4*Cb))):=by
  obtain ⟨C',hCC,hData⟩:=data_of_frame hC
  obtain ⟨C₈,hC₈,h68⟩:=lemma_6_8 (hC.trans hCC)
  obtain ⟨Kc,hKc,hCone⟩:=actual_frame_arm_cone (Deg:=Deg) hC
  obtain ⟨M,hM,hNorm⟩:=actual_frame_arm_radial_bound (Deg:=Deg) hC
  obtain ⟨A,k₀,hA,hInj⟩:=actual_uniform_frame_based_injectivity (Deg:=Deg) hC
  obtain ⟨T₀,hT₀,hTau0⟩:=uniform_frame_tau_zero (Deg:=Deg) hC
  let a:=max (4*A) (k₀:ℝ)
  have ha:1≤a:=by dsimp [a];exact (show 1≤4*A by linarith).trans (le_max_left _ _)
  have ha4:4*A≤a:=le_max_left _ _
  have hak:(k₀:ℝ)≤a:=le_max_right _ _
  let amin:=min (Real.log 2) (2*π/(C₈*Kc^2*a))
  let amax:=max (Real.log 2+2*π*(4*(T₀+1)+1)) (2*π*(2*C₈*Real.exp M))
  have hamin:0<amin:=lt_min (Real.log_pos one_lt_two) (by positivity)
  obtain ⟨r,hr,hr1,hCuspInj⟩:=actual_cusp_height_inj (b:=amax) hamin
  let Cb:=max 1 (1/(4*r))
  have hCb:1≤Cb:=le_max_left _ _
  have hCbR:1/(4*Cb)≤r:=by
    rw [div_le_iff₀ (by positivity)]
    have hh:1/(4*r)≤Cb:=le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hh
    nlinarith
  have hCb4:1/(4*Cb)≤1/4:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨Cb,hCb,?_⟩
  intro F c hc G T hS hPeriod hF hT hTau i b hb Q hQ hQ0
  have hQ':Univ ((F.S:Set ℂ)ᶜ) Q:=by rwa [hS]
  have hk:0<(F.k:ℝ):=by exact_mod_cast F.k_pos
  obtain ⟨D,P,hkD,hnm,hν,hν',hI,hη,hy,hτ,hx,hℓ⟩:=hData F
  have hyb:1/(C₈*F.k)≤F.y i∧F.y i≤C₈/F.k:=by simpa [hy,hkD] using (h68 D P).2.2 i
  have hYn:∀ w:ℂ,amin≤w.re→w.re≤amax→Q 0=F.pe i (exp (-w))→InjOn Q (ball 0 (1/(4*Cb))):=
    fun w hwa hwb hq=>(hCuspInj (F.S:Set ℂ) (F.w i) (F.pe i) F.S.finite_toSet F.n_ntriv (F.w_mem i) (F.pe_chart i)
      w hwa hwb Q hQ' hq).mono (ball_subset_ball hCbR)
  rcases hb with hb|⟨t,ht,rfl⟩
  · have hb1:‖b‖<1:=by rw [hb];norm_num
    let z:=F.ξ i*(b*exp (K*F.τ i b))
    have hz:z≠0:=mul_ne_zero (norm_ne_zero_iff.1 (by rw [F.ξ_norm];norm_num))
      (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hb];norm_num)) (exp_ne_zero _))
    let w:ℂ:= -log z
    have hR:Q 0=F.pe i (exp (-w)):=by rw [hQ0,←hF i,Frame.actual_internal_cusp_relation F i b (mem_ball1.2 hb1)];simp [w,z,exp_log hz]
    have hRe:w.re=Real.log 2+2*π*(F.τ i b).im:=by
      dsimp [w,z];rw [log_re,norm_mul,F.ξ_norm,one_mul,norm_mul,hb,norm_exp,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_div (by norm_num) (by norm_num)]
      simp [K,Complex.mul_re,Complex.mul_im] <;> ring
    have hPos:(F.τ i b).im≥0:=F.τ_im i b (mem_ball1.2 hb1)
    have hBτ:=CuspData.harnack_im (F.τ_diff i) (fun z hz=>F.τ_im i z (mem_ball1.2 hz)) one_pos (u:=b) (v:=0) hb1 (by simp)
    rw [show ‖UnboundedCenterPick.φ 0 b‖=1/2 by simpa [UnboundedCenterPick.φ] using hb] at hBτ
    have hτb:(F.τ i b).im≤4*(T₀+1)+1:=(im_le_norm _).trans (by nlinarith [hTau0 F i])
    apply hYn w _ _ hR
    · dsimp [amin];rw [hRe];exact (min_le_left _ _).trans (by nlinarith [mul_nonneg Real.pi_pos.le hPos])
    · dsimp [amax];rw [hRe];exact (by gcongr : Real.log 2+2*π*(F.τ i b).im≤Real.log 2+2*π*(4*(T₀+1)+1)).trans (le_max_left _ _)
  · have ht0:0<t:=by linarith [ht.1]
    let s:ℝ:=-Real.log t
    have hs0:0≤s:=by dsimp [s];exact neg_nonneg.2 (Real.log_nonpos ht0.le ht.2)
    have hsL:s≤Real.log 2:=by
      have h:=Real.log_le_log (by norm_num:0<(1/2:ℝ)) ht.1
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      dsimp [s];simpa using neg_le_neg h
    let u:ℂ:=(T i).A s
    have hu:‖u‖<1:=(hT i).A_maps _ (by change 0≤(s:ℂ).re;simpa using hs0)
    have he:exp (-(s:ℂ))=(t:ℂ):=by
      dsimp [s];rw [ofReal_neg,neg_neg,←ofReal_exp,Real.exp_log ht0]
    have hQu:Q 0=F.P i u:=by rw [hQ0,←he];exact ((hT i).A_eq _ (by change 0≤(s:ℂ).re;simpa using hs0)).symm
    by_cases hDeep:k₀≤F.k ∧ a/(F.k:ℝ)≤1-‖u‖
    · have hI:InjOn (F.P i) {v|‖v‖≤1-A/F.k}:=(hInj F hDeep.1 c hc hS hPeriod G T hT hTau A le_rfl).1 i
      have hMo:MapsTo (mob u) (ball (0:ℂ) (1/4)) {v|‖v‖≤1-A/F.k}:=by
        intro v hv
        have hh:=mob_deficit_quarter hu (mem_ball_zero_iff.1 hv)
        change ‖mob u v‖≤1-A/F.k
        have h1:4*A/(F.k:ℝ)≤a/F.k:=div_le_div_of_nonneg_right ha4 hk.le
        rw [mul_div_assoc] at h1
        linarith [hDeep.2]
      have hMobI:InjOn (fun v=>F.P i (mob u v)) (ball 0 (1/4)):=by
        intro v hv v' hv' hh
        have he:=hI (hMo hv) (hMo hv') hh
        have hv1:‖v‖<1:=(mem_ball_zero_iff.1 hv).trans (by norm_num)
        have hv1':‖v'‖<1:=(mem_ball_zero_iff.1 hv').trans (by norm_num)
        rw [←mob_mob_neg hu hv1,←mob_mob_neg hu hv1',he]
      exact (inj_transfer (univ_mob (F.P_univ i) hu) hQ' (by simpa only [mob_zero] using hQu.symm) (by norm_num) hMobI).mono (ball_subset_ball hCb4)
    · have hδ:1-‖u‖≤a/F.k:=by
        by_contra! h
        apply hDeep
        refine ⟨?_,h.le⟩
        have h1:a<(F.k:ℝ):=by rw [div_lt_iff₀ hk] at h;nlinarith [mul_nonneg (norm_nonneg u) hk.le]
        exact_mod_cast (hak.trans h1.le)
      have hdist:=hNorm F c hc G T hS hT hTau i s ⟨hs0,hsL⟩
      have hE:Pick.E u≤(F.k:ℝ)*Real.exp M:=by
        rw [←exp_dd_zero hu,←Real.exp_log hk,←Real.exp_add]
        exact Real.exp_le_exp.2 hdist
      have hδlo:1/(F.k*Real.exp M)≤1-‖u‖:=by
        rw [Pick.E,div_le_iff₀ (by linarith)] at hE
        rw [div_le_iff₀ (by positivity)]
        linarith [norm_nonneg u]
      have hCone':‖u-F.η i‖≤Kc*(1-‖u‖):=hCone F c G T hT hTau i s hs0
      have hEx:∃ z:ℂ,0<z.im∧u=cay (F.η i) (F.y i) z:=by
        rcases hs0.eq_or_lt with hs|hs
        · refine ⟨Complex.I*(F.y i:ℂ),by simpa using F.y_pos i,?_⟩
          dsimp [u];rw [←hs,ofReal_zero,(hT i).A_zero];simp [cay]
        · let z:=Complex.I*(s/(2*π):ℝ)+F.τ i (tReal (s/(2*π)))
          have hz:0<z.im:=by
            have hh:=F.τ_im i _ (tReal_mem (show 0<s/(2*π) by positivity))
            simp only [z,add_im,mul_im,I_re,I_im,zero_mul,one_mul,zero_add,ofReal_re];linarith [show 0<s/(2*π) by positivity]
          refine ⟨z,hz,?_⟩
          rw [show u=(T i).A s from rfl,frame_arm_real F G T hT hTau i hs]
          rfl
      obtain ⟨z,hz,huEq⟩:=hEx
      have hcmp:=cusp_im_compare (F.η_norm i) (F.y_pos i) hz hKc (by rwa [huEq] at hCone')
      rw [←huEq] at hcmp
      have hzlo:1/(C₈*Kc^2*a)≤z.im:=by
        rw [div_le_iff₀ (by positivity)]
        have hh:=mul_le_mul_of_nonneg_left hδ (show 0≤Kc^2*z.im by positivity)
        have h1:1/(C₈*F.k)≤Kc^2*(a/F.k)*z.im:=hyb.1.trans (hcmp.1.trans (by nlinarith))
        rw [div_le_iff₀ (by positivity)] at h1
        have he:Kc^2*(a/(F.k:ℝ))*z.im*(C₈*F.k)=z.im*(C₈*Kc^2*a):=by field_simp [hk.ne']
        rwa [he] at h1
      have hzhi:z.im≤2*C₈*Real.exp M:=by
        have hh:=mul_le_mul_of_nonneg_left hδlo hz.le
        have h1:z.im*(1/(F.k*Real.exp M))≤2*(C₈/F.k):=hh.trans (hcmp.2.trans (mul_le_mul_of_nonneg_left hyb.2 (by norm_num)))
        rw [mul_one_div,div_le_iff₀ (by positivity)] at h1
        field_simp [hk.ne'] at h1
        nlinarith
      let W:ℂ:=F.ξ i*exp (K*z)
      have hW0:W≠0:=mul_ne_zero (norm_ne_zero_iff.1 (by rw [F.ξ_norm];norm_num)) (exp_ne_zero _)
      let w:ℂ:=-log W
      have hW:w.re=2*π*z.im:=by
        dsimp [w,W];rw [log_re,norm_mul,F.ξ_norm,one_mul,norm_exp,Real.log_exp];simp [K,Complex.mul_re,Complex.mul_im] <;> ring
      have hQW:Q 0=F.pe i (exp (-w)):=by
        rw [hQu,huEq,F.cusp_identity i z hz]
        simp [w,W,exp_log hW0]
      apply hYn w _ _ hQW
      · dsimp [amin];rw [hW];exact (min_le_right _ _).trans (by
          have hh:=mul_le_mul_of_nonneg_left hzlo (show 0≤2*π by positivity)
          rwa [mul_one_div] at hh)
      · dsimp [amax];rw [hW];exact (mul_le_mul_of_nonneg_left hzhi (by positivity)).trans (le_max_right _ _)
end GeneralMultibrot.UnboundedActualBaseWireInj
