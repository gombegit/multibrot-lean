/- Exact two-end log calibration of a genuine QC annular fragment.
The two integer collar twists are supported away from the compact
trace, with literal lifted identity on the whole middle band. -/
module
public import GeneralMultibrot.ActualAKLSAnnularTwist
public import GeneralMultibrot.ActualAKLSLogFragment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSAnnularTwist GeneralMultibrot.ActualAKLSLogFragment
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSLogCollarCalibration
set_option maxHeartbeats 4500000

lemma exp_int_deck (j:ℤ):exp ((j:ℂ)*angularDeck)=1:=exp_eq_one_iff.2 ⟨j,by unfold angularDeck;ring⟩

theorem actual_standard_log_twist {r R:ℝ}(hr:0<r)(hrR:r<R)(j:ℤ):
    ∃T:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧T 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z,exp (M z)=T (exp z))∧
        (∀z,(M z).re=z.re)∧
        (∀z,‖exp z‖≤r→M z=z)∧
        ∀z,R≤‖exp z‖→M z=z+(j:ℂ)*angularDeck:=by
  let c:ℝ:=2*Real.pi
  have hc:0<c:=Real.two_pi_pos
  have hcC:(c:ℂ)=2*(Real.pi:ℂ):=by dsimp [c];push_cast;ring
  let a:=Real.log r/c
  let b:=Real.log R/c
  have hab:a<b:=div_lt_div_of_pos_right (Real.strictMonoOn_log hr (hr.trans hrR) hrR) hc
  obtain ⟨T,β,hT,hT0,hEq,_,_,_⟩:=actual_integer_annular_twist hab j
  let χ(z:ℂ):ℝ:=cutoff a b (z.re/c)
  let M(z:ℂ):ℂ:=z+(j:ℂ)*angularDeck*(χ z:ℂ)
  have hχ:Continuous χ:=((Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const (b-a))).comp (continuous_re.div_const c))
  have hM:Continuous M:=continuous_id.add (continuous_const.mul (continuous_ofReal.comp hχ))
  have hE(z:ℂ):exp (M z)=T (exp z):=by
    have he:annularExp (z/(c:ℂ))=exp z:=by
      unfold annularExp;congr 1
      rw [←hcC]
      field_simp [ofReal_ne_zero.2 hc.ne']
    have h:=hEq (z/(c:ℂ))
    rw [he] at h
    rw [h];unfold annularExp
    congr 1
    have hRe:(z/(c:ℂ)).re=z.re/c:=by rw [div_ofReal_re]
    rw [hRe]
    unfold M χ angularDeck
    rw [←hcC]
    field_simp [ofReal_ne_zero.2 hc.ne']
  have hRe(z:ℂ):(M z).re=z.re:=by
    dsimp [M]
    rw [←ofReal_intCast,mul_re,mul_re,mul_im]
    have ha:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
    simp [ha]
  refine ⟨T,β,hT,hT0,M,hM,hE,hRe,?_,?_⟩
  · intro z hz
    rw [norm_exp,←Real.le_log_iff_exp_le hr] at hz
    have he:z.re/c≤a:=div_le_div_of_nonneg_right hz hc.le
    have h0:χ z=0:=Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 he) (sub_nonneg.2 hab.le))
    simp [M,h0]
  · intro z hz
    rw [norm_exp,←Real.log_le_iff_le_exp (hr.trans hrR)] at hz
    have he:b≤z.re/c:=div_le_div_of_nonneg_right hz hc.le
    have h1:χ z=1:=Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (by linarith))
    simp [M,h1]

theorem actual_left_collar_lift_integer {G M:ℂ→ℂ}(hM:Continuous M)
    (hE:∀z,exp (M z)=G (exp z)){r:ℝ}(hr:0<r)
    (hId:∀w:ℂ,‖w‖≤r→G w=w):
    ∃j:ℤ,∀z,‖exp z‖≤r→M z=z+(j:ℂ)*angularDeck:=by
  let U: Set ℂ:={z|z.re≤Real.log r}
  have hU:IsPreconnected U:=((convex_Iic (Real.log r)).linear_preimage Complex.reLm).isPreconnected
  let p:ℂ:=(Real.log r:ℝ)
  have hp:p∈U:=by simp [U,p]
  have hDom(z:ℂ):z∈U↔‖exp z‖≤r:=by rw [norm_exp];exact Real.le_log_iff_exp_le hr
  have hEq(z:ℂ)(hz:z∈U):exp (M z)=exp z:=by rw [hE,hId _ ((hDom z).1 hz)]
  obtain ⟨j,hj⟩:=exp_eq_exp_iff_exists_int.1 (hEq p hp)
  have hJ:M p=p+(j:ℂ)*angularDeck:=by simpa [angularDeck,mul_assoc] using hj
  refine ⟨j,?_⟩
  intro z hz
  have he:=log_unique hU hM.continuousOn continuous_id.continuousOn hEq hp ((hDom z).2 hz)
  change M z-M p=z-p at he
  linear_combination he+hJ

theorem actual_right_collar_lift_integer {G M:ℂ→ℂ}(hM:Continuous M)
    (hE:∀z,exp (M z)=G (exp z)){R:ℝ}(hR:0<R)
    (hId:∀w:ℂ,R≤‖w‖→G w=w):
    ∃j:ℤ,∀z,R≤‖exp z‖→M z=z+(j:ℂ)*angularDeck:=by
  let U: Set ℂ:={z|Real.log R≤z.re}
  have hU:IsPreconnected U:=((convex_Ici (Real.log R)).linear_preimage Complex.reLm).isPreconnected
  let p:ℂ:=(Real.log R:ℝ)
  have hp:p∈U:=by simp [U,p]
  have hDom(z:ℂ):z∈U↔R≤‖exp z‖:=by rw [norm_exp];exact Real.log_le_iff_le_exp hR
  have hEq(z:ℂ)(hz:z∈U):exp (M z)=exp z:=by rw [hE,hId _ ((hDom z).1 hz)]
  obtain ⟨j,hj⟩:=exp_eq_exp_iff_exists_int.1 (hEq p hp)
  have hJ:M p=p+(j:ℂ)*angularDeck:=by simpa [angularDeck,mul_assoc] using hj
  refine ⟨j,?_⟩
  intro z hz
  have he:=log_unique hU hM.continuousOn continuous_id.continuousOn hEq hp ((hDom z).2 hz)
  change M z-M p=z-p at he
  linear_combination he+hJ

theorem actual_round_annulus_QC_fragment_calibrated {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {L:ℂ→ℂ}(hLc:Continuous L)(hLE:∀z:ℂ,exp (L z)=H (exp z))
    {r R:ℝ}(hr:0<r)(hrR:r<R){K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:∀z∈K,r<‖z‖∧‖z‖<R)(hHK:∀z∈K,r<‖H z‖∧‖H z‖<R):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z,exp (M z)=G (exp z))∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V∧∀z:ℂ,exp z∈V→M z=L z)∧
      ∃r' R':ℝ,r<r'∧R'<R∧
        (∀z:ℂ,‖z‖≤r'∨R'≤‖z‖→G z=z)∧
        ∀z:ℂ,‖exp z‖≤r'∨R'≤‖exp z‖→M z=z:=by
  obtain ⟨F,bF,hF,hF0,M,hMc,hME,⟨V,hVo,hKV,hFV,hMV⟩,r',R',hr',hR',hId⟩:=
    actual_round_annulus_QC_fragment_lift hH hH0 hLc hLE hr hrR hK hKn hK0 hHK
  obtain ⟨u,hu,hMin⟩:=hK.exists_isMinOn hKn continuous_norm.continuousOn
  obtain ⟨w,hw,hMax⟩:=hK.exists_isMaxOn hKn continuous_norm.continuousOn
  let r₁:ℝ:=(r+min r' ‖u‖)/2
  let r₀:ℝ:=(r+r₁)/2
  let R₁:ℝ:=(max R' ‖w‖+R)/2
  let R₀:ℝ:=(R₁+R)/2
  have hr₁:r<r₁:=by dsimp [r₁];linarith [lt_min hr' (hK0 u hu).1]
  have hr₀:r<r₀:=by dsimp [r₀];linarith
  have hrr:r₀<r₁:=by dsimp [r₀];linarith
  have hrr':r₁<r':=by dsimp [r₁];linarith [min_le_left r' ‖u‖]
  have hru:r₁<‖u‖:=by dsimp [r₁];linarith [min_le_right r' ‖u‖,(hK0 u hu).1]
  have hR₁:R₁<R:=by dsimp [R₁];linarith [max_lt hR' (hK0 w hw).2]
  have hR₀:R₀<R:=by dsimp [R₀];linarith
  have hRR:R₁<R₀:=by dsimp [R₀];linarith
  have hRR':R'<R₁:=by dsimp [R₁];linarith [le_max_left R' ‖w‖]
  have hRw:‖w‖<R₁:=by dsimp [R₁];linarith [le_max_right R' ‖w‖,(hK0 w hw).2]
  have hMid:r₁<R₁:=hru.trans_le ((show ‖u‖≤‖w‖ from hMin hw).trans hRw.le)
  have hR₁p:0<R₁:=(hr.trans hr₁).trans hMid
  obtain ⟨j,hj⟩:=actual_left_collar_lift_integer hMc hME (hr.trans hr₁)
    (fun z hz=>hId z (Or.inl (hz.trans hrr'.le)))
  obtain ⟨i,hi⟩:=actual_right_collar_lift_integer hMc hME hR₁p
    (fun z hz=>hId z (Or.inr (hRR'.le.trans hz)))
  obtain ⟨A,bA,hA,hA0,E,hEc,hEE,hEr,hEL,hEU⟩:=actual_standard_log_twist (hr.trans hr₀) hrr j
  obtain ⟨B,bB,hB,hB0,J,hJc,hJE,hJr,hJL,hJU⟩:=actual_standard_log_twist hR₁p hRR (-i)
  let E':ℂ→ℂ:=fun z=>E z-(j:ℂ)*angularDeck
  have hE'c:Continuous E':=hEc.sub continuous_const
  have hE'E(z:ℂ):exp (E' z)=A (exp z):=by dsimp [E'];rw [exp_sub,exp_int_deck,div_one,hEE]
  have hE'Re(z:ℂ):(E' z).re=z.re:=by
    dsimp [E'];rw [hEr,←ofReal_intCast,mul_re]
    have hd:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
    simp [hd]
  let P:=E'∘J
  let N:=M∘P
  let G:=F∘A∘B
  obtain ⟨bAB,hAB⟩:=qc_comp hA hB
  obtain ⟨bG,hG⟩:=qc_comp hF hAB
  have hG0:G 0=0:=by dsimp [G];rw [hB0,hA0,hF0]
  have hPc:Continuous P:=hE'c.comp hJc
  have hNc:Continuous N:=hMc.comp hPc
  have hPr(z:ℂ):(P z).re=z.re:=by change (E' (J z)).re=z.re; rw [hE'Re,hJr]
  have hNorm(z:ℂ):‖exp (P z)‖=‖exp z‖:=by rw [norm_exp,norm_exp,hPr]
  have hJE'(z:ℂ):‖exp (J z)‖=‖exp z‖:=by rw [norm_exp,norm_exp,hJr]
  have hNE(z:ℂ):exp (N z)=G (exp z):=by change exp (M (E' (J z)))=F (A (B (exp z)));rw [hME,hE'E,hJE]
  have hPL(z:ℂ)(hz:‖exp z‖≤r₀):P z=z-(j:ℂ)*angularDeck:=by
    change E' (J z)=_
    rw [hJL z (hz.trans ((hrr.trans hMid).le))]
    dsimp [E'];rw [hEL z hz]
  have hPU(z:ℂ)(hz:R₀≤‖exp z‖):P z=z-(i:ℂ)*angularDeck:=by
    change E' (J z)=_
    dsimp [E']
    rw [hEU (J z) (by rw [hJE'];exact (hMid.trans hRR).le.trans hz),hJU z hz]
    push_cast;ring
  have hPM(z:ℂ)(hz:r₁≤‖exp z‖)(hz':‖exp z‖≤R₁):P z=z:=by
    change E' (J z)=_
    rw [hJL z hz'];dsimp [E'];rw [hEU z hz];ring
  have hNL(z:ℂ)(hz:‖exp z‖≤r₀):N z=z:=by
    change M (P z)=z
    rw [hj (P z) (by rw [hNorm];exact hz.trans hrr.le),hPL z hz];ring
  have hNU(z:ℂ)(hz:R₀≤‖exp z‖):N z=z:=by
    change M (P z)=z
    rw [hi (P z) (by rw [hNorm];exact hRR.le.trans hz),hPU z hz];ring
  let W:=V∩{z:ℂ|r₁<‖z‖∧‖z‖<R₁}
  have hW:IsOpen W:=hVo.inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hKW: K⊆W:=fun z hz=>⟨hKV hz, hru.trans_le (hMin hz), (hMax hz).trans_lt hRw⟩
  refine ⟨G,bG,hG,hG0,N,hNc,hNE,⟨W,hW,hKW,?_,?_⟩,r₀,R₀,hr₀,hR₀,?_,?_⟩
  · intro z hz
    have hz0:z≠0:=fun e=>by
      have hs:r₁<‖z‖:=hz.2.1
      rw [e,norm_zero] at hs
      exact (not_lt_of_ge (hr.trans hr₁).le) hs
    have he:exp (log z)=z:=exp_log hz0
    calc
      G z=exp (N (log z)):=by rw [hNE,he]
      _=exp (M (log z)):=by change exp (M (P (log z)))=_;rw [hPM (log z) (by rw [he];exact hz.2.1.le) (by rw [he];exact hz.2.2.le)]
      _=H z:=by rw [hME,he];exact hFV hz.1
  · intro z hz
    change M (P z)=L z
    rw [hPM z hz.2.1.le hz.2.2.le]
    exact hMV z hz.1
  · intro z hz
    by_cases hz0:z=0
    · rwa [hz0]
    · have he:exp (log z)=z:=exp_log hz0
      rw [←he,←hNE]
      rcases hz with hz|hz
      · rw [hNL (log z) (by rw [he];exact hz)]
      · rw [hNU (log z) (by rw [he];exact hz)]
  · intro z hz
    exact hz.elim (hNL z) (hNU z)

end GeneralMultibrot.ActualAKLSLogCollarCalibration
