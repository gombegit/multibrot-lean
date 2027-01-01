/- Descend a genuine QC homeomorphism with both logarithmic decks
to the filled annular quotient. The second contracting deck gives
continuity at the filled origin by a compact fundamental annulus;
local holomorphic changes of coordinates preserve the actual K,
and the checked isolated-point QC theorem finishes the filling. -/
module
public import GeneralMultibrot.ActualLogAnnularQuotientGlobal
public import GeneralMultibrot.ActualAKLSQCOffPoint
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
public import GeneralMultibrot.ActualAKLSHomotheticLogLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSQCOffPoint GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.UnboundedPLYLin
namespace GeneralMultibrot.ActualAKLSDoubleDeckDescent
set_option maxHeartbeats 4500000

theorem actual_scaled_continuity_at_zero {G:ℂ→ℂ}(hG0:G 0=0)
    {a b:ℂ}(ha₀:0<‖a‖)(ha:‖a‖<1)(hb₀:0<‖b‖)(hb:‖b‖<1)
    (hEq:∀w,G (a*w)=b*G w)
    (hCon:ContinuousOn G ({0}:Set ℂ)ᶜ):ContinuousAt G 0:=by
  let S: Set ℂ:={z:ℂ|‖a‖≤‖z‖∧‖z‖≤1}
  have hSc:IsCompact S:=(isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz=>mem_closedBall_zero_iff.2 hz.2)
  have hS₀:S⊆({0}:Set ℂ)ᶜ:=fun z hz=>norm_ne_zero_iff.1 (ha₀.trans_le hz.1).ne'
  obtain ⟨M,hM⟩:=((hSc.image_of_continuousOn (hCon.mono hS₀)).image continuous_norm).bddAbove
  let C:=max M 1
  have hC:0<C:=zero_lt_one.trans_le (le_max_right M 1)
  have hc(z:ℂ)(hz:z∈S):‖G z‖≤C:=(hM (mem_image_of_mem _ (mem_image_of_mem _ hz))).trans (le_max_left _ _)
  have hPow(z:ℂ)(n:ℕ):G (a^n*z)=b^n*G z:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ',mul_assoc,hEq,ih,pow_succ',mul_assoc]
  have hA(n:ℕ):0<‖a‖^n:=pow_pos ha₀ _
  have hB(n:ℕ):0<‖b‖^n:=pow_pos hb₀ _
  rw [continuousAt_iff_punctured_nhds,hG0]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hT:Tendsto (fun n:ℕ=>‖b‖^n*C) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀.le hb).mul_const C
  obtain ⟨N,hN⟩:∃N:ℕ,‖b‖^N*C<ε:=(hT.eventually (Iio_mem_nhds hε)).exists
  refine mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) (hA N))) ?_
  intro w hw
  have hwN:‖w‖<‖a‖^N:=mem_ball_zero_iff.1 hw
  change dist (G w) 0<ε
  by_cases hw0:w=0
  · rw [hw0,hG0,dist_self];exact hε
  have hwp:0<‖w‖:=norm_pos_iff.2 hw0
  have hEx:∃n:ℕ,‖a‖^(n+1)≤‖w‖:=by
    have hT:=tendsto_pow_atTop_nhds_zero_of_lt_one ha₀.le ha
    obtain ⟨n,hn⟩:∃n:ℕ,‖a‖^n<‖w‖:=(hT.eventually (Iio_mem_nhds hwp)).exists
    refine ⟨n,?_⟩
    rw [pow_succ']
    exact (mul_le_of_le_one_left (by positivity) ha.le).trans hn.le
  let n:=Nat.find hEx
  have hn:‖a‖^(n+1)≤‖w‖:=Nat.find_spec hEx
  have hwn:‖w‖≤‖a‖^n:=by
    by_cases hn0:n=0
    · rw [hn0,pow_zero]
      exact hwN.le.trans (pow_le_one₀ ha₀.le ha.le)
    · have hk:n-1<n:=by omega
      have he:=Nat.find_min hEx hk
      have hEq:n-1+1=n:=by omega
      rw [hEq] at he
      exact (lt_of_not_ge he).le
  have hNn:N≤n:=by
    by_contra! ht
    have hnp:n+1≤N:=by omega
    have hAn:‖a‖^N≤‖a‖^(n+1):=pow_le_pow_of_le_one ha₀.le ha.le hnp
    exact hwN.not_ge (hAn.trans hn)
  let z:ℂ:=(a^n)⁻¹*w
  have hzN:‖z‖=‖w‖/‖a‖^n:=by dsimp [z];rw [norm_mul,norm_inv,norm_pow,div_eq_mul_inv,mul_comm]
  have hz:z∈S:=by
    change ‖a‖≤‖z‖∧‖z‖≤1
    rw [hzN,le_div_iff₀ (hA n),div_le_one (hA n),←pow_succ']
    exact ⟨hn,hwn⟩
  have hwz:a^n*z=w:=by dsimp [z];rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.1 ha₀.ne')),one_mul]
  rw [dist_zero_right,←hwz,hPow,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (hc z hz) (hB n).le).trans_lt
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb₀.le hb.le hNn) hC.le).trans_lt hN)

lemma descended_continuous_off_zero {E:ℂ→ℂ}(hEc:Continuous E)(hE:∀z,E (z+I)=E z+I):
    ContinuousOn (descended E) ({0}:Set ℂ)ᶜ:=by
  intro w hw
  let z:=normalizedLog w
  have he:annularExp z=w:=annularExp_normalizedLog hw
  have hA:AnalyticAt ℂ annularExp z:=by unfold annularExp;fun_prop
  have hd:HasDerivAt annularExp (deriv annularExp z) z:=
    (annularExp_deriv z).differentiableAt.hasDerivAt
  obtain ⟨g,hg,hg0,_,_,hR⟩:=exists_local_inverse hA he hd (annularExp_deriv_ne z)
  have hC:ContinuousAt (annularExp∘E∘g) w:=(show Continuous annularExp by unfold annularExp;fun_prop).continuousAt.comp
    (hEc.continuousAt.comp hg.continuousAt)
  have hEq:descended E=ᶠ[𝓝 w] (annularExp∘E∘g):=hR.mono fun v hv=>by
    change descended E v=annularExp (E (g v))
    exact (congrArg (descended E) hv.symm).trans (descended_formula hE (g v))
  exact (hC.congr_of_eventuallyEq hEq).continuousWithinAt

lemma descended_second_deck {E:ℂ→ℂ}(hE:∀z,E (z+I)=E z+I){u v:ℂ}
    (hD:∀z,E (z+u)=E z+v):
    ∀w,descended E (annularExp u*w)=annularExp v*descended E w:=by
  intro w
  by_cases hw:w=0
  · simp [hw,descended_zero]
  · let z:=normalizedLog w
    have hW:annularExp z=w:=annularExp_normalizedLog hw
    have hAdd(x y:ℂ):annularExp (x+y)=annularExp x*annularExp y:=by unfold annularExp;rw [mul_add,exp_add]
    rw [←hW,←hAdd,descended_formula hE,descended_formula hE,
      show u+z=z+u by ring,hD,hAdd,mul_comm]

theorem actual_double_deck_annular_homeomorph (E:ℂ≃ₜℂ)
    (hE:∀z,E (z+I)=E z+I){u v:ℂ}(hu:u.re<0)(hv:v.re<0)
    (hD:∀z,E (z+u)=E z+v):
    ∃Ω:ℂ≃ₜℂ,Ω 0=0∧(∀z,Ω (annularExp z)=annularExp (E z))∧
      ∀w,Ω (annularExp u*w)=annularExp v*Ω w:=by
  have hEinv:∀z,E.symm (z+I)=E.symm z+I:=by
    intro z;apply E.injective;rw [E.apply_symm_apply,hE,E.apply_symm_apply]
  have hDinv:∀z,E.symm (z+v)=E.symm z+u:=by
    intro z;apply E.injective;rw [E.apply_symm_apply,hD,E.apply_symm_apply]
  let G:=descended E
  let H:=descended E.symm
  have hGc:=descended_continuous_off_zero E.continuous hE
  have hHc:=descended_continuous_off_zero E.symm.continuous hEinv
  have hGc₀:ContinuousAt G 0:=actual_scaled_continuity_at_zero (descended_zero _)
    (by rw [annular_exp_norm];exact Real.exp_pos _) (by rw [annular_exp_norm,Real.exp_lt_one_iff];exact mul_neg_of_pos_of_neg Real.two_pi_pos hu)
    (by rw [annular_exp_norm];exact Real.exp_pos _) (by rw [annular_exp_norm,Real.exp_lt_one_iff];exact mul_neg_of_pos_of_neg Real.two_pi_pos hv)
    (descended_second_deck hE hD) hGc
  have hHc₀:ContinuousAt H 0:=actual_scaled_continuity_at_zero (descended_zero _)
    (by rw [annular_exp_norm];exact Real.exp_pos _) (by rw [annular_exp_norm,Real.exp_lt_one_iff];exact mul_neg_of_pos_of_neg Real.two_pi_pos hv)
    (by rw [annular_exp_norm];exact Real.exp_pos _) (by rw [annular_exp_norm,Real.exp_lt_one_iff];exact mul_neg_of_pos_of_neg Real.two_pi_pos hu)
    (descended_second_deck hEinv hDinv) hHc
  have hG:Continuous G:=continuous_iff_continuousAt.2 (fun z=>by
    by_cases hz:z=0
    · rwa [hz]
    · exact hGc.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz))
  have hH:Continuous H:=continuous_iff_continuousAt.2 (fun z=>by
    by_cases hz:z=0
    · rwa [hz]
    · exact hHc.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz))
  have hHG:LeftInverse H G:=by
    intro w
    by_cases hw:w=0
    · simp [hw,G,H]
    let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    rw [←he]
    change descended E.symm (descended E (annularExp z))=annularExp z
    rw [descended_formula hE,descended_formula hEinv,E.symm_apply_apply]
  have hGH:RightInverse H G:=by
    intro w
    by_cases hw:w=0
    · simp [hw,G,H]
    let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    rw [←he]
    change descended E (descended E.symm (annularExp z))=annularExp z
    rw [descended_formula hEinv,descended_formula hE,E.apply_symm_apply]
  exact ⟨⟨⟨G,H,hHG,hGH⟩,hG,hH⟩,descended_zero _,descended_formula hE,descended_second_deck hE hD⟩

theorem actual_annular_QC_descent {E:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E b)
    {Ω:ℂ≃ₜℂ}(hEq:∀z,Ω (annularExp z)=annularExp (E z)):
    ∃bΩ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic Ω bΩ∧bΩ.K≤b.K:=by
  let P(z:ℂ):Prop:=DifferentiableAt ℝ Ω z∧dz Ω z≠0∧ratio Ω z≤(b.K-1)/(b.K+1)
  have hExpD:ContDiff ℂ 1 annularExp:=by unfold annularExp;fun_prop
  have hLoc(w:ℂ)(hw:w≠0):
      ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic G bG∧∃W:Set ℂ,IsOpen W∧w∈W∧
          EqOn G Ω W∧(∀ᵐ z:ℂ,z∈W→P z):=by
    let z:=normalizedLog w
    have hEx:annularExp z=w:=annularExp_normalizedLog hw
    obtain ⟨A,bA,hA,hAe⟩:=qc_extend_holomorphic_germ hExpD (annularExp_deriv_ne z)
    obtain ⟨B,bB,hB,hBe⟩:=qc_extend_holomorphic_germ hExpD (annularExp_deriv_ne (E z))
    let Ah:=hA.1.1.homeomorph A
    obtain ⟨V,hVe,hVo,hzV⟩:=_root_.mem_nhds_iff.mp hAe
    obtain ⟨O,hOe,hOo,hEzO⟩:=_root_.mem_nhds_iff.mp hBe
    have hAv:DifferentiableOn ℂ A V:=fun w hw=>
      (((annularExp_deriv w).differentiableAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds hw) hVe)).differentiableWithinAt
    have hBo:DifferentiableOn ℂ B O:=fun w hw=>
      (((annularExp_deriv w).differentiableAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOo.mem_nhds hw) hOe)).differentiableWithinAt
    let V':=Ah '' V
    have hV'o:IsOpen V':=Ah.isOpenMap _ hVo
    have hAi:DifferentiableOn ℂ Ah.symm V':=by
      apply (DifferentiableOn.invFunOn hAv hVo Ah.injective.injOn).congr
      rintro _ ⟨w,hw,rfl⟩
      exact (Ah.symm_apply_apply w).trans (Ah.injective.injOn.leftInvOn_invFunOn hw).symm
    obtain ⟨bI,hI⟩:=hA.inverse_isQCAnalytic
    have hI':NoWanderingDomains.IsQCAnalytic Ah.symm bI:=hI
    obtain ⟨bEI,hEI⟩:=qc_comp hE hI'
    obtain ⟨bG,hG⟩:=qc_comp hB hEI
    let G:=B∘E∘Ah.symm
    let W:=V'∩(E∘Ah.symm)⁻¹' O
    have hWo:IsOpen W:=hV'o.inter (hOo.preimage (hE.1.1.continuous.comp Ah.symm.continuous))
    have hAw:Ah z=w:=(hVe hzV).trans hEx
    have hwW:w∈W:=⟨hAw ▸ mem_image_of_mem Ah hzV,by
      change E (Ah.symm w)∈O
      rw [←hAw,Ah.symm_apply_apply];exact hEzO⟩
    have hEo:EqOn G Ω W:=by
      intro w hw
      obtain ⟨p,hp,he⟩:=hw.1
      have hh:Ah.symm w=p:=by rw [←he,Ah.symm_apply_apply]
      change B (E (Ah.symm w))=Ω w
      have hBf:B (E (Ah.symm w))=annularExp (E (Ah.symm w)):=hOe hw.2
      rw [hBf,hh,←he]
      change annularExp (E p)=Ω (A p)
      rw [hVe hp,hEq p]
    refine ⟨G,bG,hG,W,hWo,hwW,hEo,?_⟩
    have hR:=actual_conformal_sandwich_ratio hI' hB hE
    have hPull:=actual_qc_ae_pull hI' (local_qc_ae_ratio hE b.one_le_K le_rfl)
    have hGae:=local_qc_ae_ratio hG bG.one_le_K le_rfl
    filter_upwards [hR,hPull,hGae] with p hpR hpE hpG hp
    have hHd:DifferentiableAt ℂ Ah.symm p:=hAi.differentiableAt (hV'o.mem_nhds hp.1)
    have hBd:DifferentiableAt ℂ B (E (Ah.symm p)):=hBo.differentiableAt (hOo.mem_nhds hp.2)
    have hGbound:ratio G p≤(b.K-1)/(b.K+1):=(hpR hHd hBd).trans_le hpE.2.2
    have he:G=ᶠ[𝓝 p]Ω:=Filter.eventually_of_mem (hWo.mem_nhds hp) hEo
    have hFD:=he.fderiv_eq (𝕜:=ℝ)
    have hDZ:dz G p=dz Ω p:=by unfold dz;rw [hFD]
    refine ⟨hpG.1.congr_of_eventuallyEq he.symm,hDZ ▸ hpG.2.1,?_⟩
    rw [←actual_ratio_eq_on_eventual_eq he]
    exact hGbound
  have hAEOff:∀ᵐ z:ℂ,z≠0→P z:=by
    rw [ae_iff]
    let S:={z:ℂ|¬(z≠0→P z)}
    apply measure_null_of_locally_null S
    intro z hz
    have hz0:z≠0:=fun he=>hz (fun h=>False.elim (h he))
    obtain ⟨G,bG,hG,W,hWo,hzW,_,hAe⟩:=hLoc z hz0
    refine ⟨S∩W,inter_mem_nhdsWithin S (hWo.mem_nhds hzW),?_⟩
    refine measure_mono_null ?_ (ae_iff.mp hAe)
    intro z hz h
    exact hz.1 (fun _=>h hz.2)
  have hOff:∀ᵐ z:ℂ,z≠0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hAE:∀ᵐ z:ℂ,P z:=by filter_upwards [hAEOff,hOff] with z h hz;exact h hz
  exact actual_qc_of_local_comparisons_off_point_ae_ratio (x₀:=0) Ω.isHomeomorph b.one_le_K hAE
    (fun z hz=>by
      obtain ⟨G,bG,hG,W,hWo,hzW,hEq,_⟩:=hLoc z hz
      exact ⟨G,bG,hG,Filter.eventually_of_mem (hWo.mem_nhds hzW) hEq⟩)

theorem actual_double_deck_annular_QC {E:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E b)
    (hPer:∀z,E (z+I)=E z+I){u v:ℂ}(hu:u.re<0)(hv:v.re<0)
    (hD:∀z,E (z+u)=E z+v):
    ∃Ω:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω β∧β.K≤b.K∧Ω 0=0∧
      (∀z,Ω (annularExp z)=annularExp (E z))∧
      ∀w,Ω (annularExp u*w)=annularExp v*Ω w:=by
  let Eh:=hE.1.1.homeomorph E
  obtain ⟨Ω,hΩ0,hEq,hScale⟩:=actual_double_deck_annular_homeomorph Eh hPer hu hv hD
  obtain ⟨β,hQC,hK⟩:=actual_annular_QC_descent hE hEq
  exact ⟨Ω,β,hQC,hK,hΩ0,hEq,hScale⟩

end GeneralMultibrot.ActualAKLSDoubleDeckDescent
