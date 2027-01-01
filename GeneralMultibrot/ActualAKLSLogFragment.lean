/- Genuine compact annular QC localization with exact prescribed
GLOBAL exponential lift on the whole compact trace, even when
the trace has disconnected components.  The lift is aligned on a
larger genuine connected logarithmic half-plane before compression;
this rules out independently chosen deck shifts on the components. -/
module
public import GeneralMultibrot.ActualAKLSFragmentBundle
public import GeneralMultibrot.ParamRaySide
public import GeneralMultibrot.CanonicalWinding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualAKLSCompactQCFragment GeneralMultibrot.ActualAKLSRadialFragment
open GeneralMultibrot.ActualAKLSInversionLocalQC
namespace GeneralMultibrot.ActualAKLSLogFragment
set_option maxHeartbeats 4500000

/-- A single exact calibrated continuous lift on the entire true
preimage of a centered disk.  No connectedness of a later compact
subset of that disk is needed. -/
theorem actual_exp_lift_match_disk {G H L:ℂ→ℂ}
    (hG:Continuous G)(hGne:∀z:ℂ,z≠0→G z≠0)
    (hL:Continuous L)(hLE:∀z:ℂ,exp (L z)=H (exp z))
    {r:ℝ}(hr:0<r)(hEq:EqOn G H (ball (0:ℂ) r)):
    ∃E:ℂ→ℂ,Continuous E∧(∀z:ℂ,exp (E z)=G (exp z))∧
      ∀z:ℂ,exp z∈ball (0:ℂ) r→E z=L z:=by
  obtain ⟨F,hF,hFE⟩:=GeneralMultibrot.ParamRays.Side.exists_lift
    (hG.comp Complex.continuous_exp) (fun z=>hGne _ (exp_ne_zero z)) (0:ℂ)
  change ∀z:ℂ,exp (F z)=G (exp z) at hFE
  let D:={z:ℂ|z.re<Real.log r}
  have hD:IsPreconnected D:=((convex_Iio (Real.log r)).linear_preimage Complex.reLm).isPreconnected
  let z₀:ℂ:=(Real.log r-1:ℝ)
  have hz₀:z₀∈D:=by change (z₀:ℂ).re<Real.log r;dsimp [z₀];linarith
  have hDom(z:ℂ):z∈D↔exp z∈ball (0:ℂ) r:=by
    rw [mem_ball_zero_iff,norm_exp]
    exact Real.lt_log_iff_exp_lt hr
  have hEqExp(z:ℂ)(hz:z∈D):exp (F z)=exp (L z):=by
    rw [hFE z,hLE z,hEq ((hDom z).1 hz)]
  let e:=L z₀-F z₀
  have he:exp e=1:=by dsimp [e];rw [exp_sub,←hEqExp z₀ hz₀,div_self (exp_ne_zero _)]
  let E:=fun z:ℂ=>F z+e
  have hEc:Continuous E:=hF.add continuous_const
  have hEE(z:ℂ):exp (E z)=G (exp z):=by dsimp [E];rw [exp_add,he,mul_one,hFE]
  have hE0:E z₀=L z₀:=by dsimp [E,e];ring
  refine ⟨E,hEc,hEE,?_⟩
  intro z hz
  have h:=log_unique hD hEc.continuousOn hL.continuousOn
    (fun w hw=>by rw [hEE,hLE,hEq ((hDom w).1 hw)]) hz₀ ((hDom z).2 hz)
  rw [hE0] at h
  linear_combination h


theorem actual_round_disk_QC_fragment_lift {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {L:ℂ→ℂ}(hLc:Continuous L)(hLE:∀z:ℂ,exp (L z)=H (exp z))
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:K⊆ball (0:ℂ) 1)(hHK:H '' K⊆ball (0:ℂ) 1):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z:ℂ,exp (M z)=G (exp z))∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V∧∀z:ℂ,exp z∈V→M z=L z)∧
      ∃t:ℝ,t<1∧∀z:ℂ,t≤‖z‖→G z=z:=by
  let Kunion:=K∪H '' K
  have hL:IsCompact Kunion:=hK.union (hK.image hH.1.1.continuous)
  have hLn:Kunion.Nonempty:=hKn.mono subset_union_left
  have hL0:Kunion⊆ball (0:ℂ) 1:=union_subset hK0 hHK
  obtain ⟨z,hz,hmax⟩:=hL.exists_isMaxOn hLn continuous_norm.continuousOn
  let s:ℝ:=(‖z‖+1)/2
  have hs:0<s:=by dsimp [s];linarith [norm_nonneg z]
  have hs1:s<1:=by dsimp [s];linarith [mem_ball_zero_iff.1 (hL0 hz)]
  have hLs:Kunion⊆ball (0:ℂ) s:=fun w hw=>mem_ball_zero_iff.2 (by
    have h:=hmax hw
    change ‖w‖≤‖z‖ at h
    dsimp [s];linarith [mem_ball_zero_iff.1 (hL0 hz)])
  -- The FIRST actual fragment agrees on the whole closed unit disk.
  obtain ⟨J,bJ,hJ,⟨V,hVo,hDiskV,hJE⟩,R,hJout⟩:=actual_compact_QC_fragment hH
    (isCompact_closedBall (0:ℂ) 1) (⟨0,mem_closedBall_self zero_le_one⟩)
  have hKV:K⊆V:=hK0.trans (ball_subset_closedBall.trans hDiskV)
  have hJ0:J 0=0:=(hJE (hDiskV (mem_closedBall_self zero_le_one))).trans hH0
  have hJne(z:ℂ)(hz:z≠0):J z≠0:=fun h=>hz (hJ.1.1.injective (h.trans hJ0.symm))
  have hJBall:EqOn J H (ball (0:ℂ) 1):=hJE.mono (ball_subset_closedBall.trans hDiskV)
  obtain ⟨Jlog,hJlogC,hJlogE,hJlogMatch⟩:=actual_exp_lift_match_disk hJ.1.1.continuous hJne hLc hLE one_pos hJBall
  let R':ℝ:=max R 1+1
  have hRR':R<R':=by dsimp [R'];linarith [le_max_left R 1]
  obtain ⟨P,bP,hP,hPF,hPM⟩:=actual_qc_radial_compression (R:=R') hs hs1
  have hRpos:0<R':=by dsimp [R'];linarith [le_max_right R 1]
  have hS:IsCompact (P '' closedBall (0:ℂ) (max R 0)):=(isCompact_closedBall _ _).image P.continuous
  have hS0:(P '' closedBall (0:ℂ) (max R 0))⊆ball (0:ℂ) 1:=by
    apply image_subset_iff.2
    intro z hz
    apply hPM
    apply closedBall_subset_ball _ hz
    dsimp [R'];linarith [max_le_max (le_refl R) (show (0:ℝ)≤1 by norm_num)]
  obtain ⟨w,hw,hMw⟩:=hS.exists_isMaxOn ⟨P 0,mem_image_of_mem _ (mem_closedBall_self (le_max_right _ _))⟩
    continuous_norm.continuousOn
  let t:ℝ:=(‖w‖+1)/2
  have ht:t<1:=by dsimp [t];linarith [mem_ball_zero_iff.1 (hS0 hw)]
  obtain ⟨bI,hI⟩:=hP.inverse_isQCAnalytic
  have hIP:NoWanderingDomains.IsQCAnalytic P.symm bI:=by
    let P':ℂ≃ₜℂ:=hP.1.1.homeomorph P
    have hEq:(P.symm:ℂ→ℂ)=P'.symm:=by
      funext z
      apply P.injective
      rw [P.apply_symm_apply]
      change z=P' (P'.symm z)
      rw [P'.apply_symm_apply]
    rw [hEq]
    exact hI
  obtain ⟨bJI,hJI⟩:=qc_comp hJ hIP
  obtain ⟨bG,hG⟩:=qc_comp hP hJI
  have hP0:P 0=0:=hPF 0 (by simpa only [norm_zero] using hs.le)
  have hPI0:P.symm 0=0:=(congrArg P.symm hP0.symm).trans (P.symm_apply_apply 0)
  have hPne(z:ℂ)(hz:z≠0):P z≠0:=fun h=>hz (P.injective (h.trans hP0.symm))
  have hPIne(z:ℂ)(hz:z≠0):P.symm z≠0:=fun h=>hz (P.symm.injective (h.trans hPI0.symm))
  have hPB:EqOn P id (ball (0:ℂ) s):=fun z hz=>hPF z (mem_ball_zero_iff.1 hz).le
  have hPIB:EqOn P.symm id (ball (0:ℂ) s):=by
    intro z hz
    have hZ:P z=z:=hPB hz
    change P.symm z=z
    rw [←hZ,P.symm_apply_apply]
    exact hZ.symm
  obtain ⟨Plog,hPlogC,hPlogE,hPlogMatch⟩:=actual_exp_lift_match_disk P.continuous hPne
    continuous_id (fun z=>rfl) hs hPB
  obtain ⟨PIlog,hPIlogC,hPIlogE,hPIlogMatch⟩:=actual_exp_lift_match_disk P.symm.continuous hPIne
    continuous_id (fun z=>rfl) hs hPIB
  let G:ℂ→ℂ:=P   ∘   J   ∘   P.symm
  let M:ℂ→ℂ:=Plog   ∘   Jlog   ∘   PIlog
  have hG0:G 0=0:=by change P (J (P.symm 0))=0;rw [hPI0,hJ0,hP0]
  have hMc:Continuous M:=hPlogC.comp (hJlogC.comp hPIlogC)
  have hME(z:ℂ):exp (M z)=G (exp z):=by
    change exp (Plog (Jlog (PIlog z)))=P (J (P.symm (exp z)))
    rw [hPlogE,hJlogE,hPIlogE]
  let W:=V∩(ball (0:ℂ) s∩H⁻¹' ball (0:ℂ) s)
  have hWo:IsOpen W:=hVo.inter (isOpen_ball.inter (isOpen_ball.preimage hH.1.1.continuous))
  have hKW:K⊆W:=fun z hz=>⟨hKV hz, hLs (Or.inl hz),hLs (Or.inr (mem_image_of_mem H hz))⟩
  refine ⟨G,bG,hG,hG0,M,hMc,hME,⟨W,hWo,hKW,?_,?_⟩,t,ht,?_⟩
  · intro z hz
    have hZ:P z=z:=hPF _ (mem_ball_zero_iff.1 hz.2.1).le
    have hIZ:P.symm z=z:=by rw [←hZ,P.symm_apply_apply];exact hZ.symm
    change P (J (P.symm z))=H z
    rw [hIZ,hJE hz.1,hPF _ (mem_ball_zero_iff.1 hz.2.2).le]
  · intro z hz
    change Plog (Jlog (PIlog z))=L z
    have hPI:PIlog z=z:=hPIlogMatch z hz.2.1
    have hJU:exp z∈ball (0:ℂ) 1:=ball_subset_ball hs1.le hz.2.1
    have hJL:Jlog z=L z:=hJlogMatch z hJU
    have hPexp:exp (L z)∈ball (0:ℂ) s:=by rw [hLE];exact hz.2.2
    rw [hPI,hJL,hPlogMatch _ hPexp]
    rfl
  · intro z hz
    have hR:R≤‖P.symm z‖:=by
      by_contra! h
      have hMem:P.symm z∈closedBall (0:ℂ) (max R 0):=
        mem_closedBall_zero_iff.2 (h.le.trans (le_max_left _ _))
      have hZ:z∈P '' closedBall (0:ℂ) (max R 0):=⟨_,hMem,P.apply_symm_apply _⟩
      have h:=hMw hZ
      change ‖z‖≤‖w‖ at h
      dsimp [t] at hz
      linarith [mem_ball_zero_iff.1 (hS0 hw)]
    change P (J (P.symm z))=z
    rw [hJout _ hR,P.apply_symm_apply]


theorem actual_disk_QC_fragment_radius_lift {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {L:ℂ→ℂ}(hLc:Continuous L)(hLE:∀z:ℂ,exp (L z)=H (exp z))
    {R:ℝ}(hR:0<R){K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:K⊆ball (0:ℂ) R)(hHK:H '' K⊆ball (0:ℂ) R):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z:ℂ,exp (M z)=G (exp z))∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V∧∀z:ℂ,exp z∈V→M z=L z)∧
      ∃t:ℝ,t<R∧∀z:ℂ,t≤‖z‖→G z=z:=by
  have hRc:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  let A:ℂ→ℂ:=fun z=>(R:ℂ)⁻¹*z
  let B:ℂ→ℂ:=fun z=>(R:ℂ)*z
  obtain ⟨bA,hA⟩:=qc_affine (inv_ne_zero hRc) 0
  obtain ⟨bB,hB⟩:=qc_affine hRc 0
  have hA':NoWanderingDomains.IsQCAnalytic A bA:=by simpa using hA
  have hB':NoWanderingDomains.IsQCAnalytic B bB:=by simpa using hB
  have hAB(z:ℂ):A (B z)=z:=by dsimp [A,B];rw [←mul_assoc,inv_mul_cancel₀ hRc,one_mul]
  have hBA(z:ℂ):B (A z)=z:=by dsimp [A,B];rw [←mul_assoc,mul_inv_cancel₀ hRc,one_mul]
  obtain ⟨bHB,hHB⟩:=qc_comp hH hB'
  obtain ⟨bJ,hJ⟩:=qc_comp hA' hHB
  let J:=A  ∘  H  ∘  B
  let Kscale:=A '' K
  have hL:IsCompact Kscale:=hK.image hA'.1.1.continuous
  have hLn:Kscale.Nonempty:=hKn.image A
  have hAn(z:ℂ):‖A z‖=‖z‖/R:=by dsimp [A];rw [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hR.le,div_eq_inv_mul]
  have hMap:MapsTo A (ball (0:ℂ) R) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,hAn,div_lt_one hR]
    exact mem_ball_zero_iff.1 hz
  have hL0:Kscale⊆ball (0:ℂ) 1:=image_subset_iff.2 (fun z hz=>hMap (hK0 hz))
  have hJL:J '' Kscale⊆ball (0:ℂ) 1:=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change A (H (B (A z)))∈_
    rw [hBA]
    exact hMap (hHK (mem_image_of_mem _ hz))
  let ell:ℂ:=(Real.log R:ℝ)
  have hEll:exp ell=(R:ℂ):=by dsimp [ell];rw [←ofReal_exp,Real.exp_log hR]
  let JL:ℂ→ℂ:=fun z=>L (z+ell)-ell
  have hJLc:Continuous JL:=(hLc.comp (continuous_id.add continuous_const)).sub continuous_const
  have hJ0:J 0=0:=by simp [J,A,B,Function.comp_def,hH0]
  have hJLE(z:ℂ):exp (JL z)=J (exp z):=by
    change exp (L (z+ell)-ell)=(R:ℂ)⁻¹*H ((R:ℂ)*exp z)
    rw [exp_sub,hLE,exp_add,hEll,mul_comm (exp z),div_eq_inv_mul]
  obtain ⟨Q,bQ,hQ,hQ0,Qlog,hQLc,hQLE,⟨V,hVo,hLV,hQE,hQLmatch⟩,t,ht,hQout⟩:=
    actual_round_disk_QC_fragment_lift hJ hJ0 hJLc hJLE hL hLn hL0 hJL
  obtain ⟨bQA,hQA⟩:=qc_comp hQ hA'
  obtain ⟨bG,hG⟩:=qc_comp hB' hQA
  let G:=B   ∘   Q   ∘   A
  let M:ℂ→ℂ:=fun z=>Qlog (z-ell)+ell
  have hLogA(z:ℂ):exp (z-ell)=A (exp z):=by rw [exp_sub,hEll];exact div_eq_inv_mul _ _
  have hG0:G 0=0:=by simp [G,A,B,Function.comp_def,hQ0]
  have hMc:Continuous M:=(hQLc.comp (continuous_id.sub continuous_const)).add continuous_const
  have hME(z:ℂ):exp (M z)=G (exp z):=by
    change exp (Qlog (z-ell)+ell)=(R:ℂ)*Q (A (exp z))
    rw [exp_add,hQLE,hLogA,hEll,mul_comm]
  refine ⟨G,bG,hG,hG0,M,hMc,hME,⟨A⁻¹' V,hVo.preimage hA'.1.1.continuous,
    fun z hz=>hLV (mem_image_of_mem A hz),?_,?_⟩,R*t,by nlinarith,?_⟩
  · intro z hz
    change B (Q (A z))=H z
    rw [hQE hz]
    change B (A (H (B (A z))))=H z
    rw [hBA,hBA]
  · intro z hz
    have hz':exp (z-ell)∈V:=by rw [hLogA];exact hz
    change Qlog (z-ell)+ell=L z
    rw [hQLmatch _ hz']
    change L (z-ell+ell)-ell+ell=L z
    rw [sub_add_cancel,sub_add_cancel]
  · intro z hz
    have hAout:t≤‖A z‖:=by rw [hAn,le_div_iff₀ hR];nlinarith
    change B (Q (A z))=z
    rw [hQout _ hAout,hBA]


theorem actual_round_annulus_QC_fragment_lift {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {L:ℂ→ℂ}(hLc:Continuous L)(hLE:∀z:ℂ,exp (L z)=H (exp z))
    {r R:ℝ}(hr:0<r)(hrR:r<R){K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:∀z∈K,r<‖z‖∧‖z‖<R)
    (hHK:∀z∈K,r<‖H z‖∧‖H z‖<R):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z:ℂ,exp (M z)=G (exp z))∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V∧∀z:ℂ,exp z∈V→M z=L z)∧
      (∃r' R':ℝ,r<r'∧R'<R∧∀z:ℂ,‖z‖≤r'∨R'≤‖z‖→G z=z):=by
  let Kunion:=K∪H '' K
  have hL:IsCompact Kunion:=hK.union (hK.image hH.1.1.continuous)
  have hLn:Kunion.Nonempty:=hKn.mono subset_union_left
  have hL0:Kunion⊆ball (0:ℂ) R:=by
    intro z hz
    rcases hz with h|⟨w,hw,rfl⟩
    · exact mem_ball_zero_iff.2 (hK0 z h).2
    · exact mem_ball_zero_iff.2 (hHK w hw).2
  obtain ⟨z,hz,hMax⟩:=hL.exists_isMaxOn hLn continuous_norm.continuousOn
  let R₁:ℝ:=(max r ‖z‖+R)/2
  have hR₁:r<R₁:=by dsimp [R₁];linarith [le_max_left r ‖z‖]
  have hR₁R:R₁<R:=by dsimp [R₁];have h:max r ‖z‖<R:=max_lt hrR (mem_ball_zero_iff.1 (hL0 hz));linarith
  have hLR:Kunion⊆ball (0:ℂ) R₁:=fun w hw=>mem_ball_zero_iff.2 (by
    have h:=hMax hw
    change ‖w‖≤‖z‖ at h
    dsimp [R₁];linarith [le_max_right r ‖z‖,mem_ball_zero_iff.1 (hL0 hz)])
  let K₀:=K∪{0}
  have hK₀:IsCompact K₀:=hK.union isCompact_singleton
  have hK₀n:K₀.Nonempty:=⟨0,Or.inr rfl⟩
  have hK₀R:K₀⊆ball (0:ℂ) R₁:=union_subset (subset_union_left.trans hLR)
    (singleton_subset_iff.2 (mem_ball_self (hr.trans hR₁)))
  have hHK₀:H '' K₀⊆ball (0:ℂ) R₁:=by
    rintro _ ⟨w,hw,rfl⟩
    rcases hw with hw|hw
    · exact hLR (Or.inr (mem_image_of_mem _ hw))
    · rw [mem_singleton_iff.1 hw,hH0];exact mem_ball_self (hr.trans hR₁)
  obtain ⟨F,bF,hF,hF0,FL,hFLc,hFLE,⟨W,hWo,hKW,hFE,hFLMatch⟩,t,ht,hFout⟩:=
    actual_disk_QC_fragment_radius_lift hH hH0 hLc hLE (hr.trans hR₁) hK₀ hK₀n hK₀R hHK₀
  let T:ℝ:=(max t 0+R₁)/2
  have hT:0<T:=by dsimp [T];linarith [le_max_right t 0,hr.trans hR₁]
  have htT:t<T:=by dsimp [T];linarith [le_max_left t 0]
  have hTR:T<R₁:=by dsimp [T];have h:max t 0<R₁:=max_lt ht (hr.trans hR₁);linarith
  obtain ⟨bI,hI,hI0,hId⟩:=actual_inversion_conj_compact_QC hF hF0 hT
    (fun z hz=>hFout z (htT.le.trans hz))
  let I:=invConj F
  let IL:ℂ→ℂ:=fun z=>-FL (-z)
  have hILc:Continuous IL:=(hFLc.comp continuous_neg).neg
  have hILE(z:ℂ):exp (IL z)=I (exp z):=by
    change exp (-FL (-z))=(F (exp z)⁻¹)⁻¹
    rw [exp_neg,hFLE,exp_neg]
  let M:=((fun w:ℂ=>w⁻¹) '' K)∪closedBall (0:ℂ) R₁⁻¹
  have hM:IsCompact M:=by
    apply IsCompact.union ?_ (isCompact_closedBall _ _)
    apply hK.image_of_continuousOn
    intro z hz
    exact (continuousAt_inv₀ (norm_ne_zero_iff.1 ((hr.trans (hK0 z hz).1).ne'))).continuousWithinAt
  have hMn:M.Nonempty:=⟨0,Or.inr (mem_closedBall_self (inv_nonneg.2 (hr.trans hR₁).le))⟩
  have hMI:M⊆ball (0:ℂ) r⁻¹:=by
    intro z hz
    rcases hz with ⟨w,hw,rfl⟩|h
    · rw [mem_ball_zero_iff,norm_inv]
      exact (inv_lt_inv₀ (hr.trans (hK0 w hw).1) hr).2 (hK0 w hw).1
    · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h).trans_lt ((inv_lt_inv₀ (hr.trans hR₁) hr).2 hR₁))
  have hIM:I '' M⊆ball (0:ℂ) r⁻¹:=by
    rintro _ ⟨z,hz,rfl⟩
    rcases hz with ⟨w,hw,rfl⟩|hz
    · change (F (w⁻¹)⁻¹)⁻¹∈_
      rw [inv_inv,hFE (hKW (Or.inl hw)),mem_ball_zero_iff,norm_inv]
      exact (inv_lt_inv₀ (hr.trans (hHK w hw).1) hr).2 (hHK w hw).1
    · change invConj F z∈ball (0:ℂ) r⁻¹
      rw [hId z ((mem_closedBall_zero_iff.1 hz).trans_lt ((inv_lt_inv₀ (hr.trans hR₁) hT).2 hTR))]
      exact hMI (Or.inr hz)
  obtain ⟨J,bJ,hJ,hJ0,JL,hJLc,hJLE,⟨V,hVo,hMV,hJE,hJLMatch⟩,t',ht',hJout⟩:=
    actual_disk_QC_fragment_radius_lift hI hI0 hILc hILE (inv_pos.2 hr) hM hMn hMI hIM
  let T':ℝ:=(max t' 0+r⁻¹)/2
  have hT':0<T':=by dsimp [T'];linarith [le_max_right t' 0,inv_pos.2 hr]
  have ht'T':t'<T':=by dsimp [T'];linarith [le_max_left t' 0]
  have hT'r:T'<r⁻¹:=by dsimp [T'];have h:max t' 0<r⁻¹:=max_lt ht' (inv_pos.2 hr);linarith
  obtain ⟨bG,hG,hG0,hGid⟩:=actual_inversion_conj_compact_QC hJ hJ0 hT'
    (fun z hz=>hJout z (ht'T'.le.trans hz))
  let G:=invConj J
  let Glog:ℂ→ℂ:=fun z=>-JL (-z)
  have hGLc:Continuous Glog:=by
    change Continuous (fun z:ℂ=>-(JL (-z)))
    exact (hJLc.comp (continuous_neg : Continuous (fun z:ℂ=>-z))).neg
  have hGLE(z:ℂ):exp (Glog z)=G (exp z):=by
    change exp (-JL (-z))=(J (exp z)⁻¹)⁻¹
    rw [exp_neg,hJLE,exp_neg]
  let r':ℝ:=(r+(T')⁻¹)/2
  have hrr':r<r':=by
    have h:= (inv_lt_inv₀ (inv_pos.2 hr) hT').2 hT'r
    rw [inv_inv] at h
    dsimp [r'];linarith
  have hr'T':r'<(T')⁻¹:=by
    have h:= (inv_lt_inv₀ (inv_pos.2 hr) hT').2 hT'r
    rw [inv_inv] at h
    dsimp [r'];linarith
  let U:=({0}:Set ℂ)ᶜ∩((fun z:ℂ=>z⁻¹)⁻¹' V∩W)
  have hU:IsOpen U:=by
    have hInv:ContinuousOn (fun z:ℂ=>z⁻¹) ({0}:Set ℂ)ᶜ:=by
      intro z hz;exact (continuousAt_inv₀ hz).continuousWithinAt
    have hh:=hInv.isOpen_inter_preimage isClosed_singleton.isOpen_compl hVo
    rw [show U=((({0}:Set ℂ)ᶜ∩(fun z:ℂ=>z⁻¹)⁻¹' V)∩W) from by ext z;simp [U,Set.mem_inter_iff];tauto]
    exact hh.inter hWo
  have hKU:K⊆U:=fun z hz=>⟨(norm_ne_zero_iff.1 ((hr.trans (hK0 z hz).1).ne')),
     hMV (Or.inl (mem_image_of_mem _ hz)),hKW (Or.inl hz)⟩
  refine ⟨G,bG,hG,hG0,Glog,hGLc,hGLE,⟨U,hU,hKU,?_,?_⟩,r',R₁,hrr',hR₁R,?_⟩
  · intro z hz
    change (J z⁻¹)⁻¹=H z
    rw [hJE hz.2.1]
    change ((F (z⁻¹)⁻¹)⁻¹)⁻¹=H z
    rw [inv_inv,inv_inv,hFE hz.2.2]
  · intro z hz
    have hzV:exp (-z)∈V:=by rw [exp_neg];exact hz.2.1
    have hzW:exp z∈W:=hz.2.2
    change -JL (-z)=L z
    rw [hJLMatch _ hzV]
    change -(-FL (-(-z)))=L z
    rw [neg_neg,neg_neg,hFLMatch _ hzW]
  · intro z hz
    rcases hz with hz|hz
    · exact hGid z (hz.trans_lt hr'T')
    · have hz0:z≠0:=norm_ne_zero_iff.1 (((hr.trans hR₁).trans_le hz).ne')
      have hInv:‖z⁻¹‖≤R₁⁻¹:=by rw [norm_inv];exact (inv_le_inv₀ ((hr.trans hR₁).trans_le hz) (hr.trans hR₁)).2 hz
      have hMem:z⁻¹∈M:=Or.inr (mem_closedBall_zero_iff.2 hInv)
      change (J z⁻¹)⁻¹=z
      rw [hJE (hMV hMem),hId _ (hInv.trans_lt ((inv_lt_inv₀ (hr.trans hR₁) hT).2 hTR)),inv_inv]


end GeneralMultibrot.ActualAKLSLogFragment
