module
public import GeneralMultibrot.ActualAKLSRadiusSeedBundle
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.RigidityGlobalTransfer

@[expose] public section
noncomputable section


open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.ActualAKLSInversionLocalQC GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFinitePhaseComparisons GeneralMultibrot.ActualAKLSSeedTruncatedQC
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualAKLSCompactQCFragment
set_option maxHeartbeats 3200000

theorem actual_compactify_QC_on_compact {E:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E b)(h0:E 0=0)
    {a:ℝ}(ha:0<a)(hHol:DifferentiableOn ℂ E {z:ℂ|a<‖z‖})
    {K:Set ℂ}(hK:IsCompact K):
    ∃F:ℂ≃ₜℂ,∃bF:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F bF∧EqOn F E K∧
      ∃R:ℝ,∀z:ℂ,R≤‖z‖→F z=z:=by
  obtain ⟨M,hM⟩:=(hK.image E.continuous).isBounded.subset_ball (0:ℂ)
  let Q:=max M 1+1
  have hQ:0<Q:=by dsimp [Q];linarith [le_max_right M 1]
  let ρ:=Q⁻¹
  have hρ:0<ρ:=inv_pos.2 hQ
  let C:=E.symm '' closedBall (0:ℂ) Q
  obtain ⟨B,hB⟩:=((isCompact_closedBall (0:ℂ) Q).image E.symm.continuous).isBounded.subset_ball (0:ℂ)
  let R:=2*(max (max B a) Q+1)
  have hR:0<R:=by dsimp [R];linarith [le_max_right (max B a) Q]
  have hRa:a*2<R:=by
    dsimp [R];linarith [(le_max_right B a).trans (le_max_left (max B a) Q)]
  have hRB:B*2<R:=by
    dsimp [R];linarith [(le_max_left B a).trans (le_max_left (max B a) Q)]
  have hRQ:Q<R:=by dsimp [R];linarith [le_max_right (max B a) Q]
  have hRρ:R⁻¹<ρ:=(inv_lt_inv₀ hR hQ).2 hRQ
  have hRC:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  let m:ℂ→ℂ:=fun z=>(E ((R:ℂ)*z⁻¹))⁻¹
  have hm0:m 0=0:=by simp [m,h0]
  have hmc0:ContinuousAt m 0:=by
    rw [continuousAt_iff_punctured_nhds,hm0]
    exact tendsto_inv₀_cobounded.comp ((tendsto_homeomorph_cobounded E).comp
      ((tendsto_mul_left_cobounded hRC).comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ))))
  let r:ℝ:=2
  have hr:1<r:=by norm_num [r]
  have hra:a*r<R:=hRa
  have hmD(z:ℂ)(hz:z∈ball (0:ℂ) r)(hz0:z≠0):DifferentiableAt ℂ m z:=by
    have hzN:=mem_ball_zero_iff.1 hz
    have hExt:a<‖(R:ℂ)*z⁻¹‖:=by
      rw [norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_inv,←div_eq_mul_inv]
      exact (lt_div_iff₀ (norm_pos_iff.2 hz0)).2 ((mul_lt_mul_of_pos_left hzN ha).trans hra)
    have hE0:E ((R:ℂ)*z⁻¹)≠0:=fun h=>mul_ne_zero hRC (inv_ne_zero hz0)
      (E.injective (h.trans h0.symm))
    have hO:IsOpen {v:ℂ|a<‖v‖}:=isOpen_lt continuous_const continuous_norm
    exact ((hHol.differentiableAt (hO.mem_nhds hExt)).comp z
      ((differentiableAt_const _).mul ((differentiableAt_inv hz0)))).inv hE0
  have hmd:DifferentiableOn ℂ m (ball (0:ℂ) r):=by
    intro z hz
    by_cases h:z=0
    · subst z
      apply DifferentiableAt.differentiableWithinAt
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hmc0).differentiableAt
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 (one_pos.trans hr)),
        self_mem_nhdsWithin (a:=(0:ℂ)) (s:=({0}:Set ℂ)ᶜ)] with w hw hw0
      exact hmD w hw hw0
    · exact (hmD z hz h).differentiableWithinAt
  have hmi:Injective m:=fun z w he=>inv_injective (mul_left_cancel₀ hRC (E.injective (inv_injective he)))
  have hMap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ):=by
    intro z hz
    by_cases hz0:z=0
    · subst z;rw [hm0];exact mem_ball_self hρ
    have hzN:‖z‖<2:=mem_ball_zero_iff.1 hz
    have heNorm:‖(R:ℂ)*z⁻¹‖=R/‖z‖:=by rw [norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_inv,←div_eq_mul_inv]
    have hBig:B<‖(R:ℂ)*z⁻¹‖:=by
      rw [heNorm,lt_div_iff₀ (norm_pos_iff.2 hz0)]
      by_cases hB0:0≤B
      · exact (mul_le_mul_of_nonneg_left hzN.le hB0).trans_lt hRB
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB0) (norm_nonneg _)).trans_lt hR
    have hEN:Q<‖E ((R:ℂ)*z⁻¹)‖:=by
      by_contra! h
      have hC:((R:ℂ)*z⁻¹)∈C:=⟨_,mem_closedBall_zero_iff.2 h,E.symm_apply_apply _⟩
      exact hBig.not_gt (mem_ball_zero_iff.1 (hB hC))
    rw [mem_ball_zero_iff]
    change ‖(E ((R:ℂ)*z⁻¹))⁻¹‖<ρ
    rw [norm_inv]
    exact (inv_lt_inv₀ (hQ.trans hEN) hQ).2 hEN
  obtain ⟨Ω,bΩ,hΩ,hΩin,hΩout⟩:=actual_qc_analytic_disk_extension hr (inv_pos.2 hR) hRρ hmd hmi.injOn hMap
  have hΩ0:Ω 0=0:=by rw [hΩin 0 (by simpa using (inv_pos.2 hR).le),zero_div,hm0]
  obtain ⟨bW,hW,hW0,hWid⟩:=actual_inversion_conj_compact_QC hΩ hΩ0 ((inv_pos.2 hR).trans hRρ) hΩout
  let W:ℂ≃ₜℂ:=hW.1.1.homeomorph (invConj Ω)
  have hWE(z:ℂ)(hz:R≤‖z‖):W z=E z:=by
    have hz0:z≠0:=norm_ne_zero_iff.1 (hR.trans_le hz).ne'
    have hzinv:‖z⁻¹‖≤R⁻¹:=by rw [norm_inv];exact (inv_le_inv₀ (hR.trans_le hz) hR).2 hz
    change (Ω z⁻¹)⁻¹=E z
    rw [hΩin _ hzinv]
    change ((E ((R:ℂ)*(z⁻¹/(R⁻¹:ℝ))⁻¹))⁻¹)⁻¹=E z
    have he:(R:ℂ)*(z⁻¹/(R⁻¹:ℝ))⁻¹=z:=by
      push_cast
      field_simp [hRC,hz0] <;> ring
    rw [he,inv_inv]
  obtain ⟨bWi,hWi⟩:=hW.inverse_isQCAnalytic
  have hWi':NoWanderingDomains.IsQCAnalytic W.symm bWi:=hWi
  let F:ℂ≃ₜℂ:=E.trans W.symm
  obtain ⟨bF,hF⟩:=qc_comp hWi' hE
  have hF':NoWanderingDomains.IsQCAnalytic F bF:=hF
  have hWzero:W 0=0:=hW0
  refine ⟨F,bF,hF',?_,R,?_⟩
  · intro z hz
    have hzM:‖E z‖<M:=mem_ball_zero_iff.1 (hM (mem_image_of_mem E hz))
    have hzQ:‖E z‖<Q:=hzM.trans_le (by dsimp [Q];linarith [le_max_left M 1])
    have hEq:ρ⁻¹=Q:=inv_inv Q
    change W.symm (E z)=E z
    apply W.injective
    rw [W.apply_symm_apply]
    exact (hWid _ (hEq.symm ▸ hzQ)).symm
  · intro z hz
    change W.symm (E z)=z
    rw [←hWE z hz,W.symm_apply_apply]

theorem actual_globalize_compact_univalent_supported {U K:Set ℂ}(hU:IsOpen U)
    (hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hK:IsCompact K)(hKn:K.Nonempty)(hSub:K⊆U)
    {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g U)(hgi:InjOn g U):
    ∃G:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G b∧
      (∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆U∧EqOn G g W)∧
      ∃R:ℝ,∀z:ℂ,R≤‖z‖→G z=z:=by
  obtain ⟨a,ha⟩:=hKn
  obtain ⟨D⟩:=actual_disk_coordinates hU hUs hUb (hSub ha)
  obtain ⟨v,hv,hmax⟩:=hK.exists_isMaxOn ⟨a,ha⟩ (D.ψd.continuousOn.norm.mono hSub)
  let s:ℝ:=(‖D.ψ v‖+1)/2
  have hvN:‖D.ψ v‖<1:=mem_ball_zero_iff.1 (D.ψb.mapsTo (hSub hv))
  have hs:0<s:=by dsimp [s];linarith [norm_nonneg (D.ψ v)]
  have hs1:s<1:=by dsimp [s];linarith
  have hSmall(z:ℂ)(hz:z∈K):‖D.ψ z‖<s:=by
    have h:=hmax hz
    change ‖D.ψ z‖≤‖D.ψ v‖ at h
    dsimp [s];linarith
  let r:ℝ:=(1+s⁻¹)/2
  have hr:1<r:=by dsimp [r];linarith [(one_lt_inv₀ hs).2 hs1]
  have hsr:s*r<1:=by
    dsimp [r]
    have he:s*((1+s⁻¹)/2)=(s+1)/2:=by field_simp [hs.ne'] <;> ring
    rw [he];linarith
  let r':ℝ:=(1+r)/2
  have hr':1<r':=by dsimp [r'];linarith
  have hr'r:r'<r:=by dsimp [r'];linarith
  let m:ℂ→ℂ:=fun z=>D.φ ((s:ℂ)*z)
  let q:ℂ→ℂ:=g∘m
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hScale:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball (0:ℂ) r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs).trans hsr
  have hmMap:MapsTo m (ball (0:ℂ) r) U:=D.φb.mapsTo.comp hScale
  have hm:DifferentiableOn ℂ m (ball (0:ℂ) r):=
    D.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hScale
  have hmi:InjOn m (ball (0:ℂ) r):=fun z hz w hw he=>
    mul_left_cancel₀ hsC (D.φb.injOn (hScale hz) (hScale hw) he)
  have hq:DifferentiableOn ℂ q (ball (0:ℂ) r):=hg.comp hm hmMap
  have hqi:InjOn q (ball (0:ℂ) r):=hgi.comp hmi hmMap
  obtain ⟨A,hA⟩:=((isCompact_closedBall (0:ℂ) r').image_of_continuousOn
    (hm.continuousOn.mono (closedBall_subset_ball hr'r))).isBounded.subset_ball (0:ℂ)
  obtain ⟨B,hB⟩:=((isCompact_closedBall (0:ℂ) r').image_of_continuousOn
    (hq.continuousOn.mono (closedBall_subset_ball hr'r))).isBounded.subset_ball (0:ℂ)
  let ρ:=max 2 (max A B)
  have hρ:1<ρ:=(by norm_num:(1:ℝ)<2).trans_le (le_max_left _ _)
  have hmM:MapsTo m (ball (0:ℂ) r') (ball 0 ρ):=
    fun z hz=>ball_subset_ball ((le_max_left A B).trans (le_max_right _ _))
      (hA (mem_image_of_mem _ (ball_subset_closedBall hz)))
  have hqM:MapsTo q (ball (0:ℂ) r') (ball 0 ρ):=
    fun z hz=>ball_subset_ball ((le_max_right A B).trans (le_max_right _ _))
      (hB (mem_image_of_mem _ (ball_subset_closedBall hz)))
  obtain ⟨Ω,bΩ,hΩ,hΩin,hΩout⟩:=actual_qc_analytic_disk_extension hr' one_pos hρ
    (hm.mono (ball_subset_ball hr'r.le)) (hmi.mono (ball_subset_ball hr'r.le)) hmM
  obtain ⟨Λ,bΛ,hΛ,hΛin,hΛout⟩:=actual_qc_analytic_disk_extension hr' one_pos hρ
    (hq.mono (ball_subset_ball hr'r.le)) (hqi.mono (ball_subset_ball hr'r.le)) hqM
  let E:=hΩ.1.1.homeomorph Ω
  obtain ⟨bI,hI⟩:=hΩ.inverse_isQCAnalytic
  obtain ⟨bG,hG⟩:=qc_comp hΛ hI
  let G:ℂ→ℂ:=Λ∘E.symm
  let W:=U∩D.ψ⁻¹' ball (0:ℂ) s
  have hW:IsOpen W:=D.ψd.continuousOn.isOpen_inter_preimage hU isOpen_ball
  refine ⟨G,bG,hG,⟨W,hW,fun z hz=>⟨hSub hz,mem_ball_zero_iff.2 (hSmall z hz)⟩,inter_subset_left,?_⟩,ρ,?_⟩
  · intro z hz
    let w:=D.ψ z/(s:ℂ)
    have hw:‖w‖<1:=by
      dsimp [w]
      rw [norm_div,norm_real,Real.norm_of_nonneg hs.le,div_lt_one hs]
      exact mem_ball_zero_iff.1 hz.2
    have hmz:m w=z:=by
      dsimp [m,w]
      rw [mul_comm (s:ℂ),div_mul_cancel₀ _ hsC,D.left z hz.1]
    have hEz:E w=z:=by change Ω w=z;rw [hΩin w hw.le,ofReal_one,div_one,hmz]
    change Λ (E.symm z)=g z
    rw [←hEz,E.symm_apply_apply,hΛin w hw.le,ofReal_one,div_one,hEz]
    change g (m w)=g z
    rw [hmz]

  · intro z hz
    have hEz:E z=z:=hΩout z hz
    change Λ (E.symm z)=z
    rw [←hEz,E.symm_apply_apply,hEz,hΛout z hz]


/-- Localize an arbitrary genuine global QC germ on any compact set.
The new global QC comparison agrees on an open neighborhood of the
compact set and is exactly the identity outside a finite disk. -/
theorem actual_compact_QC_fragment {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V)∧
      ∃R:ℝ,∀z:ℂ,R≤‖z‖→G z=z:=by
  obtain ⟨A,hA⟩:=hK.isBounded.subset_ball (0:ℂ)
  let s:=max A 1+1
  have hs:0<s:=by dsimp [s];linarith [le_max_right A 1]
  have hKs:K⊆ball (0:ℂ) s:=hA.trans (ball_subset_ball (by dsimp [s];linarith [le_max_left A 1]))
  let r:=s+1
  have hsr:s<r:=lt_add_one s
  obtain ⟨E,bE,hE,hE0,hEhol,hQuot⟩:=actual_truncated_inner_QC_germ hH (hs.trans hsr)
  obtain ⟨F,bF,hF,hFrag,RF,hFout⟩:=actual_compactify_QC_on_compact hE hE0 (hs.trans hsr) hEhol
    (isCompact_closedBall (0:ℂ) s)
  let U:=E '' ball (0:ℂ) r
  let L:=E '' K
  have hU:IsOpen U:=E.isOpenMap _ isOpen_ball
  have hUb:Bornology.IsBounded U:=((isCompact_closedBall (0:ℂ) r).image E.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  have hUs:IsSimplyConnected U:=by
    exact E.isSimplyConnected_image.2 ((convex_ball (0:ℂ) r).isSimplyConnected ⟨0,mem_ball_self (hs.trans hsr)⟩)
  have hL:IsCompact L:=hK.image E.continuous
  have hLn:L.Nonempty:=hKn.image E
  have hSub:L⊆U:=image_mono (hKs.trans (ball_subset_ball hsr.le))
  have hInj:InjOn (H∘E.symm) U:=hH.1.1.injective.injOn.comp E.symm.injective.injOn (fun _ _=>mem_univ _)
  obtain ⟨T,bT,hT,⟨W,hWo,hLW,hWU,hTeq⟩,RT,hTout⟩:=
    actual_globalize_compact_univalent_supported hU hUs hUb hL hLn hSub hQuot hInj
  obtain ⟨bG,hG⟩:=qc_comp hT hF
  let G:ℂ→ℂ:=T∘F
  let V:=ball (0:ℂ) s∩E⁻¹' W
  have hV:IsOpen V:=isOpen_ball.inter (hWo.preimage E.continuous)
  refine ⟨G,bG,hG,⟨V,hV,fun z hz=>⟨hKs hz,hLW (mem_image_of_mem E hz)⟩,?_⟩,max RF RT,?_⟩
  · intro z hz
    change T (F z)=H z
    rw [hFrag (ball_subset_closedBall hz.1),hTeq hz.2]
    change H (E.symm (E z))=H z;rw [E.symm_apply_apply]
  · intro z hz
    change T (F z)=z
    rw [hFout z ((le_max_left RF RT).trans hz),hTout z ((le_max_right RF RT).trans hz)]

end GeneralMultibrot.ActualAKLSCompactQCFragment




open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSCompactQCFragment
namespace GeneralMultibrot.ActualAKLSRadialFragment
set_option maxHeartbeats 3500000

/-- A genuine ambient QC map compresses any finite disk into the
unit disk while fixing the given smaller round disk. -/
theorem actual_qc_radial_compression {s R:ℝ}(hs:0<s)(hs1:s<1):
    ∃P:ℂ≃ₜℂ,∃bP:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic P bP∧
      (∀z:ℂ,‖z‖≤s→P z=z)∧MapsTo P (ball (0:ℂ) R) (ball 0 1):=by
  let χ:ContDiffBump (0:ℂ):=⟨s,1,hs,hs1⟩
  let g:ℂ→ℂ:=fun z=>-((1-χ z:ℝ):ℂ)*z
  have hg:ContDiff ℝ 1 g:=by
    have hc:ContDiff ℝ 1 (fun z:ℂ=>1-χ z):= contDiff_const.sub χ.contDiff
    exact (Complex.ofRealCLM.contDiff.comp hc).neg.mul contDiff_id
  have hgc:Continuous (fun z=>‖fderiv ℝ g z‖):=(hg.continuous_fderiv (by norm_num)).norm
  obtain ⟨M,hM⟩:=((isCompact_closedBall (0:ℂ) 2).image hgc).bddAbove
  let C:=max M 1
  have hC:1≤C:=le_max_right _ _
  have hD(z:ℂ):‖fderiv ℝ g z‖≤C:=by
    by_cases hz:‖z‖≤2
    · exact (hM (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))).trans (le_max_left _ _)
    · have hz':1<‖z‖:=by linarith
      have hE:g=ᶠ[𝓝 z](fun w:ℂ=>-w):=by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with w hw
        have hχ:χ w=0:=χ.zero_of_le_dist (by simpa [χ,dist_zero_right] using hw.le)
        simp [g,hχ]
      rw [hE.fderiv_eq]
      change ‖fderiv ℝ (-id) z‖≤C
      rw [((hasFDerivAt_id (𝕜:=ℝ) z).neg).fderiv,norm_neg]
      exact ContinuousLinearMap.norm_id_le.trans hC
  let ε:=1/(4*C+1)
  have hε:0<ε:=by dsimp [ε];positivity
  have hε1:ε<1:=by dsimp [ε];exact (div_lt_one (by linarith)).2 (by linarith)
  have hεC:ε*C≤1/4:=by
    dsimp [ε];rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith
  let k:ℂ→ℂ:=fun z=>(ε:ℂ)*g z
  have hk:ContDiff ℝ 1 k:=contDiff_const.mul hg
  have hkD(z:ℂ):‖fderiv ℝ k z‖≤1/4:=by
    have he:=((hg.differentiable (by norm_num) z).hasFDerivAt.const_smul (ε:ℂ)).fderiv
    change fderiv ℝ k z= (ε:ℂ) • fderiv ℝ g z at he
    rw [he,norm_smul,norm_real,Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (hD z) hε.le).trans hεC
  obtain ⟨b,hb⟩:=qc_smallPerturbation hk hkD
  let F:ℂ→ℂ:=fun z=>z+k z
  have hF:NoWanderingDomains.IsQCAnalytic F b:=hb
  have hForm(z:ℂ):F z=((1-ε*(1-χ z):ℝ):ℂ)*z:=by
    simp only [F,k,g,ofReal_sub,ofReal_mul,ofReal_one];ring
  have hCoef(z:ℂ):0≤1-ε*(1-χ z) ∧ 1-ε*(1-χ z)≤1:=by
    constructor <;> nlinarith [χ.nonneg' z,χ.le_one (x:=z),mul_nonneg hε.le (show 0≤χ z from χ.nonneg)]
  have hNorm(z:ℂ):‖F z‖≤‖z‖:=by
    rw [hForm,norm_mul,norm_real,Real.norm_of_nonneg (hCoef z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hCoef z).2
  have hOut(z:ℂ)(hz:1≤‖z‖):‖F z‖=(1-ε)*‖z‖:=by
    have hχ:χ z=0:=χ.zero_of_le_dist (by simpa [χ,dist_zero_right] using hz)
    rw [hForm,hχ,norm_mul,norm_real,sub_zero,mul_one,Real.norm_of_nonneg (by linarith)]
  have hFix(z:ℂ)(hz:‖z‖≤s):F z=z:=by
    have hχ:χ z=1:=χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
    simp [hForm,hχ]
  have hAll(m:ℕ)(z:ℂ):‖F^[m] z‖≤‖z‖:=by
    induction m with
    | zero=>simp
    | succ m ih=>rw [iterate_succ_apply'];exact (hNorm _).trans ih
  have hPower(m:ℕ)(z:ℂ)(hz:1≤‖F^[m] z‖):‖F^[m] z‖=(1-ε)^m*‖z‖:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [iterate_succ_apply'] at hz ⊢
      have hPrev:1≤‖F^[m] z‖:=hz.trans (hNorm _)
      rw [hOut _ hPrev,ih hPrev,pow_succ'];ring
  let D:=max R 1
  have hD0:0<D:=zero_lt_one.trans_le (le_max_right _ _)
  have hT:Tendsto (fun m:ℕ=>(1-ε)^m*D) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1-ε by linarith) (show 1-ε<1 by linarith)).mul_const D
  obtain ⟨m,hm⟩:∃m:ℕ,(1-ε)^m*D<1:=(hT.eventually (Iio_mem_nhds one_pos)).exists
  have hQC(m:ℕ):∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (F^[m]) β:=by
    induction m with
    | zero=>
      obtain ⟨β,hβ⟩:=qc_affine (a:=1) one_ne_zero 0
      refine ⟨β,?_⟩
      rw [iterate_zero]
      change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) β
      simpa only [one_mul,add_zero] using hβ
    | succ m ih=>
      obtain ⟨β,hβ⟩:=ih
      obtain ⟨γ,hγ⟩:=qc_comp hF hβ
      exact ⟨γ,by simpa only [iterate_succ'] using hγ⟩
  obtain ⟨β,hβ⟩:=hQC m
  let P:=hβ.1.1.homeomorph (F^[m])
  refine ⟨P,β,hβ,?_,?_⟩
  · intro z hz
    exact Function.iterate_fixed (hFix z hz) m
  · intro z hz
    apply mem_ball_zero_iff.2
    by_contra! h
    have hp:‖F^[m] z‖=(1-ε)^m*‖z‖:=hPower m z h
    have hzR:‖z‖≤D:=(mem_ball_zero_iff.1 hz).le.trans (le_max_left _ _)
    have hLt:‖F^[m] z‖<1:=by
      rw [hp]
      exact (mul_le_mul_of_nonneg_left hzR (pow_nonneg (by linarith) _)).trans_lt hm
    exact h.not_gt hLt

/-- Arbitrary genuine local QC data on compact sets strictly inside
a round disk extend globally while fixing its entire complement. -/
theorem actual_round_disk_QC_fragment {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:K⊆ball (0:ℂ) 1)(hHK:H '' K⊆ball (0:ℂ) 1):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V)∧
      ∃t:ℝ,t<1∧∀z:ℂ,t≤‖z‖→G z=z:=by
  let L:=K∪H '' K
  have hL:IsCompact L:=hK.union (hK.image hH.1.1.continuous)
  have hLn:L.Nonempty:=hKn.mono subset_union_left
  have hL0:L⊆ball (0:ℂ) 1:=union_subset hK0 hHK
  obtain ⟨z,hz,hmax⟩:=hL.exists_isMaxOn hLn continuous_norm.continuousOn
  let s:ℝ:=(‖z‖+1)/2
  have hs:0<s:=by dsimp [s];linarith [norm_nonneg z]
  have hs1:s<1:=by dsimp [s];linarith [mem_ball_zero_iff.1 (hL0 hz)]
  have hLs:L⊆ball (0:ℂ) s:=fun w hw=>mem_ball_zero_iff.2 (by
    have h:=hmax hw
    change ‖w‖≤‖z‖ at h
    dsimp [s];linarith [mem_ball_zero_iff.1 (hL0 hz)])
  obtain ⟨J,bJ,hJ,⟨V,hVo,hKV,hJE⟩,R,hJout⟩:=actual_compact_QC_fragment hH hK hKn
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
  let G:ℂ→ℂ:=P∘J∘P.symm
  let W:=V∩(ball (0:ℂ) s∩H⁻¹' ball (0:ℂ) s)
  have hWo:IsOpen W:=hVo.inter (isOpen_ball.inter (isOpen_ball.preimage hH.1.1.continuous))
  have hKW:K⊆W:=fun z hz=>⟨hKV hz, hLs (Or.inl hz),hLs (Or.inr (mem_image_of_mem H hz))⟩
  refine ⟨G,bG,hG,⟨W,hWo,hKW,?_⟩,t,ht,?_⟩
  · intro z hz
    have hZ:P z=z:=hPF _ (mem_ball_zero_iff.1 hz.2.1).le
    have hIZ:P.symm z=z:=by rw [←hZ,P.symm_apply_apply];exact hZ.symm
    change P (J (P.symm z))=H z
    rw [hIZ,hJE hz.1,hPF _ (mem_ball_zero_iff.1 hz.2.2).le]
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

end GeneralMultibrot.ActualAKLSRadialFragment




open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSCompactQCFragment GeneralMultibrot.ActualAKLSRadialFragment
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualAKLSQCFragmentInCell
set_option maxHeartbeats 4000000

theorem actual_QC_fragment_inside_cell {U K:Set ℂ}(hU:IsOpen U)
    (hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKU:K⊆U)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hHK:H '' K⊆U):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V)∧
      (∃L:Set ℂ,IsCompact L∧L⊆U∧∀z∉L,G z=z):=by
  obtain ⟨a,ha⟩:=hKn
  obtain ⟨D⟩:=actual_disk_coordinates hU hUs hUb (hKU ha)
  let L:=K∪H '' K
  have hL:IsCompact L:=hK.union (hK.image hH.1.1.continuous)
  have hLn:L.Nonempty:=⟨a,Or.inl ha⟩
  have hLU:L⊆U:=union_subset hKU hHK
  obtain ⟨E,bE,hE,⟨V,hVo,hLV,hVU,hEq⟩,_,_⟩:=
    actual_globalize_compact_univalent_supported hU hUs hUb hL hLn hLU D.ψd D.ψb.injOn
  let Eh:=hE.1.1.homeomorph E
  let C:=E '' K
  have hC:IsCompact C:=hK.image hE.1.1.continuous
  have hCn:C.Nonempty:=⟨E a,mem_image_of_mem E ha⟩
  have hC0:C⊆ball (0:ℂ) 1:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [hEq (hLV (Or.inl hz))]
    exact D.ψb.mapsTo (hKU hz)
  obtain ⟨bEi,hEi⟩:=hE.inverse_isQCAnalytic
  obtain ⟨bHE,hHE⟩:=qc_comp hH hEi
  obtain ⟨bJ,hJ⟩:=qc_comp hE hHE
  let J:ℂ→ℂ:=E∘H∘Eh.symm
  have hJC:J '' C⊆ball (0:ℂ) 1:=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change E (H (Eh.symm (Eh z)))∈_
    rw [Eh.symm_apply_apply,hEq (hLV (Or.inr (mem_image_of_mem H hz)))]
    exact D.ψb.mapsTo (hHK (mem_image_of_mem H hz))
  obtain ⟨Q,bQ,hQ,⟨W,hWo,hCW,hQJ⟩,t,ht,hQout⟩:=actual_round_disk_QC_fragment hJ hC hCn hC0 hJC
  let s:ℝ:=(max t 0+1)/2
  have hs:0<s:=by dsimp [s];linarith [le_max_right t 0]
  have hs1:s<1:=by dsimp [s];have :max t 0<1:=max_lt ht one_pos;linarith
  have hts:t<s:=by dsimp [s];have :max t 0<1:=max_lt ht one_pos;linarith [le_max_left t 0]
  let S:=D.φ '' closedBall (0:ℂ) s
  have hS:IsCompact S:=(isCompact_closedBall (0:ℂ) s).image_of_continuousOn
    (D.φd.continuousOn.mono (closedBall_subset_ball hs1))
  have hSU:S⊆U:=image_subset_iff.2 (D.φb.mapsTo.mono (closedBall_subset_ball hs1) subset_rfl)
  have hSZ:D.ψ '' S=closedBall (0:ℂ) s:=by
    ext z;constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw [D.right w (closedBall_subset_ball hs1 hw)]
      exact hw
    · intro hz
      exact ⟨D.φ z,mem_image_of_mem _ hz,D.right z (closedBall_subset_ball hs1 hz)⟩
  obtain ⟨F,bF,hF,⟨V',hV'o,hLSV,hV'U,hFE⟩,_,_⟩:=
    actual_globalize_compact_univalent_supported hU hUs hUb (hL.union hS) (hLn.mono subset_union_left)
      (union_subset hLU hSU) D.ψd D.ψb.injOn
  let Fh:=hF.1.1.homeomorph F
  have hFEq(z:ℂ)(hz:z∈V∩V'):F z=E z:=(hFE hz.2).trans (hEq hz.1).symm
  obtain ⟨bFi,hFi⟩:=hF.inverse_isQCAnalytic
  obtain ⟨bQF,hQF⟩:=qc_comp hQ hF
  obtain ⟨bG,hG⟩:=qc_comp hFi hQF
  let G:ℂ→ℂ:=Fh.symm∘Q∘F
  let Y:=V∩V'∩(H⁻¹' (V∩V')∩E⁻¹' W)
  have hYo:IsOpen Y:=(hVo.inter hV'o).inter
    (((hVo.inter hV'o).preimage hH.1.1.continuous).inter (hWo.preimage hE.1.1.continuous))
  have hKY:K⊆Y:=fun z hz=>
    ⟨⟨hLV (Or.inl hz),hLSV (Or.inl (Or.inl hz))⟩,
      ⟨⟨hLV (Or.inr (mem_image_of_mem H hz)),hLSV (Or.inl (Or.inr (mem_image_of_mem H hz)))⟩,
        hCW (mem_image_of_mem E hz)⟩⟩
  refine ⟨G,bG,hG,⟨Y,hYo,hKY,?_⟩,S,hS,hSU,?_⟩
  · intro z hz
    change Fh.symm (Q (F z))=H z
    apply Fh.injective
    rw [Fh.apply_symm_apply]
    change Q (F z)=F (H z)
    rw [hFEq z hz.1,hFEq _ hz.2.1,hQJ hz.2.2]
    change E (H (Eh.symm (Eh z)))=E (H z)
    rw [Eh.symm_apply_apply]
  · intro z hz
    have hNF:t≤‖F z‖:=by
      by_contra! h
      have hFmem:F z∈closedBall (0:ℂ) s:=mem_closedBall_zero_iff.2 (h.le.trans hts.le)
      obtain ⟨w,hw,he⟩:=hSZ.symm ▸ hFmem
      have hFw:F w=F z:=(hFE (hLSV (Or.inr hw))).trans he
      exact hz (hF.1.1.injective hFw ▸ hw)
    change Fh.symm (Q (Fh z))=z
    rw [hQout (Fh z) hNF,Fh.symm_apply_apply]

end GeneralMultibrot.ActualAKLSQCFragmentInCell




open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSQCFragmentInCell
namespace GeneralMultibrot.ActualAKLSFiniteDisjointQC
set_option maxHeartbeats 4000000

/-- Combine independently localized actual maps with disjoint
supports, without increasing or prescribing any uniform K here. -/
theorem actual_finite_disjoint_QC_combination {m:ℕ}(V:Fin m→Set ℂ)
    (hDis:∀i j:Fin m,i≠j→Disjoint (V i) (V j))
    (D:Fin m→ℂ→ℂ)(β:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hD:∀i,NoWanderingDomains.IsQCAnalytic (D i) (β i))
    (hOut:∀i,∀z∉V i,D i z=z):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∀i,EqOn G (D i) (V i))∧
      ∀z∉⋃i,V i,G z=z:=by
  classical
  have hMap(i:Fin m):MapsTo (D i) (V i) (V i):=by
    intro z hz
    by_contra h
    have he:D i (D i z)=D i z:=hOut i _ h
    have he':D i z=z:=(hD i).1.1.injective he
    exact h (by rw [he'];exact hz)
  have hAll(s:Finset (Fin m)):
      ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic G bG ∧
        (∀i∈s,EqOn G (D i) (V i))∧
        ∀z:ℂ,(∀i∈s,z∉V i)→G z=z:=by
    induction s using Finset.induction_on with
    | empty=>
      obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
      refine ⟨id,b,?_,by simp,fun _ _=>rfl⟩
      change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b
      simpa only [one_mul,add_zero] using hb
    | @insert i s his ih=>
      obtain ⟨G,bG,hG,hEq,hId⟩:=ih
      obtain ⟨bJ,hJ⟩:=qc_comp (hD i) hG
      let J:=D i∘G
      refine ⟨J,bJ,hJ,?_,?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.1 hj with he|he
        · subst j
          have hIdz:G z=z:=hId z (fun u hu hv=>
            disjoint_left.1 (hDis i u (fun e=>his (e.symm ▸ hu))) hz hv)
          change D i (G z)=D i z;rw [hIdz]
        · have hNe:i≠j:=fun e=>his (e.symm ▸ he)
          have hDoff:D j z∉V i:=fun h=>disjoint_left.1 (hDis i j hNe) h (hMap j hz)
          change D i (G z)=D j z
          rw [hEq j he hz,hOut i _ hDoff]
      · intro z hz
        change D i (G z)=z
        rw [hId z (fun j hj=>hz j (Finset.mem_insert_of_mem hj)),
          hOut i _ (hz i (Finset.mem_insert_self i s))]
  obtain ⟨G,bG,hG,hEq,hId⟩:=hAll Finset.univ
  exact ⟨G,bG,hG,fun i=>hEq i (Finset.mem_univ _),fun z hz=>hId z (fun i _ h=>hz (mem_iUnion.2 ⟨i,h⟩))⟩

/-- The original ambient comparison can be patched simultaneously
on entire compact phase sets lying in separate source and target
cells, preserving all markings outside those cells. -/
theorem actual_finite_disjoint_cell_QC_splice {m:ℕ}
    (U V K:Fin m→Set ℂ)
    (hU:∀i,IsOpen (U i))(hV:∀i,IsOpen (V i))
    (hVc:∀i,IsSimplyConnected (V i))(hVb:∀i,Bornology.IsBounded (V i))
    (hDis:∀i j:Fin m,i≠j→Disjoint (V i) (V j))
    (hK:∀i,IsCompact (K i))(hKn:∀i,(K i).Nonempty)
    (hKU:∀i,K i⊆U i)
    {B:ℂ→ℂ}{bB:NoWanderingDomains.BeltramiCoeff}(hB:NoWanderingDomains.IsQCAnalytic B bB)
    (hBV:∀i,B '' U i=V i)
    (H:Fin m→ℂ→ℂ)(β:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hH:∀i,NoWanderingDomains.IsQCAnalytic (H i) (β i))
    (hHV:∀i,H i '' K i⊆V i):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∀i,∃W:Set ℂ,IsOpen W∧K i⊆W∧W⊆U i∧EqOn G (H i) W)∧
      ∀z∉⋃i,U i,G z=B z:=by
  classical
  let E:=hB.1.1.homeomorph B
  obtain ⟨bI,hI⟩:=hB.inverse_isQCAnalytic
  let F(i:Fin m):ℂ→ℂ:=H i∘E.symm
  have hF(i:Fin m):∃b:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic (F i) b:=qc_comp (hH i) hI
  choose bF hF using hF
  let L(i:Fin m):Set ℂ:=B '' K i
  have hL(i:Fin m):IsCompact (L i):=(hK i).image hB.1.1.continuous
  have hLn(i:Fin m):(L i).Nonempty:=(hKn i).image B
  have hLV(i:Fin m):L i⊆V i:=(hBV i) ▸ image_mono (hKU i)
  have hFL(i:Fin m):F i '' L i⊆V i:=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change H i (E.symm (E z))∈_
    rw [E.symm_apply_apply]
    exact hHV i (mem_image_of_mem _ hz)
  choose D bD hD hDL hDO using fun i=>actual_QC_fragment_inside_cell
    (hV i) (hVc i) (hVb i) (hL i) (hLn i) (hLV i) (hF i) (hFL i)
  have hOut(i:Fin m)(z:ℂ)(hz:z∉V i):D i z=z:=by
    obtain ⟨S,hS,hSV,hSupp⟩:=hDO i
    exact hSupp z (fun h=>hz (hSV h))
  obtain ⟨J,bJ,hJ,hJD,hJout⟩:=actual_finite_disjoint_QC_combination V hDis D bD hD hOut
  obtain ⟨bG,hG⟩:=qc_comp hJ hB
  let G:=J∘B
  refine ⟨G,bG,hG,?_,?_⟩
  · intro i
    obtain ⟨W,hWo,hLW,hEq⟩:=hDL i
    let W':=U i∩B⁻¹' W
    refine ⟨W',(hU i).inter (hWo.preimage hB.1.1.continuous),
      fun z hz=>⟨hKU i hz,hLW (mem_image_of_mem B hz)⟩,inter_subset_left,?_⟩
    intro z hz
    have hzV:B z∈V i:=(hBV i) ▸ mem_image_of_mem B hz.1
    change J (B z)=H i z
    rw [hJD i hzV,hEq hz.2]
    change H i (E.symm (E z))=H i z
    rw [E.symm_apply_apply]
  · intro z hz
    have hBz:B z∉⋃i,V i:=by
      intro h
      obtain ⟨i,hi⟩:=mem_iUnion.1 h
      obtain ⟨w,hw,he⟩:B z∈B '' U i:=(hBV i).symm ▸ hi
      exact hz (mem_iUnion.2 ⟨i,hB.1.1.injective he ▸ hw⟩)
    exact hJout _ hBz

end GeneralMultibrot.ActualAKLSFiniteDisjointQC




open Set Filter Topology Metric Complex Function Complex
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSRadialFragment
open GeneralMultibrot.ActualAKLSInversionLocalQC
namespace GeneralMultibrot.ActualAKLSAnnularQCFragment
set_option maxHeartbeats 4000000

theorem actual_disk_QC_fragment_radius {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    {R:ℝ}(hR:0<R){K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:K⊆ball (0:ℂ) R)(hHK:H '' K⊆ball (0:ℂ) R):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V)∧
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
  let J:=A∘H∘B
  let L:=A '' K
  have hL:IsCompact L:=hK.image hA'.1.1.continuous
  have hLn:L.Nonempty:=hKn.image A
  have hAn(z:ℂ):‖A z‖=‖z‖/R:=by dsimp [A];rw [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hR.le,div_eq_inv_mul]
  have hMap:MapsTo A (ball (0:ℂ) R) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,hAn,div_lt_one hR]
    exact mem_ball_zero_iff.1 hz
  have hL0:L⊆ball (0:ℂ) 1:=image_subset_iff.2 (fun z hz=>hMap (hK0 hz))
  have hJL:J '' L⊆ball (0:ℂ) 1:=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change A (H (B (A z)))∈_
    rw [hBA]
    exact hMap (hHK (mem_image_of_mem _ hz))
  obtain ⟨Q,bQ,hQ,⟨V,hVo,hLV,hQE⟩,t,ht,hQout⟩:=actual_round_disk_QC_fragment hJ hL hLn hL0 hJL
  obtain ⟨bQA,hQA⟩:=qc_comp hQ hA'
  obtain ⟨bG,hG⟩:=qc_comp hB' hQA
  let G:=B∘Q∘A
  refine ⟨G,bG,hG,⟨A⁻¹' V,hVo.preimage hA'.1.1.continuous,
    fun z hz=>hLV (mem_image_of_mem A hz),?_⟩,R*t,by nlinarith,?_⟩
  · intro z hz
    change B (Q (A z))=H z
    rw [hQE hz]
    change B (A (H (B (A z))))=H z
    rw [hBA,hBA]
  · intro z hz
    have hAout:t≤‖A z‖:=by rw [hAn,le_div_iff₀ hR];nlinarith
    change B (Q (A z))=z
    rw [hQout _ hAout,hBA]

/-- Match a global QC map fixing zero on any compact subset of a
round annulus whose image is also inside that annulus, by a new
global QC map identically fixed near both ends. -/
theorem actual_round_annulus_QC_fragment {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)(hH0:H 0=0)
    {r R:ℝ}(hr:0<r)(hrR:r<R){K:Set ℂ}(hK:IsCompact K)(hKn:K.Nonempty)
    (hK0:∀z∈K,r<‖z‖∧‖z‖<R)
    (hHK:∀z∈K,r<‖H z‖∧‖H z‖<R):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧
      (∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn G H V)∧
      (∃r' R':ℝ,r<r'∧R'<R∧∀z:ℂ,‖z‖≤r'∨R'≤‖z‖→G z=z):=by
  let L:=K∪H '' K
  have hL:IsCompact L:=hK.union (hK.image hH.1.1.continuous)
  have hLn:L.Nonempty:=hKn.mono subset_union_left
  have hL0:L⊆ball (0:ℂ) R:=by
    intro z hz
    rcases hz with h|⟨w,hw,rfl⟩
    · exact mem_ball_zero_iff.2 (hK0 z h).2
    · exact mem_ball_zero_iff.2 (hHK w hw).2
  obtain ⟨z,hz,hMax⟩:=hL.exists_isMaxOn hLn continuous_norm.continuousOn
  let R₁:ℝ:=(max r ‖z‖+R)/2
  have hR₁:r<R₁:=by dsimp [R₁];linarith [le_max_left r ‖z‖]
  have hR₁R:R₁<R:=by dsimp [R₁];have h:max r ‖z‖<R:=max_lt hrR (mem_ball_zero_iff.1 (hL0 hz));linarith
  have hLR:L⊆ball (0:ℂ) R₁:=fun w hw=>mem_ball_zero_iff.2 (by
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
  obtain ⟨F,bF,hF,⟨W,hWo,hKW,hFE⟩,t,ht,hFout⟩:=actual_disk_QC_fragment_radius hH
    (hr.trans hR₁) hK₀ hK₀n hK₀R hHK₀
  have hF0:F 0=0:=(hFE (hKW (Or.inr rfl))).trans hH0
  let T:ℝ:=(max t 0+R₁)/2
  have hT:0<T:=by dsimp [T];linarith [le_max_right t 0,hr.trans hR₁]
  have htT:t<T:=by dsimp [T];linarith [le_max_left t 0]
  have hTR:T<R₁:=by dsimp [T];have h:max t 0<R₁:=max_lt ht (hr.trans hR₁);linarith
  obtain ⟨bI,hI,hI0,hId⟩:=actual_inversion_conj_compact_QC hF hF0 hT
    (fun z hz=>hFout z (htT.le.trans hz))
  let I:=invConj F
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
  obtain ⟨J,bJ,hJ,⟨V,hVo,hMV,hJE⟩,t',ht',hJout⟩:=actual_disk_QC_fragment_radius hI
    (inv_pos.2 hr) hM hMn hMI hIM
  have hJ0:J 0=0:=(hJE (hMV (Or.inr (mem_closedBall_self (inv_nonneg.2 (hr.trans hR₁).le))))).trans hI0
  let T':ℝ:=(max t' 0+r⁻¹)/2
  have hT':0<T':=by dsimp [T'];linarith [le_max_right t' 0,inv_pos.2 hr]
  have ht'T':t'<T':=by dsimp [T'];linarith [le_max_left t' 0]
  have hT'r:T'<r⁻¹:=by dsimp [T'];have h:max t' 0<r⁻¹:=max_lt ht' (inv_pos.2 hr);linarith
  obtain ⟨bG,hG,hG0,hGid⟩:=actual_inversion_conj_compact_QC hJ hJ0 hT'
    (fun z hz=>hJout z (ht'T'.le.trans hz))
  let G:=invConj J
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
  refine ⟨G,bG,hG,⟨U,hU,hKU,?_⟩,r',R₁,hrr',hR₁R,?_⟩
  · intro z hz
    change (J z⁻¹)⁻¹=H z
    rw [hJE hz.2.1]
    change ((F (z⁻¹)⁻¹)⁻¹)⁻¹=H z
    rw [inv_inv,inv_inv,hFE hz.2.2]
  · intro z hz
    rcases hz with hz|hz
    · exact hGid z (hz.trans_lt hr'T')
    · have hz0:z≠0:=norm_ne_zero_iff.1 (((hr.trans hR₁).trans_le hz).ne')
      have hInv:‖z⁻¹‖≤R₁⁻¹:=by rw [norm_inv];exact (inv_le_inv₀ ((hr.trans hR₁).trans_le hz) (hr.trans hR₁)).2 hz
      have hMem:z⁻¹∈M:=Or.inr (mem_closedBall_zero_iff.2 hInv)
      change (J z⁻¹)⁻¹=z
      rw [hJE (hMV hMem),hId _ (hInv.trans_lt ((inv_lt_inv₀ (hr.trans hR₁) hT).2 hTR)),inv_inv]

end GeneralMultibrot.ActualAKLSAnnularQCFragment
