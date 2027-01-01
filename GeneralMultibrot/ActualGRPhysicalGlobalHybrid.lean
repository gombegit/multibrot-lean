/- Actual sewn global dynamics and the global QC extension of the
physical target chart are combined into one quantitative global
homeomorphic straightening on the genuine little return. -/
module
public import GeneralMultibrot.ActualGRPhysicalGlobalChart
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
public import GeneralMultibrot.ActualGRUniformSewnStraightening
public import GeneralMultibrot.ActualGRTargetChartGlobal
public import GeneralMultibrot.ActualLittleFillStraighteningTransfer
@[expose] public section
noncomputable section
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualLittleFillStraighteningTransfer
open GeneralMultibrot.ActualGRPhysicalGlobalChart
namespace GeneralMultibrot.ActualGRPhysicalGlobalHybrid
set_option maxHeartbeats 3000000

theorem actual_global_hybrid_chart_from_sewn {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c a:ℂ}(L:LittleReturn d c n)(h0:(0:ℂ)∈littleFill L)
    {V₀:Set ℂ}(D:DiskCoordinates V₀ (orbitPoint d c 0 n))
    {m:ℂ→ℂ}{s t:ℝ}(hs:s∈Ioo (0:ℝ) 1)(ht:t∈Ioo (s^d) 1)
    (hm:MapsTo m (ball (0:ℂ) 1) (ball 0 (s^d)))
    (hU:L.U=(D.φ∘m) '' ball 0 1)(hV:L.V=D.φ '' ball 0 (s^d))
    (hm0:D.φ (m 0)=0)
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈closedBall (0:ℂ) 1,orbitPoint d c (D.φ (m w)) n=D.φ (ω*((s:ℂ)*w)^d))
    {H E S T:ℂ≃ₜℂ}{bE bT:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E bE)(hT:NoWanderingDomains.IsQCAnalytic T bT)
    (hTform:∀z∈closedBall (0:ℂ) t,T z=D.φ z)
    {α:ℂ}(hα:α≠0)(hS:∀z:ℂ,S z=α*(E z-E (m 0)))(hS0:S (m 0)=0)
    (hQin:∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d)
    (hConj:∀z:ℂ,S (qcPower d H z)=criticalIter d a (S z))
    (hStay:∀z:ℂ,(∀j:ℕ,(qcPower d H)^[j] z∈m '' ball 0 1)→bE.μ z=0)
    (hCollar:{w|greenPotential d a w<4}⊆S '' (m '' ball 0 1)):
    a∈multibrotSet d ∧
      ∃ J:ℂ≃ₜℂ,∃ bJ:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic J bJ ∧ bJ.K≤bE.K*bT.K ∧
        J 0=0 ∧ J '' littleFill L=filledJuliaSet d a ∧
        (∀z∈L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)) ∧
        J.symm '' closedBall (0:ℂ) 8⊆L.U ∧
        (∀ z∈littleFill L,bE.μ (D.ψ z)=0)∧
        EqOn J (S∘D.ψ) L.V∧
        (∀ᵐ z∂volume,z∈littleFill L→DifferentiableAt ℂ J z):=by
  let Q:=qcPower d H
  let A:Set ℂ:=m '' ball 0 1
  have hsD : s^d ∈ Ioo (0:ℝ) 1:=⟨pow_pos hs.1 _,pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)⟩
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hV0:L.V⊆V₀:=by
    rw [hV]
    rintro _ ⟨z,hz,rfl⟩
    exact D.φb.mapsTo (ball_subset_ball hsD.2.le hz)
  have hTinv(z:ℂ)(hz:z∈L.V):T.symm z=D.ψ z:=by
    obtain ⟨w,hw,rfl⟩:=hV ▸ hz
    have hwD:=ball_subset_ball hsD.2.le hw
    have hwT:=closedBall_subset_closedBall ht.1.le (ball_subset_closedBall hw)
    rw [D.right w hwD,←hTform w hwT,T.symm_apply_apply]
  have hAeq:A=D.ψ '' L.U:=by
    rw [hU]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨D.φ (m w),⟨w,hw,rfl⟩,D.right _ (ball_subset_ball hsD.2.le (hm hw))⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,(D.right _ (ball_subset_ball hsD.2.le (hm hw))).symm⟩
  have hQconj:∀z∈L.U,Q (D.ψ z)=D.ψ ((criticalIter d c)^[n] z):=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hU ▸ hz
    change qcPower d H (D.ψ (D.φ (m w)))=D.ψ (orbitPoint d c (D.φ (m w)) n)
    rw [D.right _ (ball_subset_ball hsD.2.le (hm hw)),hQin w (ball_subset_closedBall hw),hPow w (ball_subset_closedBall hw)]
    have hPowD:ω*((s:ℂ)*w)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
      apply pow_lt_one₀ (mul_nonneg hs.1.le (norm_nonneg _)) _ (by omega:d≠0)
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt (mem_ball_zero_iff.1 hw)
    exact (D.right _ hPowD).symm
  have hTrap:D.ψ '' littleFill L={w|∀j:ℕ,Q^[j] w∈A}:=by
    rw [hAeq]
    exact trapped_image_eq L (D.ψb.injOn.mono hV0) hQconj
  have hI(z:ℂ)(hz:z∈littleFill L):∀j:ℕ,Q^[j] (D.ψ z)∈A:=by
    have h : D.ψ z∈D.ψ '' littleFill L:=mem_image_of_mem D.ψ hz
    rw [hTrap] at h
    exact h
  have hAin:A⊆ball (0:ℂ) (s^d):=image_subset_iff.2 hm
  have hBound:∀z:ℂ,(∀j:ℕ,Q^[j] z∈A)→IsBounded (range fun j:ℕ=>Q^[j] z):=by
    intro z hz
    exact isBounded_ball.subset (by rintro _ ⟨j,rfl⟩;exact hAin (hz j))
  have hForward : (S∘D.ψ) '' littleFill L⊆filledJuliaSet d a:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (bounded_conjugate_iff (S:=S) hConj _).1 (hBound _ (hI z hz))
  have hBack:filledJuliaSet d a⊆(S∘D.ψ) '' littleFill L:=by
    intro w hw
    have hIt:∀j:ℕ,S (Q^[j] (S.symm w))=(criticalIter d a)^[j] w:=by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hConj,ih]
    have hEvery:∀j:ℕ,Q^[j] (S.symm w)∈A:=by
      intro j
      have hg:greenPotential d a ((criticalIter d a)^[j] w)=0:=by
        rw [greenPotential_iterate d hd,greenPotential_zero_of_mem_filled hd hw,mul_zero]
      obtain ⟨z,hz,he⟩:=hCollar (show ((criticalIter d a)^[j] w)∈{w|greenPotential d a w<4} by rw [mem_setOf_eq,hg];norm_num)
      exact S.injective (he.trans (hIt j).symm) ▸ hz
    have hh : S.symm w∈D.ψ '' littleFill L:=by rw [hTrap];exact hEvery
    obtain ⟨z,hz,he⟩:=hh
    exact ⟨z,hz,by change S (D.ψ z)=w;rw [he,S.apply_symm_apply]⟩
  have hK:(S∘D.ψ) '' littleFill L=filledJuliaSet d a:=subset_antisymm hForward hBack
  have hD0:D.ψ 0=m 0:=
    (congrArg D.ψ hm0).symm.trans (D.right _ (ball_subset_ball hsD.2.le (hm (mem_ball_self one_pos))))
  have ha:a∈multibrotSet d:=by
    apply (mem_multibrotSet_iff_zero_mem_filled d a).2
    have h:=hForward (mem_image_of_mem (S∘D.ψ) h0)
    change S (D.ψ 0)∈filledJuliaSet d a at h
    rwa [hD0,hS0] at h
  obtain ⟨bI,hINorm,hIQ⟩:=hT.inverse_isQCAnalytic'
  have hTE : hT.1.1.homeomorph (⇑T)=T:=Homeomorph.ext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hInv:NoWanderingDomains.IsQCAnalytic T.symm bI:=by rwa [hTE] at hIQ
  obtain ⟨bAff,hAff,hAffK⟩:=actual_affine_K_one hα (-α*E (m 0))
  have hAff':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>α*(z-E (m 0))) bAff:=by
    convert hAff using 1
    funext z;ring
  obtain ⟨bS,hSQ,hSK⟩:=actual_qc_comp_bound hAff' hE
  have hSQ':NoWanderingDomains.IsQCAnalytic S bS:=by
    convert hSQ using 1
    funext z
    exact hS z
  let J:=T.symm.trans S
  obtain ⟨bJ,hJ,hJK⟩:=actual_qc_comp_bound hSQ' hInv
  have hJ':NoWanderingDomains.IsQCAnalytic J bJ:=hJ
  have hJK':bJ.K≤bE.K*bT.K:=by
    rw [hAffK,one_mul] at hSK
    exact hJK.trans (mul_le_mul hSK (coeffK_mono hINorm) (by linarith[bI.one_le_K]) (by linarith[bE.one_le_K]))
  have hForm(z:ℂ)(hz:z∈L.V):J z=S (D.ψ z):=by change S (T.symm z)=_;rw [hTinv z hz]
  have hKsub:littleFill L⊆L.V:=(littleFill_subset_U L).trans hUV
  have hJimg:J '' littleFill L=filledJuliaSet d a:=by
    rw [←hK]
    apply image_congr
    intro z hz;exact hForm z (hKsub hz)
  have hJ0:J 0=0:=by rw [hForm 0 (hKsub h0),hD0,hS0]
  have hJconj:∀z∈L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z):=by
    intro z hz
    rw [hForm _ (L.maps hz),hForm _ (hUV hz),←hQconj z hz,hConj]
  have hR:J.symm '' closedBall (0:ℂ) 8⊆L.U:=by
    have h8:=actual_round_disk_in_green4 hd ha
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,⟨z,hz,rfl⟩,he⟩:=hCollar (h8 hw)
    have hu : D.φ (m z)∈L.U:=hU.symm ▸ mem_image_of_mem (D.φ∘m) hz
    have he' : J (D.φ (m z))=w:=by
      rw [hForm _ (hUV hu),D.right _ (ball_subset_ball hsD.2.le (hm hz)),he]
    rw [←he',J.symm_apply_apply]
    exact hu
  have hEae:∀ᵐ z:ℂ,bE.μ z=0→DifferentiableAt ℂ E z:=by
    filter_upwards[hE.ae_differentiableAt,hE.2.2] with z hz hwir hZero
    apply differentiableAt_complex_of_dzbar_zero hz
    change NoWanderingDomains.dzbar E z=0
    rw[hwir,hZero,zero_mul]
  have hPull:=actual_qc_ae_pull hInv hEae
  have hHybrid:∀ᵐ z:ℂ,z∈littleFill L→DifferentiableAt ℂ J z:=by
    filter_upwards[hPull] with z hz hzK
    have hzV:z∈L.V:=hKsub hzK
    have hzV₀:z∈V₀:=hV0 hzV
    have hTz:T.symm z=D.ψ z:=hTinv z hzV
    have hZero:bE.μ (D.ψ z)=0:=hStay _ (hI z hzK)
    rw[hTz] at hz
    have hED:=hz hZero
    have hSD:DifferentiableAt ℂ S (D.ψ z):=
      ((hED.sub (differentiableAt_const _)).const_mul α).congr_of_eventuallyEq (Eventually.of_forall hS)
    have hD:DifferentiableAt ℂ D.ψ z:=(D.ψd.mono hV0).differentiableAt (L.Vopen.mem_nhds hzV)
    exact (hSD.comp z hD).congr_of_eventuallyEq
      (Filter.eventually_of_mem (L.Vopen.mem_nhds hzV) hForm)
  exact ⟨ha,J,bJ,hJ',hJK',hJ0,hJimg,hJconj,hR,fun z hz=>hStay _ (hI z hz),hForm,hHybrid⟩

end GeneralMultibrot.ActualGRPhysicalGlobalHybrid
