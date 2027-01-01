/- Fixed-label physical interpolation and true first-exit principal
family at the SAME normalized mated reference. The actual seed is
the compact restriction of the physical Wirtinger ratio to the
upper transition band. No arbitrary spatial extension or global
analytic evaluation beyond the input domain. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticPrescribedInterpolation
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
public import GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
public import GeneralMultibrot.ActualPrimitiveFixedLabelFullExterior
public import GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory TauCeti
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
open GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
open GeneralMultibrot.ActualPrimitiveAnalyticPrescribedInterpolation
open GeneralMultibrot.ActualPrimitiveFixedLabelFullExterior
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
open GeneralMultibrot.ActualFilledCollarStraightening
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
namespace GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipalFullRatio
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_fixed_label_physical_principal_full_ratio
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d){H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)
    {a' a h b c:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcd:c<(d:ℝ)*h)(had:a<c/(d:ℝ))
    (hBase:DifferentiableOn ℂ (conjugateIter d y H) {z:ℂ|matedGreen d y H z<h})
    {P:Set E}{p₀:E}(hP:IsOpen P)(hp₀:p₀∈P)
    {W:Set ℂ}(hW:IsOpen W)
    (hBand:{z:ℂ|matedGreen d y H z∈Icc a' c}⊆W)
    {M:E × ℂ→ℂ}(hM:AnalyticOnNhd ℂ M (P×ˢW))
    (hId:∀z∈W,M (p₀,z)=z)
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)(hχI:∀z,χ z∈Icc (0:ℝ) 1)
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0):
    let B:={z:ℂ|matedGreen d y H z∈Icc b c}
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
    ∃ε>0,∃Φ D:E→ℂ≃ₜℂ,∃β βΦ:E→BeltramiCoeff,∃μ:E→C(B,ℂ),
      ball p₀ ε⊆P ∧ DifferentiableOn ℂ μ (ball p₀ ε)∧μ p₀=0∧
      D p₀=Homeomorph.refl ℂ∧
      (∀p∈ball p₀ ε,‖μ p‖≤1/3)∧
      (∀p∈ball p₀ ε,∀z∉{z:ℂ|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β p).μ z=0)∧
      (∀p∈ball p₀ ε,IsQCAnalytic (Φ p) (βΦ p)∧IsPrincipalSolution (β p) (D p)∧
        (∀z,Φ p z=z+χ z • (M (p,z)-z))∧
        Tower (conjugateIter d y H) {z:ℂ|matedGreen d y H z<h}
          (refRotation (conjugateIter d y H)) (seedExt (μ p)) (β p).μ∧
        (∀ᵐ z:ℂ,c/(d:ℝ)<matedGreen d y H z→(βΦ p).μ z=(β p).μ z)∧
        DifferentiableOn ℂ ((D p)∘conjugateIter d y H∘(D p).symm)
          ((D p) '' {z:ℂ|matedGreen d y H z<h})∧
        DifferentiableOn ℂ ((Φ p)∘(D p).symm)
          ((D p) '' {z:ℂ|c/(d:ℝ)<matedGreen d y H z}))∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 q.2)
        (ball p₀ ε ×ˢ {z:ℂ|matedGreen d y H z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)∧
      (∀p∈ball p₀ ε,ContDiff ℝ 1 (⇑(Φ p):ℂ→ℂ)∧
        (∀z:B,μ p z=dzbar (Φ p) z/dz (Φ p) z)∧
        (∀z,c/(d:ℝ)<matedGreen d y H z→
          matedGreen d y H z∉Icc b c→dzbar (Φ p) z/dz (Φ p) z=0)):=by
  dsimp only
  let τ:=matedGreen d y H
  let B:={z:ℂ|τ z∈Icc b c}
  let V:={z:ℂ|τ z∈Ioo a' c}
  let K:={z:ℂ|τ z∈Icc a b}
  have hτ:=matedGreen_continuous hd y H
  have hV:IsOpen V:=isOpen_Ioo.preimage hτ
  have hK:IsCompact K:=isCompact_matedGreenSet hd y H isCompact_Icc
  have hBc:IsCompact B:=isCompact_matedGreenSet hd y H isCompact_Icc
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 hBc
  have hVCsub:closure V⊆{z:ℂ|τ z∈Icc a' c}:=
    closure_minimal (fun z hz=>⟨hz.1.le,hz.2.le⟩) (isClosed_Icc.preimage hτ)
  have hVC:IsCompact (closure V):=
    (isCompact_matedGreenSet hd y H isCompact_Icc).of_isClosed_subset isClosed_closure hVCsub
  letI:CompactSpace (closure V):=isCompact_iff_compactSpace.1 hVC
  have hKV:K⊆V:=fun z hz=>⟨haa.trans_le hz.1,hz.2.trans_lt hbc⟩
  have hVW:closure V⊆W:=hVCsub.trans hBand
  have hχ0:∀z∉closure V,χ z=0:=by
    intro z hz
    have hNV:z∉V:=fun he=>hz (subset_closure he)
    change ¬(a'<τ z∧τ z<c) at hNV
    by_cases hLow':τ z≤a'
    · exact hLow z hLow'
    · exact hHigh z (not_lt.mp (fun hc=>hNV ⟨lt_of_not_ge hLow',hc⟩))
  obtain ⟨ε,hε,φ,m,hεP,_,_,_,_,hm,hm0,hφ⟩:=
    actual_analytic_prescribed_interpolation hP hp₀ hK hV hW hKV hVC hVW hM hId
      hχ hχI hPlateau hχ0
  -- The upper boundary of the seed is a true positive-level
  -- frontier. This proves B⊂closure V, including τ=c.
  have hBV:B⊆closure V:=by
    intro z hz
    have hbz:a'<τ z:=haa.trans (hah.trans (hhb.trans_le hz.1))
    rcases lt_or_eq_of_le hz.2 with hlt|he
    · exact subset_closure (show z∈V from ⟨hbz,hlt⟩)
    · -- At τ=c the physical cutoff is identically zero on the
      -- outer side; if V fails to approach z, its ratio is zero.
      -- The literal Green frontier needs the connected-base input.
      have hc0:0<c:=ha'.trans (haa.trans (hah.trans (hhb.trans hbc)))
      have hFr:frontier {w:ℂ|τ w<c}={w:ℂ|τ w=c}:=
        physicalGreen_frontier hd hy H.symm hc0
      have hzFr:z∈frontier {w:ℂ|τ w<c}:=by rw[hFr];exact he
      apply _root_.mem_closure_iff.2
      intro N hN hzN
      obtain ⟨w,hwN,hwC⟩:=_root_.mem_closure_iff.1 hzFr.1
        (N∩{w:ℂ|a'<τ w}) (hN.inter (isOpen_lt continuous_const hτ)) ⟨hzN,hbz⟩
      exact ⟨w,hwN.1,⟨hwN.2,hwC⟩⟩
  obtain ⟨L,hLn,hL⟩:=actual_compact_seed_restrict hBc hVC hBV
  let μ:E→C(B,ℂ):=L∘m
  have hμ:DifferentiableOn ℂ μ (ball p₀ ε):=L.differentiable.comp_differentiableOn hm
  have hμ0:μ p₀=0:=by simp[μ,hm0]
  have hμB:∀p∈ball p₀ ε,‖μ p‖<1:=fun p hp=>
    (hLn _).trans_lt ((hφ p hp).1.trans_lt (by norm_num))
  obtain ⟨β,F,D,hPsol,hHol,hTower,hSupp,hZero,hJoint⟩:=
    actual_fixed_mated_green_reference_full hd y hH
      (ha'.trans (haa.trans hah)) hhb hbc.le hcd hBase hBc
      (fun z hz=>hz) isOpen_ball hμ hμB
  classical
  let βΦ(p:E):BeltramiCoeff:=if hp:p∈ball p₀ ε then
    ((hφ p hp).2.2.2.1).choose else β p
  let Φ(p:E):ℂ≃ₜℂ:=if hp:p∈ball p₀ ε then
    ((hφ p hp).2.2.1).homeomorph (φ p) else Homeomorph.refl ℂ
  have hΦ(p:E)(hp:p∈ball p₀ ε):(⇑(Φ p):ℂ→ℂ)=φ p:=by
    dsimp[Φ];rw[dite_eq_left hp];funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hΦQ(p:E)(hp:p∈ball p₀ ε):IsQCAnalytic (Φ p) (βΦ p):=by
    rw[hΦ p hp]
    dsimp[βΦ];rw[dite_eq_left hp]
    exact ((hφ p hp).2.2.2.1).choose_spec
  have hΦEq(p:E)(hp:p∈ball p₀ ε)(z:ℂ):Φ p z=z+χ z •(M (p,z)-z):=by
    rw[show Φ p z=φ p z from congrFun (hΦ p hp) z]
    exact (hφ p hp).2.2.2.2.1 z
  have hD0:D p₀=Homeomorph.refl ℂ:=by
    ext z
    rw[show D p₀ z=F p₀ z from congrFun (hPsol p₀ (mem_ball_self hε)).2 z,
      hZero p₀ (mem_ball_self hε) hμ0]
    rfl
  have hRatio(p:E)(hp:p∈ball p₀ ε):
       ∀ᵐ z:ℂ,c/(d:ℝ)<τ z→(βΦ p).μ z=(β p).μ z:=by
    filter_upwards[GeneralMultibrot.RigidityMRMT.qc_good_differential (hΦQ p hp)] with z hz hZ
    have hΦμ:(βΦ p).μ z=dzbar (Φ p) z/dz (Φ p) z:=by
      have he : dzbar (Φ p) z=(βΦ p).μ z*dz (Φ p) z := hz.2.2.2.2
      have hn : dz (Φ p) z ≠ 0 := hz.2.2.1
      rw[he,mul_div_cancel_right₀ _ hn]
    rw[hΦμ]
    by_cases hBz:z∈B
    · have hzB:τ z∈Icc b c:=hBz
      have hOut: z∉{z:ℂ|τ z<h}:=not_lt.mpr (hhb.le.trans hzB.1)
      rw[(hTower p hp).out z hOut,show seedExt (μ p) z=(μ p) ⟨z,hBz⟩ from seedExt_mem (μ p) ⟨z,hBz⟩]
      rw[show μ p ⟨z,hBz⟩=m p ⟨z,hBV hBz⟩ from hL _ _]
      have hR: m p ⟨z,hBV hBz⟩=
        conjWirtingerDeriv (φ p) z 1 / wirtingerDeriv (φ p) z 1:=
        (hφ p hp).2.2.2.2.2.2.2.1 ⟨z,hBV hBz⟩
      rw[hR,hΦ p hp]
      simp [dz,dzbar,wirtingerDeriv_apply,conjWirtingerDeriv_apply]
    · have hZeroB:(β p).μ z=0:=by
        apply hSupp p hp
        rintro (hLz|hRz)
        · exact (not_le_of_gt hZ) hLz.2
        · exact hBz hRz
      have hHolΦ:DifferentiableAt ℂ (Φ p) z:=by
        have hCase:τ z<b∨c<τ z:=by
          by_contra hn
          push_neg at hn
          exact hBz hn
        rcases hCase with hzb|hcz
        · have hzA:a<τ z:=had.trans hZ
          have hzW:z∈W:=hBand ⟨haa.le.trans hzA.le,hzb.le.trans hbc.le⟩
          have hEq:(Φ p:ℂ→ℂ)=ᶠ[𝓝 z](fun w=>M (p,w)):=by
            filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioo_mem_nhds hzA hzb)] with w hw
            rw[hΦEq p hp w,hPlateau w ⟨hw.1.le,hw.2.le⟩,one_smul];ring
          exact (((hM (p,z) ⟨hεP hp,hzW⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt).congr_of_eventuallyEq hEq
        · have hEq:(Φ p:ℂ→ℂ)=ᶠ[𝓝 z]id:=by
            filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioi_mem_nhds hcz)] with w hw
            rw[hΦEq p hp w,hHigh w hw.le,zero_smul,add_zero];rfl
          exact differentiableAt_id.congr_of_eventuallyEq hEq
      rw[hZeroB,dzbar_eq_zero_of_differentiableAt_complex hHolΦ,zero_div]
  refine ⟨ε,hε,Φ,D,β,βΦ,μ,hεP,hμ,hμ0,hD0,
    (fun p hp=>(hLn _).trans (hφ p hp).1),hSupp,?_,?_,?_⟩
  · intro p hp
    have hDsol:IsPrincipalSolution (β p) (D p):=(hPsol p hp).2.symm ▸ (hPsol p hp).1
    have hDQC:IsQCAnalytic (D p) (β p):=hDsol.isQCAnalytic
    exact ⟨hΦQ p hp,hDsol,hΦEq p hp,hTower p hp,hRatio p hp,hHol p hp,
      actual_local_QC_quotient_holomorphic (hΦQ p hp) hDQC
        (isOpen_lt continuous_const hτ) (hRatio p hp)⟩
  · intro q hq
    apply (hJoint q hq).congr
    have ht : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
    filter_upwards [ht.eventually_mem (isOpen_ball.mem_nhds hq.1)] with w hw
    exact (congrFun (hPsol w.1 hw).2 w.2).symm
  · intro p hp
    refine ⟨by rw[hΦ p hp];exact (hφ p hp).2.1,?_,?_⟩
    · intro z
      rw[show μ p z=m p ⟨z,hBV z.2⟩ from hL _ _]
      have hR: m p ⟨z,hBV z.2⟩=
        conjWirtingerDeriv (φ p) z 1 / wirtingerDeriv (φ p) z 1:=
        (hφ p hp).2.2.2.2.2.2.2.1 ⟨z,hBV z.2⟩
      rw[hR,hΦ p hp]
      simp[dz,dzbar,wirtingerDeriv_apply,conjWirtingerDeriv_apply]
    · intro z hZ hBz
      have hHolΦ:DifferentiableAt ℂ (Φ p) z:=by
        have hCase:τ z<b∨c<τ z:=by
          by_contra hn
          push_neg at hn
          exact hBz hn
        rcases hCase with hzb|hcz
        · have hzA:a<τ z:=had.trans hZ
          have hzW:z∈W:=hBand ⟨haa.le.trans hzA.le,hzb.le.trans hbc.le⟩
          have hEq:(Φ p:ℂ→ℂ)=ᶠ[𝓝 z](fun w=>M (p,w)):=by
            filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioo_mem_nhds hzA hzb)] with w hw
            rw[hΦEq p hp w,hPlateau w ⟨hw.1.le,hw.2.le⟩,one_smul];ring
          exact (((hM (p,z) ⟨hεP hp,hzW⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt).congr_of_eventuallyEq hEq
        · have hEq:(Φ p:ℂ→ℂ)=ᶠ[𝓝 z]id:=by
            filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioi_mem_nhds hcz)] with w hw
            rw[hΦEq p hp w,hHigh w hw.le,zero_smul,add_zero];rfl
          exact differentiableAt_id.congr_of_eventuallyEq hEq
      rw[dzbar_eq_zero_of_differentiableAt_complex hHolΦ,zero_div]

end GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipalFullRatio
