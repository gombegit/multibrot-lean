/- Fixed scalar smallness for true fitted moving-label frames.
The model limit y may differ from every sample label. Compact
marked-frame convergence, frontier lower approximation, the
actual common source kernel and the elected reverse projector
give a zero at the actual limiting Tan on the fixed chart.
No moving label is artificially set equal to y. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRoomWithRawInverse
public import GeneralMultibrot.ActualPrimitiveMovingFrameLimitPhysicalTrap
public import GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
public import GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
public import GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRoomWithRawInverse
open GeneralMultibrot.ActualPrimitiveMovingFrameLimitPhysicalTrap
open GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.ActualPrimitiveWeakModelChart
namespace GeneralMultibrot.ActualPrimitiveFittedMovingLabelLimitSelectsScalar
set_option maxHeartbeats 7000000

theorem actual_fitted_moving_label_limit_selects_scalar
    {d:ℕ}(hd:2≤d)(X:JetChart d hd)
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ)
    (D:BoundaryScalarDatum X.toCopyCorridorRoomChart)
    (hRev:BoundaryScalarReverse D Δ ξ)(hy:X.a≠0)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀a∈Y,a∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d a u=u∧‖(d:ℂ)*u^(d-1)‖<1)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    (T:ℕ→CorridorFrame d Y b B C ρ)
    (hHybrid:∀F:CorridorFrame d Y b B C ρ,∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧J ''fill F.L=filledJuliaSet d F.a∧
      (∀ᵐ z:ℂ,z∈fill F.L→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d F.a (J z)<ξ→z∈F.L.U)∧
      (∀z,greenPotential d F.a (J z)<ξ→J (F.P z)=criticalIter d F.a (J z)))
    (hFit:∀j,JetCorridorFits (T j).L X)
    (hLabel:Tendsto (fun j=>(T j).a) atTop (𝓝 X.a))
    (q:ℕ→Tan d (cap d X.a X.J.symm D.e))
    (hEq:∀j,EqOn (fn (q j)) (T j).P (closure (cap d X.a X.J.symm D.e)))
    (p:Tan d (cap d X.a X.J.symm D.e))
    (hLim:Tendsto q atTop (𝓝 p)):
    D.Ψ p=0∧Tendsto (fun j=>D.Ψ (q j)) atTop (𝓝 0):=by
  let f j:ℂ→ℂ:=(T j).L.source.φ
  let g j:ℂ→ℂ:=(T j).L.target.φ
  let P j:ℂ→ℂ:=(T j).P
  let a j:ℂ:=(T j).a
  let K j:Set ℂ:=fill (T j).L
  let l:Ultrafilter ℕ:=hyperfilter ℕ
  have hl:(l:Filter ℕ)≤atTop:=Nat.hyperfilter_le_atTop
  have hEach(j:ℕ):∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧J ''K j=filledJuliaSet d (a j)∧
      (∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d (a j) (J z)<ξ→z∈(T j).L.U)∧
      (∀z,greenPotential d (a j) (J z)<ξ→J (P j z)=criticalIter d (a j) (J z)):=hHybrid (T j)
  choose J β hJ hJK hJ0 hMap hAE hRoom hConj using hEach
  have hJG(j:ℕ):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  have hTrap(j:ℕ):K j⊆closure X.model.W:=by
    have hInv:MapsTo (P j) (K j) (K j):=fun z hz k=>by rw[←iterate_succ_apply];exact hz (k+1)
    have him:K j=(J j).symm ''filledJuliaSet d (a j):=by rw[←hMap j,image_image];simp
    have hKc:IsPreconnected (K j):=him.symm ▸
      ((connected_filledJulia_and_boundary hd (hYM (T j).label)).1.isPreconnected.image _
        (J j).symm.continuous.continuousOn)
    have hKcl:IsClosed (K j):=(him.symm ▸ (isCompact_filledJuliaSet hd (a j)).image (J j).symm.continuous).isClosed
    have hNear:∀z∈closure X.model.W,dist (P j z) (X.G z)≤X.model.R:=fun z hz=>
      ((hFit j).1.2.2.2.1 z hz).le.trans (half_le_self X.model.Rpos.le)
    have hFr:∀z∈frontier X.model.W,P j z∉X.model.Q:=(X.model.robust (P j) hNear).2.2
    have hSub:K j⊆X.model.W:=by
      apply hKc.subset_of_closure_inter_subset X.model.Wopen
        ⟨0,(T j).zero,X.model.HW (subset_closure X.model.zero)⟩
      intro z hz
      by_contra hOut
      have hFrz:z∈frontier X.model.W:=by rw[X.model.Wopen.frontier_eq];exact ⟨hz.1,hOut⟩
      exact hFr z hFrz ((hFit j).1.2.2.1 (hInv hz.2))
    exact hSub.trans subset_closure
  obtain ⟨bK,CK,hbK,hCK,hAnch⟩:=actual_uniform_framed_core_anchors hd hb hB hC hρ hρ1
  have hCore(j:ℕ):K j⊆closedBall (0:ℂ) CK∧(∃z∈K j,bK≤‖z‖):=
    hAnch (T j).L (T j).zero (T j).fLo (T j).gHi (T j).critical (T j).nest
  have hF(j:ℕ):DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B:=
    ⟨(T j).L.source.φd,(T j).L.source.φb.injOn,
      by change ‖(T j).L.source.φ 0‖≤C;rw[(T j).L.source.φ0,norm_zero];exact hC,
      (T j).fLo,(T j).fHi⟩
  have hG(j:ℕ):DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B:=
    ⟨(T j).L.target.φd,(T j).L.target.φb.injOn,
      by change ‖(T j).L.target.φ 0‖≤C;rw[(T j).L.target.φ0];exact (T j).critical,
      (T j).gLo,(T j).gHi⟩
  obtain ⟨G,F,u,H,βH,N,hu,huLim,hH,hH0,hHM,hN,hKN,hNU,hConjH,hAEH,hGd,hfLim,hgLim,
    hω,hJet,hGLim,hKupper,hNest,⟨A,hKraw,hRawInv⟩,r,hr,hKr⟩:=
    actual_corridor_atlas_frame_limit_core_room_with_raw_inverse l hd hb hρ1 hF hG
      (fun j=>by change (T j).L.source.φ ''ball 0 1⊆_;rw[(T j).L.source.φb.image_eq];exact (T j).nest)
      (fun j=>(T j).L.source.φ0) (fun j=>(T j).L.phase) (fun j=>(T j).jet) (fun j=>(T j).L.power)
      hY hYM hClass (fun j=>(T j).label) hJG hJ0 hMap hJ hAE hbK
      (fun j=>(hCore j).1) (fun j=>(hCore j).2) hξ
      (fun j z hz=>by rw[(T j).L.source.φb.image_eq];exact hRoom j z hz) hConj
  have huX:u=X.a:=tendsto_nhds_unique huLim (hLabel.mono_left hl)
  have hKQ:fill F⊆X.model.Q:=by
    rw[hKraw]
    exact actual_moving_label_limit_core_in_same_Q hd (huX.symm ▸ hy)
      (fun j=>hYM (T j).label) huLim hRawInv X.model
      (Eventually.of_forall fun j=>by
        rw[←hMap j,image_image]
        simpa using hTrap j)
  have h0F:(0:ℂ)∈fill F:=by
    have h0M:(0:ℂ)∈filledJuliaSet d u:=(mem_multibrotSet_iff_zero_mem_filled d u).1 (hYM hu)
    have h0I:(0:ℂ)∈H ''fill F:=hHM.symm ▸ h0M
    obtain ⟨z,hz,hz0⟩:=h0I
    have he:z=0:=H.injective (hz0.trans hH0.symm)
    exact he ▸ hz
  have hUp0:(0:ℂ)∈X.Up:=X.Wsub (subset_closure (X.model.HW (subset_closure X.model.zero)))
  have hUpF:X.Up⊆F.U:=by
    have h:=actual_frame_kernel_contains_common_room l F.source.φd hfLim
      (Eventually.of_forall fun j=>⟨(hF j).1,(hF j).2.1,(T j).L.source.φ0⟩)
      X.Upopen X.Upconn hUp0
      (fun Z _ hZ=>Eventually.of_forall fun j=>by
        change Z⊆(T j).L.source.φ ''ball 0 1
        rw[(T j).L.source.φb.image_eq]
        exact hZ.trans (subset_closure.trans (hFit j).1.1))
    rw[F.source.φb.image_eq] at h
    exact h
  have h0:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self one_pos
  have hDf: Tendsto (fun j=>deriv (f j) 0) l (𝓝 (deriv F.source.φ 0)):=
    (hfLim.deriv (Eventually.of_forall fun j=>(hF j).1) isOpen_ball).tendsto_at h0
  have hDg: Tendsto (fun j=>deriv (g j) 0) l (𝓝 (deriv F.target.φ 0)):=
    (hgLim.deriv (Eventually.of_forall fun j=>(hG j).1) isOpen_ball).tendsto_at h0
  have hCrit:‖G 0‖≤C:=le_of_tendsto (hGLim.tendsto_at (fill_sub_source F h0F)).norm
    (Eventually.of_forall fun j=>(T j).critical)
  let T₀:CorridorFrame d Y b B C ρ:=⟨G,F,h0F,
    le_of_tendsto_of_tendsto tendsto_const_nhds hDf.norm (Eventually.of_forall fun j=>(T j).fLo),
    le_of_tendsto hDf.norm (Eventually.of_forall fun j=>(T j).fHi),
    le_of_tendsto_of_tendsto tendsto_const_nhds hDg.norm (Eventually.of_forall fun j=>(T j).gLo),
    le_of_tendsto hDg.norm (Eventually.of_forall fun j=>(T j).gHi),
    hCrit,subset_closure.trans hNest,hJet,u,hu,H,βH,hH,hH0,hHM,N,hN,hKN,hConjH,hAEH⟩
  have hNear:∀z∈closure X.model.W,dist (G z) (X.G z)≤X.model.R:=by
    intro z hz
    have hzF:=hUpF (X.Wsub hz)
    exact le_of_tendsto ((hGLim.tendsto_at hzF).dist tendsto_const_nhds)
      (Eventually.of_forall fun j=>((hFit j).1.2.2.2.1 z hz).le.trans (half_le_self X.model.Rpos.le))
  have hEqp:EqOn (fn p) G (closure (cap d X.a X.J.symm D.e)):=by
    intro z hz
    have hzF:=hUpF (X.Wsub (subset_closure (D.room hz)))
    have hQ:Tendsto (fun j=>fn (q j) z) l (𝓝 (fn p z)):=by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards[Metric.tendsto_nhds.1 (hLim.mono_left hl) ε hε] with j hj
      rw[dist_eq_norm] at *
      exact (fn_sub_le (q j) p hz).trans_lt hj
    exact tendsto_nhds_unique hQ ((hGLim.tendsto_at hzF).congr (fun j=>(hEq j hz).symm))
  have hZ:D.Ψ p=0:=actual_boundary_scalar_zero_of_corridor_frame hd D hRev hYM
    T₀ huX (hHybrid T₀) hKQ hNear p hEqp
  have hp:p∈ball D.p₀ D.r:=by
    apply mem_ball.2
    rw[dist_eq_norm]
    exact (tan_dist_le X.model.Rpos.le (fun z hz=>by
      rw[hEqp hz,D.base hz]
      exact (by simpa only[dist_eq_norm] using hNear z (subset_closure (D.room hz))))).trans_lt D.radiusSmall
  have hT: Tendsto (fun j=>D.Ψ (q j)) atTop (𝓝 (D.Ψ p)):=(D.analytic p hp).continuousAt.tendsto.comp hLim
  rw[hZ] at hT
  exact ⟨hZ,hT⟩

end GeneralMultibrot.ActualPrimitiveFittedMovingLabelLimitSelectsScalar
