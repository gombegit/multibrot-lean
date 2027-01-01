/- Exact hTransSeq for one elected finite physical atlas. The
recovery callback is the literal common-frame version of the
actual weak-copy degree-only atlas theorem. Same old chart, same
new chart, same physical parameter sequence, exact measured
domains and original physical scalar maps throughout. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarZeroLimit
public import GeneralMultibrot.ActualPrimitiveRecoveredPhysicalChartScalarSequence
public import GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
public import GeneralMultibrot.ActualPrimitiveChartNorm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBoundaryScalarZeroLimit
open GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
open GeneralMultibrot.ActualPrimitiveRecoveredPhysicalChartScalarSequence
open GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
set_option maxHeartbeats 10000000

theorem actual_selected_physical_frontier_sequence
    {d:ℕ}(hd:2≤d){I S:Type*}[Finite I]
    (X:I→JetChart d hd){y:ℂ}(hy:y∈frontier (multibrotSet d))(hy0:y≠0)
    (hX:∀i,(X i).a=y)
    {Δ ξ:ℝ}(D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
    {Y:Set ℂ}{b B C ρ r ρ₀ s b₀ M₀:ℝ}
    (hr:0<r)(hr1:r<1)(hρ:0≤ρ)(hρr:ρ<r^d)(hρ1:ρ<1)
    (hρ0:0≤ρ₀)(hs0:(1:ℝ)/2<s)(hs1:s<1)(hsρ:ρ₀<s^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hCompact:∀{G:ℂ→ℂ}(L:Frame d G)
      (hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
      (hFill:fill L⊆L.source.φ ''closedBall (0:ℂ) r)
      (hSrc:b≤‖deriv L.source.φ 0‖)(hTar:‖deriv L.target.φ 0‖≤B),
      ∃M:Frame d G,closure M.U⊆L.U∧closure M.V⊆L.V∧fill M=fill L∧
        (∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)∧b₀≤‖deriv M.source.φ 0‖∧
        (∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀))
    (hUniform:∀{F:ℂ→ℂ}(N:Frame d F)(hZero:(0:ℂ)∈fill N)
      (hCut:∀z∈closure N.U,‖N.target.ψ z‖≤(1+ρ₀/s^d)/2)
      (hRat:‖deriv N.target.φ 0‖≤(4*M₀/b₀)*‖deriv N.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill N=filledJuliaSet d y)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill N⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill N=filledJuliaSet d y∧
        (∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z)))
    (n:S→ℕ)(σ a:S→ℂ)(L:S→ℝ)
    (hp:∀u,3≤n u+1)(hσ:∀u,(σ u)^(d-1)=(d:ℂ)^(n u))
    (hCap:∀u i,(X i).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    (Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u))
    (q:∀u i,ℂ→Tan d (cap d (X i).a (X i).J.symm (D i).datum.e))
    (W:S→I→Set ℂ)(hW:∀u i,IsOpen (W u i))
    (hCl:∀u i,closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))⊆W u i)
    (hEq:∀u i c,c∈W u i→EqOn (fn (q u i c)) (actualReturn d (n u) (σ u) c)
        (closure (cap d (X i).a (X i).J.symm (D i).datum.e)))
    (Ψ:S→I→ℂ→ℂ)(hΨ:∀u i c,Ψ u i c=(D i).datum.Ψ (q u i c))
    (hRecover:∀(i:I)(u:ℕ→S)(c:ℕ→ℂ)
      (G:ℂ→ℂ)(hG:DifferentiableOn ℂ G (X i).Up)(hβ:G 0≠0)
      (K O:Set ℂ)(H:ℂ≃ₜℂ)(β:BeltramiCoeff),
      IsCompact K→IsPreconnected K→IsPreconnected Kᶜ→K.Nontrivial→
      (0:ℂ)∈K→(1:ℂ)∈K→
      (fun z:ℂ=>G 0*z) ''K⊆(X i).Up→MapsTo G ((fun z:ℂ=>G 0*z) ''K) (X i).model.Q→
      IsOpen O→((fun z:ℂ=>G 0*z) ''K)⊆O→O⊆(X i).Up→
      IsQCAnalytic H β→H 0=0→
      H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d (X i).a→
      (∀z∈O,H (G z)=criticalIter d (X i).a (H z))→
      (∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z)→
      (∀k,c k∈closure ((X i).model.openClass d (n (u k)+1)
        (coeffScale d (n (u k)) (σ (u k))) (X i).cap (X i).Up (a (u k))))→
      TendstoLocallyUniformlyOn (fun k=>actualReturn d (n (u k)) (σ (u k)) (c k)) G atTop (X i).Up→
      ∃j:I,∃t:ℕ→ℕ,Tendsto t atTop atTop∧∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧
        ∃F:CorridorFrame d Y b B C ρ,
          F.a=(X i).a∧fill F.L=(fun z:ℂ=>G 0*z) ''K∧EqOn F.P G (F.L.U∩(X i).Up)∧
          F.J=H∧JetCorridorFits F.L (X j)∧
          TendstoLocallyUniformlyOn (fun k=>actualReturn d (n (u (t k))) (σ (u (t k))) (c (t k))) F.P l F.L.U∧
          (∀ᶠ k in l,c (t k)∈(X j).model.openClass d (n (u (t k))+1)
            (coeffScale d (n (u (t k))) (σ (u (t k)))) (X j).cap (X j).Up (a (u (t k)))∧
            jetError (X j) (actualReturn d (n (u (t k))) (σ (u (t k))) (c (t k)))<1)):
    ∀(u:ℕ→S)(i:ℕ→I)(c:ℕ→ℂ),
      (∀k,c k∈frontier (physicalOO (n:=n (u k)) (X (i k)) (σ (u k)) (a (u k)) (L (u k))))→
      Tendsto (fun k=>‖Ψ (u k) (i k) (c k)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃t:ℕ→ℕ,Tendsto t atTop atTop∧
      ∀ᶠ k in atTop,∃j:I,c (t k)∈physicalOO (n:=n (u (t k))) (X j) (σ (u (t k))) (a (u (t k))) (L (u (t k)))∧
        jetError (X j) (actualReturn d (n (u (t k))) (σ (u (t k))) (c (t k)))≤1∧
        ∀ᶠ w in 𝓝 (c (t k)),‖Ψ (u (t k)) j w‖≤κ*‖Ψ (u (t k)) (i (t k)) w‖:=by
  intro u i c hF hRes
  obtain ⟨i₀,t₀,ht₀,hi⟩:=actual_fixed_chart_on_cofinal_subsequence
    (fun k j=>i k=j) (Eventually.of_forall fun k=>⟨i k,rfl⟩)
  let u₀:=u∘t₀
  let c₀:=c∘t₀
  have hF₀:∀k,c₀ k∈closure (physicalOO (n:=n (u₀ k)) (X i₀) (σ (u₀ k)) (a (u₀ k)) (L (u₀ k))):=by
    intro k
    change c (t₀ k)∈closure (physicalOO (n:=n (u (t₀ k))) (X i₀) (σ (u (t₀ k))) (a (u (t₀ k))) (L (u (t₀ k))))
    rw[←hi k]
    exact frontier_subset_closure (hF (t₀ k))
  have hR₀:Tendsto (fun k=>‖(D i₀).datum.Ψ (q (u₀ k) i₀ (c₀ k))‖) atTop (𝓝 0):=by
    apply (hRes.comp ht₀.tendsto_atTop).congr
    intro k
    simp only[Function.comp_apply]
    rw[show i (t₀ k) = i₀ from hi k,hΨ];rfl
  obtain ⟨t₁,ht₁,G,hG,hConv,p,hpG,hpball,hpzero,hpLim,hβ,K,O,H,β,
    hK,hKc,hKf,hKn,hK0,hK1,hKUp,hKMap,hO,hKO,hOUp,hH,hH0,hHImg,hConj,hAE⟩:=
    actual_boundary_datum_zero_limit hd (X i₀) (D i₀).datum ((hX i₀).symm ▸ hy0)
      (n∘u₀) (σ∘u₀) (a∘u₀) c₀ (L∘u₀) (fun k=>hp (u₀ k)) (fun k=>hσ (u₀ k))
      (fun k=>hCap (u₀ k) i₀) (fun k=>ha (u₀ k)) (fun k=>hU (u₀ k)) hF₀
      (fun k=>q (u₀ k) i₀) (fun k=>hEq _ _ _ (hCl _ _ (hF₀ k))) hR₀
  let u₁:=u₀∘t₁
  let c₁:=c₀∘t₁
  obtain ⟨j,t₂,ht₂,l,hl,F,hLabel,hFill,hSame,hJ,hFit,hConvP,hEnter⟩:=
    hRecover i₀ u₁ c₁ G hG hβ K O H β hK hKc hKf hKn hK0 hK1 hKUp hKMap hO hKO hOUp hH hH0
      hHImg hConj hAE (fun k=>closure_mono inter_subset_left (hF₀ (t₁ k))) hConv
  have hKQ₁:fill F.L⊆(X i₀).model.Q:=by
    rw[hFill]
    intro z hz
    have hzM:H z∈filledJuliaSet d (X i₀).a:=hHImg ▸ mem_image_of_mem H hz
    obtain ⟨w,hw⟩:=criticalIter_surjective d (by omega) (X i₀).a (H z)
    have hwK:w∈filledJuliaSet d (X i₀).a:=by
      have hpre: w∈criticalIter d (X i₀).a ⁻¹'filledJuliaSet d (X i₀).a:=by
        change criticalIter d (X i₀).a w∈filledJuliaSet d (X i₀).a
        rw[hw];exact hzM
      rwa[preimage_filledJuliaSet hd _] at hpre
    have hz':H.symm w∈(fun z:ℂ=>G 0*z) ''K:=by
      obtain ⟨v,hv,hvEq⟩:=hHImg.symm ▸ hwK
      exact (H.injective (hvEq.trans (H.apply_symm_apply w).symm)) ▸ hv
    have he:G (H.symm w)=z:=by apply H.injective;rw[hConj _ (hKO hz'),H.apply_symm_apply,hw]
    rw[←he]
    exact hKMap hz'
  have hCut:∀z∈closure F.L.U,‖F.L.target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (F.L.target.φ ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        (F.L.target.φd.continuousOn.mono (closedBall_subset_ball hρ1))
    intro z hz
    obtain ⟨v,hv,rfl⟩:=closure_minimal F.nest hCompact.isClosed hz
    rw[F.L.target.right _ (closedBall_subset_ball hρ1 hv)]
    exact mem_closedBall_zero_iff.1 hv
  have hInner:=actual_frame_core_strict_inner_disk (by omega:0<d) F.L hr hr1 hρr hCut
  obtain ⟨M,hMU,hMV,hMK,hCutM,hSrc,hTar⟩:=hCompact F.L hCut (hInner.trans (image_mono ball_subset_closedBall)) F.fLo F.gHi
  let N:=O∩M.U
  have hMN:fill M⊆N:=subset_inter (by rw[hMK,hFill];exact hKO) (fill_sub_source M)
  have hMMap:H ''fill M=filledJuliaSet d y:=by rw[hMK,hFill,hHImg,hX i₀]
  have hMAE:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ H z:=by rw[hMK,hFill];exact hAE
  have hMConj:∀z∈N,H (F.P z)=criticalIter d y (H z):=by
    intro z hz
    rw[hSame ⟨hMU (subset_closure hz.2),hOUp hz.1⟩,←hX i₀]
    exact hConj z hz.1
  let u₂:=u₁∘t₂
  let c₂:=c₁∘t₂
  have hOldC:∀k,c₂ k∈closure (physicalOO (n:=n (u₂ k)) (X i₀) (σ (u₂ k)) (a (u₂ k)) (L (u₂ k))) :=
    fun k=>hF₀ (t₁ (t₂ k))
  have hGood:∀ᶠ k in l,c₂ k∈physicalOO (n:=n (u₂ k)) (X j) (σ (u₂ k)) (a (u₂ k)) (L (u₂ k))∧
      jetError (X j) (actualReturn d (n (u₂ k)) (σ (u₂ k)) (c₂ k))<1:=hEnter.mono fun k hk=>
      ⟨⟨hk.1,(actual_physicalOO_geometry hd (hp (u₂ k)) (X i₀) (σ (u₂ k)) (a (u₂ k))
        (hCap (u₂ k) i₀) (ha (u₂ k)) (hU (u₂ k))).2.2.1 (hOldC k)⟩,hk.2⟩
  have hSc:∀ᶠ k in l,(scalePolynomial d (n (u₂ k)) (σ (u₂ k))).eval (c₂ k)≠0:=
    Eventually.of_forall fun k=>
      ((actual_physicalOO_geometry hd (hp (u₂ k)) (X i₀) (σ (u₂ k)) (a (u₂ k))
        (hCap (u₂ k) i₀) (ha (u₂ k)) (hU (u₂ k))).2.2.2.1 _ (hOldC k)).1
  have hCloseG:∀z∈closure (X i₀).model.W,dist (G z) ((X i₀).G z)≤(X i₀).model.R:=by
    intro z hz
    apply le_of_tendsto ((hConv.tendsto_at ((X i₀).Wsub hz)).dist tendsto_const_nhds)
    apply Eventually.of_forall
    intro k
    have hcOld:=closure_mono inter_subset_left (hF₀ (t₁ k))
    obtain ⟨W₀⟩:=actual_model_chart_weak_of_closure hd (hp (u₁ k)) (X i₀).model
      (coeffScale d (n (u₁ k)) (σ (u₁ k))) (coeff_scale_continuous _ _ _)
      (X i₀).cap (X i₀).Up hcOld
    exact (actual_chart_norm_pointwise d (n (u₁ k)+1) (coeffScale d (n (u₁ k)) (σ (u₁ k))) (X i₀).G
      (closure (X i₀).model.W) (X i₀).model.Wcompact (X i₀).model.gcont (c₁ k)
      (X i₀).model.Rpos.le).1 W₀.near z hz
  have hCloseP:∀z∈closure (X j).model.W,dist (F.P z) ((X j).G z)≤(X j).model.R:=
    fun z hz=>((hFit.1.2.2.2.1 z hz).le.trans (half_le_self (X j).model.Rpos.le))
  have hConvOld:TendstoLocallyUniformlyOn
      (fun k=>actualReturn d (n (u₂ k)) (σ (u₂ k)) (c₂ k)) G l (X i₀).Up:=by
    intro ε hε z hz
    obtain ⟨A,hA,hEv⟩:=hConv ε hε z hz
    exact ⟨A,hA,(ht₂.eventually hEv).filter_mono hl⟩
  obtain ⟨κ,hκ,t₃,ht₃,hRatio⟩:=actual_recovered_physical_chart_scalar_sequence hd (X i₀) (X j)
    hy hy0 (hX i₀) (hX j) (D i₀) (D j) M F.L.Uopen
    ((X j).Wsub.trans (subset_closure.trans hFit.1.1)) hMU
    (hMK.symm ▸ hKQ₁) (hMK.symm ▸ hFit.1.2.2.1) H β hH hH0 hMMap hMAE
    (hO.inter M.Uopen) hMN inter_subset_right hMConj
    (show 0<s by linarith) hs1 hρ0 hsρ hs0 hs1 hsρ hb₀ hM₀ hCutM hSrc hTar hUniform
    l hl (fun k=>hσ (u₂ k)) hSc hConvOld hConvP hCloseG hCloseP
    p hpG hpzero (fun k=>q (u₂ k) i₀) (fun k=>q (u₂ k) j)
    (fun k=>Ψ (u₂ k) i₀) (fun k=>Ψ (u₂ k) j) (fun k=>hΨ (u₂ k) i₀) (fun k=>hΨ (u₂ k) j) hGood
    (fun k _=>(Filter.eventually_mem_set.mpr ((hW (u₂ k) i₀).mem_nhds (hCl _ _ (hOldC k)))).mono fun z hz=>hEq _ _ _ hz)
    (fun k hk=>(Filter.eventually_mem_set.mpr ((hW (u₂ k) j).mem_nhds (hCl _ _ (subset_closure hk.1)))).mono fun z hz=>hEq _ _ _ hz)
  let t:=t₀∘t₁∘t₂∘t₃
  have ht:Tendsto t atTop atTop:=ht₀.tendsto_atTop.comp (ht₁.tendsto_atTop.comp (ht₂.comp ht₃))
  refine ⟨κ,hκ,t,ht,?_⟩
  filter_upwards[hRatio] with k hk
  refine ⟨j,hk.1.1,hk.1.2.le,?_⟩
  change ∀ᶠ w in 𝓝 (c₂ (t₃ k)),‖Ψ (u₂ (t₃ k)) j w‖≤κ*‖Ψ (u₂ (t₃ k)) (i (t k)) w‖
  rw[show i (t k)=i₀ from hi (t₁ (t₂ (t₃ k)))]
  exact hk.2

end GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
