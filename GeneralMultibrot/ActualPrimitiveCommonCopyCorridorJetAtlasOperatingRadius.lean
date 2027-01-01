/- Compact local atlas for *all* bounded actual framed germs of a
given connected boundary class. Original physical frames and
corrected recovered limits use the same cover; the latter are not
required to be raw polynomial returns or to be independently marked. -/
module
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
public import GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
public import GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
public import GeneralMultibrot.ActualPrimitiveNonzeroCopyFrameRoomChartFloor
public import GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
public import GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
public import GeneralMultibrot.ActualPrimitiveSmallQCCompactness
public import GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
open GeneralMultibrot.ActualPrimitiveNonzeroCopyFrameRoomChartFloor
open GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel GeneralMultibrot.ActualPrimitiveFramedCoreAnchors
open GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameRoom
open GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
namespace GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlasOperatingRadius
set_option maxHeartbeats 5000000

/-- Same finite class atlas, near one fixed boundary coefficient, for
any family of original + recovered frames satisfying common degree-only
bounds. The existing hybrid chart need not have any uniform QC bound;
the quantitative re-sewing replaces it by a uniformly bounded chart
with exactly the same prescribed coefficient. -/
theorem actual_common_copy_corridor_finite_jet_frame_atlas_operating_radius {ι:Type*}{d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    (floor:ℝ){F:ι→ℂ→ℂ}(L:∀j,Frame d (F j))
    (hZero:∀j,(0:ℂ)∈fill (L j))
    (hSrcLo:∀j,b≤‖deriv (L j).source.φ 0‖)(hSrcHi:∀j,‖deriv (L j).source.φ 0‖≤B)
    (hTarLo:∀j,b≤‖deriv (L j).target.φ 0‖)(hTarHi:∀j,‖deriv (L j).target.φ 0‖≤B)
    (hCrit:∀j,‖F j 0‖≤C)
    (hNest:∀j,(L j).U⊆(L j).target.φ ''closedBall (0:ℂ) ρ)
    (hJet:∀j,(deriv (L j).source.φ 0)^d=(L j).ω*deriv (L j).target.φ 0)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {a:ι→ℂ}(ha:∀j,a j∈Y)
    (J₀:ι→ℂ≃ₜℂ)(β₀:ι→BeltramiCoeff)
    (hJ₀:∀j,IsQCAnalytic (J₀ j) (β₀ j))(hJ₀0:∀j,J₀ j 0=0)
    (hMap:∀j,J₀ j ''fill (L j)=filledJuliaSet d (a j))
    (O:ι→Set ℂ)(hO:∀j,IsOpen (O j))(hKO:∀j,fill (L j)⊆O j)
    (hConj:∀j z,z∈O j→J₀ j (F j z)=criticalIter d (a j) (J₀ j z))
    (hAE:∀j,∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (J₀ j) z)
    (y:ℂ)(hy0:y≠0)(Good:CopyCorridorRoomChart d hd→Prop)
    (hRadius:∀X:CopyCorridorRoomChart d hd,X.a=y→
      (deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0→∃r:ℝ,∃hr:0<r,∃hle:r≤X.model.R,Good (shrinkCopyCorridorChart X r hr hle)):
    ∃ε>0,∃S:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Good X.toCopyCorridorRoomChart},∀j:ι,dist (a j) y<ε→
      ∃X∈S,JetCorridorFits (L j) X.val:=by
  classical
  let f j:ℂ→ℂ:=(L j).source.φ
  let g j:ℂ→ℂ:=(L j).target.φ
  have hCut(j:ι):∀z∈closure (L j).U,‖(L j).target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (g j ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((L j).target.φd.continuousOn.mono (closedBall_subset_ball hρ1))
    have hCl:closure (L j).U⊆g j ''closedBall (0:ℂ) ρ:=closure_minimal (hNest j) hCompact.isClosed
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCl hz
    change ‖(L j).target.ψ ((L j).target.φ w)‖≤ρ
    rw[(L j).target.right w (closedBall_subset_ball hρ1 hw)]
    exact mem_closedBall_zero_iff.1 hw
  have hRat(j:ι):‖deriv (g j) 0‖≤(B/b)*‖deriv (f j) 0‖:=by
    calc ‖deriv (g j) 0‖≤B:=hTarHi j
      _=(B/b)*b:=by field_simp
      _≤_:=
        mul_le_mul_of_nonneg_left (hSrcLo j) (div_pos hB hb).le
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_framed_hybrid_exact_connected_label hd hρ hρ1 (div_pos hB hb) (by norm_num:0<(1:ℝ))
  have hEvery(j:ι):∃W:Set ℂ,IsOpen W∧fill (L j)⊆W∧W⊆(L j).U∧
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''fill (L j)=filledJuliaSet d (a j)∧
      (∀z∈W,J (F j z)=criticalIter d (a j) (J z))∧
      (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ J z)∧
      {w|greenPotential d (a j) w<1/(d:ℝ)}⊆J ''W:=
    hGen (L j) (hZero j) (hCut j) (hRat j) (hYM (ha j)) (J₀ j) (β₀ j)
      (hJ₀ j) (hJ₀0 j) (hMap j) (hO j) (hKO j) (hConj j) (hAE j)
  choose W hW hKW hWU J β hJ hJK hJ0 hJImg hConjJ hAEJ hGreen using hEvery
  have hJG(j:ι):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  obtain ⟨bK,CK,hbK,hCK,hAnch⟩:=actual_uniform_framed_core_anchors hd hb hB hC hρ hρ1
  have hCore(j:ι):fill (L j)⊆closedBall (0:ℂ) CK∧(∃z∈fill (L j),bK≤‖z‖):=
    hAnch (L j) (hZero j) (hSrcLo j) (hTarHi j) (hCrit j) (hNest j)
  have hξ:0<1/(d:ℝ):=div_pos one_pos (by exact_mod_cast (show 0<d by omega))
  have hRoom(j:ι)(z:ℂ)(hz:greenPotential d (a j) (J j z)<1/(d:ℝ)):z∈W j:=by
    obtain ⟨w,hw,he⟩:=hGreen j hz
    exact (J j).injective he ▸ hw
  have hF(j:ι):DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B:=
    ⟨(L j).source.φd,(L j).source.φb.injOn,by change ‖(L j).source.φ 0‖≤C;rw[(L j).source.φ0,norm_zero];exact hC,
      hSrcLo j,hSrcHi j⟩
  have hG(j:ι):DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B:=
    ⟨(L j).target.φd,(L j).target.φb.injOn,by change ‖(L j).target.φ 0‖≤C;rw[(L j).target.φ0];exact hCrit j,
      hTarLo j,hTarHi j⟩
  apply actual_local_finite_atlas_from_ultrafilters a y
    (fun X:{X:JetChart d hd//X.a=y∧floor<X.cap∧Good X.toCopyCorridorRoomChart}=>{j:ι|JetCorridorFits (L j) X.val})
  intro l haLim
  obtain ⟨P,L₀,u,H,βH,N,hu,hulim,hH,hH0,hHM,hN,hKN,hNU,hConjH,hAEH,hP,hfLim,hgLim,
    hω,hjet,hPLim,hKupper,r,hr,hKr⟩:=
    actual_corridor_atlas_frame_limit_core_room l hd hb hρ1 hF hG
      (fun j=>by change (L j).source.φ ''ball 0 1⊆_;rw[(L j).source.φb.image_eq];exact hNest j)
      (fun j=>(L j).source.φ0) (fun j=>(L j).phase) hJet (fun j=>(L j).power)
      hY hYM hClass ha hJG hJ0 hJImg hJ hAEJ hbK (fun j=>(hCore j).1) (fun j=>(hCore j).2) hξ
      (fun j z hz=>by change z∈(L j).source.φ ''ball 0 1;rw[(L j).source.φb.image_eq];exact hWU j (hRoom j z hz))
      (fun j z hz=>hConjJ j z (hRoom j z hz))
  have huy:u=y:=tendsto_nhds_unique hulim haLim
  have hu0:u≠0:=huy.symm ▸ hy0
  have huM:u∈multibrotSet d:=hYM hu
  obtain ⟨K,O',δ,b',B',ρ',r',C',hScale,hK,hKc,hKf,hKn,hK0,hK1,hScaled,hO',hKO',hO'N,
    hδ,hC',hb',hB',hρ',hr',hLaw,X,Up,cap,hcap,hfloor,hcapRoom,hUp,hUpC,hUpComp,hUpO',hWUp,hQO',hCap,
    hUpFit,hQFit,hWFit,q,m,hq,hq0,hqt,hBarrier⟩:=
    actual_nonzero_copy_frame_uniform_room_chart_floor hd L₀ huM hu0 H hH0 hHM hN hKN hNU hConjH hP floor hr hKr
  let X':CopyCorridorRoomChart d hd:=⟨P,L₀,u,huM,hu0,H,βH,hH,hH0,hHM,N,hN,hKN,hNU,hConjH,hAEH,
    K,O',hScale,hK,hKc,hKf,hKn,hK0,hK1,hScaled,hO',hKO',hO'N,δ,b',B',ρ',r',C',hδ,hC',hb',hB',hρ',hr',hLaw,
    X,Up,hUp,hUpC,hUpComp,hUpO',hWUp,hQO',cap,hcap,hCap,hcapRoom,hUpFit,hQFit,hWFit,q,m,hq,hq0,hqt,hBarrier⟩
  obtain ⟨τ,hτ,hτR,hGood⟩ :=hRadius X' huy hjet
  obtain ⟨JX,hJX⟩:=actual_shrunk_corridor_jet_chart hd X' hτ hτR
  have hO'U:O'⊆L₀.U:=hO'N.trans hNU
  obtain ⟨_,_,_,hComp⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hF j).1) (fun j=>(hF j).2.1) L₀.source.φd L₀.source.φb.injOn hfLim
    L₀.target.φd hgLim L₀.phase hω (fun j=>(L j).power)
  rw[L₀.source.φb.image_eq] at hComp
  have hFit(S:Set ℂ)(hS:IsCompact S)(hSO:S⊆O'):∀ᶠ j in l,S⊆(L j).U:=by
    filter_upwards[hComp S hS (hSO.trans hO'U)] with j hj
    rwa[(L j).source.φb.image_eq] at hj
  have hKQ:fill L₀⊆X.Q:=by rw[←hScaled];exact X.core.trans (subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ)))
  have hNear:∀ᶠ j in l,∀z∈closure X.W,dist (F j z) (P z)<τ/2:=
    (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1
        (hPLim.mono (X.Wmodel.trans hO'U))) (τ/2) (half_pos hτ)).mono fun j hj z hz=>by rw[dist_comm];exact hj z hz
  have hCapEv:∀ᶠ j in l,∀z∈closure Up,dist (F j z) (P z)<cap/4:=
    (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hUpComp).1
        (hPLim.mono (hUpO'.trans hO'U))) (cap/4) (by positivity)).mono fun j hj z hz=>by rw[dist_comm];exact hj z hz
  have hOrigin:(0:ℂ)∈Up:=hWUp (subset_closure (X.HW (subset_closure X.zero)))
  have hFd:∀ᶠ j in l,DifferentiableOn ℂ (F j) Up:=by
    filter_upwards[hFit _ hUpComp hUpO'] with j hj
    exact (actual_jet_frame_holomorphic hd (L j)).mono (subset_closure.trans hj)
  have hJlim(k:ℕ):Tendsto (fun j=>iteratedDeriv k (F j) 0) l (𝓝 (iteratedDeriv k P 0)):=
    (actual_iterated_jet_locally_uniform (l:Filter ι) hUp hFd
      (hPLim.mono (subset_closure.trans (hUpO'.trans hO'U))) k).tendsto_at hOrigin
  have hJG:JX.G=P:=by change JX.toCopyCorridorRoomChart.G=P;rw[hJX];rfl
  have hErr:∀ᶠ j in l,jetError JX (F j)<1:=by
    have hEach(k:Fin (JX.jetCount+1)):
        Tendsto (fun j=>‖(jetScale JX:ℂ)*(iteratedDeriv k.val (F j) 0-iteratedDeriv k.val JX.G 0)‖^2)
          l (𝓝 0):=by
      rw[hJG]
      simpa using ((((hJlim k.val).sub (tendsto_const_nhds (x:=iteratedDeriv k.val P 0))).const_mul (jetScale JX:ℂ)).norm.pow 2)
    have hSum:Tendsto (fun j=>jetError JX (F j)) l (𝓝 0):=by
      dsimp[jetError]
      simpa using tendsto_finsetSum Finset.univ (fun k _=>hEach k)
    exact hSum.eventually_lt_const zero_lt_one
  have hJa:JX.a=u:=by change JX.toCopyCorridorRoomChart.a=u;rw[hJX];rfl
  have hJcap:floor<JX.cap:=by change floor<JX.toCopyCorridorRoomChart.cap;rw[hJX];exact hfloor
  have hJGood:Good JX.toCopyCorridorRoomChart:=hJX.symm ▸ hGood
  refine ⟨⟨JX,hJa.trans huy,hJcap,hJGood⟩,?_⟩
  filter_upwards[hFit _ hUpComp hUpO',hFit _ X.Qcompact hQO',hKupper X.Q X.Qopen hKQ,hNear,hCapEv,hErr] with j hjU hjQ hjK hjW hjC hjE
  refine ⟨?_,hjE⟩
  rw[hJX]
  refine ⟨hjU,hjQ,hjK,hjW,?_⟩
  intro z hz
  have h:=hjC z hz
  rw[dist_eq_norm] at h
  change ‖F j z‖<cap/2
  exact (norm_le_norm_sub_add (F j z) (P z)).trans_lt (by linarith only [h,hCap z hz])
end GeneralMultibrot.ActualPrimitiveCommonCopyCorridorJetAtlasOperatingRadius
