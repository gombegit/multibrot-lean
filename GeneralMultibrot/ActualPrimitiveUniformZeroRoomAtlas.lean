/- Compact local atlas for *all* bounded actual framed germs of a
given connected boundary class. Original physical frames and
corrected recovered limits use the same cover; the latter are not
required to be raw polynomial returns or to be independently marked. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
public import GeneralMultibrot.ActualPrimitiveZeroModelRoomChart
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
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveZeroModelRoomChart
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
namespace GeneralMultibrot.ActualPrimitiveUniformZeroRoomAtlas
set_option maxHeartbeats 5000000

theorem actual_common_copy_corridor_zero_room_atlas {ι:Type*}{d:ℕ}(hd:2≤d)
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
    :
    ∃ε>0,∃S:Finset {X:RoomEntry//floor<X.cap},∀j:ι,dist (a j) 0<ε→
      ∃X∈S,ModelRoomFits (L j) X.val.X X.val.Up X.val.cap:=by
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
  apply actual_local_finite_atlas_from_ultrafilters a (0:ℂ)
    (fun X:{X:RoomEntry//floor<X.cap}=>{j:ι|ModelRoomFits (L j) X.val.X X.val.Up X.val.cap})
  intro l haLim
  obtain ⟨P,L₀,u,H,βH,N,hu,hulim,hH,hH0,hHM,hN,hKN,hNU,hConjH,hAEH,hP,hfLim,hgLim,
    hω,hjet,hPLim,hKupper,r,hr,hKr⟩:=
    actual_corridor_atlas_frame_limit_core_room l hd hb hρ1 hF hG
      (fun j=>by change (L j).source.φ ''ball 0 1⊆_;rw[(L j).source.φb.image_eq];exact hNest j)
      (fun j=>(L j).source.φ0) (fun j=>(L j).phase) hJet (fun j=>(L j).power)
      hY hYM hClass ha hJG hJ0 hJImg hJ hAEJ hbK (fun j=>(hCore j).1) (fun j=>(hCore j).2) hξ
      (fun j z hz=>by change z∈(L j).source.φ ''ball 0 1;rw[(L j).source.φb.image_eq];exact hWU j (hRoom j z hz))
      (fun j z hz=>hConjJ j z (hRoom j z hz))
  have huy:u=0:=tendsto_nhds_unique hulim haLim
  have hH0Map:H ''fill L₀=filledJuliaSet d 0:=huy ▸ hHM
  have hPower:∀z∈N,H (P z)=(H z)^d:=by
    intro z hz
    simpa[huy,criticalIter] using hConjH z hz
  obtain ⟨X,cap,hcap,hfloor,hQO',hCap⟩:=
    actual_zero_model_room_chart hd H hH0 hH0Map hN hKN (hP.continuousOn.mono hNU) hPower floor
  let X':RoomEntry:=⟨P,fill L₀,N,X,X.Q,cap,X.Qcompact,
    subset_closure (X.WQ (subset_closure (X.HW (subset_closure X.zero))))⟩
  obtain ⟨_,_,_,hComp⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hF j).1) (fun j=>(hF j).2.1) L₀.source.φd L₀.source.φb.injOn hfLim
    L₀.target.φd hgLim L₀.phase hω (fun j=>(L j).power)
  rw[L₀.source.φb.image_eq] at hComp
  have hFit(S:Set ℂ)(hS:IsCompact S)(hSO:S⊆N):∀ᶠ j in l,S⊆(L j).U:=by
    filter_upwards[hComp S hS (hSO.trans hNU)] with j hj
    rwa[(L j).source.φb.image_eq] at hj
  have hKQ:fill L₀⊆X.Q:=by exact X.core.trans (subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ)))
  have hNear:∀ᶠ j in l,∀z∈closure X.W,dist (F j z) (P z)<X.R/2:=
    (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1
        (hPLim.mono (X.Wmodel.trans hNU))) (X.R/2) (half_pos X.Rpos)).mono (fun j hj z hz=>by rw[dist_comm];exact hj z hz)
  have hCapEv:∀ᶠ j in l,∀z∈closure X.Q,dist (F j z) (P z)<cap/4:=
    (Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Qcompact).1
        (hPLim.mono (hQO'.trans hNU))) (cap/4) (by positivity)).mono (fun j hj z hz=>by rw[dist_comm];exact hj z hz)
  refine ⟨⟨X',hfloor⟩,?_⟩
  filter_upwards[hFit _ X.Qcompact hQO',hKupper X.Q X.Qopen hKQ,hNear,hCapEv] with j hjQ hjK hjW hjC
  refine ⟨hjQ,hjQ,hjK,hjW,?_⟩
  intro z hz
  have h:=hjC z hz
  rw[dist_eq_norm] at h
  exact (norm_le_norm_sub_add (F j z) (P z)).trans_lt (by linarith[hCap z hz])
/-- The zero atlas is elected over the entire type of true quantitatively
bounded frames, before any physical copy or period is selected. -/
theorem actual_universal_zero_room_atlas {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀u∈Y,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (floor:ℝ):
    ∃ε>0,∃S:Finset {X:RoomEntry//floor<X.cap},∀j:CorridorFrame d Y b B C ρ,dist j.a 0<ε→
      ∃X∈S,ModelRoomFits j.L X.val.X X.val.Up X.val.cap:=by
  exact actual_common_copy_corridor_zero_room_atlas hd hb hB hC hρ hρ1 floor
    (fun j:CorridorFrame d Y b B C ρ=>j.L) (fun j=>j.zero) (fun j=>j.fLo) (fun j=>j.fHi)
    (fun j=>j.gLo) (fun j=>j.gHi) (fun j=>j.critical) (fun j=>j.nest) (fun j=>j.jet)
    hY hYM hClass (fun j=>j.label) (fun j=>j.J) (fun j=>j.β) (fun j=>j.qc) (fun j=>j.center)
    (fun j=>j.img) (fun j=>j.O) (fun j=>j.Oopen) (fun j=>j.core) (fun j=>j.conj) (fun j=>j.ae)
end GeneralMultibrot.ActualPrimitiveUniformZeroRoomAtlas
