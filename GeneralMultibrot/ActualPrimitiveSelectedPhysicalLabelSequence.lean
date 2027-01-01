/- Exact hSelectSeq for one finite elected boundary atlas. Initial
entries must be actual fitted marked physical frames (the canonical
regular-copy provider supplies them). The same original samples,
physical domains, chart scalar maps and label are retained through
finite extraction, Montel, Tan convergence and reverse projector.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveFittedMovingLabelLimitSelectsScalar
public import GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
open GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
open GeneralMultibrot.ActualPrimitiveFittedMovingLabelLimitSelectsScalar
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
namespace GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
set_option maxHeartbeats 7000000

theorem actual_selected_physical_label_sequence
    {d:ℕ}(hd:2≤d){I S:Type*}[Finite I]
    (X:I→JetChart d hd){y:ℂ}(hy:y≠0)(hX:∀i,(X i).a=y)
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ)
    (D:∀i,BoundaryScalarDatum (X i).toCopyCorridorRoomChart)
    (hRev:∀i,BoundaryScalarReverse (D i) Δ ξ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀a∈Y,a∈frontier (multibrotSet d)∨∃v:ℂ,criticalIter d a v=v∧‖(d:ℂ)*v^(d-1)‖<1)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    (hHybrid:∀F:CorridorFrame d Y b B C ρ,∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧J ''fill F.L=filledJuliaSet d F.a∧
      (∀ᵐ z:ℂ,z∈fill F.L→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d F.a (J z)<ξ→z∈F.L.U)∧
      (∀z,greenPotential d F.a (J z)<ξ→J (F.P z)=criticalIter d F.a (J z)))
    (n:S→ℕ)(σ a:S→ℂ)(L:S→ℝ)
    (hp:∀u,3≤n u+1)(hσ:∀u,(σ u)^(d-1)=(d:ℂ)^(n u))
    (hCap:∀u i,(X i).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    (q:∀u i,ℂ→Tan d (cap d (X i).a (X i).J.symm (D i).e))
    (hEq:∀u i c,c∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      EqOn (fn (q u i c)) (actualReturn d (n u) (σ u) c)
        (closure (cap d (X i).a (X i).J.symm (D i).e)))
    (Ψ:S→I→ℂ→ℂ)(hΨ:∀u i c,Ψ u i c=(D i).Ψ (q u i c))
    (T:S→Type*)(label:∀u,T u→ℂ)(point:∀u,T u→ℂ)
    {η:ℝ}(hη:0<η)
    (hEntry:∀u (z:T u),dist (label u z) y<η→∃i:I,
      ∃F:CorridorFrame d Y b B C ρ,F.a=label u z∧F.P=actualReturn d (n u) (σ u) (point u z)∧
      JetCorridorFits F.L (X i)∧point u z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)):
    ∀(u:ℕ→S)(z:∀k,T (u k)),Tendsto (fun k=>label (u k) (z k)) atTop (𝓝 y)→
      ∃s:ℕ→ℕ,Tendsto s atTop atTop∧∀ε>0,∀ᶠ k in atTop,∃i:I,
        point (u (s k)) (z (s k))∈closure (physicalOO (n:=n (u (s k))) (X i) (σ (u (s k))) (a (u (s k))) (L (u (s k))))∧
        ‖Ψ (u (s k)) i (point (u (s k)) (z (s k)))‖<ε:=by
  intro u z hLabel
  let E(k:ℕ)(i:I):Prop:=∃F:CorridorFrame d Y b B C ρ,
    F.a=label (u k) (z k)∧F.P=actualReturn d (n (u k)) (σ (u k)) (point (u k) (z k))∧
    JetCorridorFits F.L (X i)∧
    point (u k) (z k)∈physicalOO (n:=n (u k)) (X i) (σ (u k)) (a (u k)) (L (u k))
  have hEntries:∀ᶠ k in atTop,∃i,E k i:=by
    filter_upwards[Metric.tendsto_nhds.1 hLabel η hη] with k hk
    exact hEntry (u k) (z k) hk
  obtain ⟨i,s₀,hs₀,hI⟩:=actual_fixed_chart_on_cofinal_subsequence E hEntries
  choose F hFLabel hFMap hFit hOO using hI
  let u₀:=u∘s₀
  let c(k:ℕ):ℂ:=point (u (s₀ k)) (z (s₀ k))
  obtain ⟨s₁,hs₁,G,hG,hConv,hSc,_⟩:=actual_physical_chart_sequence_montel hd (X i)
    (n∘u₀) (σ∘u₀) (a∘u₀) c (L∘u₀) (fun k=>hp (u₀ k)) (fun k=>hCap (u₀ k) i)
    (fun k=>ha (u₀ k)) (fun k=>hU (u₀ k)) (fun k=>subset_closure (hOO k))
  let V:=cap d (X i).a (X i).J.symm (D i).e
  have he:0<(D i).e:=(D i).Epos.trans ((D i).Eh.trans ((D i).hb.trans ((D i).bc.trans (D i).ce)))
  obtain ⟨hVo,_,hVb,hVk,_,hV0⟩:=GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice.actual_mated_open_cap hd (X i).connectedLabel (X i).J.symm he
  have hVz:(0:ℂ)∈V:=(D i).H0 ▸ hV0
  have hVUp:closure V⊆(X i).Up:=(D i).room.trans (subset_closure.trans (X i).Wsub)
  obtain ⟨p,hpG,q',_,hEq',hT⟩:=actual_physical_return_limit_in_common_tan hd hVo hVz hVk hVUp
    (fun k=>hσ (u₀ (s₁ k))) hSc hConv
  let s:=s₀∘s₁
  have hs:Tendsto s atTop atTop:=hs₀.tendsto_atTop.comp hs₁.tendsto_atTop
  have hSame(k:ℕ):q' k (c (s₁ k))=q (u (s k)) i (point (u (s k)) (z (s k))):=by
    apply Subtype.ext
    ext w
    have he:fn (q' k (c (s₁ k))) w=fn (q (u (s k)) i (point (u (s k)) (z (s k)))) w:=by
      exact ((hEq' k).self_of_nhds w.2).trans (hEq _ _ _ (subset_closure (hOO (s₁ k))) w.2).symm
    exact add_right_cancel (((fn_of (q' k (c (s₁ k))) w.2).symm.trans he).trans
      (fn_of (q (u (s k)) i (point (u (s k)) (z (s k)))) w.2))
  have hQ:Tendsto (fun k=>q (u (s k)) i (point (u (s k)) (z (s k)))) atTop (𝓝 p):=hT.congr hSame
  have hFL:Tendsto (fun k=>(F (s₁ k)).a) atTop (𝓝 (X i).a):=
    (hX i).symm ▸ (hLabel.comp hs).congr (fun k=>(hFLabel (s₁ k)).symm)
  obtain ⟨_,hSmall⟩:=actual_fitted_moving_label_limit_selects_scalar hd (X i) hΔ hξ
    (D i) (hRev i) ((hX i).symm ▸ hy) hY hYM hClass hb hB hC hρ hρ1
    (F∘s₁) hHybrid (fun k=>hFit (s₁ k)) hFL _
    (fun k=>by rw[Function.comp_apply,hFMap (s₁ k)];exact hEq _ _ _ (subset_closure (hOO (s₁ k)))) p hQ
  refine ⟨s,hs,?_⟩
  intro ε hε
  filter_upwards[hSmall.eventually_mem (ball_mem_nhds (0:ℂ) hε)] with k hk
  exact ⟨i,subset_closure (hOO (s₁ k)),by rw[hΨ];simpa only[mem_ball,dist_zero_right] using hk⟩

end GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
