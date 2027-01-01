/- A finite atlas of strict physical-chart neighborhoods, obtained from
every ultrafilter of genuine original boundary samples. This is a
first atlas of normalized actual returns, not yet the common scalar
class-zero atlas of the local diameter theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameRoom
public import GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
public import GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrier
public import GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
public import GeneralMultibrot.ActualPrimitiveBoundaryFrameUniformRoomChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
open GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameRoom
open GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
open GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrier
open GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryFrameUniformRoomChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualPrimitiveOriginalLocalRoomAtlas
set_option maxHeartbeats 5000000

structure RoomAtlasChart (d:ℕ) where
  G:ℂ→ℂ
  frame:Frame d G
  a:ℂ
  boundary:a∈frontier (multibrotSet d)
  J:ℂ≃ₜℂ
  β:BeltramiCoeff
  qc:IsQCAnalytic J β
  zero:J 0=0
  map:J ''fill frame=filledJuliaSet d a
  O:Set ℂ
  Oopen:IsOpen O
  core:fill frame⊆O
  sub:O⊆frame.U
  conj:∀z∈O,J (G z)=criticalIter d a (J z)
  hol:∀ᵐ z:ℂ,z∈fill frame→DifferentiableAt ℂ J z
  K:Set ℂ
  N:Set ℂ
  scale:G 0≠0
  compact:IsCompact K
  connected:IsPreconnected K
  full:IsPreconnected Kᶜ
  nontrivial:K.Nontrivial
  Kzero:(0:ℂ)∈K
  Kone:(1:ℂ)∈K
  scaled:(fun z:ℂ=>G 0*z) ''K=fill frame
  Nopen:IsOpen N
  Ncore:fill frame⊆N
  Nsub:N⊆O
  δ:ℝ
  b:ℝ
  B:ℝ
  ρ:ℝ
  r:ℝ
  C:ℝ
  δpos:0<δ
  Cpos:0<C
  bpos:0<b
  Bpos:0<B
  ρlt:ρ<1
  rlt:r<1
  room:UniformRoomLaw d K δ b B ρ r C
  model:ModelChart G ((fun z:ℂ=>G 0*z) ''K) N
  Up:Set ℂ
  Upopen:IsOpen Up
  Upconn:IsPreconnected Up
  Upcompact:IsCompact (closure Up)
  Upsub:closure Up⊆N
  Wsub:closure model.W⊆Up
  Qsub:closure model.Q⊆N
  cap:ℝ
  capPos:0<cap
  capBound:∀z∈closure Up,‖G z‖≤cap/4
  capRoom:‖G 0‖*(C*Metric.diam K)<cap/2
  fitUp:MapsTo (fun z:ℂ=>z/G 0) (closure Up) (thickening (δ*Metric.diam K) K)
  fitQ:MapsTo (fun z:ℂ=>z/G 0) (closure model.Q) (thickening (δ*Metric.diam K) K)
  fitW:MapsTo (fun z:ℂ=>z/G 0) (closure model.W) (thickening (δ*Metric.diam K) K)
  q:ℕ→ℂ
  m:ℕ
  qUp:∀i,q i∈Up
  qNonzero:∀i,q i≠0
  qLim:Tendsto q atTop (𝓝 0)
  barrier:∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
    c∈frontier (model.openClass d (n+1) (coeffScale d n σ) cap Up a)→
    ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖

theorem actual_original_local_room_boundary_atlas {ι:Type*}{d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hHeight:CorrectedMeasuredHeightBound d ν)
    {y₀:ℂ}
    {p:ι→ℕ}{c a:ι→ℂ}{A:ι→ℂ→ℂ}
    (hA:∀j,A j (c j)≠0)(hc:∀j,‖c j‖<4)
    (R:∀j,MarkedReturnData d (p j) (c j))
    (hV:∀j,(R j).L.V⊆ball (0:ℂ) 8)
    (hPhase:∀j i,0 < i → i<p j→Disjoint ((criticalIter d (c j))^[i] ''(R j).L.U) (R j).L.V)
    (hLink:∀j W,IsOpen W→littleFill (R j).L⊆W→Linked d (p j) (c j) W (a j))
    {f g:ι→ℂ→ℂ}{ω:ι→ℂ}{b B C ρ:ℝ}(hb:0<b)(hρ:ρ<1)
    (hf:∀j,DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀j,DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hImage:∀j,f j ''ball 0 1=(fun z:ℂ=>A j (c j)*z) ''(R j).L.U)
    (hNest:∀j,f j ''ball (0:ℂ) 1⊆g j ''closedBall (0:ℂ) ρ)
    (hZero:∀j,f j 0=0)(hPhaseNorm:∀j,‖ω j‖=1)
    (hJet:∀j,(deriv (f j) 0)^d=ω j*deriv (g j) 0)
    (hPower:∀j w,w∈ball (0:ℂ) 1→normalizedReturn d (p j) (A j) (c j) (f j w)=g j (ω j*w^d))
    {y:ι→ℂ}(hy:∀j,y j∈frontier (multibrotSet d))
    {J:ι→ℂ≃ₜℂ}{Δ:ℝ}
    (hJ:∀j,IsQCGeometric (J j) Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''((fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L)=filledJuliaSet d (y j))
    {bK CK:ℝ}(hbK:0<bK)
    (hBound:∀j,(fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L⊆closedBall (0:ℂ) CK)
    (hLarge:∀j,∃x∈(fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L,bK≤‖x‖)
    {ξ:ℝ}(hξ:0<ξ)
    (hCollar:∀j,{z:ℂ|greenPotential d (y j) (J j z)<ξ}⊆f j ''ball 0 1)
    (hConj:∀j z,greenPotential d (y j) (J j z)<ξ→
      J j (normalizedReturn d (p j) (A j) (c j) z)=criticalIter d (y j) (J j z)):
    ∃ε>0,∃S:Finset {X:RoomAtlasChart d//X.a=y₀},∀j:ι,dist (y j) y₀<ε→∃X∈S,
      c j∈X.val.model.openClass d (p j) (A j) X.val.cap X.val.Up (a j):=by
  classical
  let P j:=normalizedReturn d (p j) (A j) (c j)
  let K j:=(fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L
  apply actual_local_finite_atlas_from_ultrafilters y y₀
    (fun X:{X:RoomAtlasChart d//X.a=y₀}=>{j:ι|c j∈X.val.model.openClass d (p j) (A j) X.val.cap X.val.Up (a j)})
  intro l hyLim
  obtain ⟨G,F,u,H,β,O,hu,hyConv,hH,hH0,hHM,hO,hKO,hOU,hConjH,hAE,hG,hfConv,hgConv,
    hω,hJetLimit,hP,hKupper,r,hr,hKr⟩:=actual_regular_boundary_atlas_frame_limit_core_room l hd hb hρ
      hf hg hNest hZero hPhaseNorm hJet hPower hy hJ hJ0 hMap hbK hBound hLarge hξ hCollar hConj
  have huEq:u=y₀:=tendsto_nhds_unique hyConv hyLim
  obtain ⟨K,N,δ,b',B',ρ',r',C',hScale,hK,hKc,hKf,hKn,hK0,hK1,hScaled,hN,hKN,hNO,
    hδ,hC,hb',hB',hρ',hr',hLaw,X,Up,cap,hcap,hcapRoom,hUp,hUpC,hUpComp,hUpN,hWUp,hQN,hCap,
    hUpFit,hQFit,hWFit,q,m,hq,hq0,hqt,hBarrier⟩:=
    actual_boundary_frame_uniform_room_chart hd hν hHeight F hu H hH0 hHM hO hKO hOU hConjH hG hr hKr
  have hNU:N⊆F.U:=hNO.trans hOU
  let X':RoomAtlasChart d:=⟨G,F,u,hu,H,β,hH,hH0,hHM,O,hO,hKO,hOU,hConjH,hAE,
    K,N,hScale,hK,hKc,hKf,hKn,hK0,hK1,hScaled,hN,hKN,hNO,δ,b',B',ρ',r',C',hδ,hC,hb',hB',hρ',hr',hLaw,
    X,Up,hUp,hUpC,hUpComp,hUpN,hWUp,hQN,cap,hcap,hCap,hcapRoom,hUpFit,hQFit,hWFit,q,m,hq,hq0,hqt,hBarrier⟩
  obtain ⟨_,_,_,hComp⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hf j).1) (fun j=>(hf j).2.1) F.source.φd F.source.φb.injOn hfConv
    F.target.φd hgConv F.phase hω hPower
  rw[F.source.φb.image_eq] at hComp
  have hFit:∀C:Set ℂ,IsCompact C→C⊆N→∀ᶠ j in l,C⊆(fun z:ℂ=>A j (c j)*z) ''(R j).L.U:=by
    intro C hC hCO
    filter_upwards[hComp C hC (hCO.trans hNU)] with j hj
    rw[←hImage j]
    exact hj
  refine ⟨⟨X',huEq⟩,?_⟩
  exact actual_original_frame_enters_strict_chart hd hA hc R hV hPhase hLink X
    hUpComp hUpN hQN hcap hCap (hP.mono hNU) hFit (hKupper X.Q X.Qopen
      (by rw[←hScaled];exact X.core.trans (subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ)))))
end GeneralMultibrot.ActualPrimitiveOriginalLocalRoomAtlas
