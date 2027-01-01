/- A finite atlas of strict physical-chart neighborhoods, obtained from
every ultrafilter of genuine original boundary samples. This is a
first atlas of normalized actual returns, not yet the common scalar
class-zero atlas of the local diameter theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameRoom
public import GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
public import GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrier
public import GeneralMultibrot.ActualPrimitiveUltrafilterFiniteAtlas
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
open GeneralMultibrot.ActualPrimitiveUltrafilterFiniteAtlas
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualPrimitiveOriginalFiniteAtlas
set_option maxHeartbeats 5000000

structure AtlasChart (d:ℕ) where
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
  model:ModelChart G (fill frame) O
  Up:Set ℂ
  Upopen:IsOpen Up
  Upconn:IsPreconnected Up
  Upcompact:IsCompact (closure Up)
  Upsub:closure Up⊆O
  Wsub:closure model.W⊆Up
  Qsub:closure model.Q⊆O
  cap:ℝ
  capPos:0<cap
  capBound:∀z∈closure Up,‖G z‖≤cap/4

theorem actual_original_finite_strict_boundary_atlas {ι:Type*}{d:ℕ}(hd:2≤d)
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
    ∃S:Finset (AtlasChart d),∀j:ι,∃X∈S,
      c j∈X.model.openClass d (p j) (A j) X.cap X.Up (a j):=by
  classical
  let P j:=normalizedReturn d (p j) (A j) (c j)
  let K j:=(fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L
  apply actual_finite_atlas_from_ultrafilter_limits
    (fun X:AtlasChart d=>{j:ι|c j∈X.model.openClass d (p j) (A j) X.cap X.Up (a j)})
  intro l
  obtain ⟨G,F,y₀,H,β,O,hy₀,hyConv,hH,hH0,hHM,hO,hKO,hOU,hConjH,hAE,hG,hfConv,hgConv,
    hω,hJetLimit,hP,hKupper,r,hr,hKr⟩:=actual_regular_boundary_atlas_frame_limit_core_room l hd hb hρ
      hf hg hNest hZero hPhaseNorm hJet hPower hy hJ hJ0 hMap hbK hBound hLarge hξ hCollar hConj
  have hyM:y₀∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy₀
  have hM0:(0:ℂ)∈fill F:=by
    obtain ⟨z,hz,he⟩:=hHM.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d y₀).1 hyM
    exact (H.injective (he.trans hH0.symm)) ▸ hz
  have hG0:G 0∈fill F:=by
    intro k
    rw[←iterate_succ_apply]
    exact hM0 (k+1)
  obtain ⟨X,Up,hUp,hUpC,hUpComp,hUpO,hWUp,hQO,hWO⟩:=
    actual_narrow_model_chart_from_local_hybrid hd hyM H hHM hM0 hG0 hO hKO subset_rfl (hG.mono hOU) hConjH
  have hUpU:closure Up⊆F.U:=hUpO.trans hOU
  have hQU:closure X.Q⊆F.U:=hQO.trans hOU
  obtain ⟨D,hD⟩:=isBounded_iff_forall_norm_le.1
    (hUpComp.image_of_continuousOn (hG.continuousOn.mono hUpU)).isBounded
  let cap:=4*(max D 0+1)
  have hcap:0<cap:=by dsimp[cap];positivity
  have hCap:∀z∈closure Up,‖G z‖≤cap/4:=by
    intro z hz
    have h:=hD _ (mem_image_of_mem G hz)
    dsimp[cap]
    linarith[le_max_left D 0]
  let X':AtlasChart d:=⟨G,F,y₀,hy₀,H,β,hH,hH0,hHM,O,hO,hKO,hOU,hConjH,hAE,
    X,Up,hUp,hUpC,hUpComp,hUpO,hWUp,hQO,cap,hcap,hCap⟩
  obtain ⟨_,_,_,hComp⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hf j).1) (fun j=>(hf j).2.1) F.source.φd F.source.φb.injOn hfConv
    F.target.φd hgConv F.phase hω hPower
  rw[F.source.φb.image_eq] at hComp
  have hFit:∀C:Set ℂ,IsCompact C→C⊆O→∀ᶠ j in l,C⊆(fun z:ℂ=>A j (c j)*z) ''(R j).L.U:=by
    intro C hC hCO
    filter_upwards[hComp C hC (hCO.trans hOU)] with j hj
    rw[←hImage j]
    exact hj
  refine ⟨X',?_⟩
  exact actual_original_frame_enters_strict_chart hd hA hc R hV hPhase hLink X
    hUpComp hUpO hQO hcap hCap (hP.mono hOU) hFit (hKupper X.Q X.Qopen
      (X.core.trans (subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ)))))
end GeneralMultibrot.ActualPrimitiveOriginalFiniteAtlas
