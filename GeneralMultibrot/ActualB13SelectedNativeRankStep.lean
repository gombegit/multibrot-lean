/- Source-only single selected descendant step. Prescribe the
next actual label before choosing any rectangle, keep the exact
actual raw rank census and its selected partial endpoint, and
produce the full physical forward bridge together with the one
child-disk lift and the bounded integer correction. -/
module
public import GeneralMultibrot.ActualB13FullPartialChildParentPrescribedNative
public import GeneralMultibrot.ActualB13NativeResiduePinAdapter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 6000000

theorem actual_selected_native_rank_step
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hC:0≤C)(hCx:0≤Cx)
    {δ Emax:ℝ}(hδ:0<δ)(hE:0≤Emax)
    (hδAll:∀n i (j:Fin (T.q n)),δ≤Metric.diam
      ((V.W n i).D.ψ '' ((V.W n i).A.H '' T.K (n+1) (T.child n i j))))
    (hR:∀n ϑ,ϑ∈landingAngles d hd c (T.cell (n+2)).y→
      Nonempty (RetainedActualB10PinRectangle X n ϑ Emax))
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1))):
    let N:=T.cell (n+1)
    let P:=T.p (n+1)
    let e:=(T.child n i j).val
    let W:=V.W n i
    let Ψ:=(V.W (n+1) (T.child n i j)).Φ
    let f:=criticalIter d c
    ∃ϑ:ℝ,ϑ∈landingAngles d hd c (T.cell (n+2)).y∧
      ∃R:RetainedActualB10PinRectangle X n ϑ Emax,
        ∃Census:RawRankCensus hd c P N.y N.A N.B 1 (f '' littleFill (T.L (n+1))) (N.W ⟨0,T.p_pos _⟩),
        (∀j,Census.w j=Census.v (rankSuccessor hd j))∧
        ∃k:Fin d,Census.Uall k<R.base.α∧R.base.α<Census.Vall k∧
        let β:=f^[e]∘actual_rank_partial_bridge Census k (T.cell (n+2)).y R.base.α (1/(d:ℝ)^P)
        ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
          (∀z∈𝔻,Ψ (G z)=W.Φ z)∧
          ∃l:ℤ,|(l:ℝ)|≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*
            Real.exp (C+max (Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m) Cx))/Real.pi∧
          (∀z∈CanonicalQuadCore.S (W.childH j),G ((W.g j).T' z)=X.cross.G n i j u ((W.g j).T' (z+l)))∧
          ∃r:ℝ→ℂ,FullPath 𝔻 (G 0) 0 r∧EqOn (Ψ∘r) β (Icc 0 1)∧
          ∃η:ℝ→ℂ,FullPath 𝔻 (W.p 0) (W.D.ψ (W.A.H (f^[e] ((T.cell (n+2)).y)))) η∧
            EqOn (W.σ∘η) β (Icc 0 1):=by
  intro N P e W Ψ f
  obtain ⟨ϑ,hϑ,hTarget⟩:=actual_choose_angle_for_native_child_label V n i j u
  obtain ⟨R⟩:=hR n ϑ hϑ
  obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,hAll⟩:=
    actual_retained_full_partial_child_parent_prescribed_native R hm hC hCx hE hδ hδAll hϑ
  obtain ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
    ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hNative,hG1,hLow,r,hr,hProj,η,hη,hParent⟩:=
    hAll i j
  obtain ⟨l,hl,hL⟩:=hNative u hTarget
  exact ⟨ϑ,hϑ,R,Census,hCyc,k,hLU,hUV,G,hGd,hGm,hGphys,l,hl,hL,r,hr,hProj,η,hη,hParent⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
