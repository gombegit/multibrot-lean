/- SOURCE ONLY. Retain the B10 full returned round inside the already
chosen actual tower. No re-selection of the physical link or lifted
path: relax only numerical proof fields; the functions ξ and all
selected child marks are copied literally. -/
module
public import GeneralMultibrot.ActualB13RetainedB10ActualTuple
public import GeneralMultibrot.ActualPhaseAValueCommonMiddleRetainedPinRectangleData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 9000000
local notation "𝔻" => ball (0:ℂ) 1

/-- The SAME retained tuple, with the original continuous
returned rectangle and normalized target angle retained. -/
structure RetainedActualB10PinRectangle {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(ϑ Emax:ℝ) where
  base:RetainedActualB10PinTuple X n ϑ Emax
  alphaI:base.α∈Icc (T.cell (n+1)).A (T.cell (n+1)).B
  retCont:ContinuousOn base.returned (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1)
  retLim:Tendsto (fun t:ℝ=>base.returned ((T.cell (n+1)).A,t)) (𝓝[>]0) (𝓝 0)
  rawCont:ContinuousOn base.raw (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1)
  rawMap:MapsTo base.raw (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1) 𝔻
  rawPhysical:∀z∈Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1,
    (V.W n (b13PinZero T n)).Φ (base.raw z)=physicalStrip hd c (z.2,z.1)
  rawShift:ℤ
  shiftLo:-(d:ℤ)≤rawShift
  shiftHi:rawShift≤0
  rawDeck:∀z∈Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1,
    let L:=(V.W n (b13PinZero T n)).g ⟨0,by have:= (T.qBound n).1;omega⟩
    base.raw z=L.T' (L.T (base.returned z)+rawShift)
  inverseRaw:∀z∈Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1,
    (((V.full n (b13PinZero T n)).data.Dyn.G)^[T.q n]) (base.raw z)=base.returned
      ((z.1+base.k)/(d:ℝ)^(T.p n*T.q n),z.2/(d:ℝ)^(T.p n*T.q n))

theorem actual_retained_B10_pin_rectangle {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C):
    ∃Emax:ℝ,0≤Emax∧∀n ϑ,ϑ∈landingAngles d hd c (T.cell (n+2)).y→
      Nonempty (RetainedActualB10PinRectangle X n ϑ Emax):=by
  classical
  let Hmax:=max H Hlink
  let Cmax:=max C C'
  have hHmax:0<Hmax:=hH.trans_le (le_max_left _ _)
  have hCmax:0≤Cmax:=hC.trans (le_max_left _ _)
  obtain ⟨δ,_,_,hδ,_,_,hEnv⟩:=actual_positive_finite_scale_envelope (relativeIndex T 0)
    (fun j=>(V.scales j).δ) (fun j=>(V.scales j).HOuter) (fun j=>(V.scales j).Cr)
    (fun j=>(V.scales j).δpos) (fun j=>(V.scales j).HOuterpos) (fun j=>(V.scales j).Crpos)
  obtain ⟨Emax,hEmax,hMiddle⟩:=actual_PhaseA_value_common_middle_retained_pin_rectangle_data (bound:=b) hd hm hHmax hCmax hδ
  refine ⟨Emax,hEmax,?_⟩
  intro n ϑ hϑ
  let i₀:=b13PinZero T n
  let A:=(V.full n i₀).data
  let Mc:=fun k:Fin (T.p (n+1))=>(V.full (n+1) k).data.outer.relaxScales
    (hEnv (relativeIndex T (n+1))).1 le_rfl le_rfl le_rfl
  let Jc:=fun j:Fin (T.q n)=>(X.pinLink n j).lowerOuterDelta (hEnv (relativeIndex T (n+1))).1
  have hp':Univ (physicalDomain 𝔻 (fun j=>A.D₂.ψ '' (A.B.H '' T.K (n+1) (T.child n i₀ j)))) A.p:=
    ⟨A.hp.diff,A.hp.maps,A.hp.deriv_ne,A.hp.lift⟩
  have hBack:=actual_bush_inverse_physical_identity (by omega:0<d) A.A A.B A.R A.J A.D₁ A.D₂ A.hPow A.Dyn
  have hStep:=actual_PhaseA_petal_selected_inverse_low hd (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n) (T.yPeriod (n+1))
    (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2)) (T.cell n) (T.cell (n+1)) (T.cell (n+2))
    (T.nest n) (T.nest (n+1)) i₀ A.B A.A A.R A.J A.hKK A.hb A.hFb A.D₁ A.D₂ A.hPow A.E A.hp A.hp0 A.Dyn A.M
  obtain ⟨_,hQ,hT,hDis⟩:=actual_PhaseA_value_physical_petals hd (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2)) (T.cell n)
    (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1))
  have hCrit:∃j:Fin (T.q n),(0:ℂ)∈A.D₂.ψ '' (A.B.H '' ((criticalIter d c)^[j.val*T.p n+1] '' littleFill (T.L (n+1)))):=by
    refine ⟨A.j,?_⟩
    exact ⟨A.B.H (((criticalIter d c)^[T.p n]) A.b),mem_image_of_mem _ ((hT A.j).1 A.hFb),A.D₂.ψ0⟩
  have hSize:∀j,m≤A.h (some j)∧A.h (some j)≤Hmax:=fun j=>
    ⟨(V.envelope _).1.trans (A.Dyn.heights j).1,(A.Dyn.heights j).2.trans ((V.envelope _).2.1.trans (le_max_left _ _))⟩
  have hNear:∀j,∃z∈S (A.h (some j)),z.im=A.h (some j)/2∧dd 0 ((A.M j).L.T' z)≤Cmax:=by
    intro j
    obtain ⟨z,hz,hzi,hzN⟩:=A.near j
    exact ⟨z,hz,hzi,hzN.trans ((V.envelope _).2.2.trans (le_max_left _ _))⟩
  have hData:=hMiddle (T.qBound n).1 (T.qBound n).2 (T.qBound (n+1)).1 (T.qBound (n+2)).1
    hc (T.yPeriod n) (T.L n) (T.L (n+1)) (T.L (n+2)) (T.L (n+3))
    (T.G n) (T.G (n+1)) (T.G (n+2)) (T.G (n+3)) (T.cell n) (T.cell (n+1)) (T.nest n)
    (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1)) (T.yPeriod (n+2)) (T.cell (n+3)) (T.nest (n+2)) hϑ
    A.B A.D₂ hp' A.hp0 A.E A.M A.Sys A.Dyn.Gdiff A.Dyn.Gmaps A.Dyn.Gzero hBack A.cycle hCrit hSize hNear
    (fun j u=>hStep j (l:=𝓝[>] (0:ℝ)) (u:=u)) Mc Jc
  obtain ⟨α,β,hPhase,k,hβ,hαI,hβI,zret,zraw,hRetc,hMap,hPhys,hExact,hRetLim,hRawc,hRawM,hRawPhys,rawShift,hshiftlo,hshifthi,hDeck,W,Dₛ,hDd,hDm,hDn,hDdeck,hDfirst,hRawLow,hγ0,hLift,
    hγ,hγlow,hRay,hAngle,hσ,Jmarks,hJmiddle⟩:=hData
  let JM:=fun i hi=>ActualSelectedChildAxisData.restoreOuterDelta (X.pinLink n (b13PinIndex T n i))
    (hEnv (relativeIndex T (n+1))).1 (Jmarks i hi)
  exact ⟨⟨⟨α,β,hPhase,k,hβ,hβI,zret,zraw,hMap,hPhys,W,Dₛ,hDd,hDm,hDn,hDdeck,hDfirst,hRawLow,hγ0,hLift,
    hγ,hγlow,hRay,hAngle,hσ,JM,fun i hi=>hJmiddle i hi⟩,hαI,hRetc,hRetLim,hRawc,hRawM,hRawPhys,rawShift,hshiftlo,hshifthi,hDeck,hExact⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
