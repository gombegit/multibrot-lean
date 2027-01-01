/- SOURCE ONLY. Retain the B10 full returned round inside the already
chosen actual tower. No re-selection of the physical link or lifted
path: relax only numerical proof fields; the functions ξ and all
selected child marks are copied literally. -/
module
public import GeneralMultibrot.ActualPhaseAValueMiddleFromFullAxes
public import GeneralMultibrot.ActualPhaseAValueCommonMiddleRetainedPinLowData
public import GeneralMultibrot.ActualB13RetainedB8CrossTower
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

def EmbeddedMarkedStrip.raiseHeight {h H H':ℝ}{g:ℂ→ℂ}
    (A:EmbeddedMarkedStrip h H g)(hH:H≤H'):EmbeddedMarkedStrip h H' g :=
  ⟨A.k,A.hk,A.hkH.trans hH,A.P,A.Q,A.E,A.Λ,A.diff,A.maps,A.period,A.eq⟩

def ActualNextAxisLink.raiseBounds {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}{T:Fin r→Set ℂ}
    {δ C mo Ho:ℝ}{V:ActualNextOuterAxisData hd c a Y K T δ C mo Ho}
    {h H C' H' C'':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink V h H C' R)(hH:H≤H')(hC:C'≤C''):
    ActualNextAxisLink V h H' C'' R :=
  ⟨J.ξ,J.diff,J.maps,J.period,J.low,J.physical,
    fun u=>Nonempty.map (fun A=>A.raiseHeight hH) (J.embeds u),
    J.projects,fun u=>by obtain ⟨w,hw,hwi,hN⟩:=J.near u;exact ⟨w,hw,hwi,hN.trans hC⟩⟩

def ActualNextAxisLink.lowerOuterDelta {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}{T:Fin r→Set ℂ}
    {δ δ' C mo Ho:ℝ}{V:ActualNextOuterAxisData hd c a Y K T δ C mo Ho}
    {h H C':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink V h H C' R)(ble:δ'≤δ):
    ActualNextAxisLink (V.relaxScales ble le_rfl le_rfl le_rfl) h H C' R :=
  ⟨J.ξ,J.diff,J.maps,J.period,J.low,J.physical,J.embeds,J.projects,J.near⟩

def ActualSelectedChildAxisData.restoreOuterDelta {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}
    {T:Fin r→Set ℂ}{δ δ' C mo Ho:ℝ}{V:ActualNextOuterAxisData hd c a Y K T δ C mo Ho}
    {h H C':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink V h H C' R)(ble:δ'≤δ){θ:ℝ}{γ:ℝ→ℂ}
    (A:ActualSelectedChildAxisData (V.relaxScales ble le_rfl le_rfl le_rfl)
      (J.lowerOuterDelta ble) θ γ):ActualSelectedChildAxisData V J θ γ :=
  ⟨A.l,A.L,A.B,A.embed,A.eq,A.y,A.yS,A.yMid,A.yBound,A.low,A.proj⟩

def b13PinZero {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n:ℕ):Fin (T.p n):=⟨0,T.p_pos n⟩

def b13PinIndex {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n i:ℕ):Fin (T.q n):=
  reverseChildIndex (T.qBound n).1 i

theorem b13_pin_reverse_exact {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(j:Fin (T.q n)):b13PinIndex T n (T.q n-j.val)=j:=by
  apply Fin.ext
  change (T.q n-(T.q n-j.val))%T.q n=j.val
  rw[show T.q n-(T.q n-j.val)=j.val from by omega,Nat.mod_eq_of_lt j.isLt]

def RetainedB8Cross.pinLink {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(j:Fin (T.q n)):
    ActualNextAxisLink ((V.full (n+1) (T.child n (b13PinZero T n) j)).data.outer)
      ((V.W n (b13PinZero T n)).childH j) (max H Hlink) (max C C')
      ((V.W n (b13PinZero T n)).σ∘(V.W n (b13PinZero T n)).childP j):=
  (X.link n (b13PinZero T n) j).raiseBounds (le_max_right _ _) (le_max_right _ _)

/-- All later maps are literal retained records and refer to the
same beta, returned/raw lifts, first deck change and each positive
reverse member. The numerical envelopes do not enter these identities. -/
structure RetainedActualB10PinTuple {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(ϑ Emax:ℝ) where
  α:ℝ
  β:ℝ
  phase:phaseAngle α=phaseAngle ϑ
  k:ℤ
  beta:β=(d:ℝ)^(T.p n*T.q n)*α-k
  betaI:β∈Icc (T.cell (n+1)).A (T.cell (n+1)).B
  returned:ℝ×ℝ→ℂ
  raw:ℝ×ℝ→ℂ
  returnedMap:MapsTo returned (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1) 𝔻
  returnedPhysical:∀z∈Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1,
    (V.W n (b13PinZero T n)).Φ (returned z)=physicalStrip hd c (z.2,z.1)
  round:ActualParentMarkedRoundCore d (T.q n) m (max H Hlink) (max C C')
    (2*(max C C')+π*(d:ℝ)/m)
  D:ℂ→ℂ
  Ddiff:DifferentiableOn ℂ D 𝔻
  Dmaps:MapsTo D 𝔻 𝔻
  Dnear:dd 0 (D 0)≤2*(max C C')+π*(d:ℝ)/m
  Ddeck:∀u∈𝔻,(V.W n (b13PinZero T n)).p (D u)=(V.W n (b13PinZero T n)).p u
  Dfirst:∀t∈Ioo 0 1,D (returned (β,t))=raw (β,t)
  rawLow:Tendsto (fun t:ℝ=>(((V.W n (b13PinZero T n)).g (b13PinIndex T n 0)).T (raw (β,t))).im) (𝓝[>]0) (𝓝 0)
  gammaZero:∀t∈Ioo 0 1,round.γ 0 t=((V.W n (b13PinZero T n)).g (b13PinIndex T n 0)).T (returned (β,t))
  lift:∀i≤T.q n,i≠0→∀t∈Ioo 0 1,
    ((V.W n (b13PinZero T n)).g (b13PinIndex T n i)).T' (round.γ i t)=
      ((V.full n (b13PinZero T n)).data.Dyn.G^[i]) (raw (β,t))
  gammaMem:∀i≤T.q n,∀t∈Ioo 0 1,round.γ i t∈S ((V.W n (b13PinZero T n)).childH (b13PinIndex T n i))
  gammaLow:∀i≤T.q n,∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(round.γ i t).im<ε
  ray:∀i≤T.q n,∀t∈Ioo 0 1,
    (V.W n (b13PinZero T n)).Φ (((V.W n (b13PinZero T n)).g (b13PinIndex T n i)).T' (round.γ i t))=
      physicalStrip hd c
        ((if i=0 then t else (d:ℝ)^(T.p n*(T.q n-i))*(t/(d:ℝ)^(T.p n*T.q n))),
         (if i=0 then β else (d:ℝ)^(T.p n*(T.q n-i))*α))
  angle:∀i≤T.q n,(if i=0 then β else (d:ℝ)^(T.p n*(T.q n-i))*α)∈landingAngles d hd c
    ((criticalIter d c)^[(T.child n (b13PinZero T n) (b13PinIndex T n i)).val] (T.cell (n+2)).y)
  sigma:∀i≤T.q n,Tendsto (fun t:ℝ=>if i=0 then t else (d:ℝ)^(T.p n*(T.q n-i))*(t/(d:ℝ)^(T.p n*T.q n))) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))
  selected:∀i:ℕ,∀hi:i≤T.q n,ActualSelectedChildAxisData
    ((V.full (n+1) (T.child n (b13PinZero T n) (b13PinIndex T n i))).data.outer)
    (X.pinLink n (b13PinIndex T n i)) (if i=0 then β else (d:ℝ)^(T.p n*(T.q n-i))*α) (round.γ i)
  middle:∀i:ℕ,∀hi:i≤T.q n,∃z∈S ((V.W n (b13PinZero T n)).childH (b13PinIndex T n i)),
    z.im=(V.W n (b13PinZero T n)).childH (b13PinIndex T n i)/2∧
    dd 0 (((V.W n (b13PinZero T n)).g (b13PinIndex T n i)).T' z)≤Emax∧dd 0 ((selected i hi).B z)≤Emax

theorem actual_retained_B10_pin_tuple {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C):
    ∃Emax:ℝ,0≤Emax∧∀n ϑ,ϑ∈landingAngles d hd c (T.cell (n+2)).y→
      Nonempty (RetainedActualB10PinTuple X n ϑ Emax):=by
  classical
  let Hmax:=max H Hlink
  let Cmax:=max C C'
  have hHmax:0<Hmax:=hH.trans_le (le_max_left _ _)
  have hCmax:0≤Cmax:=hC.trans (le_max_left _ _)
  obtain ⟨δ,_,_,hδ,_,_,hEnv⟩:=actual_positive_finite_scale_envelope (relativeIndex T 0)
    (fun j=>(V.scales j).δ) (fun j=>(V.scales j).HOuter) (fun j=>(V.scales j).Cr)
    (fun j=>(V.scales j).δpos) (fun j=>(V.scales j).HOuterpos) (fun j=>(V.scales j).Crpos)
  obtain ⟨Emax,hEmax,hMiddle⟩:=actual_PhaseA_value_common_middle_retained_pin_low_data (bound:=b) hd hm hHmax hCmax hδ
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
  obtain ⟨α,β,hPhase,k,hβ,hβI,zret,zraw,hMap,hPhys,W,Dₛ,hDd,hDm,hDn,hDdeck,hDfirst,hRawLow,hγ0,hLift,
    hγ,hγlow,hRay,hAngle,hσ,Jmarks,hJmiddle⟩:=hData
  let JM:=fun i hi=>ActualSelectedChildAxisData.restoreOuterDelta (X.pinLink n (b13PinIndex T n i))
    (hEnv (relativeIndex T (n+1))).1 (Jmarks i hi)
  exact ⟨⟨α,β,hPhase,k,hβ,hβI,zret,zraw,hMap,hPhys,W,Dₛ,hDd,hDm,hDn,hDdeck,hDfirst,hRawLow,hγ0,hLift,
    hγ,hγlow,hRay,hAngle,hσ,JM,fun i hi=>hJmiddle i hi⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
