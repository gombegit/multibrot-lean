/- Source-only additive variant; not kernel checked. -/
/- The actual value bush of the genuine three consecutive states
produces a parent round core with the selected physical raw access.
All auxiliary analytic witnesses come from the same normalized
parent axes and actual petal return. -/
module
public import GeneralMultibrot.ActualRawRoundCoreFromBandFullRetained
public import GeneralMultibrot.ActualRawCycleInitialProjection
public import GeneralMultibrot.ActualPetalCycleTransition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_PhaseA_value_raw_core_full_retained_rectangle {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y)))
    (hSub:littleFill Lmid⊆littleFill Lold)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y))∪
      range (fun i:Fin (p*q)=>(Nat.iterate (criticalIter d c) i.val) y₂)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid)
    {ϑ:ℝ}(hϑ:ϑ∈landingAngles d hd c Nnext.y)
      (B:FilledEnd (flowerComplement Lmid 1) (actualFlower Lmid ⟨0,hy.1⟩)){b:ℂ}(D₀:DiskCoordinates B.D b){p':ℂ→ℂ}
    (hp':Univ (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>(D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))) p')(hpa:p' 0=D₀.ψ (B.H N.y))
      {θ:Fin q→ℂ→ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (E:∀j:Fin q,UniversalEnd (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>(D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))) (𝓝ˢ (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j)))) (θ j) (P (some j)) (h (some j)))
      (M:∀j:Fin q,BasedPetalMark (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>(D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))) (D₀.ψ '' (B.H '' ((Nat.iterate (criticalIter d c) (j.val*p+1)) '' littleFill Lmid))) (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))) p' (P (some j)) (h (some j)))
      {Flt:Option (Fin q)→Filter ℂ}(S₀:Sys (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>(D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))) Flt P h)
      {I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
      (hBack:∀u∈ball (0:ℂ) 1,(Nat.iterate (criticalIter d c) p) (B.Q (D₀.φ (p' (I u))))=B.Q (D₀.φ (p' u)))
      (hCycle:ActualPetalCycleWitness (d:=d) (G:=I) hq M)
      (hCrit:∃j:Fin q,(0:ℂ)∈(D₀.ψ '' (B.H '' ((Nat.iterate (criticalIter d c) (j.val*p+1)) '' littleFill Lmid))))
      {m H C:ℝ}(hm:0<m)(hC:0≤C)(hSize:∀j,m≤h (some j)∧h (some j)≤H)
      (hNear:∀j,∃x∈S (h (some j)),x.im=h (some j)/2∧dd 0 ((M j).L.T' x)≤C)
      (hStep:∀j:Fin q,∀u:ℝ→ℂ,
        (∀ᶠ t in 𝓝[>]0,u t∈S (h (some (childSuccessor hq j))))→
        (∀ε>0,∀ᶠ t in 𝓝[>]0,(u t).im<ε)→
        (∀O∈𝓝ˢ (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))),∀ᶠ t in 𝓝[>]0,p' (I ((M (childSuccessor hq j)).L.T' (u t)))∈O)→
        ∀ε>0,∀ᶠ t in 𝓝[>]0,((M j).L.T (I ((M (childSuccessor hq j)).L.T' (u t)))).im<ε):
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let f:=criticalIter d c
    let F:=Nat.iterate f p
    let K:=actualFlower Lmid i₀
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    let Q:=fun j:Fin q=>(Nat.iterate f (j.val*p+i₀.val+1)) '' littleFill Lmid
    let Z:=fun j:Fin q=>D₀.ψ '' (B.H '' T j)
    let Qn:=fun j:Fin q=>D₀.ψ '' (B.H '' Q j)
    let Y:=physicalDomain (ball (0:ℂ) 1) Z
    let R:=B.Q∘D₀.φ∘p'
    let idx:=reverseChildIndex hq
    let D:ℝ:=(d:ℝ)^(p*q)
    let Cband:=Icc N.A N.B×ˢIoo (0:ℝ) 1
    ∃α β:ℝ,∃k:ℤ,phaseAngle α=phaseAngle ϑ∧β=D*α-k∧α∈Icc N.A N.B∧β∈Icc N.A N.B∧
    ∃zret zraw:ℝ×ℝ→ℂ,
      ContinuousOn zret Cband∧MapsTo zret Cband (ball 0 1)∧
      (∀z∈Cband,R (zret z)=physicalStrip hd c (z.2,z.1))∧
      (∀z∈Cband,(Nat.iterate I q) (zraw z)=zret ((z.1+k)/D,z.2/D))∧
      Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
      ContinuousOn zraw Cband∧MapsTo zraw Cband (ball 0 1)∧
      (∀z∈Cband,R (zraw z)=physicalStrip hd c (z.2,z.1))∧
      ∃j:ℤ,-(d:ℤ)≤j∧j≤0∧
      (∀z∈Cband,zraw z=(M j₀).L.T' ((M j₀).L.T (zret z)+j))∧
    let θr:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(p*(q-i))*α
    let σ:=fun i:ℕ=>fun t:ℝ=>if i=0 then t else (d:ℝ)^(p*(q-i))*(t/D)
    ∃W:ActualParentMarkedRoundCore d q m H C (2*C+π*(d:ℝ)/m),
      ∃Dₛ:ℂ→ℂ,DifferentiableOn ℂ Dₛ (ball 0 1)∧MapsTo Dₛ (ball 0 1) (ball 0 1)∧
      dd 0 (Dₛ 0)≤2*C+π*(d:ℝ)/m∧(∀i,W.G i=if i=0 then I∘Dₛ else I)∧
      (∀u∈ball (0:ℂ) 1,p' (Dₛ u)=p' u)∧
      W.h=(fun i=>h (some (idx i)))∧W.A=(fun i=>(M (idx i)).L.T')∧W.F=F∧W.R=R∧
      (∀i≤q,ContinuousOn (W.γ i) (Ioo 0 1)∧MapsTo (W.γ i) (Ioo 0 1) (S (h (some (idx i))))∧
        (∀ε>0,∀ᶠ t in 𝓝[>]0,(W.γ i t).im<ε))∧
      (∀i≤q,θr i∈landingAngles d hd c ((Nat.iterate f (p*(idx i).val)) Nnext.y))∧
      (∀i,Continuous (σ i)∧Tendsto (σ i) (𝓝[>]0) (𝓝[>]0))∧
      (∀i≤q,∀t∈Ioo 0 1,R ((M (idx i)).L.T' (W.γ i t))=physicalStrip hd c (σ i t,θr i))∧
      (∀t∈Ioo 0 1,W.γ 0 t=(M (idx 0)).L.T (zret (β,t)))∧
      (∀t∈Ioo 0 1,W.γ q t=(M (idx 0)).L.T ((Nat.iterate I q) (zraw (β,t))))∧
      (∀t∈Ioo 0 1,Dₛ (zret (β,t))=zraw (β,t))∧
      Tendsto (fun t:ℝ=>((M (idx 0)).L.T (zraw (β,t))).im) (𝓝[>]0) (𝓝 0)∧
      (∀i≤q,i≠0→∀t∈Ioo 0 1,(M (idx i)).L.T' (W.γ i t)=(Nat.iterate I i) (zraw (β,t))):=by
  intro i₀ j₀ f F K T Q Z Qn Y R idx D Cband
  have hQ0:Qn j₀=D₀.ψ '' (B.H '' (f '' littleFill Lmid)):=by
    simp[Qn,Q,j₀,i₀]
  obtain ⟨M₀,hM₀⟩:=actual_based_petal_mark_same_line_transport hQ0 rfl (M j₀)
  obtain ⟨α,U,V,k,hα,hPhase,hU,hV,hAU,hUα,hαV,hVB,hβ,hβL,g,hgd,hgi,hga,hGQ,hGT,n,hn,hn0,zret,zraw,
    hRetc,hRetM,hRet,hRetNorm,hRetLim,hRawc,hRawM,hDeck,hRawPhys,hRaw,hExact,hLow,hProg,hSelLim,hSelZ⟩:=
    actual_PhaseA_value_raw_cycle hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext hϑ
      B D₀ hp' hpa (E j₀) M₀ hId hIm hI0 hBack
  let β:=D*α-k
  have hαI:α∈Icc N.A N.B:=⟨hAU.trans hUα.le,hαV.le.trans hVB⟩
  have hβI:β∈Icc N.A N.B:=⟨hβ.1.le,hβ.2.le⟩
  obtain ⟨hKΩ,hQ,hT,hDis⟩:=actual_PhaseA_value_physical_petals hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hvT:Nnext.y∈T j₀:=by
    have H:=(actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext (childPhase i₀ j₀)).2.2.1
    simpa[T,childPhase,i₀,j₀] using H
  have hvΩ:=hKΩ ((hQ j₀).1 ((hT j₀).1 hvT))
  have hgc:ContinuousAt g Nnext.y:=(hgd.differentiableAt ((St.jordan i₀).isOpen.mem_nhds hvΩ)).continuousAt
  rw[hM₀] at hDeck hLow
  have hInit:=actual_raw_cycle_initial_projection hd hβI hβL (S₀.af (some j₀)) (M j₀).L n hgc hRetM hRawM hDeck hRetNorm
  let z:=fun j:Fin q=>g ((Nat.iterate F j.val) Nnext.y)
  have hInit':Tendsto (fun t:ℝ=>p' (zraw (β,t))) (𝓝[>]0) (𝓝 (z j₀)):=by
    simpa[z,j₀] using hInit
  obtain ⟨i,h0⟩:=hCrit
  obtain ⟨e,he,heCrit,hPhi⟩:=actual_petal_cycle_transitions hd hq hp' S₀ M hCycle hId hIm h0
  choose Φ hΦ using hPhi
  choose x hx hxMid hxNear using hNear
  have hFd:Differentiable ℂ F:=(differentiable_criticalIter d c).iterate p
  have hnD:|(n:ℝ)|≤d:=by
    have H₁:-(d:ℝ)≤n:=by exact_mod_cast hn
    have H₂:(n:ℝ)≤0:=by exact_mod_cast hn0
    rw[abs_of_nonpos H₂]
    linarith
  obtain ⟨W,Dₛ,hDd,hDm,hDN,hDG,hDp,hWh,hWA,hWF,hWR,hγ,hθr,hσ,hPhysical,hγ0,hγq,hDv,hLift⟩:=actual_raw_round_core_from_band_full_retained (pabs:=p) hd hq
    (fun j=>(M j).L) (S₀.af (some j₀)) hm hC hSize x (fun j=>⟨hx j,hxMid j,hxNear j⟩)
    hId hIm hI0 hBack (fun u hu v hv e=>by change B.Q (D₀.φ (p' u))=B.Q (D₀.φ (p' v));rw[e])
    e he heCrit Φ hΦ n hnD hFd hc.1 rfl rfl hβI hα hβL hRetc hRetM hRet hRawc hRawM hDeck hRaw hLow
    Z z hSelZ hInit' hSelLim hStep
  exact ⟨α,β,k,hPhase,rfl,hαI,hβI,zret,zraw,hRetc,hRetM,hRet,hExact,hRetLim,hRawc,hRawM,hRawPhys,n,hn,hn0,hDeck,W,Dₛ,hDd,hDm,hDN,hDG,hDp,hWh,hWA,hWF,hWR,hγ,hθr,hσ,hPhysical,hγ0,hγq,hDv,by rw [show idx 0 = j₀ from reverseChildIndex_zero hq]; exact hLow,hLift⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
