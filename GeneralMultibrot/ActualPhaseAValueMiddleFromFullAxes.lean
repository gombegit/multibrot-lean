/- Actual value-phase common middle, directly from the true complete
parent and next-bush chart packages. Consecutive rounds share each
full next-level chart: outer is a definition, not a fresh choice.
The link family is chosen ONCE before the selected angle. -/
module
public import GeneralMultibrot.ActualFullBushAxisData
public import GeneralMultibrot.ActualNextAxisLinkRelax
public import GeneralMultibrot.ActualPhaseAValueCommonMiddle
public import GeneralMultibrot.ActualBushInversePhysicalIdentity
public import GeneralMultibrot.ActualPhaseAPetalSelectedInverseLow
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
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_PhaseA_value_middle_from_full_axes {d bound:ℕ}(hd:2≤d)
    {m₀ H₀ m H C Cr' δ' mOuter' HOuter':ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hm:0<m)(hH:0<H)(hC:0≤C)(hCr':0≤Cr')(hδ':0<δ')(hmOuter':0<mOuter'):
    ∃Cmax Hmax Emax:ℝ,0≤Cmax∧0<Hmax∧0≤Emax∧C≤Cmax∧H≤Hmax∧
    ∀{p q r s:ℕ}(hq:2≤q)(hqb:q≤bound)(hr:2≤r)(hs:2≤s)
      {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
      (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
      (Lnext:LittleReturn d c ((p*q)*r))(Lfine:LittleReturn d c (((p*q)*r)*s))
      (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)(Gfine:ReturnGeom Lfine)
      (St:CellSystem hd c 1 Lold X)
      (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y)))
      (hSub:littleFill Lmid⊆littleFill Lold)
      {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
      (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y))∪
        range (fun i:Fin (p*q)=>(Nat.iterate (criticalIter d c) i.val) y₂)))
      (hSubNext:littleFill Lnext⊆littleFill Lmid)
      {y₃:ℂ}(hyNext:ExactPeriodicPoint d c y₃ ((p*q)*r))
      (Nfine:CellSystem hd c 1 Lfine (((X∪range (fun i:Fin p=>(Nat.iterate (criticalIter d c) i.val) y))∪
        range (fun i:Fin (p*q)=>(Nat.iterate (criticalIter d c) i.val) y₂))∪
        range (fun i:Fin ((p*q)*r)=>(Nat.iterate (criticalIter d c) i.val) y₃)))
      (hSubFine:littleFill Lfine⊆littleFill Lnext),
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let f:=criticalIter d c
    let F:=Nat.iterate f p
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    let Q:=fun j:Fin q=>(Nat.iterate f (j.val*p+i₀.val+1)) '' littleFill Lmid
    ∀{c₀ k δ r₀ Cr mOuter HOuter:ℝ}
      (V:ActualFullBushAxisData hd hq c N.y (flowerComplement Lmid 1) (actualFlower Lmid i₀)
        F T Q m H c₀ k δ r₀ C Cr mOuter HOuter)
      {m' H' c₀' k' r₀' C':ℝ}
      (Vc:∀i:Fin (p*q),ActualFullBushAxisData hd hr c ((Nat.iterate f i.val) Nnext.y)
        (flowerComplement Lnext 1) (actualFlower Lnext i) (Nat.iterate f (p*q))
        (fun j:Fin r=>actualFlower Lfine (childPhase i j))
        (fun j:Fin r=>(Nat.iterate f (j.val*(p*q)+i.val+1)) '' littleFill Lnext)
        m' H' c₀' k' δ' r₀' C' Cr' mOuter' HOuter')
      (hRing:∀i,m₀≤(Vc i).ring.h∧(Vc i).ring.h≤H₀),
    let Mc:=fun i:Fin (p*q)=>(Vc i).outer
    let idx:=reverseChildIndex hq
    ∃Jc:∀j:Fin q,ActualNextAxisLink (Mc (childPhase i₀ j)) (V.h (some j)) Hmax Cmax
        (V.B.Q∘V.D₂.φ∘V.P (some j)),
    ∀ϑ∈landingAngles d hd c Nnext.y,∃α β:ℝ,phaseAngle α=phaseAngle ϑ∧
    let θr:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(p*(q-i))*α
    ∀i:ℕ,∀hi:i≤q,∃l:ℂ→ℂ,
      OuterAccessLift (Mc (childPhase i₀ (idx i))).p (Mc (childPhase i₀ (idx i))).ring.P
        (Mc (childPhase i₀ (idx i))).ring.h
        ((Mc (childPhase i₀ (idx i))).D.ψ∘(Mc (childPhase i₀ (idx i))).B.H∘
          landedPhysicalRay hd c ((Nat.iterate f (childPhase i₀ (idx i)).val) Nnext.y) (θr i)) l∧
      ∃z∈S (V.h (some (idx i))),z.im=V.h (some (idx i))/2∧
        dd 0 ((V.M (idx i)).L.T' z)≤Emax∧dd 0 (l ((Jc (idx i)).ξ z))≤Emax:=by
  obtain ⟨Cb,hCb,hLinks⟩:=actual_PhaseA_child_link_family (δ:=δ') (HOuter:=HOuter') hd hm₀ hH₀ hm hCr' hmOuter'
  let Cmax:=max C Cb
  let Hmax:=max H HOuter'
  have hCmax:0≤Cmax:=hC.trans (le_max_left _ _)
  have hHmax:0<Hmax:=hH.trans_le (le_max_left _ _)
  obtain ⟨Emax,hEmax,hMiddle⟩:=actual_PhaseA_value_common_middle (bound:=bound) hd hm hHmax hCmax hδ'
  refine ⟨Cmax,Hmax,Emax,hCmax,hHmax,hEmax,le_max_left _ _,le_max_left _ _,?_⟩
  intro p q r s hq hqb hr hs c y hc hy X Lold Lmid Lnext Lfine O G Gnext Gfine St N hSub y₂ hyN Nnext hSubNext y₃ hyNext Nfine hSubFine
    i₀ j₀ f F T Q c₀ k δ r₀ Cr mOuter HOuter V m' H' c₀' k' r₀' C' Vc hRing Mc idx
  obtain ⟨J₀⟩:=hLinks hq hr hc hy hyN Lold Lmid Lnext Lfine O G Gnext St N hSub Nnext hSubNext
    Mc hRing i₀ V.B V.D₂ (le_max_right _ _) (fun j=>(V.Dyn.heights j).1) V.E
  let Jc:=fun j=>(J₀ j).relaxNear (le_max_right C Cb)
  refine ⟨Jc,?_⟩
  intro ϑ hϑ
  have hp':Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>V.D₂.ψ '' (V.B.H '' T j))) V.p:=
    ⟨V.hp.diff,V.hp.maps,V.hp.deriv_ne,V.hp.lift⟩
  have hBack:=actual_bush_inverse_physical_identity (by omega:0<d) V.A V.B V.R V.J V.D₁ V.D₂ V.hPow V.Dyn
  have hStep:=actual_PhaseA_petal_selected_inverse_low hd hq hr hc hy hyN Lold Lmid Lnext O G Gnext St N Nnext hSub hSubNext
    i₀ V.B V.A V.R V.J V.hKK V.hb V.hFb V.D₁ V.D₂ V.hPow V.E V.hp V.hp0 V.Dyn V.M
  obtain ⟨_,hQ,hT,hDis⟩:=actual_PhaseA_value_physical_petals hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hCrit:∃j:Fin q,(0:ℂ)∈V.D₂.ψ '' (V.B.H '' Q j):=by
    refine ⟨V.j,?_⟩
    exact ⟨V.B.H (F V.b),mem_image_of_mem _ ((hT V.j).1 V.hFb),V.D₂.ψ0⟩
  have hSize:∀j,m≤V.h (some j)∧V.h (some j)≤Hmax:=fun j=>⟨(V.Dyn.heights j).1,(V.Dyn.heights j).2.trans (le_max_left _ _)⟩
  have hNear:∀j,∃z∈S (V.h (some j)),z.im=V.h (some j)/2∧dd 0 ((V.M j).L.T' z)≤Cmax:=by
    intro j
    obtain ⟨z,hz,hzi,hzN⟩:=V.near j
    exact ⟨z,hz,hzi,hzN.trans (le_max_left _ _)⟩
  exact hMiddle hq hqb hr hs hc hy Lold Lmid Lnext Lfine O G Gnext Gfine St N hSub hyN Nnext hSubNext hyNext Nfine hSubFine hϑ
    V.B V.D₂ hp' V.hp0 V.E V.M V.Sys V.Dyn.Gdiff V.Dyn.Gmaps V.Dyn.Gzero hBack V.cycle hCrit hSize hNear (fun j u=>hStep j (l:=𝓝[>] (0:ℝ)) (u:=u)) Mc Jc

end GeneralMultibrot.ActualNormalizedFilledEnd
