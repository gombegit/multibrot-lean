/- Source-only additive retained B10 provider variant; no compiler. -/
/- One true selected value-bush access has uniform simultaneous
parent/child middle points under the same normalized actual
three consecutive return charts and their actual next-level family.
The closing round uses real selected rays, actual nested ring
links, and a single full returned band. -/
module
public import GeneralMultibrot.ActualPhaseAValueRawCoreFullRetainedRectangle
public import GeneralMultibrot.ActualCalibratedRoundCommonMiddle
public import GeneralMultibrot.ActualNextAxesReverseCrossCycle
public import GeneralMultibrot.ActualPhaseAChildLinkFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_PhaseA_value_common_middle_retained_pin_rectangle_data {d bound:ℕ}{m H C δ:ℝ}
    (hd:2≤d)(hm:0<m)(hH:0<H)(hC:0≤C)(hδ:0<δ):
    ∃Emax:ℝ,0≤Emax∧∀{p q r s:ℕ}(hq:2≤q)(hqb:q≤bound)(hr:2≤r)(hs:2≤s)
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
      (hSubFine:littleFill Lfine⊆littleFill Lnext)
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
      (hSize:∀j,m≤h (some j)∧h (some j)≤H)
      (hNear:∀j,∃x∈S (h (some j)),x.im=h (some j)/2∧dd 0 ((M j).L.T' x)≤C)
      (hStep:∀j:Fin q,∀u:ℝ→ℂ,
        (∀ᶠ t in 𝓝[>]0,u t∈S (h (some (childSuccessor hq j))))→
        (∀ε>0,∀ᶠ t in 𝓝[>]0,(u t).im<ε)→
        (∀O∈𝓝ˢ (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))),∀ᶠ t in 𝓝[>]0,p' (I ((M (childSuccessor hq j)).L.T' (u t)))∈O)→
        ∀ε>0,∀ᶠ t in 𝓝[>]0,((M j).L.T (I ((M (childSuccessor hq j)).L.T' (u t)))).im<ε)
      {C₀ mOuter HOuter:ℝ}
      (Mc:∀k:Fin (p*q),ActualNextOuterAxisData hd c ((Nat.iterate (criticalIter d c) k.val) Nnext.y)
        (flowerComplement Lnext 1) (actualFlower Lnext k)
        (fun j:Fin r=>actualFlower Lfine (childPhase k j)) δ C₀ mOuter HOuter)
      (Jc:∀j:Fin q,ActualNextAxisLink (Mc (childPhase (⟨0,hy.1⟩:Fin p) j)) (h (some j)) H C (B.Q∘D₀.φ∘P (some j))),
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let f:=criticalIter d c
    let F:=Nat.iterate f p
    let K:=actualFlower Lmid i₀
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    let Q:=fun j:Fin q=>(Nat.iterate f (j.val*p+i₀.val+1)) '' littleFill Lmid
    let Tfine:=fun j:Fin q=>fun t:Fin r=>actualFlower Lfine (childPhase (childPhase i₀ j) t)
    let a:=fun j:Fin q=>(Nat.iterate f (childPhase i₀ j).val) Nnext.y
    let Z:=fun j:Fin q=>D₀.ψ '' (B.H '' T j)
    let Qn:=fun j:Fin q=>D₀.ψ '' (B.H '' Q j)
    let Y:=physicalDomain (ball (0:ℂ) 1) Z
    let R:=B.Q∘D₀.φ∘p'
    let idx:=reverseChildIndex hq
    ∃α β:ℝ,phaseAngle α=phaseAngle ϑ∧
    ∃k:ℤ,β=(d:ℝ)^(p*q)*α-k∧α∈Icc N.A N.B∧β∈Icc N.A N.B∧
    ∃zret zraw:ℝ×ℝ→ℂ,
      ContinuousOn zret (Icc N.A N.B×ˢIoo (0:ℝ) 1)∧
      MapsTo zret (Icc N.A N.B×ˢIoo (0:ℝ) 1) (ball 0 1)∧
      (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,R (zret z)=physicalStrip hd c (z.2,z.1))∧
      (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,(Nat.iterate I q) (zraw z)=zret ((z.1+k)/(d:ℝ)^(p*q),z.2/(d:ℝ)^(p*q)))∧
      Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
      ContinuousOn zraw (Icc N.A N.B×ˢIoo (0:ℝ) 1)∧MapsTo zraw (Icc N.A N.B×ˢIoo (0:ℝ) 1) (ball 0 1)∧
      (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,R (zraw z)=physicalStrip hd c (z.2,z.1))∧
      ∃rawShift:ℤ,-(d:ℤ)≤rawShift∧rawShift≤0∧
      (∀z∈Icc N.A N.B×ˢIoo (0:ℝ) 1,zraw z=(M j₀).L.T' ((M j₀).L.T (zret z)+rawShift))∧
      ∃W:ActualParentMarkedRoundCore d q m H C (2*C+π*(d:ℝ)/m),
      ∃Dₛ:ℂ→ℂ,DifferentiableOn ℂ Dₛ (ball 0 1)∧MapsTo Dₛ (ball 0 1) (ball 0 1)∧
      dd 0 (Dₛ 0)≤2*C+π*(d:ℝ)/m∧
      (∀u∈ball (0:ℂ) 1,p' (Dₛ u)=p' u)∧
      (∀t∈Ioo 0 1,Dₛ (zret (β,t))=zraw (β,t))∧
      Tendsto (fun t:ℝ=>((M (idx 0)).L.T (zraw (β,t))).im) (𝓝[>]0) (𝓝 0)∧
      (∀t∈Ioo 0 1,W.γ 0 t=(M (idx 0)).L.T (zret (β,t)))∧
      (∀i≤q,i≠0→∀t∈Ioo 0 1,(M (idx i)).L.T' (W.γ i t)=(Nat.iterate I i) (zraw (β,t)))∧
      (∀i≤q,∀t∈Ioo 0 1,W.γ i t∈S (h (some (idx i))))∧
      (∀i≤q,∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(W.γ i t).im<ε)∧
      let θr:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(p*(q-i))*α
      let σ:=fun i:ℕ=>fun t:ℝ=>if i=0 then t else (d:ℝ)^(p*(q-i))*(t/(d:ℝ)^(p*q))
      (∀i≤q,∀t∈Ioo 0 1,R ((M (idx i)).L.T' (W.γ i t))=physicalStrip hd c (σ i t,θr i))∧
      (∀i≤q,θr i∈landingAngles d hd c (a (idx i)))∧
      (∀i≤q,Tendsto (σ i) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))∧
      ∃Jmarks:∀i:ℕ,∀hi:i≤q,ActualSelectedChildAxisData (Mc (childPhase i₀ (idx i)))
        (Jc (idx i)) (θr i) (W.γ i),
      ∀i:ℕ,∀hi:i≤q,∃z∈S (h (some (idx i))),z.im=h (some (idx i))/2∧
         dd 0 ((M (idx i)).L.T' z)≤Emax∧dd 0 ((Jmarks i hi).B z)≤Emax:=by
  obtain ⟨Emax,hEmax,hCommon⟩:=actual_calibrated_round_common_middle (bound:=bound) hd hm hH hC
    (show 0≤2*C+π*(d:ℝ)/m by positivity) hδ
  refine ⟨Emax,hEmax,?_⟩
  intro p q r s hq hqb hr hs c y hc hy X Lold Lmid Lnext Lfine O G Gnext Gfine St N hSub y₂ hyN Nnext hSubNext y₃ hyNext Nfine hSubFine
    ϑ hϑ B b D₀ p' hp' hpa θ P h E M Flt S₀ I hId hIm hI0 hBack hCycle hCrit hSize hNear hStep
    C₀ mOuter HOuter Mc Jc i₀ j₀ f F K T Q Tfine a Z Qn Y R idx
  obtain ⟨α,β,k,hPhase,hβ,hαI,hβI,zret,zraw,hUc,hUm,hUphys,hExact,hRetLim,hRawc,hRawM,hRawPhys,rawShift,hshiftlo,hshifthi,hDeck,W,Dₛ,hDd,hDm,hDN,hDG,hDp,hWh,hWA,hWF,hWR,hγ,hθr,hσ,hRay,hγ0,hγq,hDv,hRawLow,hLift⟩:=
    actual_PhaseA_value_raw_core_full_retained_rectangle hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext hϑ
      B D₀ hp' hpa E M S₀ hId hIm hI0 hBack hCycle hCrit hm hC hSize hNear hStep
  let θr:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(p*(q-i))*α
  let σ:=fun i:ℕ=>fun t:ℝ=>if i=0 then t else (d:ℝ)^(p*(q-i))*(t/(d:ℝ)^(p*q))
  let Rj:=fun j:Fin q=>B.Q∘D₀.φ∘P (some j)
  have hRel:∀i≤q,∀z∈S (W.h i),W.R (W.A i z)=Rj (idx i) z:=by
    intro i hi z hz
    have hz':z∈S (h (some (idx i))):=by rwa[hWh] at hz
    let L:=(M (idx i)).L
    rw[hWR,hWA]
    change B.Q (D₀.φ (p' (L.T' z)))=B.Q (D₀.φ (P (some (idx i)) z))
    rw[←L.proj _ (L.maps' hz'),L.right _ hz']
  have hAnchor:∀j,a j∈T j:=by
    intro j
    exact (actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext (childPhase i₀ j)).2.2.1
  have hpqr:0<(p*q)*r:=Nat.mul_pos (Nat.mul_pos hy.1 (by omega)) (by omega)
  have hGlob:littleFill Lnext⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled hpqr Lnext (mem_littleCycle.2 ⟨0,hpqr,z,hz,by simp⟩)
  have hMap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz; change z∈f⁻¹'filledJuliaSet d c
    exact (preimage_filledJuliaSet hd c).symm ▸ hz
  have haJ:∀j,a j∈filledJuliaSet d c:=by
    intro j
    obtain ⟨k,v,hv,hEq⟩:=mem_iUnion.1 (hAnchor j)
    rw[←hEq]
    exact (hMap.iterate _) (hGlob hv)
  have hTfine:∀j t,Tfine j t⊆T j:=by
    intro j t z hz
    exact mem_iUnion.2 ⟨t,(actual_state_next_flowers hd hs hc hyNext (show (0:ℝ)<1 by norm_num) Lnext Lfine Gnext Gfine Nnext Nfine hSubFine (childPhase (childPhase i₀ j) t)).2.2.2.1 hz⟩
  have hAngle:∀i≤q,θr i∈landingAngles d hd c (a (idx i)):=by
    intro i hi
    have hIndex:(childPhase i₀ (idx i)).val=p*(idx i).val:=by
      change (idx i).val*p+i₀.val=p*(idx i).val
      simp[i₀,Nat.mul_comm]
    simpa only[a,hIndex] using hθr i hi
  have hPhys:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),Rj (idx i) (W.γ i t)=physicalStrip hd c (σ i t,θr i):=by
    intro i hi
    filter_upwards[show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos] with t ht
    have hz:W.γ i t∈S (W.h i):=by rw[hWh];exact (hγ i hi).2.1 ht
    have hEq:=hRel i hi _ hz
    rw[hWR,hWA] at hEq
    rw[←hEq]
    exact hRay i hi t ht
  obtain ⟨Jmarks⟩:=show Nonempty (∀i:ℕ,∀hi:i≤q,ActualSelectedChildAxisData (Mc (childPhase i₀ (idx i)))
      (Jc (idx i)) (θr i) (W.γ i)) from
    ⟨fun i hi=>Classical.choice (actual_selected_child_round_family hd hq
      (fun j=>Mc (childPhase i₀ j)) hAnchor Jc θr W.γ σ hAngle (show (0:ℝ)<1 by norm_num)
      (fun j hj=>(hγ j hj).1) (fun j hj=>(hγ j hj).2.1) (fun j hj=>(hγ j hj).2.2) hσ hPhys i hi)⟩
  obtain ⟨G',hG',hCross⟩:=actual_next_axes_reverse_cross_cycle hd hq hr hs hc hyN hyNext Lmid Lnext Lfine G Gnext Gfine
    N Nnext hSubNext Nfine hSubFine Mc i₀
  have hCross':∀i<q,∀u∈ball (0:ℂ) 1,W.F
      (((Mc (childPhase i₀ (idx (i+1)))).B.Q∘(Mc (childPhase i₀ (idx (i+1)))).D.φ∘
        (Mc (childPhase i₀ (idx (i+1)))).p) (G' i u))=
      ((Mc (childPhase i₀ (idx i))).B.Q∘(Mc (childPhase i₀ (idx i))).D.φ∘(Mc (childPhase i₀ (idx i))).p) u:=by
    rw[hWF];exact hCross
  have hMiddle:=hCommon hq hqb (by omega:0<r) hc.1 (fun j=>Mc (childPhase i₀ j)) hAnchor haJ hTfine Jc W
    (fun _=>congrFun hWh _) hRel θr Jmarks G' hG' hCross' (M (idx 0)).L
    (fun z hz=>by rw[hWA]) (fun i hi=>(hγ i hi).2.2)
    (show 0<(d:ℝ)^(p*q) by positivity) hβ N.gapWidth hαI hβI hUc hUm
      (by simpa only[hWR] using hUphys) hExact hγ0 hγq
  refine ⟨α,β,hPhase,k,hβ,hαI,hβI,zret,zraw,hUc,hUm,hUphys,hExact,hRetLim,hRawc,hRawM,hRawPhys,rawShift,hshiftlo,hshifthi,hDeck,W,Dₛ,hDd,hDm,hDN,hDp,hDv,hRawLow,hγ0,hLift,
    (fun i hi t ht=>(hγ i hi).2.1 ht),(fun i hi=>(hγ i hi).2.2),hRay,hAngle,(fun i _ => (hσ i).2),Jmarks,?_⟩
  intro i hi
  obtain ⟨z,hz,hzi,hAz,hBz⟩:=hMiddle i hi
  have hz':z∈S (h (some (idx i))):=by rwa[hWh] at hz
  exact ⟨z,hz',by simpa only[hWh] using hzi,by simpa only[hWA] using hAz,hBz⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
