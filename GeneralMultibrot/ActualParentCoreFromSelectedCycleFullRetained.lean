/- Source-only additive variant; not kernel checked. -/
/- Put the already checked exact parent deck calibration and selected
physical reverse paths into one parent round package, with every
time-dependent mark explicitly retained. -/
module
public import GeneralMultibrot.ActualMarkedRoundChildAssembly
public import GeneralMultibrot.ActualReverseParentRoundsSetup
public import GeneralMultibrot.ActualReverseSelectedCycleLow
public import GeneralMultibrot.ActualReverseCyclePathSteps
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_parent_round_core_from_selected_cycle_full_retained {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {Y:Set ℂ}{p:ℂ→ℂ}{P:Fin q→ℂ→ℂ}{h:Fin q→ℝ}
    (L:∀i,ActualLiftedEnd p (P i) (h i))
    {N:Filter ℂ}(E:AF Y N (P ⟨0,by omega⟩) (h ⟨0,by omega⟩))
    {m H C:ℝ}(hm:0<m)(hC:0≤C)(hSize:∀i,m≤h i∧h i≤H)
    (x:Fin q→ℂ)(hx:∀i,x i∈S (h i)∧(x i).im=h i/2∧dd 0 ((L i).T' (x i))≤C)
    {I R F:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (I z))=R z)
    (hRp:∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,p u=p v→R u=R v)
    (e:Fin q→ℕ)(he:∀i,0<e i∧e i≤d)(hCrit:∃i,2≤e i)
    (Φ:Fin q→ℂ→ℂ)
    (hΦ:∀i,DifferentiableOn ℂ (Φ i) (S (h (childSuccessor hq i)))∧
      MapsTo (Φ i) (S (h (childSuccessor hq i))) (S (h i))∧
      (∀z∈S (h (childSuccessor hq i)),Φ i (z+(e i:ℂ))=Φ i z+1)∧
      ∀z∈S (h (childSuccessor hq i)),(L i).T' (Φ i z)=I ((L (childSuccessor hq i)).T' z))
    (j:ℤ)(hj:|(j:ℝ)|≤d)(hFd:Differentiable ℂ F)
    (Z:Fin q→Set ℂ){u v:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)
    (huc:ContinuousOn u (Ioo 0 δ))(hvc:ContinuousOn v (Ioo 0 δ))
    (hum:MapsTo u (Ioo 0 δ) (ball 0 1))(hvm:MapsTo v (Ioo 0 δ) (ball 0 1))
    (hDeck:∀t∈Ioo 0 δ,v t=(L ⟨0,by omega⟩).T' ((L ⟨0,by omega⟩).T (u t)+j))
    (hLow:Tendsto (fun t=>((L ⟨0,by omega⟩).T (v t)).im) (𝓝[>]0) (𝓝 0))
    {z₀:ℂ}(hz₀:z₀∈Z ⟨0,by omega⟩)
    (hInit:Tendsto (p∘v) (𝓝[>]0) (𝓝 z₀))
    (z:Fin q→ℂ)(hz:∀j,z j∈Z j)
    (hSrc:∀j:Fin q,Tendsto (fun t=>p ((Nat.iterate I (q-j.val)) (v t))) (𝓝[>]0) (𝓝 (z j)))
    (hStep:∀j:Fin q,∀f:ℝ→ℂ,
      (∀ᶠ t in 𝓝[>]0,f t∈S (h (childSuccessor hq j)))→
      (∀ε>0,∀ᶠ t in 𝓝[>]0,(f t).im<ε)→
      (∀O∈𝓝ˢ (Z j),∀ᶠ t in 𝓝[>]0,p (I ((L (childSuccessor hq j)).T' (f t)))∈O)→
      ∀ε>0,∀ᶠ t in 𝓝[>]0,((L j).T (I ((L (childSuccessor hq j)).T' (f t)))).im<ε):
    let idx:=reverseChildIndex hq
    let γ:=fun i:ℕ=>fun t:ℝ=>if i=0 then (L (idx 0)).T (u t) else
      (L (idx i)).T ((Nat.iterate I i) (v t))
    ∃W:ActualParentMarkedRoundCore d q m H C (2*C+π*(d:ℝ)/m),
      ∃Dₛ:ℂ→ℂ,DifferentiableOn ℂ Dₛ (ball 0 1)∧MapsTo Dₛ (ball 0 1) (ball 0 1)∧
      dd 0 (Dₛ 0)≤2*C+π*(d:ℝ)/m∧(∀i,W.G i=if i=0 then I∘Dₛ else I)∧
      (∀u∈ball (0:ℂ) 1,p (Dₛ u)=p u)∧
      W.h=(fun i=>h (idx i))∧W.A=(fun i=>(L (idx i)).T')∧W.γ=γ∧W.F=F∧W.R=R∧
      (∀i≤q,ContinuousOn (γ i) (Ioo 0 δ)∧MapsTo (γ i) (Ioo 0 δ) (S (h (idx i)))∧
        (∀ε>0,∀ᶠ t in 𝓝[>]0,(γ i t).im<ε))∧
      (∀t∈Ioo 0 δ,(L (idx 0)).T' (γ 0 t)=u t)∧
      (∀i≤q,i≠0→∀t∈Ioo 0 δ,(L (idx i)).T' (γ i t)=(Nat.iterate I i) (v t))∧
      (∀t∈Ioo 0 δ,Dₛ (u t)=v t):=by
  intro idx γ
  obtain ⟨hBounds,hCyc,hEA,hX,he',hCrit',hAclose,D,hDd,hDm,hDproj,hDA,hG,hΨ,hEqA,hParent⟩:=
    actual_reverse_parent_rounds_setup hd hq L E hm hC hSize x hx hId hIm hI0 hBack hRp e he hCrit Φ hΦ j hj
  obtain ⟨hγ,hγ0,hγI⟩:=actual_reverse_selected_cycle_low hq L hId hIm Z j hδ huc hvc hum hvm hDeck hLow hz₀ hInit z hz hSrc hStep
  let II:=fun i:ℕ=>if i=0 then I∘D else I
  let Ψ:=fun i:ℕ=>fun z:ℂ=>Φ (idx (i+1)) (if i=0 then z+j else z)
  have h0:idx 0=⟨0,by omega⟩:=reverseChildIndex_zero hq
  have hDv:∀t∈Ioo 0 δ,v t=D (u t):=by
    intro t ht
    have H:=hDA ((L (idx 0)).T (u t)) ((L (idx 0)).maps (hum ht))
    change D ((L (idx 0)).T' ((L (idx 0)).T (u t)))=
      (L (idx 0)).T' ((L (idx 0)).T (u t)+j) at H
    rw[(L (idx 0)).left _ (hum ht),h0] at H
    rw[hDeck t ht,←H]
  have hPath:=actual_reverse_cycle_path_steps hq L hIm hDm hδ hum hDv Ψ (fun i hi=>(hΨ i hi).2.1)
    hEqA γ (fun i hi=>(hγ i hi).2.1) hγ0 hγI
  have hEvent:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 δ:=Ioo_mem_nhdsGT hδ
  let W:ActualParentMarkedRoundCore d q m H C (2*C+π*(d:ℝ)/m):=
    ⟨fun i=>h (idx i),fun i hi=>(hBounds i hi).1,fun i hi=>(hBounds i hi).2,hCyc,
      fun i=>(L (idx i)).T',fun i hi=>Classical.choice (hEA i hi),
      fun i=>x (idx i),fun i hi=>(hX i hi).2.1,fun i hi=>(hX i hi).2.2,
      fun i=>e (idx (i+1)),fun i hi=>(he' i hi).1,fun i hi=>(he' i hi).2,hCrit',
      Ψ,II,hG,hΨ,hEqA,F,R,hFd,hParent,γ,
      fun i hi=>hEvent.mono fun t ht=>(hγ i hi).2.1 ht,
      fun i hi=>hEvent.mono fun t ht=>hPath i hi t ht,
      fun z hz=>hAclose z⟩
  have hz:(0:ℂ)∈ball 0 1:=by simp
  have hD0:=hDA ((L (idx 0)).T 0) ((L (idx 0)).maps hz)
  change D ((L (idx 0)).T' ((L (idx 0)).T 0))=(L (idx 0)).T' ((L (idx 0)).T 0+j) at hD0
  rw[(L (idx 0)).left _ hz] at hD0
  have hDN:dd 0 (D 0)≤2*C+π*(d:ℝ)/m:=by
    rw[hD0]
    have H:=actual_based_deck_turn_bound hm (hSize (idx 0)).1 (L (idx 0))
      (hx (idx 0)).1 (hx (idx 0)).2.1 (hx (idx 0)).2.2 j
    exact H.trans (by gcongr)
  exact ⟨W,D,hDd,hDm,hDN,fun _=>rfl,hDproj,rfl,rfl,rfl,rfl,rfl,hγ,hγ0,hγI,fun t ht=>(hDv t ht).symm⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
