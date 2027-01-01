/- Source-only additive variant; not kernel checked. -/
/- Exact selected parent round out of one genuine calibrated raw
band. The physical approach at each time is the true ray of the
appropriate returned anchor and scale. -/
module
public import GeneralMultibrot.ActualParentCoreFromSelectedCycleFullRetained
public import GeneralMultibrot.ActualReverseSelectedPhysicalRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_raw_round_core_from_band_full_retained {d pabs q:ℕ}(hd:2≤d)(hq:2≤q)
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
    {c a:ℂ}(hc:c∈multibrotSet d)(hF:F=Nat.iterate (criticalIter d c) pabs)
    {α β A B:ℝ}{k:ℤ}
    (hβ:β=(d:ℝ)^(pabs*q)*α-k)(hβI:β∈Icc A B)
    (hα:α∈landingAngles d hd c a)(hβL:β∈landingAngles d hd c a)
    {zret zraw:ℝ×ℝ→ℂ}
    (hRetc:ContinuousOn zret (Icc A B×ˢIoo (0:ℝ) 1))
    (hRetM:MapsTo zret (Icc A B×ˢIoo (0:ℝ) 1) (ball 0 1))
    (hRet:∀z∈Icc A B×ˢIoo (0:ℝ) 1,R (zret z)=physicalStrip hd c (z.2,z.1))
    (hRawc:ContinuousOn zraw (Icc A B×ˢIoo (0:ℝ) 1))
    (hRawM:MapsTo zraw (Icc A B×ˢIoo (0:ℝ) 1) (ball 0 1))
    (hDeck:∀z∈Icc A B×ˢIoo (0:ℝ) 1,zraw z=(L ⟨0,by omega⟩).T' ((L ⟨0,by omega⟩).T (zret z)+j))
    (hRaw:∀z∈Icc A B×ˢIoo (0:ℝ) 1,R ((Nat.iterate I q) (zraw z))=
      physicalStrip hd c (z.2/(d:ℝ)^(pabs*q),(z.1+k)/(d:ℝ)^(pabs*q)))
    (hLow:Tendsto (fun t:ℝ=>((L ⟨0,by omega⟩).T (zraw (β,t))).im) (𝓝[>]0) (𝓝 0))
    (Z:Fin q→Set ℂ)(z:Fin q→ℂ)(hz:∀j,z j∈Z j)
    (hInit:Tendsto (fun t:ℝ=>p (zraw (β,t))) (𝓝[>]0) (𝓝 (z ⟨0,by omega⟩)))
    (hSrc:∀j:Fin q,Tendsto (fun t:ℝ=>p ((Nat.iterate I (q-j.val)) (zraw (β,t)))) (𝓝[>]0) (𝓝 (z j)))
    (hStep:∀j:Fin q,∀f:ℝ→ℂ,
      (∀ᶠ t in 𝓝[>]0,f t∈S (h (childSuccessor hq j)))→
      (∀ε>0,∀ᶠ t in 𝓝[>]0,(f t).im<ε)→
      (∀O∈𝓝ˢ (Z j),∀ᶠ t in 𝓝[>]0,p (I ((L (childSuccessor hq j)).T' (f t)))∈O)→
      ∀ε>0,∀ᶠ t in 𝓝[>]0,((L j).T (I ((L (childSuccessor hq j)).T' (f t)))).im<ε):
    let idx:=reverseChildIndex hq
    let θ:=fun i:ℕ=>if i=0 then β else (d:ℝ)^(pabs*(q-i))*α
    let σ:=fun i:ℕ=>fun t:ℝ=>if i=0 then t else (d:ℝ)^(pabs*(q-i))*(t/(d:ℝ)^(pabs*q))
    let u:=fun i:ℕ=>fun t:ℝ=>if i=0 then zret (β,t) else (Nat.iterate I i) (zraw (β,t))
    ∃W:ActualParentMarkedRoundCore d q m H C (2*C+π*(d:ℝ)/m),
      ∃Dₛ:ℂ→ℂ,DifferentiableOn ℂ Dₛ (ball 0 1)∧MapsTo Dₛ (ball 0 1) (ball 0 1)∧
      dd 0 (Dₛ 0)≤2*C+π*(d:ℝ)/m∧(∀i,W.G i=if i=0 then I∘Dₛ else I)∧
      (∀u∈ball (0:ℂ) 1,p (Dₛ u)=p u)∧
      W.h=(fun i=>h (idx i))∧W.A=(fun i=>(L (idx i)).T')∧W.F=F∧W.R=R∧
      (∀i≤q,ContinuousOn (W.γ i) (Ioo 0 1)∧MapsTo (W.γ i) (Ioo 0 1) (S (h (idx i)))∧
        (∀ε>0,∀ᶠ t in 𝓝[>]0,(W.γ i t).im<ε))∧
      (∀i≤q,θ i∈landingAngles d hd c ((Nat.iterate (criticalIter d c) (pabs*(idx i).val)) a))∧
      (∀i,Continuous (σ i)∧Tendsto (σ i) (𝓝[>]0) (𝓝[>]0))∧
      (∀i≤q,∀t∈Ioo 0 1,R ((L (idx i)).T' (W.γ i t))=physicalStrip hd c (σ i t,θ i))∧
      (∀t∈Ioo 0 1,W.γ 0 t=(L (idx 0)).T (zret (β,t)))∧
      (∀t∈Ioo 0 1,W.γ q t=(L (idx 0)).T ((Nat.iterate I q) (zraw (β,t))))∧
      (∀t∈Ioo 0 1,Dₛ (zret (β,t))=zraw (β,t))∧
      (∀i≤q,i≠0→∀t∈Ioo 0 1,(L (idx i)).T' (W.γ i t)=(Nat.iterate I i) (zraw (β,t))):=by
  intro idx θ σ u
  let u₀:=fun t:ℝ=>zret (β,t)
  let v₀:=fun t:ℝ=>zraw (β,t)
  have hM:MapsTo (fun t:ℝ=>(β,t)) (Ioo (0:ℝ) 1) (Icc A B×ˢIoo (0:ℝ) 1):=fun t ht=>⟨hβI,ht⟩
  have hPc:ContinuousOn (fun t:ℝ=>(β,t)) (Ioo (0:ℝ) 1):=(continuous_const.prodMk continuous_id).continuousOn
  have hInit':Tendsto (p∘v₀) (𝓝[>] (0:ℝ)) (𝓝 (z ⟨0,by omega⟩)):=by
    simpa only[Function.comp_def,v₀] using hInit
  obtain ⟨W,Dₛ,hDd,hDm,hDN,hDG,hDp,hWh,hWA,hWγ,hWF,hWR,hγ,hγ0,hγI,hDv⟩:=actual_parent_round_core_from_selected_cycle_full_retained hd hq L E hm hC hSize x hx
    hId hIm hI0 hBack hRp e he hCrit Φ hΦ j hj hFd Z (show (0:ℝ)<1 by norm_num)
    (hRetc.comp hPc hM) (hRawc.comp hPc hM) (hRetM.comp hM) (hRawM.comp hM)
    (fun t ht=>hDeck (β,t) (hM ht)) hLow (hz _) hInit' z hz hSrc hStep
  have hBack':∀w∈ball (0:ℂ) 1,(Nat.iterate (criticalIter d c) pabs) (R (I w))=R w:=by rw[←hF];exact hBack
  obtain ⟨hθ,hσ,hRay⟩:=actual_reverse_selected_physical_rays hd hq hc hβ hβI hα hβL hId hIm hI0 hBack' hRet hRawM hRaw
  have hγW:∀i≤q,ContinuousOn (W.γ i) (Ioo 0 1)∧MapsTo (W.γ i) (Ioo 0 1) (S (h (idx i)))∧
      (∀ε>0,∀ᶠ t in 𝓝[>]0,(W.γ i t).im<ε):=by
    rw[hWγ]
    exact hγ
  have hProj:∀i≤q,∀t∈Ioo 0 1,R ((L (idx i)).T' (W.γ i t))=physicalStrip hd c (σ i t,θ i):=by
    intro i hi t ht
    rw[hWγ]
    by_cases h:i=0
    · subst i
      rw[hγ0 t ht]
      exact hRay 0 (by omega) t ht
    · rw[hγI i hi h t ht]
      simpa only[u,σ,θ,h,if_false,v₀,Function.comp_apply] using hRay i hi t ht
  have hγ0':∀t∈Ioo (0:ℝ) 1,W.γ 0 t=(L (idx 0)).T (zret (β,t)):=by
    intro t ht
    rw[hWγ]
    simp only[if_true,u₀,idx,Function.comp_apply]
  have hγq':∀t∈Ioo (0:ℝ) 1,W.γ q t=(L (idx 0)).T ((Nat.iterate I q) (zraw (β,t))):=by
    intro t ht
    rw[hWγ]
    have hLast:idx q=idx 0:=reverseChildIndex_last hq
    simp only[show q≠0 by omega,if_false,idx,Function.comp_apply]
    rw[reverseChildIndex_last hq]
  have hLift:∀i≤q,i≠0→∀t∈Ioo 0 1,(L (idx i)).T' (W.γ i t)=(Nat.iterate I i) (zraw (β,t)):=by
    intro i hi hn t ht
    rw[hWγ]
    exact hγI i hi hn t ht
  exact ⟨W,Dₛ,hDd,hDm,hDN,hDG,hDp,hWh,hWA,hWF,hWR,hγW,hθ,hσ,hProj,hγ0',hγq',hDv,hLift⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
