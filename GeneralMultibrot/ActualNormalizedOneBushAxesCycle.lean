/- Uniform based actual peripheral axes for one genuine normalized
filled bush. All analytic bounds and the simultaneous calibrated
cycle have now been welded together: only the literal normalized
physical petal data, common local physical inclusion, nondegenerate
size controls, and actual ordinary anchor gaps remain as input.
No artificial assumed cycle of lifts or derivative-contraction
hypothesis occurs in the conclusion. -/
module
public import GeneralMultibrot.ActualNormalizedOneBushAxes
public import GeneralMultibrot.ActualEnlargedPetalCycleCalibration
public import GeneralMultibrot.ActualNormalizedAnchorAndHeights
public import GeneralMultibrot.ActualNormalizedFilledMiddleMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real Classical
open GeneralMultibrot GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

/-- The exact calibrated cycle of the already chosen physical marks,
with actual critical degree and a pinned one-deck return. -/
def ActualPetalCycleWitness {d q:ℕ}(hq:2≤q){Y:Set ℂ}{Q Z:Fin q→Set ℂ}
    {p G:ℂ→ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    (M:∀i,BasedPetalMark Y (Q i) (Z i) p (P (some i)) (h (some i))):Prop:=
  ∃e:Fin q→ℕ,
    (∀i,e i=if (0:ℂ)∈Q (childSuccessor hq i) then d else 1)∧
    (∀i,e i≤d)∧
    (∀i,∀z∈S (h (some (childSuccessor hq i))),
      p (G ((M (childSuccessor hq i)).L.T' (z+(e i:ℂ))))=
      p (G ((M (childSuccessor hq i)).L.T' z)))∧
    ∀i,∃z∈S (h (some (childSuccessor hq i))),
      G ((M (childSuccessor hq i)).L.T' (z+(e i:ℂ)))=
        (M i).L.T' ((M i).L.T (G ((M (childSuccessor hq i)).L.T' z))+1)

theorem actual_normalized_one_bush_axes_cycle {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {m δ r ρ L:ℝ}(hm:0<m)(hδ:0<δ)(hr:0<r)(hr1:r<1)(hρ:1<ρ)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C k H c:ℝ,0<C∧0<k∧k<1∧0<H∧0<c∧c≤1/2∧∀(Z Q B K:Fin q→Set ℂ)
      (hZ:∀i,IsCompact (Z i)∧IsPreconnected (Z i)∧IsPreconnected (Z i)ᶜ∧(Z i).Nontrivial)
      (hQ:∀i,IsCompact (Q i)∧IsConnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)
      (hK:∀i,IsCompact (K i)∧IsPreconnected (K i)∧IsPreconnected (K i)ᶜ∧(K i).Nontrivial)
      (hBc:∀i,IsPreconnected (B i))
      (hZQ:∀i,Z i⊆Q i)(hKB:∀i,K i⊆B i)
      (hQD:∀i,Q i⊆ball (0:ℂ) 1)(hQZ:∀i j,i≠j→Disjoint (Q i) (Z j))
      (hZR:∀i,Z i⊆closedBall (0:ℂ) r)(hDia:∀i,δ≤Metric.diam (Z i))
      (i₀:Fin q)(h0Z:(0:ℂ)∈Z i₀)
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (A:Sys (ball (0:ℂ) 1\⋃i,Z i) (physicalF (ball (0:ℂ) 1) Z) P h)
      {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (Z i) (φ i) (θ i))
      (AE:∀i,UniversalEnd (ball (0:ℂ) 1\⋃j,Z j) (𝓝ˢ (Z i)) (θ i) (P (some i)) (h (some i)))
      (hM:∀i,m≤h (some i))
      (hOnto:∀t>0,∃ O∈outerF (ball (0:ℂ) 1),O∩(ball (0:ℂ) 1\⋃i,Z i)⊆P none '' S (min t (h none)))
      {U:Set ℂ}(hU:IsOpen U)(hUD:U⊆ball (0:ℂ) 1)
      {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f (ball 0 1))(hfm:MapsTo f (ball 0 1) (ball 0 1))
      (hfi:InjOn f U)(hBU:∀i,B i⊆U)
      (hFQ:∀i,f '' B i=Q i)(hFZ:∀i,f '' K i=Z i)
      (hPre:∀i,ball (0:ℂ) 1∩f⁻¹'Z i=K i)
      (hGQ:∀i,(fun z:ℂ=>z^d) '' B i=Q (childSuccessor hq i))
      (hGZ:∀i,(fun z:ℂ=>z^d) '' K i=Z (childSuccessor hq i))
      (hFullQ:∀i,(0:ℂ)∈Q (childSuccessor hq i)→(fun z:ℂ=>z^d)⁻¹'Q (childSuccessor hq i)=B i)
      (hCritical:∀i,(0:ℂ)∈Q (childSuccessor hq i)→(0:ℂ)∈Z (childSuccessor hq i))
      {p p':ℂ→ℂ}(hp:Univ (ball (0:ℂ) 1\⋃i,Z i) p)(hp':Univ (ball (0:ℂ) 1\⋃i,K i) p')
      {a a':ℂ}(ha:a∈ball (0:ℂ) 1\⋃i,Z i)(hpa:p 0=a)(hpa':p' 0=a')
      (hPowAnchor:(a')^d=a)(hFAnchor:f a'=a)
      (hBaseB:∀i,a'∈B i)(hAnchorQ:∀i,a∈Q i)
      (haR:‖a‖≤r)(haGap:∀i,ρ≤‖θ i a‖),
      ∃D:BushMiddleDynamics d Z P h p f a' m H c k,
      ∃MM:∀i,BasedPetalMark (ball (0:ℂ) 1\⋃j,Z j) (Q i) (Z i) p (P (some i)) (h (some i)),
        (∀i,∃w∈S (h (some i)),w.im=h (some i)/2∧dd 0 ((MM i).L.T' w)<C)∧
        ActualPetalCycleWitness (d:=d) (G:=D.G) hq MM:=by
  let W:=m⁻¹
  have hW:0<W:=inv_pos.2 hm
  obtain ⟨k,hk,hk1,hMid⟩:=actual_normalized_filled_middle_map hd hq hW hL0 hr hr1 hδ hL
  obtain ⟨H,c,hH,hc,hc1,hAnch⟩:=actual_normalized_anchor_and_heights hq hm hδ hr hr1 hρ hL0 hL
  obtain ⟨C,hC,hAxes⟩:=actual_marked_cycle_axis_bound (d:=d) (q:=q) hq hm hH hc hc1 hk hk1
  refine ⟨C,k,H,c,hC,hk,hk1,hH,hc,hc1,?_⟩
  intro Z Q B K hZ hQ hK hBc hZQ hKB hQD hQZ hZR hDia i₀ h0Z P h A φ θ E AE hM hOnto
    U hU hUD f hfd hfm hfi hBU hFQ hFZ hPre hGQ hGZ hFullQ hCritical p p' hp hp' a a' ha hpa hpa'
    hPowAnchor hFAnchor hBaseB hAnchorQ haR haGap
  have hZd:Pairwise (Disjoint on Z):=fun i j hij=>(hQZ i j hij).mono (hZQ i) subset_rfl
  have hKD:∀i,K i⊆ball (0:ℂ) 1:=fun i=>(hKB i).trans ((hBU i).trans hUD)
  let b:=fun i=>Classical.choose (hK i).2.2.2.nonempty
  have hb:∀i,b i∈K i:=fun i=>Classical.choose_spec (hK i).2.2.2.nonempty
  have hGMap:∀i,MapsTo (fun z:ℂ=>z^d) (K i) (Z (childSuccessor hq i)):=fun i=>
    hGZ i ▸ mapsTo_image _ _
  have hWi:∀i,(h (some i))⁻¹≤W:=fun i=>(inv_le_inv₀ (A.pos (some i)) hm).2 (hM i)
  have ha':a'∈(fun z:ℂ=>z^d)⁻¹'(ball (0:ℂ) 1\⋃i,Z i):=by
    change (a')^d∈ball (0:ℂ) 1\⋃i,Z i
    rwa[hPowAnchor]
  obtain ⟨V,G,hV,hVm,hV0,hG,hGm,hG0,hPow,hComp,hDer⟩:=hMid K Z b
    (fun i=>(hK i).1) (fun i=>(hK i).2.1) (fun i=>(hK i).2.2.2) hb hKD
    (fun i=>(hZ i).1) (fun i=>(hZ i).2.1) (fun i=>(hZ i).2.2.1) (fun i=>(hZ i).2.2.2) hZd hZR hDia
    (childSuccessor hq) (childSuccessor_injective hq) hGMap i₀ h0Z
    A E AE hWi hOnto hfd hfm hPre hp hp' ha ha' hpa hpa' hPowAnchor hFAnchor
  have hpU:UnboundedCuspTheory.Univ (ball (0:ℂ) 1\⋃i,Z i) p:=⟨hp.diff,hp.maps,hp.deriv_ne,hp.lift⟩
  have hZBall:∀i,Z i⊆ball (0:ℂ) 1:=fun i=>(hZQ i).trans (hQD i)
  have hAnchor':∀i,p 0∈Q i:=by rw[hpa];exact hAnchorQ
  have hB0:∀i,V 0∈B i:=by rw[hV0];exact hBaseB
  have hPreU:∀i,U∩f⁻¹'Z i=K i:=by
    intro i
    apply subset_antisymm ?_ ?_
    · exact (inter_subset_inter_left _ hUD).trans (hPre i).le
    · intro x hx
      exact ⟨hBU i (hKB i hx),((hPre i).symm ▸ hx).2⟩
  obtain ⟨MM,e,heExact,hed,hPeriodic,hPinned⟩:=actual_enlarged_petal_cycle_calibration hd hq Z Q B K hZ hQ hK
    hBc hZQ hKB hQD hQZ i₀ h0Z hpU AE hAnchor' hU hUD hV hG hGm hG0 hPow hComp
    (hfd.mono hUD) hfi (hfm.mono_left hUD) hBU hB0 hFQ hFZ hPreU hGQ hGZ hFullQ hCritical
  obtain ⟨hUpper,hAH⟩:=hAnch Z (fun i=>(hZ i).1) (fun i=>(hZ i).2.1) (fun i=>(hZ i).2.2.1) (fun i=>(hZ i).2.2.2)
    hZd hZBall hDia i₀ h0Z A E AE hM haR haGap
  have hA0:∀i,∀z∈S (h i/2),P i z=p 0→c≤z.im/h i:=by
    rw[hpa];exact hAH
  exact ⟨⟨V,G,hV,hVm,hV0,hG,hGm,hG0,hPow,hComp,hDer,fun i=>⟨hM i,hUpper i⟩,hA0⟩,MM,hAxes A hpU some (fun i=>⟨hM i,hUpper i⟩) (fun i=>(MM i).L) hG hGm hG0 hDer hA0 e hed hPeriodic hPinned,⟨e,heExact,hed,hPeriodic,hPinned⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
