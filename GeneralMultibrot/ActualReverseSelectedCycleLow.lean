/- The selected raw-cycle path stays low on every original marked
petal strip in its backward order. At step zero retain the original
unshifted returned ray; the exact deck correction is applied once
before the first inverse. -/
module
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
public import GeneralMultibrot.ActualMarkedLowFilterLimit
public import GeneralMultibrot.ActualPhysicalInverseIterates
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_reverse_selected_cycle_low {q:ℕ}(hq:2≤q)
    {P:Fin q→ℂ→ℂ}{h:Fin q→ℝ}{p I:ℂ→ℂ}(L:∀i,ActualLiftedEnd p (P i) (h i))
    (hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))
    (Z:Fin q→Set ℂ)(m:ℤ){u v:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)
    (huc:ContinuousOn u (Ioo 0 δ))(hvc:ContinuousOn v (Ioo 0 δ))
    (hum:MapsTo u (Ioo 0 δ) (ball 0 1))(hvm:MapsTo v (Ioo 0 δ) (ball 0 1))
    (hDeck:∀t∈Ioo 0 δ,v t=(L ⟨0,by omega⟩).T' ((L ⟨0,by omega⟩).T (u t)+m))
    (hLow:Tendsto (fun t=>((L ⟨0,by omega⟩).T (v t)).im) (𝓝[>]0) (𝓝 0))
    {z₀:ℂ}(hz₀:z₀∈Z ⟨0,by omega⟩)
    (hInit:Tendsto (p∘v) (𝓝[>]0) (𝓝 z₀))
    (z:Fin q→ℂ)(hz:∀j,z j∈Z j)
    (hSrc:∀j:Fin q,Tendsto (fun t=>p ((I^[q-j.val]) (v t))) (𝓝[>]0) (𝓝 (z j)))
    (hStep:∀j:Fin q,∀f:ℝ→ℂ,
      (∀ᶠ t in 𝓝[>]0,f t∈S (h (childSuccessor hq j)))→
      (∀ε>0,∀ᶠ t in 𝓝[>]0,(f t).im<ε)→
      (∀O∈𝓝ˢ (Z j),∀ᶠ t in 𝓝[>]0,p (I ((L (childSuccessor hq j)).T' (f t)))∈O)→
      ∀ε>0,∀ᶠ t in 𝓝[>]0,((L j).T (I ((L (childSuccessor hq j)).T' (f t)))).im<ε):
    let idx:=reverseChildIndex hq
    let γ:=fun i:ℕ=>fun t:ℝ=>if i=0 then (L (idx 0)).T (u t) else
      (L (idx i)).T ((I^[i]) (v t))
    (∀i≤q,ContinuousOn (γ i) (Ioo 0 δ)∧MapsTo (γ i) (Ioo 0 δ) (S (h (idx i)))∧
      (∀ε>0,∀ᶠ t in 𝓝[>]0,(γ i t).im<ε))∧
    (∀t∈Ioo 0 δ,(L (idx 0)).T' (γ 0 t)=u t)∧
    ∀i≤q,i≠0→∀t∈Ioo 0 δ,(L (idx i)).T' (γ i t)=(I^[i]) (v t):=by
  intro idx γ
  have hi0:idx 0=⟨0,by omega⟩:=reverseChildIndex_zero hq
  let w:=fun t=> (L (idx 0)).T (u t)
  have hEvent:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 δ:=Ioo_mem_nhdsGT hδ
  have hw:∀ᶠ t in 𝓝[>]0,w t∈S (h (idx 0)):=hEvent.mono fun _ ht=>(L (idx 0)).maps (hum ht)
  have hvEq:∀ᶠ t:ℝ in 𝓝[>]0,(L (idx 0)).T' (w t+m)=v t:=hEvent.mono fun t ht=>by
    dsimp[w];rw[hi0,hDeck _ ht]
  have hwLow:∀ε>0,∀ᶠ t in 𝓝[>]0,(w t).im<ε:=by
    intro ε hε
    filter_upwards[hEvent,hLow.eventually (Iio_mem_nhds hε)] with t ht hL
    have hh:=hDeck _ ht
    rw[hh,(L ⟨0,by omega⟩).right _ (add_mem ((L ⟨0,by omega⟩).maps (hum ht)) m)] at hL
    change ((L (idx 0)).T (u t)).im < ε
    rw[hi0]
    simpa [add_im] using hL
  have hSources:∀i≤q,∀O∈𝓝ˢ (Z (idx i)),∀ᶠ t in 𝓝[>]0,p ((I^[i]) ((L (idx 0)).T' (w t+m)))∈O:=by
    intro i hi O hO
    by_cases h:i=0
    · subst i
      have H:=hInit.eventually (mem_nhdsSet_iff_forall.1 (hi0 ▸ hO) z₀ hz₀)
      filter_upwards[hvEq,H] with t ht hT
      change p (v t)∈O at hT
      simpa only[iterate_zero,id_eq,ht,Function.comp_apply] using hT
    · let j:Fin q:=⟨q-i,by omega⟩
      have hIdx:idx i=j:=by apply Fin.ext;change (q-i)%q=q-i;rw[Nat.mod_eq_of_lt j.isLt]
      have hj:q-j.val=i:=by dsimp[j];omega
      have H:∀ᶠ t in 𝓝[>]0,p ((I^[q-j.val]) (v t))∈O:=(hSrc j).eventually
        (mem_nhdsSet_iff_forall.1 (hIdx ▸ hO) (z j) (hz j))
      filter_upwards[hvEq,H] with t ht hT
      rw[hj] at hT
      rwa[ht]
  obtain ⟨_,hAll⟩:=actual_marked_selected_low_chain_path L hIm Z q idx m hw hwLow
    (fun i hi f hf hfl hO=>by
      have H:=hStep (idx (i+1)) f
      rw[reverseChildIndex_step hq hi] at H
      exact H hf hfl hO) hSources
  have hGc(i:ℕ):DifferentiableOn ℂ (I^[i]) (ball 0 1):=by
    induction i with
    | zero=>rw[iterate_zero];exact (differentiableOn_id : DifferentiableOn ℂ (id:ℂ→ℂ) (ball (0:ℂ) 1))
    | succ i ih=>rw[iterate_succ'];exact hId.comp ih (hIm.iterate _)
  have hΓ(i:ℕ)(hi:i≠0):ContinuousOn (γ i) (Ioo 0 δ)∧MapsTo (γ i) (Ioo 0 δ) (S (h (idx i))):=by
    simp only[γ,hi,if_false]
    exact ⟨(L (idx i)).diff.continuousOn.comp ((hGc i).continuousOn.comp hvc hvm)
      ((hIm.iterate _).comp hvm),(L (idx i)).maps.comp ((hIm.iterate _).comp hvm)⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h:i=0
    · subst i
      exact ⟨by simpa only[γ,if_true,Function.comp_def] using (L (idx 0)).diff.continuousOn.comp huc hum,
        by simpa only[γ,if_true,Function.comp_def] using (L (idx 0)).maps.comp hum,by simpa[γ,w] using hwLow⟩
    · have H:=hAll i hi
      exact ⟨(hΓ i h).1,(hΓ i h).2,fun ε hε=>by
        filter_upwards[hvEq,H.2.1 ε hε] with t ht hT
        simpa only[γ,h,if_false,ht] using hT⟩
  · intro t ht
    simp only[γ,if_pos rfl]
    exact (L (idx 0)).left _ (hum ht)
  · intro i hi h t ht
    simp only[γ,h,if_false]
    exact (L (idx i)).left _ ((hIm.iterate _) (hvm ht))

end GeneralMultibrot.ActualNormalizedFilledEnd
