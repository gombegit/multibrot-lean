/- For the prescribed-gate transfer, the genuine rank
reference lift is fixed by the desired partial inverse
branch; it is NOT chosen by average crossing reduction.
The geometric reference may start at another mark on the
same actual coarse side. The exact marked return sheet
carries that interval to its actual corresponding fine
side; the shared exact upper ideal coordinate gives the
same physical outer cap. No arbitrary branch choice.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPairedProperRankLift
public import GeneralMultibrot.ActualALPinVerticalFar

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.CanonicalActualALCoverPinning (MarkedCoverIso)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

theorem actual_AL_prescribed_pair_inverse_completion
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H₀:ℝ}(hH₀:0<H₀){Y C Z:Set ℂ}(hY:IsOpen Y)
    (hYU:Y⊆{z:ℂ|greenPotential d c z<H₀})(hC:IsCompact C)
    {ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(A:Sys Y N P h)
    {i out:ι}(he:i≠out)(hN:N i=𝓝ˢ C)
    (O:OuterGreenMark hd c H₀ (P out) (h out))
    {Q:ℂ→ℂ}{k:ℝ}{N':Filter ℂ}(B:AF Z N' Q k)
    (L:MarkedCoverIso (P i) Q (criticalIter d c) (h i) k)
    {M M':Set ℝ}(hMarks:∀x:ℝ,x∈M↔L.b x∈M')
    (hPer:∀x:ℝ,∀n:ℤ,x∈M'↔x+n∈M')
    {l u a b:ℝ}(hl:l∈M)(hu:u∈M)(ha:a∈M')(hb:b∈M')
    (hFree:Disjoint (Ioo l u) M)(hFree':Disjoint (Ioo a b) M')
    {J K J' K' U V:Set ℝ}
    (α:ProperIdealPath k 0 k J K)(α':ProperIdealPath k 0 k J' K')
    (β:ProperIdealPath (h i) 0 (h i) U V)
    (hA:(α.path 0).re∈Ioo a b)(hA':(α'.path 0).re∈Ioo a b)
    (hNear:(β.path 0).re∈Ioo l u)(hFar:α.path 1=α'.path 1)
    {p q p' q':ℂ}(rank:Path p q)(geom:Path p' q')
    (hRank:∀t∈Ioo (0:I) 1,rank t=P i (β.path t))
    (hGeom:∀t∈Ioo (0:I) 1,Q (α'.path t)=geom t)
    (hR:∀t∈Ioo (0:I) 1,Q (α.path t)=criticalIter d c (rank t))
    (hq:greenPotential d c q=H₀)(hg:Injective geom):
    ∃x∈C,∃β':ProperIdealPath (h i) 0 (h i) univ univ,∃γ:Path x q,
      (β'.path 0).re∈Ioo l u∧β'.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,γ t=P i (β'.path t))∧
      (∀t:I,criticalIter d c (γ t)=geom t)∧Injective γ∧
      Tendsto (P i) (𝓝[S (h i)] (β.path 1)) (𝓝 q):=by
  obtain ⟨n,β',hPin,hInv,hLow,hTop,hPhys⟩:=actual_AL_pair_rank_inverse_sheet B L hMarks hPer hl hu ha hb
    hFree hFree' α α' β (fun t ht=>by rw [←hRank t ht];exact hR t ht) hNear hA hA' hFar
  let AC:AF Y (𝓝ˢ C) (P i) (h i):=hN ▸ A.af i
  obtain ⟨x,hx,z,ξ,hξ,hξF,hξI⟩:=actual_AL_complete_inverse_vertical hd c hC AC α' β' geom hGeom hPhys
  obtain ⟨T,T',M,a₀,hM,hqPhys⟩:=actual_AL_pin_completed_vertical_far hd hc hH₀ hY hYU A he O β rank hq hRank
  have hFull:Tendsto (P i) (𝓝[S (h i)] (β.path 1)) (𝓝 q):=by
    refine ((hqPhys ▸ actual_AL_outer_mark_physical_limit hd hc hH₀ O a₀).comp hM).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.c _ hz
  have hLim:Tendsto ξ.extend (𝓝[<] (1:ℝ)) (𝓝 q):=by
    have hp:Tendsto (P i) (𝓝[S (h i)] (β'.path 1)) (𝓝 q):=hTop.symm ▸ hFull
    refine (hp.comp (actual_AL_terminal_strip_limit β')).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change P i ((actualProperPath β').extend t)=ξ.extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,hξ _ ht]
    rfl
  have hzLim:Tendsto ξ.extend (𝓝[<] (1:ℝ)) (𝓝 z):=by
    simpa only [Path.extend_one] using ξ.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have hz:z=q:=tendsto_nhds_unique hzLim hLim
  subst z
  exact ⟨x,hx,β',ξ,hLow,hTop,hξ,hξF,hξI hg,hFull⟩

end GeneralMultibrot.ActualALMeasuredSelection
