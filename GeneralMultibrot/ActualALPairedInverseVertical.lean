/- Pull the avoiding geometric representative back by the
already pinned physical rank lift's SAME proper covering
inverse. Both target ideal endpoints are identical, hence
both inverse ideal endpoints are identical. Their physical
endpoints agree by the actual lower-access uniqueness and
the actual reflected outer Green cap. No independent branch
choice or global physical injection.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPairedProperRankLift
public import GeneralMultibrot.ActualALPairedPhysicalEndpoints

@[expose] public section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
open GeneralMultibrot.CanonicalActualALCoverPinning (MarkedCoverIso)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

theorem actual_AL_paired_inverse_vertical {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H₀:ℝ}(hH₀:0<H₀){Y C:Set ℂ}(hY:IsOpen Y)(hBY:IsBounded Y)
    (hYU:Y⊆{z:ℂ|greenPotential d c z<H₀})(hC:IsCompact C)
    {ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(A:Sys Y N P h)
    {i out:ι}(he:i≠out)(hN:N i=𝓝ˢ C)
    (O:OuterGreenMark hd c H₀ (P out) (h out))
    {Q:ℂ→ℂ}{k:ℝ}(L:MarkedCoverIso (P i) Q (criticalIter d c) (h i) k)
    {J K J' K' U V:Set ℝ}
    (α:ProperIdealPath k 0 k J K)(α':ProperIdealPath k 0 k J' K')
    (β:ProperIdealPath (h i) 0 (h i) U V)
    (hNear:α.path 0=α'.path 0)(hFar:α.path 1=α'.path 1)
    (hInv:∀t∈Ioo (0:I) 1,β.path t=L.R (α.path t))
    {p q p' q':ℂ}(rank:Path p q)(geom:Path p' q')
    (hRank:∀t∈Ioo (0:I) 1,rank t=P i (β.path t))
    (hGeom:∀t∈Ioo (0:I) 1,Q (α'.path t)=geom t)
    (hq:greenPotential d c q=H₀)(hg:Injective geom):
    ∃β':ProperIdealPath (h i) 0 (h i) univ univ,∃γ:Path p q,
      β'.path 0=β.path 0∧β'.path 1=β.path 1∧
      (∀t∈Ioo (0:I) 1,β'.path t=L.R (α'.path t))∧
      (∀t∈Ioo (0:I) 1,γ t=P i (β'.path t))∧
      (∀t:I,criticalIter d c (γ t)=geom t)∧Injective γ∧p∈C∧
      Tendsto (P i) (𝓝[S (h i)] (β.path 1)) (𝓝 q):=by
  obtain ⟨β',hβ'⟩:=actual_proper_ideal_inverse_lift L.Rd L.Rm (fun y=>⟨L.a y,L.alo y⟩) L.rup α' (0:ℤ)
  have hInv':∀t∈Ioo (0:I) 1,β'.path t=L.R (α'.path t):=by
    intro t ht;simpa using hβ' t ht
  have hE:=actual_AL_inverse_vertical_exact_ends L α β hInv
  have hE':=actual_AL_inverse_vertical_exact_ends L α' β' hInv'
  have hStart:β'.path 0=β.path 0:=by rw [hE'.1,hE.1,hNear]
  have hRe:α.path 1=((α.path 1).re:ℂ)+k*Complex.I:=by
    apply Complex.ext <;> simp [α.finish.2]
  obtain ⟨v,hv⟩:=L.rup (α.path 1).re
  have hLim:Tendsto L.R (𝓝[S k] (α.path 1)) (𝓝 ((v:ℂ)+(h i:ℂ)*Complex.I)):=by rw [hRe];exact hv
  have hEnd:β'.path 1=β.path 1:=(hE'.2 _ (hFar ▸ hLim)).trans (hE.2 _ hLim).symm
  have hProj:∀t∈Ioo (0:I) 1,criticalIter d c (P i (β'.path t))=Q (α'.path t):=by
    intro t ht;rw [←L.phys _ (β'.interior t ht),hInv' t ht,L.TR _ (α'.interior t ht)]
  have AC:AF Y (𝓝ˢ C) (P i) (h i):=hN ▸ A.af i
  obtain ⟨x,hx,y,ξ,hξ,hAll,hI⟩:=actual_AL_complete_inverse_vertical hd c hC AC α' β' geom hGeom hProj
  obtain ⟨T,T',M,a,hMa,hPhys⟩:=actual_AL_pin_completed_vertical_far hd hc hH₀ hY hYU A he O β rank hq hRank
  obtain ⟨hp,heq⟩:=actual_AL_paired_vertical_physical_endpoints hd hc hH₀ hBY (A.af i) M O β β'
    hStart.symm hEnd.symm hMa rank ξ hRank hξ
  subst x
  subst y
  have hFull:Tendsto (P i) (𝓝[S (h i)] (β.path 1)) (𝓝 q):=by
    refine ((hPhys ▸ actual_AL_outer_mark_physical_limit hd hc hH₀ O a).comp hMa).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.c _ hz
  exact ⟨β',ξ,hStart,hEnd,hInv',hξ,hAll,hI hg,hx,hFull⟩

end GeneralMultibrot.ActualALMeasuredSelection
