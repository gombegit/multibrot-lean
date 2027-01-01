/- 
The exact common restriction argument for two genuine actual returns
of the same iteration. Only the connectedness principle remains a
separate input (McMullen, Theorem 6.13); the intersection restriction
itself is not an assumed polynomial-like map.
-/
module
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
@[expose] public section
open Set Filter Topology Function Metric Complex
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleFillCanonicalEquality
namespace GeneralMultibrot.ActualPrimitiveSameReturnCoreIntersection
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Every component of a bounded full open set is full.  Each of the
other components has connected closure touching the unbounded
complement, and its closure does not meet the chosen component. -/
theorem actual_full_open_component {T:Set ℂ} (hTo:IsOpen T)
    (hTb:Bornology.IsBounded T) (hTf:IsPreconnected Tᶜ) (a:ℂ) :
    IsPreconnected (connectedComponentIn T a)ᶜ := by
  let V:=connectedComponentIn T a
  have hVT:V⊆T:=connectedComponentIn_subset _ _
  refine compl_preconnected_of_all_components_unbounded
    (hTb.subset hVT) ?_
  intro x hx hb
  have hTC: Tᶜ⊆Vᶜ:=compl_subset_compl.2 hVT
  have hTun:=unbounded_compl_of_bounded hTb
  by_cases hxT:x∈T
  · let W:=connectedComponentIn T x
    have hxW:x∈W:=mem_connectedComponentIn hxT
    have hWT:W⊆T:=connectedComponentIn_subset _ _
    have hWo:IsOpen W:=hTo.connectedComponentIn
    have hWb:Bornology.IsBounded W:=hTb.subset hWT
    have hWcl:closure W⊆W∪Tᶜ:=by
      simpa [W] using CutTopology.closure_comp hTo.isClosed_compl x
    have hWV:W⊆Vᶜ:=by
      intro z hz hzV
      have h1:connectedComponentIn T z=W:=by
        exact (connectedComponentIn_eq hz).symm
      have h2:connectedComponentIn T z=V:=by
        exact (connectedComponentIn_eq hzV).symm
      exact hx (show x∈V from (h1.symm.trans h2) ▸ hxW)
    have hclV:closure W⊆Vᶜ:=fun z hz=>(hWcl hz).elim (fun h => hWV h) (fun h => hTC h)
    have hWne:W≠univ:=fun h=>NormedSpace.unbounded_univ ℝ ℂ (h ▸ hWb)
    obtain ⟨q,hq⟩:=nonempty_frontier_iff.mpr ⟨⟨x,hxW⟩,hWne⟩
    have hqT:q∈Tᶜ:=(hWcl hq.1).resolve_left
      (fun h=>hq.2 (hWo.interior_eq.symm ▸ h))
    have hC:closure W⊆connectedComponentIn Vᶜ x:=
      (isPreconnected_connectedComponentIn : IsPreconnected W).closure.subset_connectedComponentIn
        (subset_closure hxW) hclV
    have hTC':Tᶜ⊆connectedComponentIn Vᶜ x:=by
      have h:=hTf.subset_connectedComponentIn hqT hTC
      rwa [←connectedComponentIn_eq (hC hq.1)] at h
    exact hTun (hb.subset hTC')
  · exact hTun (hb.subset (hTf.subset_connectedComponentIn hxT hTC))

/-- The component of the common target containing zero, together with
the corresponding component of its actual polynomial preimage, gives a
genuine smaller return. Its filled set contains the whole intersection
of the original two fills provided that intersection is connected. -/
theorem actual_same_return_intersection_restriction {d n:ℕ} (hd:2≤d)
    {c:ℂ} (L₁ L₂:LittleReturn d c n)
    (hU₁:L₁.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L₁.V) 0)
    (hU₂:L₂.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L₂.V) 0)
    (hVb₁:Bornology.IsBounded L₁.V) (hVb₂:Bornology.IsBounded L₂.V)
    (hVf₁:IsPreconnected L₁.Vᶜ) (hVf₂:IsPreconnected L₂.Vᶜ)
    (h0₁:(0:ℂ)∈littleFill L₁) (h0₂:(0:ℂ)∈littleFill L₂)
    (hConn:IsPreconnected (littleFill L₁∩littleFill L₂)) :
    ∃ L:LittleReturn d c n,
      L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      L.U⊆L₁.U ∧ L.U⊆L₂.U ∧
      littleFill L= littleFill L₁∩littleFill L₂ := by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let K:=littleFill L₁∩littleFill L₂
  let T:=L₁.V∩L₂.V
  let V:=connectedComponentIn T 0
  let U:=connectedComponentIn (F⁻¹'V) 0
  have h0K:(0:ℂ)∈K:=⟨h0₁,h0₂⟩
  have hKT:K⊆T:=fun z hz=>⟨L₁.closureIn (subset_closure (littleFill_subset_U L₁ hz.1)),
    L₂.closureIn (subset_closure (littleFill_subset_U L₂ hz.2))⟩
  have hKV:K⊆V:=hConn.subset_connectedComponentIn h0K hKT
  have hFK:MapsTo F K K:=fun z hz=>⟨littleFill_return_invariant L₁ hz.1,
    littleFill_return_invariant L₂ hz.2⟩
  have hKU:K⊆U:=hConn.subset_connectedComponentIn h0K (fun z hz=>hKV (hFK hz))
  have hTo:IsOpen T:=L₁.Vopen.inter L₂.Vopen
  have hTb:Bornology.IsBounded T:=hVb₁.subset inter_subset_left
  have hVT:V⊆T:=connectedComponentIn_subset _ _
  have hVo:IsOpen V:=hTo.connectedComponentIn
  have hVb:Bornology.IsBounded V:=hTb.subset hVT
  have hTfc: (L₁.Vᶜ∩L₂.Vᶜ).Nonempty:=by
    by_contra h
    have he: L₁.V∪L₂.V=univ:=by
      rw [←compl_union] at h
      exact compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h)
    exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hVb₁.union hVb₂)
  have hTf:IsPreconnected Tᶜ:=by
    change IsPreconnected (L₁.V∩L₂.V)ᶜ
    rw [compl_inter]
    exact IsPreconnected.union' hTfc hVf₁ hVf₂
  have hVf:=actual_full_open_component hTo hTb hTf (0:ℂ)
  have hFc:Continuous F:=return_continuous d c n
  have hUo:IsOpen U:=(hVo.preimage hFc).connectedComponentIn
  have hU₁':U⊆L₁.U:=by
    rw [hU₁]
    exact connectedComponentIn_mono _ (preimage_mono (hVT.trans inter_subset_left))
  have hU₂':U⊆L₂.U:=by
    rw [hU₂]
    exact connectedComponentIn_mono _ (preimage_mono (hVT.trans inter_subset_right))
  have hUb:IsCompact (closure U):=L₁.compactClosure.of_isClosed_subset isClosed_closure (closure_mono hU₁')
  have hClT:closure U⊆T:=fun z hz=>⟨L₁.closureIn (closure_mono hU₁' hz),
    L₂.closureIn (closure_mono hU₂' hz)⟩
  have hClV:closure U⊆V:=
    (isPreconnected_connectedComponentIn : IsPreconnected U).closure.subset_connectedComponentIn
      (subset_closure (hKU h0K)) hClT
  have hFr:∀ z∈frontier U,F z∉V:=by
    intro z hz
    have hCl:closure U⊆U∪(F⁻¹'V)ᶜ:=by
      simpa only [compl_compl,U] using CutTopology.closure_comp (hVo.preimage hFc).isClosed_compl 0
    exact (hCl hz.1).resolve_left (fun he=>hz.2 (hUo.interior_eq.symm ▸ he))
  let L: LittleReturn d c n:={
    U:=U,V:=V,Uopen:=hUo,Vopen:=hVo,compactClosure:=hUb,closureIn:=hClV,
    maps:=connectedComponentIn_subset _ _,frontierAvoid:=hFr,
    noncritical:=fun z hz hn=>L₁.noncritical z (hU₁' hz) hn}
  refine ⟨L,rfl,isPreconnected_connectedComponentIn,hVb,hVf,hU₁',hU₂',?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨fun j=>hU₁' (hz j),fun j=>hU₂' (hz j)⟩
  · intro hz j
    exact hKU ((hFK.iterate j) hz)

/-- Exact same-core equality: the only extra hypothesis is the planar
connectedness principle for the actual intersection; all component,
compact nesting and noncritical geometry follow from the original returns. -/
theorem actual_same_return_core_of_connected_intersection {d n:ℕ}
    (hd:2≤d) (hn:0<n) {c:ℂ} (L₁ L₂:LittleReturn d c n)
    (hU₁:L₁.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L₁.V) 0)
    (hU₂:L₂.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹'L₂.V) 0)
    (hVc₁:IsPreconnected L₁.V) (hVc₂:IsPreconnected L₂.V)
    (hVb₁:Bornology.IsBounded L₁.V) (hVb₂:Bornology.IsBounded L₂.V)
    (hVf₁:IsPreconnected L₁.Vᶜ) (hVf₂:IsPreconnected L₂.Vᶜ)
    (hSkip₁:∀ z∈L₁.U,∀ i:ℕ,0 < i → i<n→(criticalIter d c)^[i] z≠0)
    (hSkip₂:∀ z∈L₂.U,∀ i:ℕ,0 < i → i<n→(criticalIter d c)^[i] z≠0)
    (h0₁:(0:ℂ)∈littleFill L₁) (h0₂:(0:ℂ)∈littleFill L₂)
    (hConn:IsPreconnected (littleFill L₁∩littleFill L₂)) :
    littleFill L₁=littleFill L₂ := by
  obtain ⟨L,hU,hVc,hVb,hVf,hSub₁,hSub₂,hK⟩:=
    actual_same_return_intersection_restriction hd L₁ L₂ hU₁ hU₂ hVb₁ hVb₂ hVf₁ hVf₂ h0₁ h0₂ hConn
  have h0:(0:ℂ)∈littleFill L:=hK.symm ▸ ⟨h0₁,h0₂⟩
  have hSkip:∀ z∈L.U,∀ i:ℕ,0 < i → i<n→(criticalIter d c)^[i] z≠0:=
    fun z hz=>hSkip₁ z (hSub₁ hz)
  have h1:=actual_little_fill_eq_from_containment hd hn L L₁ hU hU₁ hVc hVc₁ hVb hVb₁ hVf hVf₁ hSkip hSkip₁ h0
    ((littleFill_subset_U L).trans hSub₁)
  have h2:=actual_little_fill_eq_from_containment hd hn L L₂ hU hU₂ hVc hVc₂ hVb hVb₂ hVf hVf₂ hSkip hSkip₂ h0
    ((littleFill_subset_U L).trans hSub₂)
  exact h1.trans h2.symm

end
end GeneralMultibrot.ActualPrimitiveSameReturnCoreIntersection
