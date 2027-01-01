/- The actual compact phase of the corrected return is full, once
it is isolated as a compact component of an ordinary polynomial
preimage. The elementary filled-hull argument is independent of
polynomial-like trapping and of connectedness of the original Julia
set. Adapted from ActualPreimageFullness.lean's generic component
argument, with the connected complementary hull theorem directly. -/
module
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.FatouComponentCover
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
public import GeneralMultibrot.TauCeti.Topology.Frontier
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex Bornology
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
set_option maxHeartbeats 2600000

theorem actual_polynomial_iterate_open {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ):
    IsOpenMap ((criticalIter d c)^[n]):=by
  let f:=criticalIter d c
  have hF:IsOpenMap f:=GeneralMultibrot.FatouComponentCover.criticalIter_isOpenMap hd c
  change IsOpenMap (f^[n])
  induction n with
  |zero=>simpa using (Homeomorph.refl ℂ).isOpenMap
  |succ n ih=>rw[iterate_succ'];exact hF.comp ih

theorem actual_compact_preimage_component_full {F:ℂ→ℂ}(hF:Continuous F)(hFo:IsOpenMap F)
    {V:Set ℂ}(hV:IsCompact V)(hVf:IsPreconnected Vᶜ){a:ℂ}
    (hUb:IsBounded (connectedComponentIn (F⁻¹'V) a)):
    IsPreconnected (connectedComponentIn (F⁻¹'V) a)ᶜ:=by
  let U:=connectedComponentIn (F⁻¹'V) a
  have hUc:IsClosed U:=(hV.isClosed.preimage hF).connectedComponentIn
  have hUm:MapsTo F U V:=connectedComponentIn_subset _ _
  have hVfu:TauCeti.filledHull V=V:=TauCeti.filledHull_eq_self hVf
    (fun h=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hV.isBounded.union h))
  have hNo:∀x∉U,¬IsBounded (connectedComponentIn Uᶜ x):=by
    intro x hx hHb
    let H:=connectedComponentIn Uᶜ x
    have hHo:IsOpen H:=hUc.isOpen_compl.connectedComponentIn
    have hHc:IsCompact (closure H):=hHb.isCompact_closure
    have hxH:x∈H:=mem_connectedComponentIn hx
    have hfrU:frontier H⊆U:=by
      intro z hz
      have hh:=TauCeti.frontier_connectedComponentIn_subset_compl hUc.isOpen_compl x hz
      simpa using hh
    have hCl:closure (F '' H)⊆F ''closure H∪∅:=by
      rw[union_empty]
      exact closure_minimal (image_mono subset_closure) (hHc.image hF).isClosed
    have hFr:frontier (F '' H)⊆F ''frontier H:=by
      simpa using TauCeti.frontier_image_subset_of_closure_subset hFo hCl
    have hB:IsBounded (F '' H):=(hHc.image hF).isBounded.subset (image_mono subset_closure)
    have hHsub:=TauCeti.subset_filledHull_of_frontier_subset hB (hFr.trans (show MapsTo F (frontier H) V from fun z hz=>hUm (hfrU hz)).image_subset)
    rw[hVfu] at hHsub
    have hHm:MapsTo F H V:=fun z hz=>hHsub (mem_image_of_mem _ hz)
    have hClm:=hHm.closure_left hF hV.isClosed
    have hHne:H≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he▸hHb)
    obtain ⟨q,hq⟩:=nonempty_frontier_iff.mpr ⟨⟨x,hxH⟩,hHne⟩
    have hqU:=hfrU hq
    have hC:closure H⊆connectedComponentIn (F⁻¹'V) q:=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hq.1
        (show closure H⊆F⁻¹'V from hClm)
    have he:connectedComponentIn (F⁻¹'V) q=U:=(connectedComponentIn_eq hqU).symm
    rw[he] at hC
    exact hx (hC (subset_closure hxH))
  have hUF:TauCeti.filledHull U=U:=by
    apply subset_antisymm _ TauCeti.subset_filledHull
    intro z hz
    by_contra hn
    exact hNo z hn (TauCeti.mem_filledHull_iff.mp hz)
  change IsPreconnected Uᶜ
  rw[←hUF]
  exact (TauCeti.isConnected_compl_filledHull (by simp[Complex.rank_real_complex]) hUb).isPreconnected

end GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
