/-
Private general-degree Multibrot AL3.0. Construct the actual common
open model neighborhood in the original physical domains. The only
earlier-obstacle input is the exact compact sibling exclusion.
The additional inverse-hole exclusion is proved from the genuine
relative return and the uniqueness of its physical critical fiber.
-/
module
public import GeneralMultibrot.ActualNestedBushInverse
public import GeneralMultibrot.ActualPairedSatelliteState

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualNestedBushInverse GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
noncomputable section
namespace GeneralMultibrot.ActualALTrackedNeighborhood
open GeneralMultibrot
set_option maxHeartbeats 1800000

/-- The true old PL filled set has one open neighborhood lying
simultaneously over the actual earlier punctured domains, when all
the remaining physical sibling bushes are compact and miss it.
No assumption that the global return is injective or degree d. -/
theorem actual_AL_tracked_common_neighborhood {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (T:TrackedReturn d hd c n){B Z V:Set ℂ}
    (hB:IsCompact B)(hBc:IsPreconnected B)(hBL:B⊆littleFill T.L)
    (h0:(0:ℂ)∈B)(hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hBZ:B⊆Z)(hClosed:IsClosed (Z\B))(hDis:Disjoint (littleFill T.L) (Z\B))
    (hVo:IsOpen V)(hVb:IsBounded V)(hLV:littleFill T.L⊆V):
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    let K:=connectedComponentIn (F ⁻¹'B) 0
    let Y₀:=V\Z
    let Y₁:=F ⁻¹'Y₀
    ∃O:Set ℂ,IsOpen O∧littleFill T.L⊆O∧O\B⊆Y₀∧O\K⊆Y₁∧
      Y₀⊆Bᶜ∧Y₁⊆Kᶜ∧IsBounded Y₀∧IsBounded Y₁:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let K:=connectedComponentIn (F ⁻¹'B) 0
  let Y₀:=V\Z
  let Y₁:=F ⁻¹'Y₀
  have hFc:Continuous F:=return_continuous d c n
  have hUnique:∀z∈T.L.U,F z=F 0→z=0:=by
    intro z hz he
    exact critical_return_fiber_unique hd c hn T.L.Vopen T.hVb T.hVf
      (T.L.maps (littleFill_subset_U T.L T.h0))
      (fun x hx i hi hlt=>T.hSkip x (T.hU.symm ▸ hx) i hi hlt)
      z (T.hU ▸ hz) he
  obtain ⟨_,_,hK⟩:=actual_relative_bush_family hd T.L hB hBc hBL h0 hFB hUnique
  have hKe:K=T.L.U∩F ⁻¹'B:=by
    change connectedComponentIn (F ⁻¹'B) 0=T.L.U∩F ⁻¹'B
    have hEq0:=hK 1 0 h0
    simpa [relativeBush,F] using hEq0.symm
  let O:=T.L.U∩V∩F ⁻¹'V∩(Z\B)ᶜ∩F ⁻¹'((Z\B)ᶜ)
  have hO:IsOpen O:=((((T.L.Uopen.inter hVo).inter (hVo.preimage hFc)).inter
    hClosed.isOpen_compl).inter (hClosed.isOpen_compl.preimage hFc))
  have hLO:littleFill T.L⊆O:=by
    intro z hz
    have hfz: F z∈littleFill T.L:=littleFill_return_invariant T.L hz
    exact ⟨⟨⟨⟨littleFill_subset_U T.L hz,hLV hz⟩,hLV hfz⟩,
      fun he=>disjoint_left.1 hDis hz he⟩,fun he=>disjoint_left.1 hDis hfz he⟩
  refine ⟨O,hO,hLO,?_,?_,?_,?_,hVb.subset sdiff_subset,?_⟩
  · intro z hz
    exact ⟨hz.1.1.1.1.2,fun he=>hz.1.1.2 ⟨he,hz.2⟩⟩
  · intro z hz
    change F z∈V\Z
    refine ⟨hz.1.1.1.2,?_⟩
    intro hf
    by_cases hb:F z∈B
    · have hMem : z∈K := by rw [hKe];exact ⟨hz.1.1.1.1.1,hb⟩
      exact hz.2 hMem
    · exact hz.1.2 ⟨hf,hb⟩
  · intro z hz hb
    exact hz.2 (hBZ hb)
  · intro z hz hk
    have hBz : z∈F ⁻¹'B := connectedComponentIn_subset (F ⁻¹'B) 0 hk
    exact hz.2 (hBZ hBz)
  · exact (iterate_preimage_bounded hd c n hVb).subset (preimage_mono sdiff_subset)

end GeneralMultibrot.ActualALTrackedNeighborhood
