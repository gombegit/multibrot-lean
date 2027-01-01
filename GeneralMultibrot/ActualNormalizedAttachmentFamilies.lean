/-
Private general-degree Multibrot. Actual normalized inverse sector
charts give exact physical attachment fibers, all excluded-side
return injections, and the required pair separation of every old
adjacent vertex by true global rays landing in the younger bush.
-/
module
public import GeneralMultibrot.ActualMarkedStripCellRefinement
public import GeneralMultibrot.ActualAttachmentBijection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualAttachmentBijection
open GeneralMultibrot.ActualChildInwardWitness GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualNormalizedAttachmentFamilies
set_option maxHeartbeats 1600000

/-- A true old-return normalized chart gives all actual excluded-side
injectivities and exact old beta fiber points, one per genuine new
raw excluded side. The chart-side identity is the checked actual
hybrid inverse-sector correspondence, not a formal symbolic matching. -/
theorem actual_normalized_inverse_family {d n m:ℕ} (hd:2≤d) {c a q β:ℂ}
    {A B H:ℝ} {K V C W T:Set ℂ} {J:ℂ→ℂ}
    (M:MarkedStrip hd c m q A B H C W)
    (hKV:K⊆V) (hJi:InjOn J V)
    (hInv:MapsTo ((criticalIter d c)^[n]) K K)
    (hConj:∀w∈K,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' K=filledJuliaSet d a)
    (hβ:β∈K) (hβT:J β∈T)
    (hModel:∀j,∃ S:Set ℂ,J '' (K∩outside hd c (M.x j) (M.L j) (M.R j))=filledJuliaSet d a∩S∧
      BijOn (criticalIter d a) S T) :
    (∀j,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (M.x j) (M.L j) (M.R j)))∧
    ∀j,∃! w:ℂ,w∈K∩outside hd c (M.x j) (M.L j) (M.R j)∧(criticalIter d c)^[n] w=β := by
  refine ⟨?_,?_⟩
  · intro j x hx y hy he
    obtain ⟨S,hEq,hBij⟩:=hModel j
    have hx':J x∈J '' (K∩outside hd c (M.x j) (M.L j) (M.R j)):=mem_image_of_mem J hx
    have hy':J y∈J '' (K∩outside hd c (M.x j) (M.L j) (M.R j)):=mem_image_of_mem J hy
    rw [hEq] at hx' hy'
    exact hJi (hKV hx.1) (hKV hy.1) (hBij.injOn hx'.2 hy'.2
      ((hConj x hx.1).symm.trans ((congrArg J he).trans (hConj y hy.1))))
  · intro j
    obtain ⟨S,hEq,hBij⟩:=hModel j
    exact actual_excluded_side_unique_marked_fiber hd hKV hJi hInv hConj hImg hEq hBij hβ hβT

/-- Exact old adjacent-vertex pair separation in the complement of
an actual new bush. All old labels are those of the true complete
parent raw strip, and the new excluded sides are the actual d
normalized inverse branches of the complementary sector. -/
theorem actual_marked_cell_pair_separation {d n m m':ℕ} (hd:2≤d) {c a q q' β:ℂ}
    (hc:c∈multibrotSet d) {A B H A' B' H':ℝ}
    {K V Wold C W X Ω Bush T:Set ℂ} {J:ℂ→ℂ}
    (M:MarkedStrip hd c m q A B H K Wold)
    (M':MarkedStrip hd c m' q' A' B' H' C W)
    (old:CellMark M X Ω)
    (hFull:range M.x={w|w∈K∧(criticalIter d c)^[n] w=β})
    (hCK:C⊆K) (hAvoid:∀r,M.x r∉C) (hCB:C⊆Bush)
    (hKV:K⊆V) (hJi:InjOn J V)
    (hInv:MapsTo ((criticalIter d c)^[n]) K K)
    (hConj:∀w∈K,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' K=filledJuliaSet d a)
    (hβ:β∈K) (hβT:J β∈T)
    (hModel:∀j,∃ S:Set ℂ,J '' (K∩outside hd c (M'.x j) (M'.L j) (M'.R j))=filledJuliaSet d a∩S∧
      BijOn (criticalIter d a) S T) :
    (∀j,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (M'.x j) (M'.L j) (M'.R j)))∧
    ∀u v:↥(X∩frontier Ω),u≠v→∃r:Fin d,
      u.1∈outside hd c (M'.x r) (M'.L r) (M'.R r)∧
      v.1∉outside hd c (M'.x r) (M'.L r) (M'.R r)∧
      ∀D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\Bush→u.1∈D→v.1∉D := by
  obtain ⟨hInj,hFiber⟩:=actual_normalized_inverse_family hd M' hKV hJi hInv hConj hImg hβ hβT hModel
  have hOld(r:Fin d):M.L r<M.R r∧M.R r<M.L r+1∧
      M.L r∈landingAngles d hd c (M.x r)∧M.R r∈landingAngles d hd c (M.x r):=
    ⟨(M.pair_gap r).1.2.2.1,(M.pair_gap r).2,(M.pair_gap r).1.1,(M.pair_gap r).1.2.1⟩
  have hNew(r:Fin d):M'.L r<M'.R r∧M'.R r<M'.L r+1∧
      M'.L r∈landingAngles d hd c (M'.x r)∧M'.R r∈landingAngles d hd c (M'.x r):=
    ⟨(M'.pair_gap r).1.2.2.1,(M'.pair_gap r).2,(M'.pair_gap r).1.1,(M'.pair_gap r).1.2.1⟩
  have hz(r:Fin d):M'.x r∈C:=by
    have e:M'.x r∈range M'.x:=mem_range_self _
    rw [M'.filled_fiber] at e;exact e.1
  have hInside(r s:Fin d):M'.x s∈inside hd c (M.x r) (M.L r) (M.R r):=
    M.puncture_inward r ⟨hCK (hz s),fun e=>hAvoid r (e ▸ hz s)⟩
  have hBush:M'.x '' univ⊆Bush:=by rintro z ⟨r,_,rfl⟩;exact hCB (hz r)
  exact ⟨hInj,actual_old_adjacent_centers_different_bush_components hd hc M.injective_x hFull hOld hNew hBush hInside
    M'.disjoint_excluded hFiber (τ:=old.label) old.inj (u:=fun u=>u.1) old.located⟩

end GeneralMultibrot.ActualNormalizedAttachmentFamilies
