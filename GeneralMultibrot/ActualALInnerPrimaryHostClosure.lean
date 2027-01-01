/- S2 actual primary inverse host reaches its own fixed
inner divider. This is not local connectivity. Use density of
the finite-punctured true old petal, the genuine noncut property
at EACH old preimage center, and actual finite cut intersection.
No claim that simultaneous removal itself is connected.
Source-only, fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualALCompletePreimageCutCells
public import GeneralMultibrot.ActualDLReferenceWholePhaseSaturation
public import GeneralMultibrot.ActualPhaseAInnerNoCut
public import GeneralMultibrot.ActualOuterFirstSeparator
public import GeneralMultibrot.ActualFiniteGapDensity
public import GeneralMultibrot.PullbackTailPersistence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALPeriodicPetalMaps
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAInnerNoCut
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualALCompletePreimageCutCells GeneralMultibrot.ActualOuterFirstSeparator
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualFiniteGapDensity
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PullbackTailPersistence
namespace GeneralMultibrot.ActualALInnerPrimaryHostClosure
set_option maxHeartbeats 3500000

/-- The entire old petal lies in the CLOSURE of the genuine
periodic inverse region selected by its actual new flower.
The old petal can have many other true preimages of old marks.
Instead of erasing all of those simultaneously, use the
intersection of genuine single-star cells. -/
theorem actual_AL_inner_primary_host_closure {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(O:ReturnGeom L)(G:ReturnGeom M)
    (S:CellSystem hd c H L X)
    (N:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)
    {J:ℂ→ℂ}{V₀:Set ℂ}{a:ℂ}(T:HybridGeom (a:=a) L J V₀)
    (i:Fin p)(s:ℕ){z:ℂ}(hz:z∈actualFlower M i):
    let F:=(criticalIter d c)^[s*p]
    let K:=(criticalIter d c)^[i.val+1] ''littleFill L
    let U:=cell d hd c X H (S.sample i)
    let C:=connectedComponentIn (F⁻¹'U) z
    K⊆closure C∧(criticalIter d c)^[i.val] S.y∈closure C:=by
  intro F K U C
  let f:=criticalIter d c
  let n:=s*p
  let Y:=F⁻¹'X
  let h:=H/(d:ℝ)^n
  have hHp:0<h:=div_pos hH (by positivity)
  have hGeo:=actual_state_next_flowers hd hq hc hy hH L M O G S N hSub
  have hBK:actualFlower M i⊆K:=(hGeo i).2.2.2.1
  have hU:actualFlower M i⊆U:=(hGeo i).2.2.2.2.2.2
  have hFz:F z∈actualFlower M i:=by
    dsimp [F]
    rw [Nat.mul_comm,iterate_mul]
    exact ((hGeo i).2.2.2.2.2.1.iterate s) hz
  have hzU:F z∈U:=hU hFz
  have hzY:z∉Y:=fun he=>connectedComponentIn_subset _ _ hzU
    (Or.inl (mem_iUnion₂.2 ⟨F z,he,star_center_mem (by
      obtain ⟨r,hr,hP⟩:=S.oldPeriods (F z) he
      exact (full_phases_finite_nonempty hd hc.1 hP (hc.2.1 _ _ hP.periodic)).2)⟩))
  have hKgeom:IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial:=by
    have hEq:K=f^[(i.val+1)%p] ''littleFill L:=actual_little_phase_image_mod hd L O.Ueq O.Vconn O.Vbounded O.zero (i.val+1)
    rw [hEq]
    exact actual_little_petal_all_geometry hd hy.1 (Nat.mod_lt _ hy.1) L O
  have hKglob:K⊆filledJuliaSet d c:=by
    rintro _ ⟨v,hv,rfl⟩
    have hV : v ∈ littleCycle L := mem_littleCycle.2 ⟨0,hy.1,v,hv,by simp⟩
    exact littleCycle_subset_filled hy.1 L (littleCycle_forward hy.1 L hV (i.val+1))
  have hYfin:Y.Finite:=by
    refine (S.oldFinite.biUnion (t:=fun w:ℂ=>{v:ℂ|orbitPoint d c v n=w})
      (fun w _=>finite_actual_iterate_fiber hd c w n)).subset ?_
    intro v hv
    exact mem_iUnion₂.2 ⟨F v,hv,rfl⟩
  have hPh(v:ℂ)(hv:v∈Y):(phases d hd c v).Finite∧(phases d hd c v).Nonempty:=by
    obtain ⟨r,hr,hP⟩:=S.oldPeriods (F v) hv
    have hFin:=(full_phases_finite_nonempty hd hc.1 hP (hc.2.1 _ _ hP.periodic)).1
    obtain ⟨A,B,hA,hB,hne⟩:=S.oldDividing (F v) hv
    obtain ⟨θ,hθ,_⟩:=iterate_preimage_of_landing_ray_exact_phase (n:=n) (x:=v) hd hc.1 hA rfl
    exact ⟨actual_preimage_star_phases_finite hd hc.1 hFin,phaseAngle θ,norm_phaseAngle θ,hθ⟩
  have hKsub:K\Y⊆C:=by
    intro w hw
    have hSingle:∀v∈Y,w∈cell d hd c {v} h z:=by
      intro v hv
      have hPc:IsPreconnected (K\{v}):=actual_state_inner_preimages_noncut hd hc L O S T i n v hv
      have hz':z∈K\{v}:=⟨hBK hz,fun he=>hzY (mem_singleton_iff.1 he ▸ hv)⟩
      have hw':w∈K\{v}:=⟨hw.1,fun he=>hw.2 (mem_singleton_iff.1 he ▸ hv)⟩
      have hAvoid:K\{v}⊆(truncatedCuts d hd c {v} h)ᶜ:=by
        intro u hu hcut
        rcases hcut with hOld|hOut
        · have hS:oldCuts d hd c {v}=star d hd c v:=by simp [oldCuts]
          have hMem:u∈filledJuliaSet d c∩star d hd c v:=⟨hKglob hu.1,hS ▸ hOld⟩
          rw [star_filled_inter hd hc.1 (hPh _ hv).2] at hMem
          exact hu.2 hMem
        · have hg:=greenPotential_zero_of_mem_filled hd (hKglob hu.1)
          change h≤greenPotential d c u at hOut
          rw [hg] at hOut
          exact not_le_of_gt hHp hOut
      exact hPc.subset_connectedComponentIn hz' hAvoid hw'
    have hzH:greenPotential d c z<h:=by rw [greenPotential_zero_of_mem_filled hd (hKglob (hBK hz))];exact hHp
    have hwH:greenPotential d c w<h:=by rw [greenPotential_zero_of_mem_filled hd (hKglob hw.1)];exact hHp
    have hCell:=actual_same_finite_cut_cell hd hc.1 hHp hYfin (fun v hv=>(hPh v hv).1) hzH hwH hSingle
    change w ∈ connectedComponentIn (((criticalIter d c)^[n])⁻¹' cell d hd c X H (S.sample i)) z
    rw [actual_inverse_host_is_full_cut_cell hd hc.1 X n H hzU]
    exact hCell
  have hDense:K⊆closure (K\Y):=connected_diff_finite_dense hKgeom.2.1 hKgeom.2.2.2 hYfin
  have hCl:K⊆closure C:=hDense.trans (closure_mono hKsub)
  have hxK:(criticalIter d c)^[i.val] S.y∈K:=by
    have h:(criticalIter d c)^[i.val] S.y∈X∩K:=(S.contact i).symm ▸ mem_singleton _
    exact h.2
  exact ⟨hCl,hCl hxK⟩

end GeneralMultibrot.ActualALInnerPrimaryHostClosure
