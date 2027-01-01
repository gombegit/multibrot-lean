/- Every positive orbit point of the genuine nonreturning reference
polynomial has singleton full puzzle nest, from the actual
critical-value nest singleton and exact iterate image. -/
module
public import GeneralMultibrot.ActualMultiNonreturnCriticalValueShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualNonreturnStrictRings
open GeneralMultibrot.ActualMultiNonreturnCriticalValueShrink GeneralMultibrot.ActualRepellingFixedStar
open GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualMultiStarGeometry
namespace GeneralMultibrot.ActualMultiNonreturnAllPositiveNests
set_option maxHeartbeats 1500000

theorem actual_multi_nonreturn_positive_orbit_nest_singleton {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){a:ℂ}
    (ha:a∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo:∀ i : ℕ, 0 < i →criticalOrbit d a i∉multiPiece hd a Q R N 0)
    (k:ℕ):
    (⋂n:ℕ,closure (multiOrbitPiece hd a Q R n (k+1)))={criticalOrbit d a (k+1)}:=by
  let T:ℕ→Set ℂ:=fun n=>closure (multiOrbitPiece hd a Q R n 1)
  let F:ℂ→ℂ:=(criticalIter d a)^[k]
  have hFc:Continuous F:=(show Differentiable ℂ F from iterate_holo d a k).continuous
  have hT:Antitone T:=fun i j hij=>closure_mono
    (multiPiece_antitone hd hQ ha hR hij)
  have hTc(n:ℕ):IsCompact (T n):=
    (multiOrbitPiece_bounded hd hQ ha R n 1).isCompact_closure
  have hSingleton:(⋂n,T n)={a}:=actual_multi_nonreturn_critical_value_nest_singleton hd hQ ha hR hNo
  have hFa:F a=criticalOrbit d a (k+1):=by
    unfold F criticalOrbit
    rw [iterate_add_apply]
    rw [show ((criticalIter d a)^[1]) 0=a from criticalOrbit_one_of_pos (by omega:0<d) a]
  have hImage(n:ℕ):closure (multiOrbitPiece hd a Q R n (k+1))⊆F '' T (n+k):=by
    rw [show multiOrbitPiece hd a Q R n (k+1)=F '' multiOrbitPiece hd a Q R (n+k) 1 from by
      simpa only [F,multiOrbitPiece,Nat.add_comm] using (multiOrbit_iterate_image hd hQ ha hR n k 1).symm]
    exact closure_minimal (image_mono subset_closure) ((hTc (n+k)).image hFc).isClosed
  apply subset_antisymm
  · intro z hz
    by_contra h
    have hzNe:z≠F a:=fun he=>h (mem_singleton_iff.2 (he.trans hFa))
    let B:=T 0∩F⁻¹' {z}
    have hBc:IsCompact B:=(hTc 0).inter_right (isClosed_singleton.preimage hFc)
    have hDis:Disjoint B (⋂n,T n):=by
      apply disjoint_left.2
      intro y hy hy'
      have he:y=a:=mem_singleton_iff.1 (hSingleton ▸ hy')
      exact hzNe ((mem_singleton_iff.1 hy.2).symm.trans (congrArg F he))
    obtain ⟨m,hm⟩:=hBc.elim_directed_family_closed T (fun n=>(hTc n).isClosed) hDis hT.directed_ge
    obtain ⟨y,hy,hFy⟩:=hImage m (mem_iInter.1 hz m)
    exact disjoint_left.1 hm ⟨hT (Nat.zero_le _) hy,hFy⟩ (hT (Nat.le_add_right _ _) hy)
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    exact mem_iInter.2 fun n=>subset_closure (multiOrbitPiece_mem hd hQ ha hR n (k+1))

end GeneralMultibrot.ActualMultiNonreturnAllPositiveNests
