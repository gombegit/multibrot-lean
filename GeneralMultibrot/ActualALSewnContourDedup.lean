/- Deduplicate whole physical inverse curves, not contact heights.
A point of equality at interior parameters forces equal target contour
and equal parameter, then uniqueness of the entire inverse curve. -/
module
public import GeneralMultibrot.ActualALSewnRegularContourSeparation
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover
open GeneralMultibrot.ActualALSewnRegularContourSeparation
namespace GeneralMultibrot.ActualALSewnContourDedup
set_option maxHeartbeats 900000
theorem actual_sewn_contour_dedup
    {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
    {ι κ:Type}[Finite ι]
    (C:κ→ℝ→ℂ)(J:ι→κ)(Γ:ι→ℝ→ℂ)
    (hC:∀i u,C i u∈target R)
    (hΓ:∀i,Continuous (Γ i))
    (hC1:∀i u,ContDiffAt ℝ 1 (Γ i) u)
    (hLift:∀i u,Γ i u∈A.D∧R.G (Γ i u)=C (J i) u)
    (hTargetSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→
      C i u=C j v→i=j∧u=v):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀i u,ContDiffAt ℝ 1 (Q i) u)∧
      (range Q=range Γ)∧
      ∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→
        Q i u=Q j v→i=j∧u=v:=by
  classical
  let T:=range Γ
  letI:Finite T:=(Set.finite_range Γ).to_subtype
  letI:Fintype T:=Fintype.ofFinite T
  let E:=Fintype.equivFin T
  let Q:Fin (Fintype.card T)→ℝ→ℂ:=fun i=>(E.symm i).val
  have hRep(i):∃j:ι,Γ j=Q i:=(E.symm i).property
  have hRange:range Q=range Γ:=by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact (E.symm i).property
    · intro hf
      let u:T:=⟨f,hf⟩
      exact ⟨E u,by change (E.symm (E u)).val=f; rw [E.symm_apply_apply]⟩
  refine ⟨Fintype.card T,Q,?_,hRange,?_⟩
  · intro i u
    obtain ⟨j,hj⟩:=hRep i
    rw [←hj]
    exact hC1 j u
  · intro i j u v hu hv he
    obtain ⟨k,hk⟩:=hRep i
    obtain ⟨k',hk'⟩:=hRep j
    have hEq:Γ k u=Γ k' v:=by rw [hk,hk'];exact he
    have htEq:C (J k) u=C (J k') v:=by
      rw [←(hLift k u).2,←(hLift k' v).2,hEq]
    obtain ⟨hJ,huv⟩:=hTargetSep _ _ _ _ hu hv htEq
    subst v
    have hLift':∀w,Γ k' w∈A.D∧R.G (Γ k' w)=C (J k) w:=by
      intro w
      rw [hJ]
      exact hLift k' w
    have hSame:=actual_sewn_equal_contour_lifts_of_meet D (C (J k)) (Γ k) (Γ k')
      (hC _) (hΓ _) (hΓ _) (hLift k) hLift' hEq
    have hQeq:Q i=Q j:=hk.symm.trans (hSame.trans hk')
    exact ⟨E.symm.injective (Subtype.ext hQeq),rfl⟩
end GeneralMultibrot.ActualALSewnContourDedup
