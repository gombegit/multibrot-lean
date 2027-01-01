/- Relabel a complete actual physical marked system by a genuine
bijection of the compact-hole labels. All analytic projections,
heights, ordinary end reflections, exterior charts and actual
exhaustion are the literal same data. The unique outer end stays
unchanged. No fresh charts or phase choice. Source recovery
awaiting fresh checking. -/
module
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualALPhysicalMarkedEndSystem
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1700000

theorem actual_AL_hole_domain_reindex {m n:ℕ}{U:Set ℂ}{K:Fin m→Set ℂ}(e:Fin n≃Fin m):
    physicalDomain U (fun i=>K (e i))=physicalDomain U K:=by
  have h:(⋃i,K (e i))=⋃i,K i:=by
    ext z;constructor
    · rintro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.2 ⟨e i,hi⟩
    · rintro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.2 ⟨e.symm i,by simpa using hi⟩
  simp only [physicalDomain,h]

def actualALReindexMarkedSystem {m n:ℕ}{U:Set ℂ}{K:Fin m→Set ℂ}
    (M:MarkedSystem U K)(e:Fin n≃Fin m):MarkedSystem U (fun i=>K (e i)):=by
  let E:=Equiv.optionCongr e
  have hDom:physicalDomain U (fun i=>K (e i))=physicalDomain U K:=
    actual_AL_hole_domain_reindex (U := U) (K := K) e
  have hF(i:Option (Fin n)):physicalF U (fun i=>K (e i)) i=physicalF U K (E i):=by cases i <;> rfl
  let S:Sys (physicalDomain U (fun i=>K (e i))) (physicalF U (fun i=>K (e i)))
      (fun i=>M.P (E i)) (fun i=>M.h (E i)):=by
    refine ⟨fun i=>?_,fun i j h=>?_,fun i j=>?_⟩
    · rw [hDom,hF];exact M.S.af (E i)
    · rw [hF,hF];exact M.S.disj _ _ (fun he=>h (E.injective he))
    · obtain ⟨k,hk₀,hk₁⟩:=M.S.third (E i) (E j)
      exact ⟨E.symm k,fun he=>hk₀ (by rw [←he,E.apply_symm_apply]),fun he=>hk₁ (by rw [←he,E.apply_symm_apply])⟩
  let F:EndExhaustion (U:=U) (K:=fun i=>K (e i)) (fun i=>M.P (E i)) (fun i=>M.h (E i)):=by
    refine ⟨?_,?_⟩
    · intro t ht
      rw [hDom]
      exact M.exhaust.outer t ht
    · intro i t ht
      rw [hDom]
      exact M.exhaust.inner (e i) t ht
  refine ⟨fun i=>M.φ (e i),fun i=>M.θ (e i),fun i=>M.P (E i),fun i=>M.h (E i),
    fun i=>M.ext (e i),S,hDom.symm ▸ M.conn,F,M.outerTurn,fun i=>M.innerTurn (e i),?_,fun i=>M.refl (e i)⟩
  intro i
  rw [hDom]
  exact M.Uend (e i)

def actualALRetargetMarkedSystem {m:ℕ}{U V:Set ℂ}{K L:Fin m→Set ℂ}
    (M:MarkedSystem U K)(hU:U=V)(hK:K=L):MarkedSystem V L:=hU ▸ hK ▸ M

theorem actual_AL_retarget_marked_system_exact {m:ℕ}{U V:Set ℂ}{K L:Fin m→Set ℂ}
    (M:MarkedSystem U K)(hU:U=V)(hK:K=L):
    let R:=actualALRetargetMarkedSystem M hU hK
    R.P=M.P∧R.h=M.h∧R.φ=M.φ∧R.θ=M.θ∧∀i,HEq (R.refl i) (M.refl i):=by
  subst V;subst L
  exact ⟨rfl,rfl,rfl,rfl,fun _=>HEq.rfl⟩

theorem actual_AL_reindex_marked_system_exact {m n:ℕ}{U:Set ℂ}{K:Fin m→Set ℂ}
    (M:MarkedSystem U K)(e:Fin n≃Fin m):
    let R:=actualALReindexMarkedSystem M e
    R.P=(fun i=>M.P (Equiv.optionCongr e i))∧R.h=(fun i=>M.h (Equiv.optionCongr e i))∧
      R.φ=(fun i=>M.φ (e i))∧R.θ=(fun i=>M.θ (e i))∧∀i,HEq (R.refl i) (M.refl (e i)):=by
  exact ⟨rfl,rfl,rfl,rfl,fun _=>HEq.rfl⟩

end GeneralMultibrot.ActualALMeasuredSelection
