/- Reconstructed previously direct-checked phase image agreement. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoPhaseAgreement

theorem actual_pseudo_original_all_phase_images {d p:ℕ}(hp:0<p){c:ℂ}
    {φ:ℂ≃ₜℂ}{C U V:Set ℂ}(hCU:C⊆U)(hOff:∀z∉C,φ z=z)(hUV:U⊆V)
    (hPhase:∀ i : ℕ, 0 < i → i < p → Disjoint ((criticalIter d c∘φ)^[i] ''U) V):
    ∀ i : ℕ, 0 < i → i ≤ p → (criticalIter d c∘φ)^[i] ''U=(criticalIter d c)^[i] ''U:=by
  let f:=criticalIter d c
  let F:ℂ→ℂ:=f∘φ
  have hφU:φ ''U=U:=by
    have hMap:=actual_compact_supported_homeo_maps hCU hOff
    have hOff':∀z∉C,φ.symm z=z:=fun z hz=>by
      apply φ.injective;rw[φ.apply_symm_apply,hOff z hz]
    have hMap':MapsTo φ.symm U U:=actual_compact_supported_homeo_maps hCU hOff'
    exact subset_antisymm (image_subset_iff.2 hMap) (fun z hz=>⟨φ.symm z,hMap' hz,φ.apply_symm_apply _⟩)
  have hEq:∀z∈U,∀ i : ℕ,0 < i → i ≤ p→F^[i] z=f^[i] (φ z):=by
    intro z hz i hi
    induction i,hi using Nat.le_induction with
    | base=>intro _;rfl
    | succ k hk ih=>
      intro hkp
      have hAvoid:F^[k] z∉C:=fun h=>disjoint_left.1 (hPhase k hk (by omega)) (mem_image_of_mem _ hz) (hUV (hCU h))
      rw[iterate_succ_apply',iterate_succ_apply',←ih (by omega)]
      change f (φ (F^[k] z))=f (F^[k] z)
      rw[hOff _ hAvoid]
  intro i hi hip
  calc _=(fun z=>f^[i] (φ z)) ''U:=image_congr (fun z hz=>hEq z hz i hi hip)
       _=f^[i] ''(φ ''U):=(image_image _ _ _).symm
       _=_:=by rw[hφU]
end GeneralMultibrot.ActualPrimitivePseudoPhaseAgreement
