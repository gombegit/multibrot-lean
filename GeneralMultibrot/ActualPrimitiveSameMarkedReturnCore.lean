/- The actual filled core of a global marked polynomial model
in a bounded physical return domain is EXACTLY the bounded
physical survivor there, whenever the full model filled set is
inside the domain and local conjugacy is valid there. Thus two
genuine model charts of the same return on the same domain have
the same physical core, independently of polynomial-like source
choices. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingReturn
public import GeneralMultibrot.FilledJulia
@[expose] public section
noncomputable section
open Set Function Bornology
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem actual_marked_core_eq_survivor {d:ℕ}(hd:2≤d){a:ℂ}
    {g:ℂ→ℂ}{H:ℂ≃ₜℂ}{W:Set ℂ}(hW:Bornology.IsBounded W)
    (hFill:H '' filledJuliaSet d a⊆W)
    (hConj:∀z,H z∈W→ g (H z)=H (criticalIter d a z)):
    H '' filledJuliaSet d a={x:ℂ|∀n:ℕ,g^[n] x∈W}:=by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hK:∀n:ℕ,(criticalIter d a)^[n] z∈filledJuliaSet d a:=by
      intro n
      rw[mem_filledJuliaSet_iff_green hd,greenPotential_iterate d hd,
        greenPotential_zero_of_mem_filled hd hz,mul_zero]
    have hIter:∀n:ℕ,g^[n] (H z)=H ((criticalIter d a)^[n] z):=by
      intro n
      induction n with
      | zero=>rfl
      | succ n ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hConj _ (hFill (mem_image_of_mem H (hK n)))]
    intro n
    rw[hIter]
    exact hFill (mem_image_of_mem H (hK n))
  · intro hx
    let z:=H.symm x
    have hIter:∀n:ℕ,H ((criticalIter d a)^[n] z)=g^[n] x:=by
      intro n
      induction n with
      | zero=>simp[z]
      | succ n ih=>
        rw[iterate_succ_apply',iterate_succ_apply',←ih,
          hConj _ (by rw[ih];exact hx n)]
    have hK:z∈filledJuliaSet d a:=by
      change Bornology.IsBounded (range fun n:ℕ=>(criticalIter d a)^[n] z)
      apply ((hW.isCompact_closure.image H.symm.continuous).isBounded).subset
      rintro _ ⟨n,rfl⟩
      refine ⟨g^[n] x,subset_closure (hx n),?_⟩
      rw[←hIter n,H.symm_apply_apply]
    exact ⟨z,hK,H.apply_symm_apply x⟩
end GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
