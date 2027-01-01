/- Algebra for the actual exterior rank bound. If A is generated
by at most n elements and its winding map onto Z^n is surjective,
that winding map is injective on the abelianization A. This does
NOT assert injectivity of winding on the fundamental group. -/
module
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
@[expose] public section
open Set Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1000000

theorem actual_abelian_rank_winding_injective
    {A:Type*}[AddCommGroup A][Module ℤ A]{n:ℕ}
    (P:(Fin n→ℤ)→ₗ[ℤ] A)(hP:Surjective P)
    (W:A→ₗ[ℤ](Fin n→ℤ))(hW:Surjective W):
    Injective W:=by
  have hWP:Surjective (W.comp P):=hW.comp hP
  have hIn:Injective (W.comp P):=
    IsNoetherian.injective_of_surjective_endomorphism (W.comp P) hWP
  intro a b he
  obtain ⟨x,rfl⟩:=hP a
  obtain ⟨y,rfl⟩:=hP b
  exact congrArg P (hIn he)

/-- A subgroup with full winding image is then the entire
Abelianization, even when its chosen nonabelian lifts do not
generate the fundamental group. -/
theorem actual_abelian_rank_subgroup_full
    {A:Type*}[AddCommGroup A][Module ℤ A]{n:ℕ}
    (P:(Fin n→ℤ)→ₗ[ℤ] A)(hP:Surjective P)
    (W:A→ₗ[ℤ](Fin n→ℤ))(hW:Surjective W)
    (S:Submodule ℤ A)(hS:S.map W=⊤):
    S=⊤:=by
  have hIn:=actual_abelian_rank_winding_injective P hP W hW
  apply top_unique
  intro a ha
  have hw:W a∈S.map W:=by rw[hS];exact Submodule.mem_top
  obtain ⟨x,hx,he⟩:=Submodule.mem_map.1 hw
  exact (hIn he) ▸ hx

end GeneralMultibrot.ActualNormalizedFilledEnd
