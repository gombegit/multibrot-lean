/- An explicit n-generator bound for a based group, plus genuine
integer winding columns surjecting onto Z^n, implies that the
chosen peripheral subgroup surjects on abelianization. No claim
about generating the nonabelian group itself. -/
module
public import GeneralMultibrot.ActualB13AbelianRankEquality
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Module.Submodule.Range
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_winding_abelianization_generation {G:Type*}[Group G]
    {n:ℕ}(a:Fin n→G)(hGen:Subgroup.closure (range a)=⊤)
    (W:G→*Multiplicative (Fin n→ℤ))
    (S:Subgroup G)(hS:∀z:Multiplicative (Fin n→ℤ),∃x∈S,W x=z):
    S⊔commutator G=⊤:=by
  let A:=Additive (Group.Abelianization G)
  let q:G→*Group.Abelianization G:=Group.Abelianization.of
  let v:Fin n→A:=fun i=>Additive.ofMul (q (a i))
  let P:(Fin n→ℤ)→ₗ[ℤ] A:=(Pi.basisFun ℤ (Fin n)).constr ℤ v
  let D:Subgroup G:={
    carrier:={z|Additive.ofMul (q z)∈LinearMap.range P}
    one_mem':=by change Additive.ofMul (q 1) ∈ LinearMap.range P;rw[map_one];exact Submodule.zero_mem _
    mul_mem':=by
      intro x y hx hy
      change Additive.ofMul (q (x*y)) ∈ LinearMap.range P
      rw[map_mul]
      exact Submodule.add_mem _ hx hy
    inv_mem':=by
      intro x hx
      change Additive.ofMul (q x⁻¹) ∈ LinearMap.range P
      rw[map_inv]
      exact Submodule.neg_mem _ hx }
  have hD:D=⊤:=by
    apply top_unique
    rw[←hGen,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change v i∈LinearMap.range P
    refine ⟨Pi.basisFun ℤ (Fin n) i,?_⟩
    simp[P]
  have hP:Surjective P:=by
    intro z
    obtain ⟨y,hy⟩:=Group.Abelianization.surjective_of G (Additive.toMul z)
    have hMem:y∈D:=hD.symm ▸ Subgroup.mem_top y
    change Additive.ofMul (q y)∈LinearMap.range P at hMem
    have e:q y=Additive.toMul z:=hy
    rw[e] at hMem
    exact hMem
  let Wq:Group.Abelianization G→*Multiplicative (Fin n→ℤ):=Group.Abelianization.lift W
  let Wa:A→+ (Fin n→ℤ):={
    toFun:=fun z=>Multiplicative.toAdd (Wq (Additive.toMul z))
    map_zero':=by simp
    map_add':=by intro x y;change Multiplicative.toAdd (Wq (Additive.toMul x*Additive.toMul y))=_;rw[map_mul];rfl }
  let Wl:=Wa.toIntLinearMap
  have hWl(v₁:G):Wl (Additive.ofMul (q v₁))=Multiplicative.toAdd (W v₁):=rfl
  have hW:Surjective Wl:=by
    intro z
    obtain ⟨x,hx,hW⟩:=hS (Multiplicative.ofAdd z)
    refine ⟨Additive.ofMul (q x),?_⟩
    exact (hWl x).trans (congrArg Multiplicative.toAdd hW)
  have hIn:=actual_abelian_rank_winding_injective P hP Wl hW
  apply top_unique
  intro x hx
  obtain ⟨y,hy,he⟩:=hS (W x)
  have hq:q y=q x:=by
    apply congrArg Additive.toMul
    apply hIn
    change Wl (Additive.ofMul (q y)) = Wl (Additive.ofMul (q x))
    exact (hWl y).trans ((congrArg Multiplicative.toAdd he).trans (hWl x).symm)
  have hD':y⁻¹*x∈commutator G:=by
    rw[←Group.Abelianization.ker_of G]
    change q (y⁻¹*x)=1
    rw[map_mul,map_inv,hq,inv_mul_cancel]
  exact Subgroup.mem_sup_of_normal_right.2 ⟨y,hy,y⁻¹*x,hD',by rw [←mul_assoc,mul_inv_cancel,one_mul]⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
