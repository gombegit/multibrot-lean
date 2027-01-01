/- Equality on genuine peripheral meridians is enough when they
generate source abelianization and the target is residually
nilpotent. This is NOT the assertion that winding vectors
determine multipuncture loop classes, or that arbitrary
independently conjugated meridians freely generate. -/
module
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
@[expose] public section
open Set Function
open scoped commutatorElement
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_hom_agreement_of_abelian_generating_subset
    {G H:Type*}[Group G][Group H]
    (S:Subgroup G)(hGen:S⊔commutator G=⊤)
    (F J:G→*H)(hAgree:∀x∈S,F x=J x)
    (hResidual:∀y:H,(∀n:ℕ,y∈(⊤:Subgroup H).lowerCentralSeries n)→y=1):
    F=J:=by
  have hAll:∀n:ℕ,∀x:G,F x*(J x)⁻¹∈(⊤:Subgroup H).lowerCentralSeries n:=by
    intro n
    induction n with
    | zero=>intro x;exact Subgroup.mem_top _
    | succ n ih=>
      let N:Subgroup H:=(⊤:Subgroup H).lowerCentralSeries (n+1)
      haveI:N.Normal:=inferInstanceAs ((⊤:Subgroup H).lowerCentralSeries (n+1)).Normal
      let Q:=H⧸N
      let q:H→*Q:=QuotientGroup.mk' N
      let f:G→*Q:=q.comp F
      let g:G→*Q:=q.comp J
      let d:G→Q:=fun x=>f x*(g x)⁻¹
      -- In this single nilpotent layer the pointwise difference
      -- is central, by the preceding exact lower-series congruence.
      have hComm(x:G)(y:Q):d x*y=y*d x:=by
        obtain ⟨z,rfl⟩:=QuotientGroup.mk'_surjective N y
        have hc:⁅F x*(J x)⁻¹,z⁆∈N:=by
          change ⁅F x*(J x)⁻¹,z⁆∈⁅(⊤:Subgroup H).lowerCentralSeries n,⊤⁆
          exact Subgroup.commutator_mem_commutator (ih x) (Subgroup.mem_top _)
        have hq:q ⁅F x*(J x)⁻¹,z⁆=1:=(QuotientGroup.eq_one_iff _).2 hc
        rw[map_commutatorElement,map_mul,map_inv] at hq
        exact commutatorElement_eq_one_iff_mul_comm.1 hq
      -- The central difference is now a genuine homomorphism,
      -- not an unlicensed subtraction of nonabelian maps.
      let D:G→*Q:={
        toFun:=d
        map_one':=by simp[d]
        map_mul':=by
          intro x y
          change f (x*y)*(g (x*y))⁻¹=(f x*(g x)⁻¹)*(f y*(g y)⁻¹)
          rw[map_mul,map_mul,mul_inv_rev]
          calc
            (f x*f y)*((g y)⁻¹*(g x)⁻¹)=f x*(d y*(g x)⁻¹):=by simp[d,mul_assoc]
            _=f x*((g x)⁻¹*d y):=by rw[hComm y ((g x)⁻¹)]
            _=(f x*(g x)⁻¹)*(f y*(g y)⁻¹):=by simp[d,mul_assoc] }
      have hS:S≤D.ker:=by
        intro x hx
        change f x*(g x)⁻¹=1
        simp[f,g,hAgree x hx]
      have hC:commutator G≤D.ker:=by
        rw[commutator_def]
        apply Subgroup.commutator_le.2
        intro x hx y hy
        change D ⁅x,y⁆=1
        rw[map_commutatorElement]
        apply commutatorElement_eq_one_iff_mul_comm.2
        exact hComm x (D y)
      have hKer:D.ker=⊤:=by
        apply top_unique
        rw[←hGen]
        exact sup_le hS hC
      intro x
      have hx:x∈D.ker:=hKer.symm ▸ Subgroup.mem_top x
      have hEq:q (F x*(J x)⁻¹)=1:=by
        rw[map_mul,map_inv]
        exact hx
      exact (QuotientGroup.eq_one_iff _).1 hEq
  ext x
  exact mul_inv_eq_one.1 (hResidual _ (fun n=>hAll n x))

end GeneralMultibrot.ActualNormalizedFilledEnd
