/-
SPDX-License-Identifier: Apache-2.0
Actual Kahn vertical access relation at a general-degree primitive
center. This is the finite witness for the direction of Lemma 4.11:
deep lift of an arbitrary starting access, proper homotopy to the
target leaf-base access, then bounded-depth lift of the desired
cut-avoiding access. No abstract Iter or model hypothesis.
-/
module
public import GeneralMultibrot.CenterPrimitiveForwardAccess

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPrimitiveForwardAccess GeneralMultibrot.CenterPrimitiveLeafAccess
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveAccessExhaustion

namespace GeneralMultibrot.CenterPrimitiveVerticalRelation
noncomputable section
set_option maxHeartbeats 5000000

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "F" => criticalIter d c
local notation "L" => closure (U d c 1)

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j))) (hp : 2≤p)
include hd hc M hDisj hp

/-- Proper homotopy compares actual half-open rays without any
assumed parametrization at the upper endpoint. -/
theorem true_leaf_half_homotopy (u v : HalfRay D)
    (hu : u.path halfZero∈L) (hv : v.path halfZero∈L)
    (huOff : ∀ t : Half,0<(t:ℝ)→u.path t∉T)
    (hvOff : ∀ t : Half,0<(t:ℝ)→v.path t∉T) :
    u.Homotopic v := by
  have hu₀ : (HalfRay.extendReal u) 0∈L := by
    rw [show (HalfRay.extendReal u) 0=u.path halfZero from HalfRay.extendReal_eq u halfZero]
    exact hu
  have hv₀ : (HalfRay.extendReal v) 0∈L := by
    rw [show (HalfRay.extendReal v) 0=v.path halfZero from HalfRay.extendReal_eq v halfZero]
    exact hv
  have hu' : ∀ t∈Ioo (0:ℝ) 1,(HalfRay.extendReal u) t∉T := by
    intro t ht
    let s : Half := ⟨t,ht.1.le,ht.2⟩
    rw [show (HalfRay.extendReal u) t=u.path s from HalfRay.extendReal_eq u s]
    exact huOff s ht.1
  have hv' : ∀ t∈Ioo (0:ℝ) 1,(HalfRay.extendReal v) t∉T := by
    intro t ht
    let s : Half := ⟨t,ht.1.le,ht.2⟩
    rw [show (HalfRay.extendReal v) t=v.path s from HalfRay.extendReal_eq v s]
    exact hvOff s ht.1
  have h := actual_primitive_leaf_accesses_homotopic hd hc M hDisj hp
    (HalfRay.extendReal_vertical u) (HalfRay.extendReal_vertical v) hu₀ hv₀ hu' hv'
  rwa [HalfRay.extendReal_toHalf,HalfRay.extendReal_toHalf] at h

/-- Exact witness that any physical vertical access from the union
of primitive phases generates every cut-avoiding actual class by
iterated lifts and proper homotopies, in the direction needed for
Kahn's marked width argument. The first lift depth is cofinal and
the final depth is less than the true period. -/
theorem actual_primitive_vertical_relation {γ₀ γ : ℝ→ℂ}
    (g₀ : VerticalArc D γ₀) (g : VerticalArc D γ)
    (hOff : ∀ t∈Ioo (0:ℝ) 1,γ t∉T) :
    ∀ N : ℕ,∃ n≥N,∃ m<p,∃ a b a' : HalfRay D,
      (∀ t : Half,F^[n] (a.path t)=g₀.toHalf.path t) ∧
      a.Homotopic b ∧ b.path halfZero∈L ∧
      (∀ t : Half,0<(t:ℝ)→b.path t∉T) ∧
      (∀ t : Half,F^[m] (a'.path t)=b.path t) ∧
      a'.Homotopic g.toHalf := by
  intro N
  obtain ⟨n,hn,a,r,hLift,hrLeaf,hrOff,hr⟩ :=
    actual_primitive_forward_access hd hc M hDisj hp g₀ N
  obtain ⟨m,hm,b,a',hbLeaf,hbOff,hLift',ha'⟩ :=
    actual_primitive_cut_avoiding_exhaustion hd hc M hDisj hp g hOff
  have hOne := true_leaf_half_homotopy hd hc M hDisj hp r b hrLeaf hbLeaf hrOff hbOff
  exact ⟨n,hn,m,hm,a,b,a',hLift,hr.trans hOne,hbLeaf,hbOff,hLift',ha'.symm⟩

end
end GeneralMultibrot.CenterPrimitiveVerticalRelation
