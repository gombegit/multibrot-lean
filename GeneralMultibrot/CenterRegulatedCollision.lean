/-
SPDX-License-Identifier: Apache-2.0
All-degree physical regulated-segment collision obstruction without
quadratic involution or abstract finite-graph realization. Use actual
rotated Reg-convex compact set and unique first contact from 0.
-/
module
public import GeneralMultibrot.CenterRegulatedMaps
public import GeneralMultibrot.PrimitiveAlignment

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterRegulatedMaps
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveAlignment

namespace GeneralMultibrot.CenterRegulatedCollision
noncomputable section
set_option maxHeartbeats 5000000

/-- Regulated-convexity as a geometric property of a true subset of K. -/
def RegConvex (K : Set ℂ) (φ : Set ℂ→ℂ→ℂ) (S : Set ℂ) : Prop :=
  S⊆K∧∀ x∈S,∀ y∈S,seg K φ x y⊆S

theorem regConvex_segment {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} (C : Cont K φ) {x y : ℂ}
    (hx : x∈K) (hy : y∈K) : RegConvex K φ (seg K φ x y) :=
  ⟨(C.seg_spec arcFact hx hy).2.1,fun _ ha _ hb=>C.seg_sub jordanFact arcFact hx hy ha hb⟩

theorem regConvex_union {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} (C : Cont K φ) {S T : Set ℂ}
    (hS : RegConvex K φ S) (hT : RegConvex K φ T) (hST : (S∩T).Nonempty) : RegConvex K φ (S∪T) := by
  obtain ⟨z,hzS,hzT⟩ := hST
  refine ⟨union_subset hS.1 hT.1,?_⟩
  intro a ha b hb w hw
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl (hS.2 a ha b hb hw)
  · rcases C.seg_triangle jordanFact arcFact (hS.1 ha) (hS.1 hzS) (hT.1 hb) hw with h|h
    · exact Or.inl (hS.2 a ha z hzS h)
    · exact Or.inr (hT.2 z hzT b hb h)
  · rcases C.seg_triangle jordanFact arcFact (hT.1 ha) (hT.1 hzT) (hS.1 hb) hw with h|h
    · exact Or.inr (hT.2 a ha z hzT h)
    · exact Or.inl (hS.2 z hzS b hb h)
  · exact Or.inr (hT.2 a ha b hb hw)

/-- An actual finite Reg-convex compact subset preserved by nontrivial
root rotation cannot avoid 0. The first contact from 0 is unique and
must be rotation fixed. No finite graph or order-two assumption. -/
theorem compact_regConvex_rotation_contains_zero {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (M : MarkedCoordinates d p c) (h0 : (0:ℂ)∈filledJuliaSet d c)
    {ζ : ℂ} (hζ : ζ^d=1) (hζ1 : ζ≠1) {Q : Set ℂ} (hQ : IsCompact Q) (hQn : Q.Nonempty)
    (hConv : RegConvex (filledJuliaSet d c) M.φ Q) (hRot : (fun w : ℂ=>ζ*w) '' Q=Q) : 0∈Q := by
  classical
  by_contra h0Q
  obtain ⟨x,hx⟩ := hQn
  let K := filledJuliaSet d c
  let φ := M.φ
  let C := M.cont
  obtain ⟨hA,hReg⟩ := C.seg_spec arcFact h0 (hConv.1 hx)
  obtain ⟨q,hq,A',hSub,hA',hFirst⟩ := hA.first hQ.isClosed hx
  have hqK := hConv.1 hq
  have hq0 : q≠0 := fun h=>h0Q (h ▸ hq)
  have hFirst' : seg K φ 0 q∩Q={q} := by
    rw [C.seg_eq jordanFact arcFact hA' (hReg.mono hSub)];exact hFirst
  have hAll : ∀ b∈Q,q∈seg K φ 0 b := by
    intro b hb
    by_contra hn
    have hbK := hConv.1 hb
    have hClosed := (C.seg_spec arcFact h0 hbK).1.isCompact.isClosed
    obtain ⟨ε,hε,hεQ⟩ := Metric.isOpen_iff.1 hClosed.isOpen_compl q hn
    obtain ⟨r,hr,hrne,hrd⟩ := C.seg_near arcFact hqK h0 hq0 hε
    rw [←C.seg_symm jordanFact arcFact hqK h0] at hr
    have hrQ : r∉Q := by
      intro he
      have hh : r∈seg K φ 0 q∩Q := ⟨hr,he⟩
      rw [hFirst'] at hh
      exact hrne hh
    have hTri := C.seg_triangle jordanFact arcFact h0 hbK hqK hr
    rcases hTri with he|he
    · exact hεQ (mem_ball.2 hrd) he
    · exact hrQ (hConv.2 b hb q hq he)
  have hζq : ζ*q∈Q := hRot ▸ mem_image_of_mem (fun w : ℂ=>ζ*w) hq
  have hqSeg := hAll (ζ*q) hζq
  have hSeg := marked_seg_rotate hd M hζ h0 hqK
  rw [mul_zero] at hSeg
  obtain ⟨t,ht,hte⟩ : q∈(fun w : ℂ=>ζ*w) '' seg K φ 0 q := hSeg.symm ▸ hqSeg
  obtain ⟨s,hs,hse⟩ : q∈(fun w : ℂ=>ζ*w) '' Q := hRot.symm ▸ hq
  have hζ0 : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  have hts : t=s := mul_left_cancel₀ hζ0 (hte.trans hse.symm)
  have htQ : t∈Q := hts.symm ▸ hs
  have htq : t=q := by
    have hh : t∈seg K φ 0 q∩Q := ⟨ht,htQ⟩
    rw [hFirst'] at hh;exact hh
  rw [htq] at hte
  exact hζ1 (mul_right_cancel₀ hq0 (hte.trans (one_mul q).symm))

/-- If a regulated segment joins two root-rotated points in the actual
filled set, it contains the origin. The finite rotated convex union is
actual, constructed from the true rotation property of regulated arcs. -/
theorem rotated_endpoint_seg_contains_zero {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (M : MarkedCoordinates d p c) (h0 : (0:ℂ)∈filledJuliaSet d c)
    {ζ x : ℂ} (hζ : ζ^d=1) (hζ1 : ζ≠1) (hx : x∈filledJuliaSet d c) :
    0∈seg (filledJuliaSet d c) M.φ x (ζ*x) := by
  let K := filledJuliaSet d c
  let A := seg K M.φ x (ζ*x)
  have hx' : ζ*x∈K := by
    change ζ*x∈filledJuliaSet d c
    rw [←actual_rotation_filled hd c hζ]
    exact mem_image_of_mem _ hx
  obtain ⟨hA,hAR⟩ := M.cont.seg_spec arcFact hx hx'
  have hAx : x∈A := hA.left_mem
  have hAy : ζ*x∈A := hA.right_mem
  have hζ0 : ζ≠0 := by intro h;simp [h,zero_pow (by omega : d≠0)] at hζ
  have hPower : ∀ n : ℕ,(ζ^n)^d=1 := fun n=>by rw [←pow_mul,mul_comm n d,pow_mul,hζ,one_pow]
  have hConv : ∀ n : ℕ,0<n→RegConvex K M.φ (rotatedHull ζ A n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.zero_le n) with he|he
      · subst n;rw [rotatedHull_one];exact regConvex_segment M.cont hx hx'
      have hR := ih he
      have hxN : ζ^n*x∈K := by
        change ζ^n*x∈filledJuliaSet d c
        rw [←actual_rotation_filled hd c (hPower n)]
        exact mem_image_of_mem _ hx
      have hyN : ζ^n*(ζ*x)∈K := by
        change ζ^n*(ζ*x)∈filledJuliaSet d c
        rw [←actual_rotation_filled hd c (hPower n)]
        exact mem_image_of_mem _ hx'
      have hSeg := marked_seg_rotate hd M (hPower n) hx hx'
      have hRotConv : RegConvex K M.φ ((fun w : ℂ=>ζ^n*w) '' A) := hSeg.symm ▸ regConvex_segment M.cont hxN hyN
      rw [rotatedHull_succ]
      apply regConvex_union M.cont hR hRotConv
      refine ⟨ζ^n*x,?_,mem_image_of_mem _ hAx⟩
      exact mem_iUnion₂.2 ⟨n-1,Finset.mem_range.2 (by omega),ζ*x,hAy,by change ζ^(n-1)*(ζ*x)=ζ^n*x;rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]⟩
  let Q := rotatedHull ζ A d
  have hQ : IsCompact Q := (Finset.range d).finite_toSet.isCompact_biUnion (fun k hk=>hA.isCompact.image (continuous_const.mul continuous_id))
  have hQn : Q.Nonempty := ⟨x,mem_iUnion₂.2 ⟨0,Finset.mem_range.2 (by omega),x,hAx,by simp⟩⟩
  have hQrot := rotatedHull_generator_invariant ζ A (by omega : 0<d) hζ
  exact (zero_mem_rotatedHull_iff hζ0 A (by omega)).1
    (compact_regConvex_rotation_contains_zero hd M h0 hζ hζ1 hQ hQn (hConv d (by omega)) hQrot)

/-- Any collision of distinct points on a regulated arc of an actual
center forces 0 on the intervening subarc. -/
theorem regulated_fiber_collision {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    (h0 : (0:ℂ)∈filledJuliaSet d c) {a b : ℂ} (ha : a∈filledJuliaSet d c)
    (hab : a≠b) (hF : criticalIter d c a=criticalIter d c b) : 0∈seg (filledJuliaSet d c) M.φ a b := by
  obtain ⟨ζ,hζ,he⟩ := actual_fiber_rotation hd hF
  have hζ1 : ζ≠1 := fun h=>hab (by simpa [h] using he.symm)
  rw [he]
  exact rotated_endpoint_seg_contains_zero hd M h0 hζ hζ1 ha

/-- A genuine regulated arc avoiding the critical point maps injectively,
hence its image is exactly the unique regulated arc of its image ends. -/
theorem marked_seg_forward_avoiding_zero {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    (h0 : (0:ℂ)∈filledJuliaSet d c) {x y : ℂ} (hx : x∈filledJuliaSet d c) (hy : y∈filledJuliaSet d c)
    (hAvoid : 0∉seg (filledJuliaSet d c) M.φ x y) :
    criticalIter d c '' seg (filledJuliaSet d c) M.φ x y=
      seg (filledJuliaSet d c) M.φ (criticalIter d c x) (criticalIter d c y) := by
  obtain ⟨hA,hReg⟩ := M.cont.seg_spec arcFact hx hy
  have hInj : InjOn (criticalIter d c) (seg (filledJuliaSet d c) M.φ x y) := by
    intro a ha b hb he
    by_contra hne
    exact hAvoid (M.cont.seg_sub jordanFact arcFact hx hy ha hb
      (regulated_fiber_collision hd M h0 (hReg.1 ha) hne he))
  have him := hA.image (show ContinuousOn (criticalIter d c) _ from (by unfold criticalIter;fun_prop : Continuous _).continuousOn) hInj
  exact (M.cont.seg_eq jordanFact arcFact him (marked_reg_forward hd M hReg)).symm

/-- A segment with critical endpoint is still mapped injectively: a
collision forces the critical point between the colliding points,
which can only occur at the endpoint, then its critical fiber is unique. -/
theorem marked_seg_forward_from_zero {d p : ℕ} (hd : 2≤d) {c : ℂ} (M : MarkedCoordinates d p c)
    (h0 : (0:ℂ)∈filledJuliaSet d c) {x : ℂ} (hx : x∈filledJuliaSet d c) :
    criticalIter d c '' seg (filledJuliaSet d c) M.φ 0 x=
      seg (filledJuliaSet d c) M.φ c (criticalIter d c x) := by
  obtain ⟨hA,hReg⟩ := M.cont.seg_spec arcFact h0 hx
  have hInj : InjOn (criticalIter d c) (seg (filledJuliaSet d c) M.φ 0 x) := by
    intro a ha b hb he
    by_contra hne
    have hCollision := regulated_fiber_collision hd M h0 (hReg.1 ha) hne he
    have hEnd := M.cont.seg_end jordanFact arcFact h0 hx ha hb hCollision
    have hPow : a^d=b^d := add_right_cancel he
    rcases hEnd with h|h
    · subst a
      exact hne (eq_zero_of_pow_eq_zero (by simpa [zero_pow (by omega : d≠0)] using hPow.symm)).symm
    · subst b
      exact hne (eq_zero_of_pow_eq_zero (by simpa [zero_pow (by omega : d≠0)] using hPow))
  have him := hA.image (show ContinuousOn (criticalIter d c) _ from (by unfold criticalIter;fun_prop : Continuous _).continuousOn) hInj
  have he := (M.cont.seg_eq jordanFact arcFact him (marked_reg_forward hd M hReg)).symm
  simpa [criticalIter,zero_pow (by omega : d≠0)] using he

end
end GeneralMultibrot.CenterRegulatedCollision
