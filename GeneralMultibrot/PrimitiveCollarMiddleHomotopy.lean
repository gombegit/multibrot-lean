/-
SPDX-License-Identifier: Apache-2.0
Actual lower/upper physical collar interpolation and genuine middle-path
homotopy projected from the simply connected universal plane, with four
boundary paths prescribed exactly. These are the analytic/topological
pieces needed for proper horizontal homotopies with matching end labels.
-/
module
public import GeneralMultibrot.PrimitiveHorizontalGluing

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalGluing
open GeneralMultibrot.PrimitiveAccessGeometry

namespace GeneralMultibrot.PrimitiveCollarMiddleHomotopy
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval

/-- Continuous actual endpoint reversal. -/
def reverse (s : I) : I := ⟨1-(s:ℝ),sub_nonneg.2 s.property.2,sub_le_self _ s.property.1⟩

theorem reverse_cont : Continuous reverse := (continuous_const.sub continuous_subtype_val).subtype_mk _
theorem reverse_zero : reverse 0=1 := Subtype.ext (by norm_num [reverse])
theorem reverse_one : reverse 1=0 := Subtype.ext (by norm_num [reverse])
theorem reverse_reverse (t : I) : reverse (reverse t)=t := Subtype.ext (by simp [reverse])

def reversePath (b : C(I,ℂ)) : C(I,ℂ) := b.comp ⟨reverse,reverse_cont⟩
def reverseTime (G : C(I×I,ℂ)) : C(I×I,ℂ) := G.comp ⟨fun z=>(z.1,reverse z.2),continuous_fst.prodMk (reverse_cont.comp continuous_snd)⟩
def reverseParam (G : C(I×I,ℂ)) : C(I×I,ℂ) := G.comp ⟨fun z=>(reverse z.1,z.2),(reverse_cont.comp continuous_fst).prodMk continuous_snd⟩

theorem reverseRight_left {D : Set ℂ} (b : C(I,ℂ)) (hb : RightProper D b) : LeftProper D (reversePath b) := by
  refine ⟨by change b (reverse 0)∈D;rw [reverse_zero];exact hb.1,fun t ht=>?_⟩
  change b (reverse t)∉D
  apply hb.2
  intro h
  apply ht
  rw [←reverse_reverse t,h,reverse_one]

theorem reverseLeft_right {D : Set ℂ} {G : C(I×I,ℂ)} (hG : ∀ s,LeftProper D (fun t=>G (s,t))) :
    ∀ s,RightProper D (fun t=>reverseTime G (s,t)) := by
  intro s
  refine ⟨by change G (s,reverse 1)∈D;rw [reverse_one];exact (hG s).1,fun t ht=>?_⟩
  change G (s,reverse t)∉D
  apply (hG s).2
  intro h
  apply ht
  rw [←reverse_reverse t,h,reverse_zero]

/-- For a genuine physical collar, radial contraction of any point is
continuous in both its point and its radial time. -/
def radialPoint {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (z : N) (t : I) : ℂ :=
  A.emb (PhysicalLowerCollar.radialAt (A.coord.symm z) t)

theorem radialPoint_cont {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) :
    Continuous (fun z : N×I=>radialPoint A z.1 z.2) :=
  A.emb.continuous.comp (PhysicalLowerCollar.continuous_radialAt.comp ((A.coord.symm.continuous.comp continuous_fst).prodMk continuous_snd))

theorem radialPoint_one {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (z : N) : radialPoint A z 1=z.val := by
  unfold radialPoint
  rw [PhysicalLowerCollar.radialAt_one]
  exact congrArg Subtype.val (A.coord.apply_symm_apply z)

theorem radialPoint_proper {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) {z : N} (hz : z.val∉D) :
    LeftProper D (radialPoint A z) := by
  have hPos : 0<((A.coord.symm z).2:ℝ) := by
    apply lt_of_le_of_ne (A.coord.symm z).2.property.1
    intro he
    have h0 : (A.coord.symm z).2=0 := Subtype.ext he.symm
    exact hz (by have h := (A.boundary (A.coord.symm z)).2 h0;rw [A.coord.apply_symm_apply] at h;exact h)
  refine ⟨(A.boundary _).2 (Subtype.ext (by simp [PhysicalLowerCollar.radialAt])),fun t ht h=>?_⟩
  have he := congrArg Subtype.val ((A.boundary _).1 h)
  change (t:ℝ)*((A.coord.symm z).2:ℝ)=0 at he
  have hp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (fun h=>ht (Subtype.ext h.symm))
  exact (ne_of_gt (mul_pos hp hPos)) he

/-- Radial family along a continuously moving actual collar endpoint. -/
def radialFamily {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (b : C(I,ℂ))
    (hN : ∀ s,b s∈N) : C(I×I,ℂ) :=
  ⟨fun z=>radialPoint A ⟨b z.1,hN z.1⟩ z.2,
    (radialPoint_cont A).comp (((b.continuous.subtype_mk _).comp continuous_fst).prodMk continuous_snd)⟩

theorem radialFamily_one {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (b : C(I,ℂ))
    (hN : ∀ s,b s∈N) (s : I) : radialFamily A b hN (s,1)=b s := radialPoint_one A _

theorem radialFamily_proper {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (b : C(I,ℂ))
    (hN : ∀ s,b s∈N) (hb : ∀ s,b s∉D) : ∀ s,LeftProper D (fun t=>radialFamily A b hN (s,t)) :=
  fun s=>radialPoint_proper A (hb s)

/-- Deform an arbitrary actual proper prefix within its physical collar to
its genuine radial representative with the outside endpoint literally fixed. -/
theorem actual_collar_prefix_slide {C D N : Set ℂ} (A : PhysicalLowerCollar C D N)
    (b : C(I,ℂ)) (hb : LeftProper D b) (hN : ∀ t,b t∈N) :
    ∃ H : C(I×I,ℂ),(∀ t,H (0,t)=b t) ∧
      (∀ t,H (1,t)=radialPoint A ⟨b 1,hN 1⟩ t) ∧
      (∀ s,H (s,1)=b 1) ∧ ∀ s,LeftProper D (fun t=>H (s,t)) := by
  let c : C(I,Collar) := ⟨fun t=>A.coord.symm ⟨b t,hN t⟩,A.coord.symm.continuous.comp (b.continuous.subtype_mk _)⟩
  have hcB (t : I) : A.emb (c t)=b t := congrArg Subtype.val (A.coord.apply_symm_apply ⟨b t,hN t⟩)
  have hcp : Prefix c := by
    refine ⟨(A.boundary _).1 (by change A.emb (c 0)∈D;rw [hcB];exact hb.1),?_⟩
    intro t ht
    apply lt_of_le_of_ne (c t).2.property.1
    intro he
    have h0 : (c t).2=0 := Subtype.ext he.symm
    have hBad : A.emb (c t)∈D := (A.boundary _).2 h0
    rw [hcB] at hBad
    exact hb.2 t (fun h=>by rw [h] at ht;norm_num at ht) hBad
  let p : PrefixPath := ⟨c,hcp⟩
  obtain ⟨G,hG0,hG1,hGEnd,hG⟩ := prefix_slide_to_radial p
  let H := A.emb.comp G
  refine ⟨H,fun t=>?_,fun t=>?_,fun s=>?_,fun s=>?_⟩
  · change A.emb (G (0,t))=b t
    rw [hG0];exact hcB _
  · change A.emb (G (1,t))=radialPoint A ⟨b 1,hN 1⟩ t
    rw [hG1,PhysicalLowerCollar.radialPrefix_eq_radialAt]
    rfl
  · change A.emb (G (s,1))=b 1
    rw [hGEnd];exact hcB _
  · refine ⟨(A.boundary _).2 (hG s).start,fun t ht he=>?_⟩
    have htp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (fun h=>ht (Subtype.ext h.symm))
    have hp := (hG s).pos t htp
    have h0 := congrArg Subtype.val ((A.boundary _).1 he)
    exact (ne_of_gt hp) h0

/-- A continuously moving middle path in the universal plane with four
exact prescribed boundary paths. This affine formula never needs the
physical projected domain to be convex. -/
def mix (s : I) (a b : ℂ) : ℂ := (1-(s:ℝ):ℂ)*a+(s:ℝ)*b

def middleFill (a b p q : C(I,ℂ)) : C(I×I,ℂ) :=
  ⟨fun z=>mix z.1 (a z.2) (b z.2)+
    (1-(z.2:ℝ):ℂ)*(p z.1-mix z.1 (a 0) (b 0))+
    (z.2:ℝ)*(q z.1-mix z.1 (a 1) (b 1)),by unfold mix;fun_prop⟩

theorem middleFill_left (a b p q : C(I,ℂ)) (s : I) : middleFill a b p q (s,0)=p s := by
  change mix s (a 0) (b 0)+(1-(0:ℝ):ℂ)*(p s-mix s (a 0) (b 0))+(0:ℝ)*(q s-mix s (a 1) (b 1))=p s
  simp

theorem middleFill_right (a b p q : C(I,ℂ)) (s : I) : middleFill a b p q (s,1)=q s := by
  change mix s (a 1) (b 1)+(1-(1:ℝ):ℂ)*(p s-mix s (a 0) (b 0))+(1:ℝ)*(q s-mix s (a 1) (b 1))=q s
  simp

theorem middleFill_zero (a b p q : C(I,ℂ)) (hp : p 0=a 0) (hq : q 0=a 1) (t : I) : middleFill a b p q (0,t)=a t := by
  change mix 0 (a t) (b t)+(1-(t:ℝ):ℂ)*(p 0-mix 0 (a 0) (b 0))+(t:ℝ)*(q 0-mix 0 (a 1) (b 1))=a t
  simp [mix,hp,hq]

theorem middleFill_one (a b p q : C(I,ℂ)) (hp : p 1=b 0) (hq : q 1=b 1) (t : I) : middleFill a b p q (1,t)=b t := by
  change mix 1 (a t) (b t)+(1-(t:ℝ):ℂ)*(p 1-mix 1 (a 0) (b 0))+(t:ℝ)*(q 1-mix 1 (a 1) (b 1))=b t
  simp [mix,hp,hq]

end
end GeneralMultibrot.PrimitiveCollarMiddleHomotopy
