/-
Private general-degree Multibrot. A genuine cross-surface map which
reflects based loop homotopy cannot turn a nontrivial same-flower return
into a peripheral translation. This is the needed topological interface
to AL §5.1.3 when the two ends of a nontrivial class are the same hole.
-/
module
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Filter Topology Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S isOpen_S)
open CanonicalStripAutomorphism (convex_S)

/-- The exact based-homotopy reflection argument for actual covers.
Only the lifted target space must be simply connected; the source must
be path connected. The lift need not be globally injective, but it is
injective on every actual source covering fiber. -/
theorem actual_lift_fiber_injective {E X E' Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E'] [TopologicalSpace Y]
    [PathConnectedSpace E] [SimplyConnectedSpace E']
    {p : E→X} (cov : IsCoveringMap p)
    {q : E'→Y} (hq : Continuous q)
    {j : X→Y} (hj : Continuous j)
    {T : E→E'} (hT : Continuous T)
    (hSquare : ∀ x,q (T x)=j (p x))
    (hReflect : ∀ x : X,∀ α β : Path x x,
      (α.map hj).Homotopic (β.map hj)→α.Homotopic β)
    {u v : E} (hpuv : p u=p v) (hTuv : T u=T v) : u=v := by
  let α : Path u u := Path.refl u
  let β : Path u v := PathConnectedSpace.somePath u v
  let a : Path (p u) (p u) := α.map cov.continuous
  let b : Path (p u) (p u) := (β.map cov.continuous).cast rfl hpuv
  let A : Path (T u) (T u) := α.map hT
  let B : Path (T u) (T u) := (β.map hT).cast rfl hTuv
  have ea : (a.map hj)=(A.map hq).cast (hSquare u).symm (hSquare u).symm := by
    ext t
    exact (hSquare (α t)).symm
  have eb : (b.map hj)=(B.map hq).cast (hSquare u).symm (hSquare u).symm := by
    ext t
    exact (hSquare (β t)).symm
  have hm : (a.map hj).Homotopic (b.map hj) := by
    rw [ea,eb]
    exact ((SimplyConnectedSpace.paths_homotopic A B).map ⟨q,hq⟩).pathCast
      (hSquare u).symm (hSquare u).symm
  have hr := hReflect _ a b hm
  have hL₀ : cov.liftPath a.toContinuousMap u a.source=α.toContinuousMap := by
    symm
    exact (cov.eq_liftPath_iff' _).mpr ⟨rfl,α.source⟩
  have hL₁ : cov.liftPath b.toContinuousMap u b.source=β.toContinuousMap := by
    symm
    exact (cov.eq_liftPath_iff' _).mpr ⟨rfl,β.source⟩
  have he := cov.liftPath_apply_one_eq_of_homotopicRel hr u a.source b.source
  change (cov.liftPath a.toContinuousMap u a.source) 1=(cov.liftPath b.toContinuousMap u b.source) 1 at he
  rw [hL₀,hL₁] at he
  exact α.target.symm.trans (he.trans β.target)

lemma EndTransport.int_period {P Q J : ℂ→ℂ} {h h' : ℝ}
    (E : EndTransport P Q J h h') {z : ℂ} (hz : z∈S h) (n : ℤ) :
    E.T (z+n)=E.T z+n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have he := E.per (z+n) (CanonicalIdeal.add_mem hz n)
      push_cast at he ih ⊢
      rw [show z+(n+1:ℂ)=(z+n)+1 by ring,he,ih]
      ring
  | pred n ih =>
      have he := E.per (z+(-n-1:ℤ)) (CanonicalIdeal.add_mem hz (-n-1))
      push_cast at he ih ⊢
      rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring] at he
      rw [ih] at he
      linear_combination -he

/-- For actual universal-strip projections, a based-homotopy-injective
surface map gives fiberwise injectivity of the actual end transport.
The cover is the actual source restriction (not just an AF schema). -/
theorem actual_end_transport_fiber_injective {X Y : Set ℂ}
    {P Q J : ℂ→ℂ} {h h' : ℝ}
    (hh : 0<h) (hh' : 0<h') (E : EndTransport P Q J h h')
    (Pm : MapsTo P (S h) X) (Pc : IsCoveringMap Pm.restrict)
    (Qm : MapsTo Q (S h') Y) (Qc : ContinuousOn Q (S h'))
    (Jm : MapsTo J X Y) (Jc : ContinuousOn J X)
    (hReflect : ∀ (hJ : Continuous Jm.restrict) (x : X) (α β : Path x x),
      (α.map hJ).Homotopic (β.map hJ)→α.Homotopic β)
    {z w : ℂ} (hz : z∈S h) (hw : w∈S h)
    (hP : P z=P w) (hT : E.T z=E.T w) : z=w := by
  letI : ContractibleSpace (S h) := (convex_S h).contractibleSpace
    ⟨(h/2:ℝ)*I,by change 0<((h/2:ℝ)*I:ℂ).im ∧ ((h/2:ℝ)*I:ℂ).im<h;simp [hh]⟩
  letI : ContractibleSpace (S h') := (convex_S h').contractibleSpace
    ⟨(h'/2:ℝ)*I,by change 0<((h'/2:ℝ)*I:ℂ).im ∧ ((h'/2:ℝ)*I:ℂ).im<h';simp [hh']⟩
  let j : X→Y := Jm.restrict
  let q : S h'→Y := Qm.restrict
  let T : S h→S h' := E.m.restrict
  have hj : Continuous j := (continuousOn_iff_continuous_restrict.mp Jc).subtype_mk _
  have hq : Continuous q := (continuousOn_iff_continuous_restrict.mp Qc).subtype_mk _
  have ht : Continuous T := (continuousOn_iff_continuous_restrict.mp E.d.continuousOn).subtype_mk _
  have hR : ∀ x : X,∀ α β : Path x x,(α.map hj).Homotopic (β.map hj)→α.Homotopic β := by
    intro x α β he
    exact hReflect hj x α β he
  have e := actual_lift_fiber_injective Pc hq hj ht
    (fun x=>Subtype.ext (E.c x x.2)) hR (u:=⟨z,hz⟩) (v:=⟨w,hw⟩) (Subtype.ext hP) (Subtype.ext hT)
  exact congrArg Subtype.val e

/-- If the original same-flower deck lift is not peripheral, its
transport cannot be a translation when the actual end lift is injective
on the source fibers. This handles nontrivial returning classes left
outside the distinct-flower case. -/
theorem actual_no_return_collapse {X : Set ℂ} {N : Filter ℂ} {P Q J A A' B : ℂ→ℂ}
    {h h' : ℝ} (U : AF X N P h) (hh' : 0<h')
    (E : EndTransport P Q J h h') (L : Lift P P h h A A') (hN : Nt h h A)
    (hsquare : ∀ z∈S h,B (E.T z)=E.T (A z))
    (hfiber : ∀ z∈S h,∀ w∈S h,P z=P w→E.T z=E.T w→z=w) :
    ¬∃ n : ℤ,∀ y∈S h',B y=y+n := by
  rintro ⟨n,hn⟩
  let z : ℂ := (h/4:ℝ)*I
  have hz : z∈S (h/2) := by
    have hh := U.h_pos
    change 0<z.im ∧ z.im<h/2
    simp [z]
    constructor <;> linarith
  have hz' : z∈S h := half_sub U.h_pos hz
  have he : E.T (A z)=E.T (z+n) := by
    rw [←hsquare z hz',hn _ (E.m hz'),E.int_period hz' n]
  have hp : P (A z)=P (z+n) := (L.c z hz').trans (U.per hz' n).symm
  have hA := hfiber _ (L.m hz') _ (CanonicalIdeal.add_mem hz' n) hp he
  exact hN z hz (by rw [hA]; exact CanonicalIdeal.add_mem hz n)

end GeneralMultibrot.CanonicalIdeal
