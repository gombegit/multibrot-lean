/-
SPDX-License-Identifier: Apache-2.0.
Global exterior-to-collar comparison for primitive marked geometry.
The collar-prefix slide and open strip homotopy are degree-independent.
Actual collar/exterior charts and their compatibility may remain explicit
geometric inputs; no general local connectedness assumption enters.
-/
module

public import GeneralMultibrot.PrimitiveAccessGeometry
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Piecewise
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology Function Metric
open GeneralMultibrot.PrimitiveAccessGeometry
open scoped Classical

namespace GeneralMultibrot.PrimitiveExteriorAccess

noncomputable section

/-! ## The actual lower collar prefix, with its tail untouched -/

/-- A collar prefix starts on the inner boundary and thereafter stays
strictly outside it. It need not avoid the regulated radial cuts, and
its last point need not be on the outer boundary. -/
structure Prefix (γ : unitInterval → Collar) : Prop where
  start : (γ 0).2 = 0
  pos : ∀ t : unitInterval, 0 < (t:ℝ) → 0 < ((γ t).2:ℝ)

structure PrefixPath where
  path : C(unitInterval,Collar)
  proper : Prefix path

/-- A proper prefix homotopy fixes the final point and permits the
initial endpoint to slide along the entire inner boundary. Interior
crosscuts are NOT obstacles here: this is the homotopy in the complement
of the disk, used to replace a prefix that previously met the hull. -/
def PrefixHomotopic (γ δ : PrefixPath) : Prop :=
  ∃ H : C(unitInterval × unitInterval,Collar),
    (∀ t, H (0,t) = γ.path t) ∧ (∀ t, H (1,t) = δ.path t) ∧
    (∀ s : unitInterval, H (s,1) = γ.path 1) ∧
    (∀ s : unitInterval, Prefix (fun t => H (s,t)))

/-- Radial path from the inner boundary directly to any positive-height
point of the actual collar. -/
def radialPrefix (y : Collar) (hy : 0 < (y.2:ℝ)) : PrefixPath := by
  let r : unitInterval → ℝ := fun t => (t:ℝ)*(y.2:ℝ)
  have hr : ∀ t, r t ∈ unitInterval := by
    intro t
    exact ⟨mul_nonneg (unitInterval.nonneg t) (unitInterval.nonneg y.2),
      (mul_le_of_le_one_left (unitInterval.nonneg y.2) (unitInterval.le_one t)).trans
      (unitInterval.le_one y.2)⟩
  let path : C(unitInterval,Collar) :=
    ⟨fun t => (y.1,⟨r t,hr t⟩),continuous_const.prodMk
      ((continuous_subtype_val.mul continuous_const).subtype_mk _)⟩
  refine ⟨path,?_⟩
  constructor
  · apply Subtype.ext
    simp [path,r]
  · intro t ht
    exact mul_pos ht hy

theorem radialPrefix_end (y : Collar) (hy : 0 < (y.2:ℝ)) :
    (radialPrefix y hy).path 1 = y := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1:ℝ)*(y.2:ℝ) = y.2
    simp

/-- The endpoint of a proper prefix has positive height. -/
theorem PrefixPath.end_pos (γ : PrefixPath) :
    0 < ((γ.path 1).2:ℝ) := γ.proper.pos 1 zero_lt_one

/-- Sliding the lower prefix to the radial prefix at its own endpoint,
with the endpoint fixed. The angular coordinate is obtained from the
old path at the advanced time (1-s)t+s; no angular continuity at a seam
or winding hypothesis is necessary. The initial boundary point slides,
and radial interpolation remains positive for every t>0. -/
theorem prefix_slide_to_radial (γ : PrefixPath) :
    PrefixHomotopic γ (radialPrefix (γ.path 1) γ.end_pos) := by
  let T : unitInterval × unitInterval → unitInterval := fun u =>
    ⟨Crossing.mix u.1 (u.2:ℝ) 1,
      Crossing.mix_mem_convex (convex_Icc _ _) u.2.property unitInterval.one_mem u.1⟩
  let r : unitInterval × unitInterval → ℝ := fun u =>
    Crossing.mix u.1 ((γ.path u.2).2:ℝ) ((u.2:ℝ)*((γ.path 1).2:ℝ))
  have hr : ∀ u, r u ∈ unitInterval := by
    intro u
    have hlast : (u.2:ℝ)*((γ.path 1).2:ℝ) ∈ unitInterval :=
      unitInterval.mul_mem u.2.property (γ.path 1).2.property
    exact Crossing.mix_mem_convex (convex_Icc _ _) (γ.path u.2).2.property hlast u.1
  let K : unitInterval × unitInterval → Collar := fun u => ((γ.path (T u)).1,⟨r u,hr u⟩)
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    unfold Crossing.mix
    fun_prop
  have hrad : Continuous r := by
    dsimp [r,Crossing.mix]
    fun_prop
  have hK : Continuous K :=
    (continuous_fst.comp (γ.path.continuous.comp hT)).prodMk (hrad.subtype_mk _)
  refine ⟨⟨K,hK⟩,?_,?_,?_,?_⟩
  · intro t
    have htime : T (0,t) = t := Subtype.ext (by simp [T,Crossing.mix])
    apply Prod.ext
    · change (γ.path (T (0,t))).1 = (γ.path t).1
      rw [htime]
    · apply Subtype.ext
      simp [K,r,Crossing.mix]
  · intro t
    have htime : T (1,t) = 1 := Subtype.ext (by simp [T,Crossing.mix])
    apply Prod.ext
    · change (γ.path (T (1,t))).1 = (γ.path 1).1
      rw [htime]
    · apply Subtype.ext
      simp [K,r,Crossing.mix,radialPrefix]
  · intro s
    have htime : T (s,1) = 1 := Subtype.ext (by simp [T,Crossing.mix])
    apply Prod.ext
    · change (γ.path (T (s,1))).1 = (γ.path 1).1
      rw [htime]
    · apply Subtype.ext
      change r (s,1) = ((γ.path 1).2:ℝ)
      simp [r,Crossing.mix]
      ring
  · intro s
    constructor
    · apply Subtype.ext
      change r (s,0) = (0:ℝ)
      simp [r,Crossing.mix,γ.proper.start]
    · intro t ht
      change 0 < r (s,t)
      have hpos := γ.proper.pos t ht
      have hlast := mul_pos ht γ.end_pos
      exact Crossing.mix_mem_convex (convex_Ioi 0) hpos hlast s

/-- If the last point after the last contact with the hull lies inside a
genuine sector, the radial replacement avoids every marked crosscut.
The old prefix is permitted to meet cuts; the proper homotopy only
requires the original disk avoidance and endpoint conditions. -/
theorem prefix_replacement_avoids_marked_hull {b : ℕ} (M : Marking b)
    (γ : PrefixPath) (j : Fin b) (hy : γ.path 1 ∈ M.sector j) :
    ∃ δ : PrefixPath, PrefixHomotopic γ δ ∧
      δ.path 1 = γ.path 1 ∧ ∀ t, δ.path t ∉ M.crosscuts := by
  refine ⟨radialPrefix (γ.path 1) γ.end_pos,
    prefix_slide_to_radial γ,radialPrefix_end _ _,?_⟩
  intro t ht
  exact M.angularSector_avoids_marks hy.1 ht.1


/-- Rescaled first half of a path parameter, clamped after the join. -/
def firstHalf (t : unitInterval) : unitInterval :=
  ⟨min (2*(t:ℝ)) 1,⟨le_min (mul_nonneg (by norm_num) (unitInterval.nonneg t)) zero_le_one,min_le_right _ _⟩⟩

/-- Rescaled second half, clamped before the join. -/
def secondHalf (t : unitInterval) : unitInterval :=
  ⟨max (2*(t:ℝ)-1) 0,⟨le_max_right _ _,max_le (by linarith [unitInterval.le_one t]) zero_le_one⟩⟩

@[fun_prop] theorem continuous_firstHalf : Continuous firstHalf :=
  ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

@[fun_prop] theorem continuous_secondHalf : Continuous secondHalf :=
  (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const).subtype_mk _

theorem firstHalf_mid {t : unitInterval} (ht : (t:ℝ)=1/2) : firstHalf t = 1 := by
  apply Subtype.ext
  change min (2*(t:ℝ)) 1 = 1
  rw [ht]
  norm_num

theorem secondHalf_mid {t : unitInterval} (ht : (t:ℝ)=1/2) : secondHalf t = 0 := by
  apply Subtype.ext
  change max (2*(t:ℝ)-1) 0 = 0
  rw [ht]
  norm_num

/-- Glue a moving prefix to an unchanged tail in the actual ambient
topological space. The sole gluing hypothesis is equality at the
joining endpoint for every homotopy parameter. -/
def gluePrefixHomotopy {X : Type*} [TopologicalSpace X]
    (K : C(unitInterval × unitInterval,X)) (tail : C(unitInterval,X))
    (hjoin : ∀ s, K (s,1) = tail 0) : C(unitInterval × unitInterval,X) :=
  ⟨fun u => if (u.2:ℝ) ≤ 1/2 then K (u.1,firstHalf u.2) else tail (secondHalf u.2),
    Continuous.if_le
      (K.continuous.comp (continuous_fst.prodMk (continuous_firstHalf.comp continuous_snd)))
      (tail.continuous.comp (continuous_secondHalf.comp continuous_snd))
      (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun u hu => by rw [firstHalf_mid hu,secondHalf_mid hu,hjoin])⟩

theorem gluePrefixHomotopy_left {X : Type*} [TopologicalSpace X]
    (K : C(unitInterval × unitInterval,X)) (tail : C(unitInterval,X))
    (hj : ∀ s, K (s,1) = tail 0) (s t : unitInterval) (ht : (t:ℝ) ≤ 1/2) :
    gluePrefixHomotopy K tail hj (s,t) = K (s,firstHalf t) := by
  change (if (t:ℝ) ≤ 1/2 then K (s,firstHalf t) else tail (secondHalf t)) = _
  rw [ite_eq_left ht]

theorem gluePrefixHomotopy_right {X : Type*} [TopologicalSpace X]
    (K : C(unitInterval × unitInterval,X)) (tail : C(unitInterval,X))
    (hj : ∀ s, K (s,1) = tail 0) (s t : unitInterval) (ht : 1/2 ≤ (t:ℝ)) :
    gluePrefixHomotopy K tail hj (s,t) = tail (secondHalf t) := by
  rcases eq_or_lt_of_le ht with he | hl
  · rw [gluePrefixHomotopy_left K tail hj s t he.symm.le,firstHalf_mid he.symm,
      secondHalf_mid he.symm,hj]
  · change (if (t:ℝ) ≤ 1/2 then K (s,firstHalf t) else tail (secondHalf t)) = _
    rw [ite_eq_right (not_le.mpr hl)]

/-- Actual physical prefix replacement with the entire tail kept
literally unchanged. The map emb carries the model collar into the
ambient space, with its inner edge in D and positive heights outside D.
The final prefix/tail lie in the chosen marked access outside T
except for the initial boundary and final endpoint at infinity. -/
theorem physical_prefix_replace_with_fixed_tail
    {X : Type*} [TopologicalSpace X] {b : ℕ} (M : Marking b)
    (D T : Set X) (emb : C(Collar,X)) (γ : PrefixPath) (j : Fin b)
    (hy : γ.path 1 ∈ M.sector j)
    (hinner : ∀ y : Collar, y.2 = 0 → emb y ∈ D)
    (hout : ∀ y : Collar, 0 < (y.2:ℝ) → emb y ∉ D)
    (hsector : ∀ y ∈ M.sector j, 0 < (y.2:ℝ) → emb y ∉ T)
    (tail : C(unitInterval,X)) (hjoin : emb (γ.path 1) = tail 0)
    (htailD : ∀ t : unitInterval, (t:ℝ) < 1 → tail t ∉ D)
    (htailT : ∀ t : unitInterval, (t:ℝ) < 1 → tail t ∉ T) :
    ∃ K : C(unitInterval × unitInterval,X),
      (∀ t : unitInterval, (t:ℝ) ≤ 1/2 → K (0,t) = emb (γ.path (firstHalf t))) ∧
      (∀ t : unitInterval, (t:ℝ) ≤ 1/2 → K (1,t) = emb ((radialPrefix (γ.path 1) γ.end_pos).path (firstHalf t))) ∧
      (∀ s t : unitInterval, 1/2 ≤ (t:ℝ) → K (s,t) = tail (secondHalf t)) ∧
      (∀ s, K (s,0) ∈ D) ∧
      (∀ s t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 → K (s,t) ∉ D) ∧
      (∀ t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 → K (1,t) ∉ T) := by
  obtain ⟨K,hK0,hK1,hKend,hKprop⟩ := prefix_slide_to_radial γ
  let K' : C(unitInterval × unitInterval,X) := ⟨fun u=>emb (K u),emb.continuous.comp K.continuous⟩
  have hj : ∀ s, K' (s,1) = tail 0 := by intro s; change emb (K (s,1)) = tail 0; rw [hKend s,hjoin]
  let H := gluePrefixHomotopy K' tail hj
  have hFirst0 : firstHalf 0 = 0 := Subtype.ext (by simp [firstHalf])
  have hFirstPos : ∀ t : unitInterval, 0 < (t:ℝ) → 0 < (firstHalf t:ℝ) := by
    intro t ht
    change 0 < min (2*(t:ℝ)) 1
    exact lt_min (mul_pos (by norm_num) ht) one_pos
  have hSecondLt : ∀ t : unitInterval, (t:ℝ) < 1 → (secondHalf t:ℝ) < 1 := by
    intro t ht
    change max (2*(t:ℝ)-1) 0 < 1
    exact max_lt (by linarith) one_pos
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [gluePrefixHomotopy_left K' tail hj 0 t ht]
    change emb (K (0,firstHalf t)) = _
    rw [hK0]
  · intro t ht
    rw [gluePrefixHomotopy_left K' tail hj 1 t ht]
    change emb (K (1,firstHalf t)) = _
    rw [hK1]
  · exact gluePrefixHomotopy_right K' tail hj
  · intro s
    rw [gluePrefixHomotopy_left K' tail hj s 0 (by norm_num),hFirst0]
    exact hinner _ (hKprop s).start
  · intro s t ht ht'
    by_cases h : (t:ℝ) ≤ 1/2
    · rw [gluePrefixHomotopy_left K' tail hj s t h]
      exact hout _ ((hKprop s).pos (firstHalf t) (hFirstPos t ht))
    · rw [gluePrefixHomotopy_right K' tail hj s t (le_of_lt (lt_of_not_ge h))]
      exact htailD _ (hSecondLt t ht')
  · intro t ht ht'
    by_cases h : (t:ℝ) ≤ 1/2
    · rw [gluePrefixHomotopy_left K' tail hj 1 t h]
      change emb (K (1,firstHalf t)) ∉ T
      rw [hK1]
      apply hsector
      · exact ⟨hy.1,mem_univ _⟩
      · exact (radialPrefix (γ.path 1) γ.end_pos).proper.pos _ (hFirstPos t ht)
    · rw [gluePrefixHomotopy_right K' tail hj 1 t (le_of_lt (lt_of_not_ge h))]
      exact htailT _ (hSecondLt t ht')


/-! ## Global exterior interpolation, including nonunique landing angles -/

/-- A vertical arc in the actual plane, starting in a disk-set D and
escaping to infinity. -/
structure VerticalArc (D : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Ico 0 1)
  start : γ 0 ∈ D
  avoid : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∉ D
  top : ∀ R : ℝ, ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) 1, 1-t < δ → R < ‖γ t‖

/-- Actual open-time proper homotopy, uniformly approaching the
specified lower set C and infinity. It does not incorrectly assume
that each interpolated path already has a single lower landing point. -/
structure OpenExteriorHomotopy (D C : Set ℂ) (K : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn K (Icc 0 1 ×ˢ Ioo 0 1)
  avoid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, K (s,t) ∉ D
  lower : ∀ O : Set ℂ, IsOpen O → C ⊆ O →
    ∃ δ>0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, t<δ → K (s,t) ∈ O
  top : ∀ R : ℝ, ∃ δ>0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
    1-t<δ → R<‖K (s,t)‖

/-- A genuine periodic exterior-strip coordinate, with height ≥0 and
period 1 in the angular direction. The chart is continuous at the lower
boundary, maps strictly positive heights outside the actual hull T,
and its upper escape bound is uniform in angle. Existence for a chosen
physical regulated hull is a separate geometric input. -/
structure ExteriorStrip (T : Set ℂ) (Ψ : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn Ψ (Ici 0 ×ˢ univ)
  period : ∀ (x θ : ℝ) (n : ℤ), Ψ (x,θ+n) = Ψ (x,θ)
  out : ∀ x θ : ℝ, 0<x → Ψ (x,θ) ∉ T
  boundary : ∀ θ : ℝ, Ψ (0,θ) ∈ T
  top : ∀ R : ℝ, ∃ B : ℝ, ∀ x θ : ℝ, B<x → R<‖Ψ (x,θ)‖

def boundaryAngles (Ψ : ℝ × ℝ → ℂ) (C : Set ℂ) : Set ℝ :=
  {θ | Ψ (0,θ) ∈ C}

namespace ExteriorStrip
variable {T : Set ℂ} {Ψ : ℝ × ℝ → ℂ} (E : ExteriorStrip T Ψ)
include E

theorem boundary_continuous : Continuous (fun θ : ℝ => Ψ (0,θ)) :=
  E.cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨le_rfl,mem_univ _⟩)

theorem absolute_height_continuous : Continuous (fun q : ℝ × ℝ => Ψ (|q.1|,q.2)) :=
  E.cont.comp_continuous (continuous_abs.comp continuous_fst |>.prodMk continuous_snd)
    (fun q => ⟨abs_nonneg q.1,mem_univ _⟩)

theorem boundaryAngles_closed {C : Set ℂ} (hC : IsClosed C) :
    IsClosed (boundaryAngles Ψ C) := hC.preimage E.boundary_continuous

theorem boundaryAngles_period {C : Set ℂ} (θ : ℝ) (n : ℤ) :
    θ+n ∈ boundaryAngles Ψ C ↔ θ ∈ boundaryAngles Ψ C := by
  change Ψ (0,θ+n) ∈ C ↔ Ψ (0,θ) ∈ C
  rw [E.period]

/-- Actual tube of positive heights near a compact boundary angular
interval mapped into an open neighborhood. -/
theorem boundary_tube {O : Set ℂ} (hO : IsOpen O) {α β : ℝ}
    (h : ∀ θ ∈ Icc α β, Ψ (0,θ) ∈ O) :
    ∃ η>0, ∀ x ∈ Ico 0 η, ∀ θ ∈ Icc α β, Ψ (x,θ) ∈ O := by
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:ℝ))) (isCompact_Icc (a:=α) (b:=β))
    (hO.preimage E.absolute_height_continuous)
    (by rintro ⟨x,θ⟩ ⟨hx,hθ⟩; obtain rfl := mem_singleton_iff.mp hx; simpa using h θ hθ)
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.1 hu 0 (h₁ rfl)
  refine ⟨η,hη,fun x hx θ hθ => ?_⟩
  have hmap := h₃ (show (x,θ) ∈ u ×ˢ v from ⟨hball (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; exact hx.2),h₂ hθ⟩)
  simpa [abs_of_nonneg hx.1] using hmap

end ExteriorStrip

/-- Left gap bracketing of a boundary angular component. Adapted
from Kurik (Apache-2.0), MLC/KahnTreeB.gapL, commitment 1927e00ddc59.
It uses local openness around a whole closed connected interval in S,
not a single limiting landing angle. -/
theorem angular_gap_left {S Q : Set ℝ} {θ₀ : ℝ} (hS : IsClosed S) (hQ : IsOpen Q)
    (h0 : θ₀ ∈ S) (h : ∀ θ ≤ θ₀, Icc θ θ₀ ⊆ S → θ ∈ Q)
    (h1 : ∃ θ ∉ S, θ < θ₀) :
    ∃ α ∉ S, α < θ₀ ∧ Icc α θ₀ ⊆ Q := by
  set A := {θ | θ ∉ S ∧ θ < θ₀}
  have hA : A.Nonempty := by obtain ⟨θ,h2,h3⟩ := h1; exact ⟨θ,h2,h3⟩
  have hB : BddAbove A := ⟨θ₀,fun θ hθ => hθ.2.le⟩
  set α := sSup A
  have h2 : α ≤ θ₀ := csSup_le hA fun θ hθ => hθ.2.le
  have h3 : ∀ θ, α<θ → θ≤θ₀ → θ∈S := fun θ h4 h5 => by
    rcases h5.eq_or_lt with h6|h6
    · rwa [h6]
    · by_contra h7; exact absurd (le_csSup hB (show θ∈A from ⟨h7,h6⟩)) (not_le.2 h4)
  have h4 : α∈S := by
    rcases h2.eq_or_lt with h5|h5
    · rwa [h5]
    · have h6 : α∈closure (Ioo α θ₀) := by rw [closure_Ioo h5.ne]; exact ⟨le_rfl,h2⟩
      exact closure_minimal (s:=Ioo α θ₀) (fun θ hθ => h3 θ hθ.1 hθ.2.le) hS h6
  have h5 : ∀ θ ∈ Icc α θ₀, θ∈S := fun θ hθ => by
    rcases hθ.1.eq_or_lt with h6|h6
    · rwa [← h6]
    · exact h3 θ h6 hθ.2
  obtain ⟨ε,h6,h7⟩ := Metric.isOpen_iff.1 hQ α (h α h2 h5)
  obtain ⟨β,h8,h9⟩ := exists_lt_of_lt_csSup hA (show α-ε<sSup A by change α-ε<α; linarith)
  refine ⟨β,h8.1,h8.2,fun θ hθ => ?_⟩
  rcases le_total α θ with h10|h10
  · exact h θ hθ.2 fun x hx => h5 x ⟨h10.trans hx.1,hx.2⟩
  · refine h7 ?_
    rw [mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith [hθ.1]

/-- Right-hand version of angular_gap_left. -/
theorem angular_gap_right {S Q : Set ℝ} {θ₀ : ℝ} (hS : IsClosed S) (hQ : IsOpen Q)
    (h0 : θ₀ ∈ S) (h : ∀ θ, θ₀≤θ → Icc θ₀ θ ⊆ S → θ∈Q)
    (h1 : ∃ θ ∉ S, θ₀<θ) :
    ∃ α ∉ S, θ₀<α ∧ Icc θ₀ α⊆Q := by
  obtain ⟨α,a1,a2,a3⟩ := angular_gap_left (S:=Neg.neg ⁻¹' S) (Q:=Neg.neg ⁻¹' Q)
    (θ₀ := -θ₀) (hS.preimage continuous_neg) (hQ.preimage continuous_neg) (by simpa using h0)
    (fun θ hθ hθ' => h (-θ) (by linarith) fun x hx => by
      have := hθ' (show -x∈Icc θ (-θ₀) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      simpa using this)
    (by obtain ⟨θ,h2,h3⟩ := h1; exact ⟨-θ,by simpa using h2,by linarith⟩)
  exact ⟨-α,a1,by linarith,fun θ hθ => by
    have := a3 (show -θ∈Icc α (-θ₀) from ⟨by linarith [hθ.2],by linarith [hθ.1]⟩)
    simpa using this⟩

/-- Both neighboring angular gaps exist because the set is periodic,
closed and misses at least one angle. A compact bracket around its
component maps into an arbitrary open neighborhood of C, also at small
positive heights. -/
theorem ExteriorStrip.component_bracket {T C : Set ℂ} {Ψ : ℝ × ℝ → ℂ}
    (E : ExteriorStrip T Ψ) (hC : IsClosed C) {θ₀ : ℝ}
    (h0 : θ₀∈boundaryAngles Ψ C) (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    {O : Set ℂ} (hO : IsOpen O) (hCO : C⊆O) :
    ∃ α∉boundaryAngles Ψ C, ∃ β∉boundaryAngles Ψ C,
      α<θ₀ ∧ θ₀<β ∧ ∃ η>0, ∀ x∈Ico 0 η, ∀ θ∈Icc α β, Ψ (x,θ)∈O := by
  obtain ⟨θ₁,hθ₁⟩ := hne
  let n : ℤ := ⌊θ₀-θ₁⌋
  have hn₁ : θ₁+(n:ℝ) ≤ θ₀ := by
    have h := Int.floor_le (θ₀-θ₁)
    dsimp [n]; linarith
  have hn₂ : θ₀< θ₁+((n+1:ℤ):ℝ) := by
    have h := Int.lt_floor_add_one (θ₀-θ₁)
    dsimp [n]; push_cast; linarith
  have hgap₁ := (E.boundaryAngles_period (C:=C) θ₁ n).not.mpr hθ₁
  have hgap₂ := (E.boundaryAngles_period (C:=C) θ₁ (n+1)).not.mpr hθ₁
  have hstrict₁ : θ₁+(n:ℝ)<θ₀ := by
    apply lt_of_le_of_ne hn₁
    intro h
    exact hgap₁ (h.symm ▸ h0)
  have hQ : IsOpen {θ : ℝ | Ψ (0,θ)∈O} := hO.preimage E.boundary_continuous
  have hSQ : boundaryAngles Ψ C ⊆ {θ : ℝ | Ψ (0,θ)∈O} := fun _ h => hCO h
  obtain ⟨α,a1,a2,a3⟩ := angular_gap_left (E.boundaryAngles_closed hC) hQ h0
    (fun θ hθ hs => hSQ (hs ⟨le_rfl,hθ⟩)) ⟨_,hgap₁,hstrict₁⟩
  obtain ⟨β,b1,b2,b3⟩ := angular_gap_right (E.boundaryAngles_closed hC) hQ h0
    (fun θ hθ hs => hSQ (hs ⟨hθ,le_rfl⟩)) ⟨_,hgap₂,hn₂⟩
  refine ⟨α,a1,β,b1,a2,b2,E.boundary_tube hO ?_⟩
  intro θ hθ
  rcases le_total θ θ₀ with h|h
  · exact a3 ⟨hθ.1,h⟩
  · exact b3 ⟨h,hθ.2⟩

/-- The real angular coordinate is trapped on the appropriate side
of every off-component angle near the lower endpoint, without assuming
it converges to a single point. -/
def SidedLanding (S : Set ℝ) (y : ℝ → ℝ) (θ₀ : ℝ) : Prop :=
  ∀ θ ∉ S, (θ₀<θ → ∀ᶠ t in 𝓝[>] (0:ℝ), y t<θ) ∧
    (θ<θ₀ → ∀ᶠ t in 𝓝[>] (0:ℝ), θ<y t)

/-- Actual logarithmic coordinates of a vertical access, allowing an
entire angular component at its lower landing. -/
structure LiftedAccess (Ψ : ℝ × ℝ → ℂ) (C : Set ℂ)
    (γ : ℝ → ℂ) (x y : ℝ → ℝ) (θ₀ : ℝ) : Prop where
  x_cont : ContinuousOn x (Ioo 0 1)
  y_cont : ContinuousOn y (Ioo 0 1)
  pos : ∀ t∈Ioo (0:ℝ) 1, 0<x t
  eq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t) = γ t
  lower : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0)
  upper : ∀ B : ℝ, ∃ δ>0, ∀ t∈Ioo (0:ℝ) 1, 1-t<δ → B<x t
  landing : θ₀∈boundaryAngles Ψ C
  sided : SidedLanding (boundaryAngles Ψ C) y θ₀

/-- Actual physical exterior homotopy between logarithmic lifts approaching
the same angular component. Convex interpolation stays at positive height,
uniformly near the actual disk at the lower end and uniformly escaping at
the upper end, even when angles have no limit. Adapted from the general
method in KahnTreeB.Lf.hom with period normalized to 1. -/
theorem exterior_same_component_open_homotopy
    {T C D : Set ℂ} {Ψ : ℝ × ℝ → ℂ} (E : ExteriorStrip T Ψ)
    (hC : IsClosed C) (_hCD : C⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    {γ γ' : ℝ → ℂ} {x y x' y' : ℝ → ℝ} {θ₀ : ℝ}
    (h : LiftedAccess Ψ C γ x y θ₀) (h' : LiftedAccess Ψ C γ' x' y' θ₀) :
    ∃ K : ℝ×ℝ→ℂ, OpenExteriorHomotopy D C K ∧
      (∀ t∈Ioo (0:ℝ) 1, K (0,t)=γ t) ∧
      (∀ t∈Ioo (0:ℝ) 1, K (1,t)=γ' t) := by
  let mix (f g : ℝ→ℝ) (q : ℝ×ℝ) := (1-q.1)*f q.2+q.1*g q.2
  let K : ℝ×ℝ→ℂ := fun q => Ψ (mix x x' q,mix y y' q)
  have hc : ∀ {S : Set ℝ}, Convex ℝ S → ∀ s ∈ Icc (0:ℝ) 1, ∀ a b : ℝ,
      a∈S → b∈S → (1-s)*a+s*b∈S := by
    intro S hS s hs a b ha hb
    simpa [smul_eq_mul] using hS ha hb (sub_nonneg.mpr hs.2) hs.1 (by ring : 1-s+s=1)
  have hpos : ∀ s∈Icc (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) 1, 0<mix x x' (s,t) :=
    fun s hs t ht => hc (convex_Ioi 0) s hs _ _ (h.pos t ht) (h'.pos t ht)
  have hcontMix {f g : ℝ→ℝ} (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1)) :
      ContinuousOn (mix f g) (Icc 0 1 ×ˢ Ioo 0 1) := by
    have hm : MapsTo Prod.snd (Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (Ioo 0 1) := fun _ h => h.2
    exact ((continuousOn_const.sub continuousOn_fst).mul (hf.comp continuousOn_snd hm)).add
      (continuousOn_fst.mul (hg.comp continuousOn_snd hm))
  refine ⟨K,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · exact E.cont.comp ((hcontMix h.x_cont h'.x_cont).prodMk
        (hcontMix h.y_cont h'.y_cont)) (fun q hq => ⟨(hpos q.1 hq.1 q.2 hq.2).le,mem_univ _⟩)
    · intro s hs t ht hbad
      exact E.out _ _ (hpos s hs t ht) (hDT hbad)
    · intro O hO hCO
      obtain ⟨α,a1,β,b1,a2,b2,η,hη,htube⟩ := E.component_bracket hC h.landing hne hO hCO
      have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), x t<η ∧ y t∈Icc α β := by
        filter_upwards [h.lower.eventually (gt_mem_nhds hη),(h.sided α a1).2 a2,
          (h.sided β b1).1 b2] with t hx hy₁ hy₂ using ⟨hx,hy₁.le,hy₂.le⟩
      have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), x' t<η ∧ y' t∈Icc α β := by
        filter_upwards [h'.lower.eventually (gt_mem_nhds hη),(h'.sided α a1).2 a2,
          (h'.sided β b1).1 b2] with t hx hy₁ hy₂ using ⟨hx,hy₁.le,hy₂.le⟩
      obtain ⟨δ,hδ,ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and h₂)
      refine ⟨δ,hδ,fun s hs t ht htδ => ?_⟩
      obtain ⟨⟨hx,hy⟩,hx',hy'⟩ := ha ⟨ht.1,htδ⟩
      exact htube _ ⟨(hpos s hs t ht).le,hc (convex_Iio η) s hs _ _ hx hx'⟩ _
        (hc (convex_Icc α β) s hs _ _ hy hy')
    · intro R
      obtain ⟨B,hB⟩ := E.top R
      obtain ⟨δ,hδ,hd⟩ := h.upper B
      obtain ⟨δ',hδ',hd'⟩ := h'.upper B
      exact ⟨min δ δ',lt_min hδ hδ',fun s hs t ht hdt =>
        hB _ _ (hc (convex_Ioi B) s hs _ _ (hd t ht (hdt.trans_le (min_le_left _ _)))
          (hd' t ht (hdt.trans_le (min_le_right _ _))))⟩
  · intro t ht
    simpa [K,mix] using h.eq t ht
  · intro t ht
    simpa [K,mix] using h'.eq t ht


/-! ## Recover angular landing components from actual exterior paths -/

theorem VerticalArc.start_tendsto {D : Set ℂ} {γ : ℝ→ℂ} (h : VerticalArc D γ) :
    Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (γ 0)) := by
  have h0 := h.cont 0 ⟨le_rfl,one_pos⟩
  have h1 := h0.mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)
  rwa [nhdsWithin_Ioo_eq_nhdsGT one_pos] at h1

namespace ExteriorStrip
variable {T : Set ℂ} {Ψ : ℝ×ℝ→ℂ} (E : ExteriorStrip T Ψ)
include E

omit E in
/-- Any real angle lies in one translated fundamental interval. -/
theorem shifted_fundamental (θ y : ℝ) :
    ∃ n : ℤ, θ+n≤y ∧ y<θ+((n+1:ℤ):ℝ) := by
  refine ⟨⌊y-θ⌋,?_,?_⟩
  · have h := Int.floor_le (y-θ); linarith
  · have h := Int.lt_floor_add_one (y-θ); push_cast; linarith

theorem bounded_height_strip (R : ℝ) :
    ∃ B : ℝ, ∀ h θ : ℝ, 0≤h → h≤R → ‖Ψ (h,θ)‖≤B := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=R)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).image E.absolute_height_continuous
      |>.isBounded.exists_norm_le
  refine ⟨B,?_⟩
  intro h θ h0 hR
  obtain ⟨n,hn₁,hn₂⟩ := shifted_fundamental 0 θ
  have he : Ψ (h,θ-n) = Ψ (h,θ) := by
    have hper := E.period h (θ-n) n
    rw [sub_add_cancel] at hper
    exact hper.symm
  have h := hB _ (show Ψ (|h|,θ-n) ∈
      (fun q : ℝ×ℝ => Ψ (|q.1|,q.2)) '' (Icc 0 R ×ˢ Icc 0 1) from
    ⟨(h,θ-n),⟨⟨h0,hR⟩,⟨by simpa using sub_nonneg.mpr (show (n:ℝ)≤θ by simpa using hn₁),
      by push_cast at hn₂; linarith⟩⟩,rfl⟩)
  rwa [abs_of_nonneg h0,he] at h

/-- True positive logarithmic height goes to zero at every physical
landing point in T. This follows from compactness of each closed
positive-height fundamental band and uniform upper escape, not from
a presumed continuous boundary inverse. -/
theorem lifted_height_lower {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    (hc : γ 0∈T) (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (γ 0)))
    (hpos : ∀ t∈Ioo (0:ℝ) 1, 0<x t)
    (heq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t) :
    Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  rw [tendsto_order]
  refine ⟨fun a ha => hi.mono (fun t ht => ha.trans (hpos t ht)),?_⟩
  intro ε hε
  obtain ⟨R,hR⟩ := E.top (‖γ 0‖+1)
  let K := (fun q : ℝ×ℝ => Ψ (|q.1|,q.2)) '' (Icc ε R ×ˢ Icc 0 1)
  have hKcompact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image E.absolute_height_continuous
  have hcK : γ 0 ∉ K := by
    rintro ⟨q,hq,he⟩
    exact E.out _ _ (abs_pos.mpr (by linarith [hq.1.1] : q.1≠0)) (he.symm ▸ hc)
  filter_upwards [hi,hγ.eventually (hKcompact.isClosed.isOpen_compl.mem_nhds hcK),
    hγ.eventually (ball_mem_nhds (γ 0) one_pos)] with t ht htK htball
  by_contra! hne
  have hb : x t ≤ R := by
    by_contra! hbig
    have hn := hR (x t) (y t) hbig
    rw [heq t ht] at hn
    have hb := norm_sub_norm_le (γ t) (γ 0)
    rw [dist_eq_norm] at htball
    linarith
  obtain ⟨n,ha,hb'⟩ := shifted_fundamental 0 (y t)
  have hy : y t-n∈Icc (0:ℝ) 1 := ⟨by linarith,by push_cast at hb'; linarith⟩
  have he : Ψ (x t,y t-n) = Ψ (x t,y t) := by
    have hper := E.period (x t) (y t-n) n
    rw [sub_add_cancel] at hper
    exact hper.symm
  apply htK
  exact ⟨(x t,y t-n),⟨⟨hne,hb⟩,hy⟩,by
    change Ψ (|x t|,y t-n) = γ t
    rw [abs_of_nonneg (hpos t ht).le,he,heq t ht]⟩

/-- At infinity the logarithmic height necessarily tends to infinity
uniformly along each vertical arc: all bounded-height strip images
are bounded. -/
theorem lifted_height_upper {D : Set ℂ} {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    (hγ : VerticalArc D γ)
    (hpos : ∀ t∈Ioo (0:ℝ) 1, 0<x t)
    (heq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t) :
    ∀ B : ℝ, ∃ δ>0, ∀ t∈Ioo (0:ℝ) 1, 1-t<δ → B<x t := by
  intro B
  obtain ⟨R,hR⟩ := E.bounded_height_strip B
  obtain ⟨δ,hδ,htop⟩ := hγ.top R
  refine ⟨δ,hδ,fun t ht htδ => ?_⟩
  by_contra! hb
  exact not_lt_of_ge ((heq t ht) ▸ hR (x t) (y t) (hpos t ht).le hb) (htop t ht htδ)

/-- Actual open-time strip lift of a cut-avoiding vertical arc supplied
by a genuine covering onto the physical exterior. Its initial point at
a positive time is chosen via onto, and lifting uses contractibility
of (0,1). No lift is postulated on the lower boundary. -/
theorem lift_actual_exterior_path {D : Set ℂ} {γ : ℝ→ℂ}
    (hγ : VerticalArc D γ) (havoid : ∀ t∈Ioo (0:ℝ) 1, γ t∉T)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val, E.out _ _ q.property⟩ : ↥(Tᶜ)))) :
    ∃ x y : ℝ→ℝ, ContinuousOn x (Ioo 0 1) ∧ ContinuousOn y (Ioo 0 1) ∧
      (∀ t∈Ioo (0:ℝ) 1, 0<x t) ∧ (∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t) := by
  classical
  let J : Set ℝ := Ioo 0 1
  let Q : Set (ℝ×ℝ) := {q | 0<q.1}
  let t₀ : J := ⟨1/2,by dsimp [J]; norm_num⟩
  have : ContractibleSpace J := (convex_Ioo (𝕜:=ℝ) (0:ℝ) 1).contractibleSpace ⟨_,t₀.property⟩
  have : LocallyPathConnectedSpace J := (convex_Ioo (𝕜:=ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  let g : C(J,↥(Tᶜ)) :=
    ⟨fun t => ⟨γ t.val,havoid t.val t.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp (hγ.cont.mono Ioo_subset_Ico_self)).subtype_mk _⟩
  obtain ⟨q₀,hq₀,he⟩ := honto (γ t₀.val) (havoid _ t₀.property)
  obtain ⟨L,⟨_,hL⟩,-⟩ := hCover.existsUnique_continuousMap_lifts g t₀
    (⟨q₀,hq₀⟩ : Q) (Subtype.ext he)
  let v : ℝ→ℝ×ℝ := fun t => if ht : t∈J then (L ⟨t,ht⟩).val else (0,0)
  have hv : ContinuousOn v J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : J.domRestrict v = fun t : J => (L t).val := by
      funext t
      simp [v,Set.domRestrict,t.property]
    rw [heq]
    exact continuous_subtype_val.comp L.continuous
  refine ⟨Prod.fst∘v,Prod.snd∘v,continuous_fst.comp_continuousOn hv,
    continuous_snd.comp_continuousOn hv,?_,?_⟩
  · intro t ht
    change t∈J at ht
    change 0<(v t).1
    simpa [v,ht] using (L ⟨t,ht⟩).property
  · intro t ht
    change t∈J at ht
    have h := congrArg Subtype.val (congrFun hL ⟨t,ht⟩)
    change Ψ (L ⟨t,ht⟩).val = γ t at h
    simpa [v,ht,Function.comp_def,Prod.eta] using h


/-- Near a landing on C, the logarithmic angle avoids every integer
translate of an angle whose actual boundary point is off C. This
uniform-in-translate statement follows from periodicity and separation
of the two actual landing points. -/
theorem eventually_avoid_angular_gap {C : Set ℂ} {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    (h0 : γ 0∈C) (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (γ 0)))
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0))
    (hpos : ∀ t∈Ioo (0:ℝ) 1, 0<x t)
    (heq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t)
    {θ : ℝ} (hθ : θ∉boundaryAngles Ψ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℤ, y t ≠ θ+n := by
  have hne : Ψ (0,θ) ≠ γ 0 := fun h => hθ (show Ψ (0,θ) ∈ C from h.symm ▸ h0)
  obtain ⟨O,O',hO,hO',hθO,hγO,hd⟩ := t2_separation hne
  obtain ⟨η,hη,htube⟩ := E.boundary_tube hO (α:=θ) (β:=θ) (fun t ht => by
    have ht' : t = θ := le_antisymm ht.2 ht.1
    rwa [ht'])
  filter_upwards [Ioo_mem_nhdsGT one_pos,hx.eventually (gt_mem_nhds hη),
    hγ.eventually (hO'.mem_nhds hγO)] with t ht hxt hγt
  intro n hn
  have hmem := htube (x t) ⟨(hpos t ht).le,hxt⟩ θ ⟨le_rfl,le_rfl⟩
  have hper : Ψ (x t,θ) = γ t := by
    rw [← E.period (x t) θ n,← hn,heq t ht]
  exact Set.disjoint_left.mp hd (hper ▸ hmem) hγt

/-- A connected initial portion of a true angular lift stays on one
side of every shifted gap; it cannot jump between translates. -/
theorem gap_side_initial {C : Set ℂ} {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    (h0 : γ 0∈C) (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (γ 0)))
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0)) (hy : ContinuousOn y (Ioo 0 1))
    (hpos : ∀ t∈Ioo (0:ℝ) 1, 0<x t)
    (heq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t)
    {θ : ℝ} (hθ : θ∉boundaryAngles Ψ C) :
    ∃ δ>0, ∀ n : ℤ,
      (∀ t∈Ioo (0:ℝ) δ, y t<θ+n) ∨ (∀ t∈Ioo (0:ℝ) δ, θ+n<y t) := by
  have h := E.eventually_avoid_angular_gap h0 hγ hx hpos heq hθ
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.and (Ioo_mem_nhdsGT one_pos))
  refine ⟨δ,hδ,fun n => ?_⟩
  have hconn : IsPreconnected (y '' Ioo 0 δ) :=
    isPreconnected_Ioo.image _ (hy.mono (fun t ht => (hd ht).2))
  rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi
      (Set.disjoint_left.mpr fun z hz hz' => lt_asymm hz hz')
      (by rintro _ ⟨t,ht,rfl⟩; exact lt_or_gt_of_ne ((hd ht).1 n)) with h | h
  · exact Or.inl (fun t ht => h ⟨t,ht,rfl⟩)
  · exact Or.inr (fun t ht => h ⟨t,ht,rfl⟩)

/-- A genuine cut-avoiding exterior path, once lifted in the strip,
lands in a definite angular component. The proof does NOT require
convergence to an individual angle. It uses gap avoidance, a compact
fundamental angular bracket, and a true cluster point. Adapted from
Kurik, MLC/KahnTreeB.Un.land (Apache-2.0), for period 1. -/
theorem exists_sided_landing {C : Set ℂ} {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    (h0 : γ 0∈C) (hγ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (γ 0)))
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0)) (hy : ContinuousOn y (Ioo 0 1))
    (hpos : ∀ t∈Ioo (0:ℝ) 1, 0<x t)
    (heq : ∀ t∈Ioo (0:ℝ) 1, Ψ (x t,y t)=γ t)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C) :
    ∃ θ₀, Ψ (0,θ₀)=γ 0 ∧ θ₀∈boundaryAngles Ψ C ∧
      SidedLanding (boundaryAngles Ψ C) y θ₀ := by
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hphys : Tendsto (fun t=>Ψ (x t,y t)) (𝓝[>] (0:ℝ)) (𝓝 (γ 0)) :=
    hγ.congr' (hi.mono fun t ht => (heq t ht).symm)
  have hSide := fun θ hθ => E.gap_side_initial h0 hγ hx hy hpos heq (θ:=θ) hθ
  obtain ⟨θ₁,hθ₁⟩ := hne
  obtain ⟨δ,hδ,hs⟩ := hSide θ₁ hθ₁
  have hm : δ/2∈Ioo (0:ℝ) δ := ⟨by linarith,by linarith⟩
  obtain ⟨n,hn₁,hn₂⟩ := shifted_fundamental θ₁ (y (δ/2))
  have hleft := (hs n).resolve_left (fun h => not_lt_of_ge hn₁ (h _ hm))
  have hright := (hs (n+1)).resolve_right (fun h => not_lt_of_ge hn₂.le (h _ hm))
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), y t∈Icc (θ₁+n) (θ₁+((n+1:ℤ):ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using ⟨(hleft t ht).le,(hright t ht).le⟩
  obtain ⟨θ₀,_,hcluster⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hev.frequently
  have hmapped : Ψ (0,θ₀)=γ 0 := by
    by_contra h
    obtain ⟨O,O',hO,hO',hθO,hγO,hd⟩ := t2_separation h
    have hU : {q : ℝ×ℝ | Ψ (|q.1|,q.2)∈O}∈𝓝 ((0:ℝ),θ₀) :=
      (hO.preimage E.absolute_height_continuous).mem_nhds (by simpa using hθO)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨t,hyB,ht,hxA,hγO'⟩ :=
      ((hcluster.frequently hB).and_eventually (hi.and ((hx.eventually hA).and
        (hphys.eventually (hO'.mem_nhds hγO))))).exists
    have hmem := hAB (show (x t,y t) ∈ A×ˢB from ⟨hxA,hyB⟩)
    change Ψ (|x t|,y t)∈O at hmem
    rw [abs_of_pos (hpos t ht)] at hmem
    exact Set.disjoint_left.mp hd hmem hγO'
  have hmem : θ₀∈boundaryAngles Ψ C := show Ψ (0,θ₀) ∈ C from hmapped.symm ▸ h0
  refine ⟨θ₀,hmapped,hmem,?_⟩
  intro θ hθ
  obtain ⟨ε,hε,hs'⟩ := hSide θ hθ
  have hside := hs' 0
  push_cast at hside
  simp only [add_zero] at hside
  have ev {P : ℝ→Prop} (h : ∀ t∈Ioo 0 ε, P t) : ∀ᶠ t in 𝓝[>] (0:ℝ), P t := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using h t ht
  constructor
  · intro hl
    apply ev
    apply hside.resolve_right
    intro hwrong
    obtain ⟨t,ht₁,ht₂⟩ := ((hcluster.frequently (Iio_mem_nhds hl)).and_eventually (ev hwrong)).exists
    exact lt_asymm ht₁ ht₂
  · intro hr
    apply ev
    apply hside.resolve_left
    intro hwrong
    obtain ⟨t,ht₁,ht₂⟩ := ((hcluster.frequently (Ioi_mem_nhds hr)).and_eventually (ev hwrong)).exists
    exact lt_asymm ht₁ ht₂

/-- The actual covering, physical vertical arc and nonempty off-C angular
gap supply the lifted access data, including both height limits and sided
landing. This removes the separate lifted-access hypothesis in the
global interpolation theorem. -/
theorem lift_actual_access_to_component {D C : Set ℂ} {γ : ℝ→ℂ}
    (hγ : VerticalArc D γ) (h0 : γ 0∈C) (hCT : C⊆T)
    (havoid : ∀ t∈Ioo (0:ℝ) 1, γ t∉T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val, E.out _ _ q.property⟩ : ↥(Tᶜ)))) :
    ∃ x y : ℝ→ℝ, ∃ θ₀, Ψ (0,θ₀)=γ 0 ∧ LiftedAccess Ψ C γ x y θ₀ := by
  obtain ⟨x,y,hx,hy,hpos,heq⟩ := E.lift_actual_exterior_path hγ havoid honto hCover
  have hlow := E.lifted_height_lower (hCT h0) hγ.start_tendsto hpos heq
  have hupp := E.lifted_height_upper hγ hpos heq
  obtain ⟨θ₀,hmapped,hmem,hside⟩ :=
    E.exists_sided_landing h0 hγ.start_tendsto hlow hy hpos heq hne
  exact ⟨x,y,θ₀,hmapped,hx,hy,hpos,heq,hlow,hupp,hmem,hside⟩

end ExteriorStrip

/-! ## Closing open exterior homotopies in a physical collar -/

abbrev Half := ↥(Ico (0:ℝ) 1)
def halfZero : Half := ⟨0,le_rfl,zero_lt_one⟩

/-- Actual continuous vertical rays on the half-open interval. The
escape condition is uniform in the tail and has no angle-limit clause. -/
structure HalfRay (D : Set ℂ) where
  path : C(Half,ℂ)
  start : path halfZero∈D
  avoid : ∀ t : Half, 0<(t:ℝ) → path t∉D
  top : ∀ R : ℝ, ∃ δ>0, ∀ t : Half, 1-(t:ℝ)<δ → R<‖path t‖

def VerticalArc.toHalf {D : Set ℂ} {γ : ℝ→ℂ} (h : VerticalArc D γ) : HalfRay D :=
  ⟨⟨fun t=>γ t.val,continuousOn_iff_continuous_domRestrict.mp h.cont⟩,
    h.start,fun t ht=>h.avoid t.val ⟨ht,t.property.2⟩,fun R=>by
      obtain ⟨δ,hδ,hR⟩ := h.top R
      refine ⟨min δ 1,lt_min hδ one_pos,fun t ht=>?_⟩
      exact hR t.val ⟨by linarith [ht.trans_le (min_le_right _ _)],t.property.2⟩
        (ht.trans_le (min_le_left _ _))⟩

namespace HalfRay
variable {D : Set ℂ}

/-- A true closed-lower-end proper homotopy, with all parameter slices
escaping uniformly to infinity and allowing their inner boundary
positions to slide. -/
def Homotopic (a b : HalfRay D) : Prop :=
  ∃ K : C(unitInterval×Half,ℂ),
    (∀ t, K (0,t)=a.path t) ∧ (∀ t, K (1,t)=b.path t) ∧
    (∀ s, K (s,halfZero)∈D) ∧
    (∀ s : unitInterval, ∀ t : Half, 0<(t:ℝ) → K (s,t)∉D) ∧
    (∀ R : ℝ, ∃ δ>0, ∀ s : unitInterval, ∀ t : Half, 1-(t:ℝ)<δ → R<‖K (s,t)‖)

theorem Homotopic.symm {a b : HalfRay D} (h : a.Homotopic b) : b.Homotopic a := by
  obtain ⟨K,h0,h1,hstart,havoid,htop⟩ := h
  let flip : unitInterval→unitInterval := fun s=>⟨1-(s:ℝ),⟨sub_nonneg.mpr (unitInterval.le_one s),
    by linarith [unitInterval.nonneg s]⟩⟩
  have hc : Continuous flip := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let L : C(unitInterval×Half,ℂ) := ⟨fun u=>K (flip u.1,u.2),
    K.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)⟩
  have hf0 : flip 0=1 := Subtype.ext (by simp [flip])
  have hf1 : flip 1=0 := Subtype.ext (by simp [flip])
  exact ⟨L,fun t=>by change K (flip 0,t)=b.path t; rw [hf0,h1],
    fun t=>by change K (flip 1,t)=a.path t; rw [hf1,h0],
    fun s=>hstart (flip s),fun s t ht=>havoid (flip s) t ht,
    fun R=>by obtain ⟨δ,hδ,h⟩ := htop R; exact ⟨δ,hδ,fun s t ht=>h (flip s) t ht⟩⟩

theorem Homotopic.trans {a b c : HalfRay D} (hab : a.Homotopic b) (hbc : b.Homotopic c) :
    a.Homotopic c := by
  obtain ⟨K,hK0,hK1,hKD,hKa,hKt⟩ := hab
  obtain ⟨L,hL0,hL1,hLD,hLa,hLt⟩ := hbc
  let P : C(unitInterval×Half,ℂ) := ⟨fun u=>
      if (u.1:ℝ)≤1/2 then K (firstHalf u.1,u.2) else L (secondHalf u.1,u.2),
    Continuous.if_le
      (K.continuous.comp ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd))
      (L.continuous.comp ((continuous_secondHalf.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const
      (fun u hu=>by rw [firstHalf_mid hu,secondHalf_mid hu,hK1,hL0])⟩
  have hleft (s : unitInterval) (t : Half) (hs : (s:ℝ)≤1/2) : P (s,t)=K (firstHalf s,t) := by
    change (if (s:ℝ)≤1/2 then K (firstHalf s,t) else L (secondHalf s,t))=_
    rw [ite_eq_left hs]
  have hright (s : unitInterval) (t : Half) (hs : 1/2<(s:ℝ)) : P (s,t)=L (secondHalf s,t) := by
    change (if (s:ℝ)≤1/2 then K (firstHalf s,t) else L (secondHalf s,t))=_
    rw [ite_eq_right (not_le.mpr hs)]
  have hf0 : firstHalf 0=0 := Subtype.ext (by simp [firstHalf])
  have hs1 : secondHalf 1=1 := Subtype.ext (by norm_num [secondHalf])
  refine ⟨P,fun t=>by rw [hleft _ _ (by norm_num),hf0,hK0],
    fun t=>by rw [hright _ _ (by norm_num),hs1,hL1], ?_,?_,?_⟩
  · intro s
    by_cases h : (s:ℝ)≤1/2
    · rw [hleft _ _ h]; exact hKD _
    · rw [hright _ _ (lt_of_not_ge h)]; exact hLD _
  · intro s t ht
    by_cases h : (s:ℝ)≤1/2
    · rw [hleft _ _ h]; exact hKa _ _ ht
    · rw [hright _ _ (lt_of_not_ge h)]; exact hLa _ _ ht
  · intro R
    obtain ⟨δ,hδ,h₁⟩ := hKt R
    obtain ⟨ε,hε,h₂⟩ := hLt R
    refine ⟨min δ ε,lt_min hδ hε,fun s t ht=>?_⟩
    by_cases h : (s:ℝ)≤1/2
    · rw [hleft _ _ h]; exact h₁ _ _ (ht.trans_le (min_le_left _ _))
    · rw [hright _ _ (lt_of_not_ge h)]; exact h₂ _ _ (ht.trans_le (min_le_right _ _))

end HalfRay

/-- Scaling a unit interval into the initial time interval [0,τ]. -/
def scaleDown (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1) (u : unitInterval) : Half :=
  ⟨τ*(u:ℝ),mul_nonneg hτ.le (unitInterval.nonneg u),
    (mul_le_of_le_one_right hτ.le (unitInterval.le_one u)).trans_lt hτ'⟩

/-- Inverse initial-interval scaling, clamped after τ. -/
def scaleUp (τ : ℝ) (hτ : 0<τ) (t : Half) : unitInterval :=
  ⟨min ((t:ℝ)/τ) 1, le_min (div_nonneg t.property.1 hτ.le) zero_le_one,min_le_right _ _⟩

theorem continuous_scaleDown (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1) :
    Continuous (scaleDown τ hτ hτ') := (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem continuous_scaleUp (τ : ℝ) (hτ : 0<τ) : Continuous (scaleUp τ hτ) :=
  ((continuous_subtype_val.div_const τ).min continuous_const).subtype_mk _

theorem scaleDown_scaleUp (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1) (t : Half)
    (ht : (t:ℝ)≤τ) : scaleDown τ hτ hτ' (scaleUp τ hτ t)=t := by
  apply Subtype.ext
  change τ*min ((t:ℝ)/τ) 1 = t.val
  rw [min_eq_left ((div_le_iff₀ hτ).mpr (by simpa using ht)),←mul_div_assoc,mul_comm τ,
    mul_div_cancel_right₀ _ hτ.ne']

theorem scaleUp_at_join (τ : ℝ) (hτ : 0<τ) (t : Half) (ht : (t:ℝ)=τ) :
    scaleUp τ hτ t = 1 := Subtype.ext (by
      change min ((t:ℝ)/τ) 1 = 1
      rw [ht,div_self hτ.ne',min_self])

/-- A physical collar that contains a lower exterior neighborhood of
the particular marked disk C, with its inner boundary contained in D
and every positive radial height outside D. Its inverse coordinates
are only used within N. -/
structure PhysicalLowerCollar (C D : Set ℂ) (N : Set ℂ) where
  coord : Collar ≃ₜ N
  boundary : ∀ u : Collar, (coord u : ℂ)∈D ↔ u.2=0
  neighborhood : Set ℂ
  neighborhood_open : IsOpen neighborhood
  contains_C : C⊆neighborhood
  exterior_in_collar : neighborhood \ D ⊆ N

namespace PhysicalLowerCollar
variable {C D N : Set ℂ} (A : PhysicalLowerCollar C D N)

def emb : C(Collar,ℂ) := ⟨fun u=>(A.coord u:ℂ),continuous_subtype_val.comp A.coord.continuous⟩

theorem closed_collar (A : PhysicalLowerCollar C D N) : IsClosed N := by
  have h := isCompact_range A.emb.continuous
  have heq : range A.emb = N := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩; exact (A.coord u).property
    · intro hx
      obtain ⟨u,hu⟩ := A.coord.surjective ⟨x,hx⟩
      exact ⟨u,congrArg Subtype.val hu⟩
  rw [heq] at h
  exact h.isClosed

def radialAt (y : Collar) (t : unitInterval) : Collar :=
  (y.1,⟨(t:ℝ)*(y.2:ℝ),mul_nonneg (unitInterval.nonneg t) (unitInterval.nonneg y.2),
      (mul_le_of_le_one_left (unitInterval.nonneg y.2) (unitInterval.le_one t)).trans
      (unitInterval.le_one y.2)⟩)

theorem radialPrefix_eq_radialAt (y : Collar) (hy : 0<(y.2:ℝ)) (t : unitInterval) :
    (radialPrefix y hy).path t = radialAt y t := rfl

/-- Repair the initial portion [0,τ] of an actual half-open ray inside
the supplied collar, by the proved prefix slide. The resulting ray is
proper-homotopic to the initial one and retains its entire tail. -/
theorem repair_ray_prefix (γ : HalfRay D) (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1)
    (hPrefix : ∀ t : Half, (t:ℝ)≤τ → γ.path t∈N) :
    ∃ δ : HalfRay D, γ.Homotopic δ ∧
      ∀ t : Half, δ.path t =
        if (t:ℝ)≤τ then
          A.emb (radialAt
            (A.coord.symm ⟨γ.path ⟨τ,hτ.le,hτ'⟩,hPrefix _ le_rfl⟩) (scaleUp τ hτ t))
        else γ.path t := by
  -- Build the actual finite prefix in the collar.
  let τ₀ : Half := ⟨τ,hτ.le,hτ'⟩
  have hdown (u : unitInterval) : (scaleDown τ hτ hτ' u : ℝ) ≤ τ :=
    mul_le_of_le_one_right hτ.le (unitInterval.le_one u)
  let g : unitInterval→Collar := fun u =>
    A.coord.symm ⟨γ.path (scaleDown τ hτ hτ' u),hPrefix _ (hdown u)⟩
  have hg : Continuous g := A.coord.symm.continuous.comp
    ((γ.path.continuous.comp (continuous_scaleDown τ hτ hτ')).subtype_mk _)
  have hproper : Prefix g := by
    constructor
    · apply (A.boundary _).mp
      change (A.coord (A.coord.symm _):ℂ) ∈ D
      rw [A.coord.apply_symm_apply]
      have heq : scaleDown τ hτ hτ' 0 = halfZero := Subtype.ext (by simp [scaleDown,halfZero])
      change γ.path (scaleDown τ hτ hτ' 0)∈D
      rw [heq]
      exact γ.start
    · intro t ht
      have hgpos : 0<(scaleDown τ hτ hτ' t:ℝ) := mul_pos hτ ht
      have hn := γ.avoid _ hgpos
      by_contra! h
      have heq : (g t).2=0 := Subtype.ext (le_antisymm h (unitInterval.nonneg _))
      have hmem := (A.boundary _).mpr heq
      change (A.coord (A.coord.symm _):ℂ)∈D at hmem
      rw [A.coord.apply_symm_apply] at hmem
      exact hn hmem
  let P : PrefixPath := ⟨⟨g,hg⟩,hproper⟩
  obtain ⟨K,hK0,hK1,hKend,hKprop⟩ := prefix_slide_to_radial P
  have hend : P.path 1 = A.coord.symm ⟨γ.path τ₀,hPrefix _ le_rfl⟩ := by
    change A.coord.symm _ = _
    have heq : scaleDown τ hτ hτ' 1 = τ₀ := Subtype.ext (by simp [scaleDown,τ₀])
    simp [heq]
  let F : unitInterval×Half→ℂ := fun u =>
    if (u.2:ℝ)≤τ then A.emb (K (u.1,scaleUp τ hτ u.2)) else γ.path u.2
  have hF : Continuous F := by
    apply Continuous.if_le
      (A.emb.continuous.comp (K.continuous.comp
        (continuous_fst.prodMk ((continuous_scaleUp τ hτ).comp continuous_snd))))
      (γ.path.continuous.comp continuous_snd)
      (continuous_subtype_val.comp continuous_snd) continuous_const
    intro u hu
    change A.emb (K (u.1,scaleUp τ hτ u.2)) = γ.path u.2
    rw [scaleUp_at_join τ hτ u.2 hu,hKend,hend]
    change (A.coord (A.coord.symm _):ℂ) = _
    rw [A.coord.apply_symm_apply]
    exact congrArg γ.path (Subtype.ext hu.symm)
  have hFleft (s : unitInterval) (t : Half) (ht : (t:ℝ)≤τ) :
      F (s,t) = A.emb (K (s,scaleUp τ hτ t)) := by dsimp [F]; rw [ite_eq_left ht]
  have hFright (s : unitInterval) (t : Half) (ht : τ<(t:ℝ)) :
      F (s,t) = γ.path t := by dsimp [F]; rw [ite_eq_right (not_le.mpr ht)]
  have hStart (s : unitInterval) : F (s,halfZero)∈D := by
    have hz : scaleUp τ hτ halfZero=0 := Subtype.ext (by simp [scaleUp,halfZero])
    rw [hFleft _ _ hτ.le,hz]
    exact (A.boundary _).mpr (hKprop s).start
  have hAvoid : ∀ s : unitInterval, ∀ t : Half, 0<(t:ℝ) → F (s,t)∉D := by
    intro s t ht
    by_cases h : (t:ℝ)≤τ
    · rw [hFleft _ _ h]
      have hpos : 0<(scaleUp τ hτ t:ℝ) := lt_min (div_pos ht hτ) one_pos
      have hc := (hKprop s).pos _ hpos
      exact fun hmem=> (ne_of_gt hc) (congrArg Subtype.val ((A.boundary _).mp hmem))
    · rw [hFright _ _ (lt_of_not_ge h)]
      exact γ.avoid t ht
  have hTop : ∀ R : ℝ, ∃ ε>0, ∀ s : unitInterval, ∀ t : Half,
      1-(t:ℝ)<ε → R<‖F (s,t)‖ := by
    intro R
    obtain ⟨δ,hδ,h⟩ := γ.top R
    refine ⟨min δ (1-τ),lt_min hδ (by linarith),fun s t ht=>?_⟩
    have hτt : τ<(t:ℝ) := by linarith [ht.trans_le (min_le_right _ _)]
    rw [hFright s t hτt]
    exact h _ (ht.trans_le (min_le_left _ _))
  let δ : HalfRay D := ⟨⟨fun t=>F (1,t),hF.comp (continuous_const.prodMk continuous_id)⟩,
    hStart 1,hAvoid 1,fun R=>by obtain ⟨ε,hε,h⟩ := hTop R; exact ⟨ε,hε,h 1⟩⟩
  refine ⟨δ,⟨⟨F,hF⟩,?_,fun _=>rfl,hStart,hAvoid,hTop⟩,?_⟩
  · intro t
    by_cases ht : (t:ℝ)≤τ
    · change F (0,t)=γ.path t
      rw [hFleft _ _ ht,hK0]
      change (A.coord (A.coord.symm _):ℂ)=γ.path t
      rw [A.coord.apply_symm_apply]
      change γ.path (scaleDown τ hτ hτ' (scaleUp τ hτ t))=γ.path t
      rw [scaleDown_scaleUp τ hτ hτ' t ht]
    · exact hFright _ _ (lt_of_not_ge ht)
  · intro t
    change F (1,t)=_
    by_cases ht : (t:ℝ)≤τ
    · rw [hFleft _ _ ht,hK1,ite_eq_left ht,radialPrefix_eq_radialAt,hend]
    · rw [hFright _ _ (lt_of_not_ge ht),ite_eq_right ht]

theorem radialAt_one (y : Collar) : radialAt y 1=y := by
  rcases y with ⟨a,b⟩
  simp [radialAt]

theorem continuous_radialAt : Continuous (fun u : Collar×unitInterval=>radialAt u.1 u.2) :=
  (continuous_fst.comp continuous_fst).prodMk
    (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).subtype_mk _)

theorem prefix_mem_collar (A : PhysicalLowerCollar C D N) {γ : ℝ→ℂ} (g : VerticalArc D γ) (τ : ℝ) (hτ : 0<τ)
    (_hτ' : τ<1) (hmem : ∀ t∈Ioo (0:ℝ) 1, t≤τ → γ t∈N) :
    ∀ t : Half, (t:ℝ)≤τ → g.toHalf.path t∈N := by
  intro t ht
  rcases t.property.1.eq_or_lt with hz|hp
  · have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), γ x∈N := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hτ one_pos)] with x hx
      exact hmem x ⟨hx.1,hx.2.trans_le (min_le_right _ _)⟩
        (hx.2.trans_le (min_le_left _ _)).le
    have h₀ : γ 0∈N := (closed_collar A).mem_of_tendsto g.start_tendsto hev
    change γ t.val∈N
    rwa [←hz]
  · exact hmem t ⟨hp,t.property.2⟩ ht

/-- Close the open lower end of the actual exterior homotopy, without
requiring the interpolated logarithmic-coordinate paths to have angular
limits. Uniform approach to C supplies a single physical collar-cut time;
radial replacement then extends the whole family to t=0, and the
endpoint repairs concatenate with this middle homotopy. -/
theorem close_open_exterior_homotopy (A : PhysicalLowerCollar C D N) {K : ℝ×ℝ→ℂ} (hK : OpenExteriorHomotopy D C K)
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : ∀ t∈Ioo (0:ℝ) 1, K (0,t)=γ t)
    (h₁ : ∀ t∈Ioo (0:ℝ) 1, K (1,t)=γ' t) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨ε,hε,hNear⟩ := hK.lower A.neighborhood A.neighborhood_open A.contains_C
  let τ : ℝ := min ε 1 / 2
  have hτ : 0<τ := half_pos (lt_min hε one_pos)
  have hτ₁ : τ<1 := by dsimp [τ]; linarith [min_le_right ε (1:ℝ)]
  have hτε : τ<ε := by dsimp [τ]; linarith [min_le_left ε (1:ℝ)]
  have hmem (s : unitInterval) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) (h : t≤τ) :
      K (s,t)∈N := A.exterior_in_collar ⟨hNear s s.property t ht (h.trans_lt hτε),
        hK.avoid s s.property t ht⟩
  let Y (s : unitInterval) : Collar :=
    A.coord.symm ⟨K (s,τ),hmem s τ ⟨hτ,hτ₁⟩ le_rfl⟩
  have hY : Continuous Y := A.coord.symm.continuous.comp
    ((hK.cont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun s=>⟨s.property,⟨hτ,hτ₁⟩⟩)).subtype_mk _)
  have hYpos (s : unitInterval) : 0<((Y s).2:ℝ) := by
    by_contra! he
    have hzero : (Y s).2 = 0 := Subtype.ext (le_antisymm he (unitInterval.nonneg _))
    have hn := (A.boundary (Y s)).mpr hzero
    change (A.coord (A.coord.symm _):ℂ)∈D at hn
    rw [A.coord.apply_symm_apply] at hn
    exact hK.avoid s s.property τ ⟨hτ,hτ₁⟩ hn
  let L (u : unitInterval×Half) : ℂ :=
    A.emb (radialAt (Y u.1) (scaleUp τ hτ u.2))
  let U (u : unitInterval×Half) : ℂ := K (u.1,u.2)
  have hL : Continuous L := A.emb.continuous.comp (continuous_radialAt.comp
    ((hY.comp continuous_fst).prodMk ((continuous_scaleUp τ hτ).comp continuous_snd)))
  -- On the closed terminal strip, positive t is separated from zero.
  have hU : ContinuousOn U {u : unitInterval×Half | τ≤(u.2:ℝ)} := by
    apply hK.cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
    intro u hu
    exact ⟨u.1.property,⟨hτ.trans_le hu,u.2.property.2⟩⟩
  let F (u : unitInterval×Half) := if (u.2:ℝ)≤τ then L u else U u
  have hj (u : unitInterval×Half) (hu : (u.2:ℝ)=τ) : L u=U u := by
    dsimp [L,U]
    rw [scaleUp_at_join τ hτ u.2 hu,radialAt_one]
    change (A.coord (A.coord.symm _):ℂ)=_
    rw [A.coord.apply_symm_apply]
    change K (u.1,τ)=K (u.1,u.2)
    rw [hu]
  have hF : Continuous F := by
    exact continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
      hL.continuousOn hU hj
  have hleft (s : unitInterval) (t : Half) (ht : (t:ℝ)≤τ) :
      F (s,t)=L (s,t) := by dsimp [F]; rw [ite_eq_left ht]
  have hright (s : unitInterval) (t : Half) (ht : τ<(t:ℝ)) :
      F (s,t)=K (s,t) := by dsimp [F,U]; rw [ite_eq_right (not_le.mpr ht)]
  have hstart (s : unitInterval) : F (s,halfZero)∈D := by
    rw [hleft s halfZero hτ.le]
    apply (A.boundary _).mpr
    apply Subtype.ext
    simp [radialAt,scaleUp,halfZero]
  have havoid (s : unitInterval) (t : Half) (ht : 0<(t:ℝ)) :
      F (s,t)∉D := by
    by_cases h : (t:ℝ)≤τ
    · rw [hleft s t h]
      intro hbad
      have hz := congrArg Subtype.val ((A.boundary _).mp hbad)
      have hpos : 0<((scaleUp τ hτ t:unitInterval):ℝ) := lt_min (div_pos ht hτ) one_pos
      have hmult := mul_pos hpos (hYpos s)
      exact (ne_of_gt hmult) hz
    · rw [hright s t (lt_of_not_ge h)]
      exact hK.avoid s s.property t ⟨ht,t.property.2⟩
  have htop (R : ℝ) : ∃ δ>0, ∀ s : unitInterval, ∀ t : Half,
      1-(t:ℝ)<δ → R<‖F (s,t)‖ := by
    obtain ⟨δ,hδ,hd⟩ := hK.top R
    refine ⟨min δ (1-τ),lt_min hδ (by linarith),fun s t ht=>?_⟩
    have hτt : τ<(t:ℝ) := by linarith [ht.trans_le (min_le_right _ _)]
    rw [hright s t hτt]
    exact hd s s.property t ⟨hτ.trans hτt,t.property.2⟩
      (ht.trans_le (min_le_left _ _))
  let δ (s : unitInterval) : HalfRay D :=
    ⟨⟨fun t=>F (s,t),hF.comp (continuous_const.prodMk continuous_id)⟩,
      hstart s,havoid s,fun R=>by obtain ⟨η,hη,h⟩:=htop R; exact ⟨η,hη,h s⟩⟩
  have hmid : (δ 0).Homotopic (δ 1) :=
    ⟨⟨F,hF⟩,fun _=>rfl,fun _=>rfl,hstart,havoid,htop⟩
  have hend (s : unitInterval) {β : ℝ→ℂ} (b : VerticalArc D β)
      (heq : ∀ t∈Ioo (0:ℝ) 1, K (s,t)=β t) : b.toHalf.Homotopic (δ s) := by
    have hPref := A.prefix_mem_collar b τ hτ hτ₁ (fun t ht h=>heq t ht ▸ hmem s t ht h)
    obtain ⟨b',hb',hEq⟩ := A.repair_ray_prefix b.toHalf τ hτ hτ₁ hPref
    have hbδ : b' = δ s := by
      cases b' with
      | mk path start avoid top =>
        congr 1
        ext t
        change path t = F (s,t)
        have hpath := hEq t
        by_cases ht : (t:ℝ)≤τ
        · rw [hleft s t ht,ite_eq_left ht] at *
          rw [hpath]
          dsimp [L,Y]
          congr 2
          apply congrArg A.coord.symm
          apply Subtype.ext
          exact (heq τ ⟨hτ,hτ₁⟩).symm
        · rw [hright s t (lt_of_not_ge ht),hpath,ite_eq_right ht]
          exact (heq t ⟨hτ.trans (lt_of_not_ge ht),t.property.2⟩).symm
    rw [←hbδ]
    exact hb'
  exact (hend 0 g h₀).trans (hmid.trans (hend 1 g' h₁).symm)

end PhysicalLowerCollar
/-! ## Genuine global access classes and the leaf reduction -/

/-- The representative of a landing component can move to any point
of the same closed angular interval. -/
theorem LiftedAccess.move {Ψ : ℝ×ℝ→ℂ} {C : Set ℂ} {γ : ℝ→ℂ} {x y : ℝ→ℝ}
    {θ₀ θ₁ : ℝ} (h : LiftedAccess Ψ C γ x y θ₀)
    (hinterval : uIcc θ₀ θ₁ ⊆ boundaryAngles Ψ C) :
    LiftedAccess Ψ C γ x y θ₁ := by
  refine ⟨h.x_cont,h.y_cont,h.pos,h.eq,h.lower,h.upper,
    hinterval right_mem_uIcc,?_⟩
  intro a ha
  constructor
  · intro h₁
    have h₀ : θ₀<a := by
      by_contra! hnot
      exact ha (hinterval (by rw [uIcc_of_ge (h₁.le.trans hnot)]; exact ⟨h₁.le,hnot⟩))
    exact (h.sided a ha).1 h₀
  · intro h₁
    have h₀ : a<θ₀ := by
      by_contra! hnot
      exact ha (hinterval (by rw [uIcc_of_le (hnot.trans h₁.le)]; exact ⟨hnot,h₁.le⟩))
    exact (h.sided a ha).2 h₀

/-- A full angular turn changes only the lift, not the actual arc. -/
theorem LiftedAccess.shift {T C : Set ℂ} {Ψ : ℝ×ℝ→ℂ} (E : ExteriorStrip T Ψ)
    {γ : ℝ→ℂ} {x y : ℝ→ℝ} {θ : ℝ} (h : LiftedAccess Ψ C γ x y θ) (n : ℤ) :
    LiftedAccess Ψ C γ x (fun t=>y t+n) (θ+n) := by
  refine ⟨h.x_cont,h.y_cont.add continuousOn_const,h.pos,?_,h.lower,h.upper,
    (E.boundaryAngles_period θ n).mpr h.landing,?_⟩
  · intro t ht
    rw [E.period]
    exact h.eq t ht
  · intro a ha
    have ha' : a-(n:ℝ)∉boundaryAngles Ψ C := by
      intro hm
      apply ha
      simpa using (E.boundaryAngles_period (C:=C) (a-(n:ℝ)) n).mpr hm
    constructor
    · intro h₁
      have hlt : θ<a-(n:ℝ) := by linarith
      filter_upwards [(h.sided (a-n) ha').1 hlt] with t ht
      linarith
    · intro h₁
      have hlt : a-(n:ℝ)<θ := by linarith
      filter_upwards [(h.sided (a-n) ha').2 hlt] with t ht
      linarith

/-- Actual global vertical accesses with representatives in one
angular component modulo a full turn are properly homotopic in the
physical complement of D. The proof uses the actual closed collar and
does not identify accesses merely by an abstract equivalence relation. -/
theorem actual_same_angular_component_homotopic
    {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsClosed C) (hCD : C⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    {x y x' y' : ℝ→ℝ} {θ θ' : ℝ}
    (h : LiftedAccess Ψ C γ x y θ) (h' : LiftedAccess Ψ C γ' x' y' θ')
    (n : ℤ) (halign : uIcc θ (θ'+n) ⊆ boundaryAngles Ψ C) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨K,hK,h₀,h₁⟩ := exterior_same_component_open_homotopy E hC hCD hDT hne
    (h.move halign) (h'.shift E n)
  exact A.close_open_exterior_homotopy hK g g' h₀ h₁

/-- Leaf-angular connectedness modulo a full turn suffices for all
*actual* cut-avoiding vertical accesses at the leaf disk to be
proper-homotopic. The logarithmic lift is obtained from the true exterior
cover, and its sided landing is proved above, not supplied as an input.
The angular-connectedness property itself must come from the physical
regulated hull's leaf marking. -/
theorem actual_leaf_accesses_homotopic
    {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsClosed C) (hCD : C⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val, E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hAngular : ∀ θ∈boundaryAngles Ψ C, ∀ θ'∈boundaryAngles Ψ C,
      ∃ n : ℤ, uIcc θ (θ'+n) ⊆ boundaryAngles Ψ C)
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : γ 0∈C) (h₁ : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1, γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1, γ' t∉T) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨x,y,θ,_,h⟩ := E.lift_actual_access_to_component g h₀ (hCD.trans hDT) ha hne honto hCover
  obtain ⟨x',y',θ',_,h'⟩ := E.lift_actual_access_to_component g' h₁ (hCD.trans hDT) ha' hne honto hCover
  obtain ⟨n,hn⟩ := hAngular θ h.landing θ' h'.landing
  exact actual_same_angular_component_homotopic E A hC hCD hDT hne g g' h h' n hn

end
end GeneralMultibrot.PrimitiveExteriorAccess
