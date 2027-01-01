/-
Private general-degree Multibrot. Simultaneous wide actual side
geodesics with coherent selected ordinary marks instead of fixed
midpoints. For accessible selected marks each actual projected
geodesic has a genuine physical landing at both ends.
-/
module
public import GeneralMultibrot.CanonicalAccessibleSideSelection
public import GeneralMultibrot.CanonicalAccessibleGeodesicLanding

@[expose] public section
open Set Filter Topology Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

/-- The genuine linked width product excludes every interlacing
deck transform for the coherent accessible choices. -/
theorem actual_wide_picked_deck_nonlinked {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {Q : MarkedSidePartition ι} {base : ι} (K : OrdinarySidePick Q)
    (R S : WideMarkedSideClass H Q base)
    {T T' : ℂ→ℂ} (D : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    HPNonlinked ((a*R.left.picked K+b)/(c*R.left.picked K+d))
      ((a*R.right.picked K+b)/(c*R.right.picked K+d)) (S.left.picked K) (S.right.picked K) := by
  obtain ⟨F',G',R'⟩ := actual_deck_marked_rectangle H R.left R.right R.rectangle D M
  let L := R.left.transport D
  let U := R.right.transport D
  rw [←R.left.picked_transport K D M,←R.right.picked_transport K D M]
  change HPNonlinked (L.picked K) (U.picked K) (S.left.picked K) (S.right.picked K)
  have hSord : S.left.picked K<S.right.picked K := actual_mark_order_intervals
    S.left S.right S.ord _ (S.left.picked_mem K) _ (S.right.picked_mem K)
  have nonlink (A B : LiftedHPSide H Q base) {F G : ℂ→ℂ}
      (Rm : MarkedHPRectangle R.W A.ideal B.ideal F G) :
      ¬(A.picked K<S.left.picked K ∧ S.left.picked K<B.picked K ∧ B.picked K<S.right.picked K) ∧
      ¬(S.left.picked K<A.picked K ∧ A.picked K<S.right.picked K ∧ S.right.picked K<B.picked K) := by
    constructor
    · rintro ⟨h1,h2,h3⟩
      have o1 := actual_picked_order_intervals K A S.left h1
      have o2 := actual_picked_order_intervals K S.left B h2
      have o3 := actual_picked_order_intervals K B S.right h3
      have hw := actual_linked_rectangle_width Rm S.rectangle
        (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
          fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
      nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
    · rintro ⟨h1,h2,h3⟩
      have o1 := actual_picked_order_intervals K S.left A h1
      have o2 := actual_picked_order_intervals K A S.right h2
      have o3 := actual_picked_order_intervals K S.right B h3
      have hw := actual_linked_rectangle_width S.rectangle Rm
        (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
          fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
      nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
  rcases le_total (L.picked K) (U.picked K) with hLU|hUL
  · simpa [HPNonlinked,min_eq_left hLU,max_eq_right hLU,min_eq_left hSord.le,max_eq_right hSord.le] using nonlink L U R'
  · simpa [HPNonlinked,min_eq_right hUL,max_eq_left hUL,min_eq_left hSord.le,max_eq_right hSord.le] using nonlink U L R'.reverse

/-- Actual wide class represented using its two coherent ordinary
selected markers. -/
def pickedWideArc {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
    {h : ι→ℝ} {H : Sys Y N P h} {Q : MarkedSidePartition ι} {base : ι}
    (K : OrdinarySidePick Q) (R : WideMarkedSideClass H Q base) : PickedHPArc H base :=
  ⟨R.left.picked K,R.right.picked K,
    actual_mark_order_intervals R.left R.right R.ord _ (R.left.picked_mem K) _ (R.right.picked_mem K),
    R.left.pickedPoint K,R.right.pickedPoint K⟩

/-- Actual simultaneous simple disjoint representatives, with chosen
accessible ordinary points and true physical endpoint limits. The
distinctness assumption refers only to the actual lifted side pair
class under deck transport, exactly as in the midpoint theorem. -/
theorem actual_simultaneous_accessible_wide_representatives {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (hY : IsBounded Y)
    {Q : MarkedSidePartition ι} {base : ι} {κ : Type*}
    (K : OrdinarySidePick Q) (R : κ→WideMarkedSideClass H Q base)
    (hLand : ∀ e s,∃ l : ℂ,Tendsto (fun t : ℝ=>P e ((K.pick e s:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))
    (hDistinct : ∀ i j,i≠j→∀ (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T'),
      ¬(((R i).left.transport L).ideal=(R j).left.ideal ∧
         ((R i).right.transport L).ideal=(R j).right.ideal ∨
         ((R i).left.transport L).ideal=(R j).right.ideal ∧
         ((R i).right.transport L).ideal=(R j).left.ideal)) :
    let A := fun i=>pickedWideArc K (R i)
    (∀ i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (A i).a (A i).b)) ∧
    Pairwise (fun i j=>Disjoint
      (physicalHP (P base) (h base) ''hpGeodesic (A i).a (A i).b)
      (physicalHP (P base) (h base) ''hpGeodesic (A j).a (A j).b)) ∧
    ∀ i,∃ l r : ℂ,
      Tendsto (physicalHP (P base) (h base))
        (𝓝[hpGeodesic (A i).a (A i).b] ((A i).a:ℂ)) (𝓝 l) ∧
      Tendsto (physicalHP (P base) (h base))
        (𝓝[hpGeodesic (A i).a (A i).b] ((A i).b:ℂ)) (𝓝 r) := by
  dsimp only
  let A := fun i=>pickedWideArc K (R i)
  have hNon : ∀ i j (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T')
      (a b c d : ℝ), Mob (h base) (h base) T a b c d→
      HPNonlinked ((a*(A i).a+b)/(c*(A i).a+d)) ((a*(A i).b+b)/(c*(A i).b+d)) (A j).a (A j).b :=
    fun i j T T' L a b c d M=>actual_wide_picked_deck_nonlinked K (R i) (R j) L M
  have hNe : ∀ i j,i≠j→∀ (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T')
      (a b c d : ℝ), Mob (h base) (h base) T a b c d→
      ¬HPEndsSame ((a*(A i).a+b)/(c*(A i).a+d)) ((a*(A i).b+b)/(c*(A i).b+d)) (A j).a (A j).b := by
    intro i j hij T T' L a b c d M he
    apply hDistinct i j hij T T' L
    change HPEndsSame ((a*(R i).left.picked K+b)/(c*(R i).left.picked K+d))
      ((a*(R i).right.picked K+b)/(c*(R i).right.picked K+d)) ((R j).left.picked K) ((R j).right.picked K) at he
    rw [←(R i).left.picked_transport K L M,←(R i).right.picked_transport K L M] at he
    have same (B C : LiftedHPSide H Q base) (he : B.picked K=C.picked K) : B.ideal=C.ideal :=
      (actual_lifted_sides_overlap B C ⟨B.picked K,B.picked_mem K,he.symm ▸ C.picked_mem K⟩).1
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨same _ _ h1,same _ _ h2⟩
    · exact Or.inr ⟨same _ _ h1,same _ _ h2⟩
  obtain ⟨hI,hD⟩ := actual_simultaneous_geodesic_representatives H base A hNon hNe
  refine ⟨hI,hD,?_⟩
  intro i
  obtain ⟨l,hl⟩ := (R i).left.picked_radial_landing K hLand
  obtain ⟨r,hr⟩ := (R i).right.picked_radial_landing K hLand
  have hL := actual_accessible_geodesic_landing H hY (A i).ord.ne (A i).left hl
  have hR := actual_accessible_geodesic_landing H hY (A i).ord.ne.symm (A i).right hr
  rw [hpGeodesic_symm] at hR
  exact ⟨l,r,hL,hR⟩

end GeneralMultibrot.CanonicalIdeal
