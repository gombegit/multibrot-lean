/-
Private general-degree Multibrot. Actual finite marked flower list for all
wide nontrivial flower classes in every bounded physical hole domain.
Total number of wide side-pair classes is O(p b²), with no dependence on
absolute period or widths; constants intentionally nonoptimized.
-/
module
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
public import GeneralMultibrot.CanonicalWideSideCount

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum

/-- Every actual wide flower class has a representative in the complete
marked flower list, whose size is at most 14p (not merely the number of
retained arcs). Marked endpoint maps and central embeddings are actual. -/
theorem actual_complete_marked_flower_list {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : Bornology.IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (m : ℕ) (A : Fin m→Arc P h) (M : ∀ i,MarkedFlower H (A i)),
      m≤14*p ∧ (∀ i j,i≠j→¬(A i).Rel H.pos (A j)) ∧
      ∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (A i) := by
  classical
  obtain ⟨P,h,H,hc,E,hO,hI⟩ := actual_physical_end_system L hUb hUs hconn hfull hn
  obtain ⟨m,A,D,hA,hfullGood,hD,hcover,hcost⟩ := select H L.openDomain L.two (L.core_area H hc E hO hI)
  have hDsum : 0≤∑ e,D e := Finset.sum_nonneg fun e _=>hD e
  have hAsum : 0≤∑ i ∈ Finset.univ.filter (fun i : Fin m => 3 * p ≤ i.val), (A i).ell :=
    Finset.sum_nonneg fun i _=>(Arc.ell_pos H (A i)).le
  have hmc : (m:ℝ)≤14*p := by nlinarith
  have hm : m≤14*p := by exact_mod_cast hmc
  let M : ∀ i,MarkedFlower H (A i) := fun i=>Classical.choice (exists_marked_flower H (A i))
  refine ⟨P,h,H,m,A,M,hm,hA,fun b hb=>?_⟩
  obtain ⟨R⟩ := exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap b
  exact hfullGood b (R.good (H.pos _) (by rw [← R.wid]; exact hb.le))

/-- Simultaneous distinct actual wide side classes, assigned to their
nontrivial flower and the two periodically marked interval labels, are
bounded by 9 m b². This supplies the finite AL depth list without a
separate cutoff assumption. -/
theorem actual_wide_flower_list_bound {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) {m b n : ℕ}
    (A : Fin m→Arc P h) (M : ∀ i,MarkedFlower H (A i))
    (l u l' u' : Fin m→Fin b→ℝ)
    (hlen : ∀ i j,u i j-l i j≤1) (hlen' : ∀ i j,u' i j-l' i j≤1)
    (f : Fin n→Fin m×((Fin b×ℤ)×(Fin b×ℤ))) (hi : Injective f)
    (rect : ∀ j,∃ W F,4<W ∧ ActualSideRectangle (A (f j).1)
      (l (f j).1 (f j).2.1.1+(f j).2.1.2) (u (f j).1 (f j).2.1.1+(f j).2.1.2)
      (l' (f j).1 (f j).2.2.1+(f j).2.2.2) (u' (f j).1 (f j).2.2.1+(f j).2.2.2) W F) :
    n≤9*m*b^2 := by
  classical
  let T (i : Fin m) : Set ℝ := {x|(M i).lower x ∈ Ioo 1 ((M i).R.W-1)}
  let T' (i : Fin m) : Set ℝ := {x|(M i).upper x ∈ Ioo 1 ((M i).R.W-1)}
  have hmark : ∀ j,SideValid (l (f j).1) (u (f j).1) (T (f j).1) (f j).2.1 ∧
    SideValid (l' (f j).1) (u' (f j).1) (T' (f j).1) (f j).2.2 := by
    intro j
    obtain ⟨W,F,hW,D⟩ := rect j
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := wide_side_meets_trim (M (f j).1) D hW
    exact ⟨⟨x,hx',hx⟩,⟨y,hy',hy⟩⟩
  have e : ∀ i,∃ g : Fin b×ℤ→Fin b×Fin 3,InjOn g {p|SideValid (l i) (u i) (T i) p} :=
    fun i=>exists_side_code (hlen i) (fun x hx y hy=>(M i).lowerTurn x y hx hy)
  have e' : ∀ i,∃ g : Fin b×ℤ→Fin b×Fin 3,InjOn g {p|SideValid (l' i) (u' i) (T' i) p} :=
    fun i=>exists_side_code (hlen' i) (fun x hx y hy=>(M i).upperTurn x y hx hy)
  choose g hg using e
  choose g' hg' using e'
  let F : Fin n→Fin m×((Fin b×Fin 3)×(Fin b×Fin 3)) :=
    fun j=>⟨(f j).1,g (f j).1 (f j).2.1,g' (f j).1 (f j).2.2⟩
  have hF : Injective F := by
    intro j k he
    have e : (f j).1=(f k).1 := congrArg (fun z : Fin m×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.1) he
    have e1 := congrArg (fun z : Fin m×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.2.1) he
    have e2 := congrArg (fun z : Fin m×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.2.2) he
    change g (f j).1 (f j).2.1=g (f k).1 (f k).2.1 at e1
    change g' (f j).1 (f j).2.2=g' (f k).1 (f k).2.2 at e2
    rw [← e] at e1 e2
    apply hi
    refine Prod.ext e (Prod.ext ?_ ?_)
    · exact hg (f j).1 (hmark j).1 (by rw [e]; exact (hmark k).1) e1
    · exact hg' (f j).1 (hmark j).2 (by rw [e]; exact (hmark k).2) e2
  have hcard := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod,pow_two,mul_comm,mul_left_comm,mul_assoc] using hcard

end GeneralMultibrot.CanonicalIdeal
