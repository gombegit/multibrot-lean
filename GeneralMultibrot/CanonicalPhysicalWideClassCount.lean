/-
Private general-degree Multibrot. Physical wide side-family finite count,
without replacing actual path modulus by intrinsic rectangle width. Exact
marked deck shifts and a complete oriented flower list normalize genuine
classes. Same-end flower-trivial classes are treated separately.
-/
module
public import GeneralMultibrot.CanonicalSideClassTranslate

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ParametricWidth (Curve width)
open GeneralMultibrot.CanonicalQuadCore (S)

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h} {a : Arc P h}

theorem physical_side_meets_trim (M : MarkedFlower H a) {l u l' u' : ℝ}
    (hl : l<u) (hl' : l'<u') (Γ : Set (Curve PathI ℂ))
    (hΓ : ∀ γ∈Γ,SmoothMarkedSide (H:=H) a l u l' u' γ) (hW : 4<width volume Γ) :
    (∃ x∈Ioo l u,M.lower x∈Ioo 1 (M.R.W-1)) ∧
    ∃ x∈Ioo l' u',M.upper x∈Ioo 1 (M.R.W-1) := by
  have e := hW.trans_le (physical_side_family_width M Γ hΓ)
  let L := max (M.lower l) (M.upper u')
  let U := min (M.lower u) (M.upper l')
  have hLU : 2<U-L := by
    change 4<ENNReal.ofReal (max 0 (U-L)+2) at e
    by_contra! h
    have h' : max 0 (U-L)≤2 := max_le (by norm_num) h
    have h4 : max 0 (U-L)+2≤4 := by linarith
    exact (not_le_of_gt e) ((ENNReal.ofReal_le_ofReal h4).trans_eq (by norm_num))
  have hL0 : 0<L := (M.lowerMaps (mem_univ l)).1.trans_le (le_max_left _ _)
  have hU : U<M.R.W := (min_le_left _ _).trans_lt (M.lowerMaps (mem_univ u)).2
  obtain ⟨x,hx1,hx2⟩ := exists_between (show max L 1<min U (M.R.W-1) from
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have hxc : x∈Ioo 1 (M.R.W-1) := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
  have hlo : M.lower l<x := (le_max_left _ _).trans_lt ((le_max_left L 1).trans_lt hx1)
  have hhi : x<M.lower u := (hx2.trans_le (min_le_left U _)).trans_le (min_le_left _ _)
  have hlo' : M.upper u'<x := (le_max_right _ _).trans_lt ((le_max_left L 1).trans_lt hx1)
  have hhi' : x<M.upper l' := (hx2.trans_le (min_le_left U _)).trans_le (min_le_right _ _)
  have hleft : ∃ y∈Ioo l u,M.lower y=x := by
    obtain ⟨y,hy,he⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le)
      M.lowerCont.continuousOn ⟨hlo.le,hhi.le⟩
    have h1 : l<y := lt_of_le_of_ne hy.1 (fun e=>by rw [← e] at he; linarith)
    have h2 : y<u := lt_of_le_of_ne hy.2 (fun e=>by rw [e] at he; linarith)
    exact ⟨y,⟨h1,h2⟩,he⟩
  have hright : ∃ y∈Ioo l' u',M.upper y=x := by
    obtain ⟨y,hy,he⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr hl'.le) (left_mem_Icc.mpr hl'.le)
      M.upperCont.continuousOn ⟨hlo'.le,hhi'.le⟩
    have h1 : l'<y := lt_of_le_of_ne hy.1 (fun e=>by rw [← e] at he; linarith)
    have h2 : y<u' := lt_of_le_of_ne hy.2 (fun e=>by rw [e] at he; linarith)
    exact ⟨y,⟨h1,h2⟩,he⟩
  obtain ⟨y,hy,he⟩ := hleft
  obtain ⟨z,hz,hf⟩ := hright
  exact ⟨⟨y,hy,he ▸ hxc⟩,⟨z,hz,hf ▸ hxc⟩⟩


/-- Normalized physical marked families, with only actual physical width
and genuine proper lifts as input, have finitely many labels. -/
theorem normalized_physical_wide_bound {κ : Type*} [Fintype κ] {b n : ℕ}
    (A : κ→Arc P h) (M : ∀ i,MarkedFlower H (A i))
    (l u l' u' : κ→Fin b→ℝ)
    (hpos : ∀ i j,l i j<u i j) (hpos' : ∀ i j,l' i j<u' i j)
    (hlen : ∀ i j,u i j-l i j≤1) (hlen' : ∀ i j,u' i j-l' i j≤1)
    (f : Fin n→κ×((Fin b×ℤ)×(Fin b×ℤ))) (hi : Injective f)
    (Γ : Fin n→Set (Curve PathI ℂ)) (hwide : ∀ j,4<width volume (Γ j))
    (hΓ : ∀ j γ,γ∈Γ j→SmoothMarkedSide (H:=H) (A (f j).1)
      (l (f j).1 (f j).2.1.1+(f j).2.1.2) (u (f j).1 (f j).2.1.1+(f j).2.1.2)
      (l' (f j).1 (f j).2.2.1+(f j).2.2.2) (u' (f j).1 (f j).2.2.1+(f j).2.2.2) γ) :
    n≤9*Fintype.card κ*b^2 := by
  classical
  let T (i : κ) : Set ℝ := {x|(M i).lower x∈Ioo 1 ((M i).R.W-1)}
  let T' (i : κ) : Set ℝ := {x|(M i).upper x∈Ioo 1 ((M i).R.W-1)}
  have hmark : ∀ j,SideValid (l (f j).1) (u (f j).1) (T (f j).1) (f j).2.1 ∧
      SideValid (l' (f j).1) (u' (f j).1) (T' (f j).1) (f j).2.2 := by
    intro j
    have hl : l (f j).1 (f j).2.1.1+(f j).2.1.2<u (f j).1 (f j).2.1.1+(f j).2.1.2 := by linarith [hpos (f j).1 (f j).2.1.1]
    have hr : l' (f j).1 (f j).2.2.1+(f j).2.2.2<u' (f j).1 (f j).2.2.1+(f j).2.2.2 := by linarith [hpos' (f j).1 (f j).2.2.1]
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := physical_side_meets_trim (M (f j).1) hl hr (Γ j) (hΓ j) (hwide j)
    exact ⟨⟨x,hx',hx⟩,⟨y,hy',hy⟩⟩
  choose g hg using fun i=>exists_side_code (hlen i) (T:=T i) (fun x hx y hy=>(M i).lowerTurn x y hx hy)
  choose g' hg' using fun i=>exists_side_code (hlen' i) (T:=T' i) (fun x hx y hy=>(M i).upperTurn x y hx hy)
  let F : Fin n→κ×((Fin b×Fin 3)×(Fin b×Fin 3)) :=
    fun j=>⟨(f j).1,g (f j).1 (f j).2.1,g' (f j).1 (f j).2.2⟩
  have hF : Injective F := by
    intro j k he
    have e : (f j).1=(f k).1 := congrArg (fun z : κ×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.1) he
    have e1 := congrArg (fun z : κ×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.2.1) he
    have e2 := congrArg (fun z : κ×((Fin b×Fin 3)×(Fin b×Fin 3))=>z.2.2) he
    change g (f j).1 (f j).2.1=g (f k).1 (f k).2.1 at e1
    change g' (f j).1 (f j).2.2=g' (f k).1 (f k).2.2 at e2
    rw [← e] at e1 e2
    apply hi
    refine Prod.ext e (Prod.ext ?_ ?_)
    · exact hg (f j).1 (hmark j).1 (by rw [e]; exact (hmark k).1) e1
    · exact hg' (f j).1 (hmark j).2 (by rw [e]; exact (hmark k).2) e2
  have hcard := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod,pow_two,mul_comm,mul_left_comm,mul_assoc] using hcard

/-- One oriented side class includes its actual flower lift, marked side
labels and both independent deck offsets. -/
structure SideDatum {ι : Type*} (P : ι→ℂ→ℂ) (h : ι→ℝ) (b : ℕ) where
  arc : Arc P h
  left : Fin b
  right : Fin b
  lx : ℤ
  rx : ℤ

/-- Equivalence of actual oriented marked side classes: the two deck
translations belong to one actual flower-lift comparison and shift both
marked endpoints, not unrelated independent choices. -/
def SideDatum.Equiv {b : ℕ} (x y : SideDatum P h b) : Prop :=
  x.arc.e=y.arc.e ∧ x.arc.f=y.arc.f ∧ x.left=y.left ∧ x.right=y.right ∧
  ∃ n m : ℤ,x.lx+n=y.lx ∧ x.rx+m=y.rx ∧ ∀ z∈S (h x.arc.e),y.arc.T (z+n)=x.arc.T z+m

/-- Every finite list of pairwise inequivalent wide oriented proper side
families in a complete actual flower list has the same finite polynomial
bound. Normalization is by actual deck equality and leaves the physical
curve itself unchanged. -/
theorem physical_wide_classes_bound {κ : Type*} [Fintype κ] {b n : ℕ}
    (A : κ→Arc P h) (M : ∀ i,MarkedFlower H (A i))
    (complete : ∀ a : Arc P h,2<a.wid→∃ i,a.Eqv (A i))
    (l u : ι→Fin b→ℝ) (hpos : ∀ e j,l e j<u e j) (hlen : ∀ e j,u e j-l e j≤1)
    (D : Fin n→SideDatum P h b) (hD : ∀ i j,i≠j→¬(D i).Equiv (D j))
    (Γ : Fin n→Set (Curve PathI ℂ)) (hwide : ∀ j,4<width volume (Γ j))
    (hΓ : ∀ j γ,γ∈Γ j→SmoothMarkedSide (H:=H) (D j).arc
      (l (D j).arc.e (D j).left+(D j).lx) (u (D j).arc.e (D j).left+(D j).lx)
      (l (D j).arc.f (D j).right+(D j).rx) (u (D j).arc.f (D j).right+(D j).rx) γ) :
    n≤9*Fintype.card κ*b^2 := by
  classical
  have e : ∀ j,∃ i,(D j).arc.Eqv (A i) := fun j=>complete _ (physical_side_wide_flower H (Γ j) (hΓ j) (hwide j))
  have e' : ∀ j,∃ i, (D j).arc.e=(A i).e ∧ (D j).arc.f=(A i).f ∧ ∃ n m : ℤ,
      ∀ z∈S (h (D j).arc.e),(A i).T (z+n)=(D j).arc.T z+m := e
  choose i he hf n' m' heq using e'
  let F : Fin n→κ×((Fin b×ℤ)×(Fin b×ℤ)) := fun j=>
    ⟨i j,⟨(D j).left,(D j).lx+n' j⟩,⟨(D j).right,(D j).rx+m' j⟩⟩
  have hF : Injective F := by
    intro j k hEqF
    by_contra hjk
    have ei : i j=i k := congrArg (fun z : κ×((Fin b×ℤ)×(Fin b×ℤ))=>z.1) hEqF
    have eL : (D j).left=(D k).left := congrArg (fun z : κ×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.1.1) hEqF
    have eR : (D j).right=(D k).right := congrArg (fun z : κ×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.2.1) hEqF
    have eLX : (D j).lx+n' j=(D k).lx+n' k := congrArg (fun z : κ×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.1.2) hEqF
    have eRX : (D j).rx+m' j=(D k).rx+m' k := congrArg (fun z : κ×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.2.2) hEqF
    have ee : (D j).arc.e=(D k).arc.e := (he j).trans (by rw [ei,← he k])
    have ef : (D j).arc.f=(D k).arc.f := (hf j).trans (by rw [ei,← hf k])
    apply hD j k hjk
    refine ⟨ee,ef,eL,eR,n' j-n' k,m' j-m' k,by omega,by omega,fun z hz=>?_⟩
    have hz' : z+(n' j-n' k:ℤ)∈S (h (D k).arc.e) := ee ▸ add_mem hz _
    have ek := heq k _ hz'
    have ej := heq j _ hz
    rw [← ei,show z+(n' j-n' k:ℤ)+n' k=z+n' j by push_cast; ring,ej] at ek
    push_cast at ek ⊢
    linear_combination -ek
  refine normalized_physical_wide_bound A M (fun i=>l (A i).e) (fun i=>u (A i).e)
    (fun i=>l (A i).f) (fun i=>u (A i).f) (fun i=>hpos _) (fun i=>hpos _)
    (fun i=>hlen _) (fun i=>hlen _) F hF Γ hwide ?_
  intro j γ hγ
  have hclass := smooth_marked_side_translate H (he j) (hf j) (heq j) (hΓ j γ hγ)
  simpa [F,Int.cast_add,add_assoc,he j,hf j] using hclass

end GeneralMultibrot.CanonicalIdeal
