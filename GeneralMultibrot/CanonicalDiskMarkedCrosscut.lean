/-
Private general-degree Multibrot. A genuine simple crosscut of the
closed round disk gives two actual Jordan interior components,
each with the exact corresponding unit boundary arc as part of
its frontier. Every low approach to an interior point of that
boundary arc stays eventually in its component. This is the
ordinary-prime-end side identification mechanism after intrinsic
inversion of the actual cusp-ray pair.
-/
module
public import GeneralMultibrot.ActualJordanCrosscutCells
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanCrosscutCells (opposite_arcs_jordan jordan_boundary_two_arcs)
open TauCeti

/-- The two actual Jordan regions of a simple disk crosscut, with
their distinguishing low one-sided ordinary approaches. -/
theorem actual_disk_marked_crosscut_cells {a b : ℂ}
    (ha : a∈sphere (0:ℂ) 1) (hb : b∈sphere (0:ℂ) 1) (hab : a≠b)
    (γ : Path a b) (hγ : Injective γ)
    (hγB : ∀ t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1) :
    ∃ α : Path a b,∃ β : Path b a,∃ D E : Set ℂ,
      Injective α∧Injective β∧range α∪range β=sphere (0:ℂ) 1∧range α∩range β={a,b}∧
      IsOpen D∧IsOpen E∧D.Nonempty∧E.Nonempty∧IsPreconnected D∧IsPreconnected E∧Disjoint D E∧
      D⊆ball (0:ℂ) 1\range γ∧E⊆ball (0:ℂ) 1\range γ∧
      (∀ z∈D,D=connectedComponentIn (ball (0:ℂ) 1\range γ) z)∧
      (∀ z∈E,E=connectedComponentIn (ball (0:ℂ) 1\range γ) z)∧
      frontier D=range γ∪range α∧frontier E=range γ∪range β∧
      (∀ z∈range α\{a,b},∃ ε>0,ball z ε∩ball (0:ℂ) 1⊆D)∧
      (∀ z∈range β\{a,b},∃ ε>0,ball z ε∩ball (0:ℂ) 1⊆E) := by
  obtain ⟨α,β,hα,hβ,hUnion,hInter⟩ := jordan_boundary_two_arcs (isJordanCurve_sphere 0 one_pos) ha hb hab
  have hαS : range α⊆sphere (0:ℂ) 1 := hUnion ▸ subset_union_left
  have hβS : range β⊆sphere (0:ℂ) 1 := hUnion ▸ subset_union_right
  have hγC : range γ⊆closedBall (0:ℂ) 1 := by
    rintro z ⟨t,rfl⟩
    rcases eq_or_ne t 0 with rfl|ht0
    · rw [γ.source];exact sphere_subset_closedBall ha
    rcases eq_or_ne t 1 with rfl|ht1
    · rw [γ.target];exact sphere_subset_closedBall hb
    exact ball_subset_closedBall (hγB _ ⟨
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm ht0),
      lt_of_le_of_ne (unitInterval.le_one _) ht1⟩)
  have hγS : range γ∩sphere (0:ℂ) 1={a,b} := by
    ext z;constructor
    · rintro ⟨⟨t,rfl⟩,hz⟩
      rcases eq_or_ne t 0 with rfl|ht0
      · simp [γ.source]
      rcases eq_or_ne t 1 with rfl|ht1
      · simp [γ.target]
      have ht : t∈Ioo (0:I) 1 := ⟨
        lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm ht0),
        lt_of_le_of_ne (unitInterval.le_one _) ht1⟩
      exact False.elim (lt_irrefl (1:ℝ) (by have h := mem_ball.mp (hγB t ht); rwa [mem_sphere.mp hz] at h))
    · rintro (rfl|he)
      · exact ⟨⟨0,γ.source⟩,ha⟩
      · have h : z=b := he;subst z
        exact ⟨⟨1,γ.target⟩,hb⟩
  have hγβ : range γ∩range β={a,b} := by
    apply Subset.antisymm
    · exact hγS ▸ (show range γ∩range β⊆range γ∩sphere (0:ℂ) 1 from fun _ h=>⟨h.1,hβS h.2⟩)
    · rintro z (rfl|he)
      · exact ⟨⟨0,γ.source⟩,⟨1,β.target⟩⟩
      · have e : z=b := he;subst z
        exact ⟨⟨1,γ.target⟩,⟨0,β.source⟩⟩
  have hαγ : range γ.symm∩range α={b,a} := by
    rw [Path.symm_range]
    apply Subset.antisymm
    · intro z hz
      have he : z∈{a,b} := hγS ▸ (show z∈range γ∩sphere (0:ℂ) 1 from ⟨hz.1,hαS hz.2⟩)
      rcases he with h|h
      · exact Or.inr h
      · exact Or.inl h
    · rintro z (rfl|he)
      · exact ⟨⟨1,γ.target⟩,⟨1,α.target⟩⟩
      · have e : z=a := he;subst z
        exact ⟨⟨0,γ.source⟩,⟨0,α.source⟩⟩
  let J := range γ∪range α
  let K := range γ∪range β
  let D := filledHull J\J
  let E := filledHull K\K
  have hJ : IsJordanCurve J := by
    have h := opposite_arcs_jordan γ.symm α (hγ.comp unitInterval.symm_bijective.injective) hα hαγ
    simpa only [Path.symm_range,J] using h
  have hK : IsJordanCurve K := opposite_arcs_jordan γ β hγ hβ hγβ
  have hDC : D⊆ball (0:ℂ) 1\range γ := by
    have hJC : J⊆closedBall (0:ℂ) 1 := union_subset hγC (hαS.trans sphere_subset_closedBall)
    have hD : D⊆closedBall (0:ℂ) 1 := sdiff_subset.trans
      ((filledHull_subset_closedConvexHull hJ.nonempty).trans
      (closedConvexHull_min hJC (convex_closedBall _ _) isClosed_closedBall))
    have hi : D⊆ball (0:ℂ) 1 := by
      rw [←interior_closedBall _ (show (1:ℝ)≠0 by norm_num)]
      exact interior_maximal hD hJ.isClosed.isOpen_filledHull_sdiff
    exact fun z hz=>⟨hi hz,fun he=>hz.2 (Or.inl he)⟩
  have hEC : E⊆ball (0:ℂ) 1\range γ := by
    have hKC : K⊆closedBall (0:ℂ) 1 := union_subset hγC (hβS.trans sphere_subset_closedBall)
    have hE : E⊆closedBall (0:ℂ) 1 := sdiff_subset.trans
      ((filledHull_subset_closedConvexHull hK.nonempty).trans
      (closedConvexHull_min hKC (convex_closedBall _ _) isClosed_closedBall))
    have hi : E⊆ball (0:ℂ) 1 := by
      rw [←interior_closedBall _ (show (1:ℝ)≠0 by norm_num)]
      exact interior_maximal hE hK.isClosed.isOpen_filledHull_sdiff
    exact fun z hz=>⟨hi hz,fun he=>hz.2 (Or.inl he)⟩
  have hDcomp (z : ℂ) (hz : z∈D) : D=connectedComponentIn (ball (0:ℂ) 1\range γ) z := by
    apply Subset.antisymm (hJ.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz hDC)
    rw [hJ.filledHull_sdiff_eq_connectedComponentIn hz]
    refine connectedComponentIn_mono _ fun w hw=>?_ 
    rintro (h|h)
    · exact hw.2 h
    · exact (not_lt_of_ge (mem_sphere.mp (hαS h)).ge) (mem_ball.mp hw.1)
  have hEcomp (z : ℂ) (hz : z∈E) : E=connectedComponentIn (ball (0:ℂ) 1\range γ) z := by
    apply Subset.antisymm (hK.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz hEC)
    rw [hK.filledHull_sdiff_eq_connectedComponentIn hz]
    refine connectedComponentIn_mono _ fun w hw=>?_
    rintro (h|h)
    · exact hw.2 h
    · exact (not_lt_of_ge (mem_sphere.mp (hβS h)).ge) (mem_ball.mp hw.1)
  have hDis : Disjoint D E := by
    rw [disjoint_left]
    intro z hz hw
    have he : D=E := (hDcomp z hz).trans (hEcomp z hw).symm
    have he' : J=K := by rw [←hJ.frontier_filledHull_sdiff,←hK.frontier_filledHull_sdiff];exact congrArg frontier he
    let u : I := ⟨1/2,by norm_num⟩
    have ha' : α u≠a := fun he=>by have h:=hα (he.trans α.source.symm);have hh:=congrArg Subtype.val h;norm_num [u] at hh
    have hb' : α u≠b := fun he=>by have h:=hα (he.trans α.target.symm);have hh:=congrArg Subtype.val h;norm_num [u] at hh
    have hzJ : α u∈J := Or.inr (mem_range_self u)
    have hzK : α u∈K := he' ▸ hzJ
    rcases hzK with h|h
    · have hS : α u∈{a,b} := hγS ▸ (show α u∈range γ∩sphere (0:ℂ) 1 from ⟨h,hαS (mem_range_self u)⟩)
      exact hS.elim ha' hb'
    · have hS : α u∈{a,b} := hInter ▸ (show α u∈range α∩range β from ⟨mem_range_self u,h⟩)
      exact hS.elim ha' hb'
  have near (A X : Set ℂ) (hFront : frontier X=range γ∪A) (hAS : A⊆sphere (0:ℂ) 1)
      (hXB : X⊆ball (0:ℂ) 1\range γ)
      (hComp : ∀ z∈X,X=connectedComponentIn (ball (0:ℂ) 1\range γ) z) :
      ∀ z∈A\{a,b},∃ ε>0,ball z ε∩ball (0:ℂ) 1⊆X := by
    intro z hz
    have hzγ : z∉range γ := fun he=>hz.2 (hγS ▸ ⟨he,hAS hz.1⟩)
    obtain ⟨ε,hε,hεγ⟩ := Metric.isOpen_iff.mp (isCompact_range γ.continuous).isClosed.isOpen_compl z hzγ
    have hzX : z∈closure X := frontier_subset_closure (hFront.symm ▸ Or.inr hz.1)
    obtain ⟨w,hw,hwε⟩ := Metric.mem_closure_iff.mp hzX ε hε
    rw [dist_comm] at hwε
    let C := ball z ε∩ball (0:ℂ) 1
    have hC : IsPreconnected C := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hwC : w∈C := ⟨mem_ball.mpr hwε,(hXB hw).1⟩
    have hCG : C⊆ball (0:ℂ) 1\range γ := fun _ hz=>⟨hz.2,hεγ hz.1⟩
    exact ⟨ε,hε,(hComp w hw).symm ▸ hC.subset_connectedComponentIn hwC hCG⟩
  refine ⟨α,β,D,E,hα,hβ,hUnion,hInter,hJ.isClosed.isOpen_filledHull_sdiff,hK.isClosed.isOpen_filledHull_sdiff,
    hJ.nonempty_filledHull_sdiff,hK.nonempty_filledHull_sdiff,hJ.isConnected_filledHull_sdiff.isPreconnected,
    hK.isConnected_filledHull_sdiff.isPreconnected,hDis,hDC,hEC,hDcomp,hEcomp, hJ.frontier_filledHull_sdiff,
    hK.frontier_filledHull_sdiff,?_,?_⟩
  · exact near (range α) D hJ.frontier_filledHull_sdiff hαS hDC hDcomp
  · exact near (range β) E hK.frontier_filledHull_sdiff hβS hEC hEcomp

end GeneralMultibrot.CanonicalFullContinuum
