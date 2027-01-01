module

public import GeneralMultibrot.CenterPhaseContact
public import GeneralMultibrot.PrimitivePathArcs
public import Mathlib.Topology.Separation.Connected

@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.CenterPhaseContact GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.ActualJuliaJordanHull GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveRegulatedCore

namespace GeneralMultibrot.CenterContactChain

set_option maxHeartbeats 2000000

theorem two_phase_arcs_jordan_full {U V K : Set ℂ} (hDis : Disjoint U V)
    {p q : ℂ} (hpU : p∉U) (hpV : p∉V) (hqU : q∉U) (hqV : q∉V)
    {α β : ℝ→ℂ} (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαi : InjOn α (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    (hα0 : α 0=p) (hα1 : α 1=q) (hβ0 : β 0=q) (hβ1 : β 1=p)
    (hαU : ∀ t∈Ioo (0:ℝ) 1,α t∈U) (hβV : ∀ t∈Ioo (0:ℝ) 1,β t∈V)
    (hαK : α '' Icc 0 1⊆K) (hβK : β '' Icc 0 1⊆K) :
    ∃ C : Set ℂ,IsJordanCurve C ∧ C⊆K ∧ (C∩U).Nonempty ∧ (C∩V).Nonempty ∧
      α '' Icc 0 1⊆C ∧ β '' Icc 0 1⊆C := by
  let γ := fun t : ℝ=>if t≤1 then α t else β (t-1)
  have hγL : ∀ t∈Icc (0:ℝ) 1,γ t=α t := fun t ht=>if_pos ht.2
  have hγR : ∀ t∈Icc (1:ℝ) 2,γ t=β (t-1) := by
    intro t ht
    by_cases h : t=1
    · subst t; simp [γ,hα1,hβ0]
    · exact if_neg fun ht' => h (le_antisymm ht' ht.1)
  have hshift : MapsTo (fun t : ℝ=>t-1) (Icc 1 2) (Icc 0 1) := by
    intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hγc : ContinuousOn γ (Icc (0:ℝ) 2) := by
    have hL : ContinuousOn γ (Icc 0 1) := hα.congr hγL
    have hR : ContinuousOn γ (Icc 1 2) := (hβ.comp (continuous_id.sub continuous_const).continuousOn hshift).congr hγR
    apply (hL.union_of_isClosed hR isClosed_Icc isClosed_Icc).mono
    intro t ht
    rcases le_total t 1 with h|h
    · exact Or.inl ⟨ht.1,h⟩
    · exact Or.inr ⟨h,ht.2⟩
  have hγ0 : γ 0=p := by simp [γ,hα0]
  have hγ2 : γ 2=p := by norm_num [γ,hβ1]
  have hαaway : ∀ t∈Icc (0:ℝ) 1,α t∉V := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; rwa [hα0]
    · rcases ht.2.eq_or_lt with h'|h'
      · subst t; rwa [hα1]
      · exact fun hz=>Set.disjoint_left.1 hDis (hαU t ⟨h,h'⟩) hz
  have hγi : InjOn γ (Ico (0:ℝ) 2) := by
    intro s hs t ht he
    by_cases hS : s≤1 <;> by_cases hT : t≤1
    · rw [hγL s ⟨hs.1,hS⟩,hγL t ⟨ht.1,hT⟩] at he
      exact hαi ⟨hs.1,hS⟩ ⟨ht.1,hT⟩ he
    · rw [hγL s ⟨hs.1,hS⟩,hγR t ⟨le_of_not_ge hT,ht.2.le⟩] at he
      exfalso
      exact hαaway s ⟨hs.1,hS⟩ (he.symm ▸ hβV (t-1) ⟨by linarith,by linarith [ht.2]⟩)
    · rw [hγR s ⟨le_of_not_ge hS,hs.2.le⟩,hγL t ⟨ht.1,hT⟩] at he
      exfalso
      exact hαaway t ⟨ht.1,hT⟩ (he ▸ hβV (s-1) ⟨by linarith,by linarith [hs.2]⟩)
    · rw [hγR s ⟨le_of_not_ge hS,hs.2.le⟩,hγR t ⟨le_of_not_ge hT,ht.2.le⟩] at he
      have h := hβi (show s-1∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith [hs.2]⟩)
        (show t-1∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith [ht.2]⟩) he
      linarith
  let C := γ '' Icc (0:ℝ) 2
  have hC : IsJordanCurve C := TauCeti.isJordanCurve_image_Icc (by norm_num) hγc (hγ0.trans hγ2.symm) hγi
  have hCK : C⊆K := by
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t 1 with h|h
    · rw [hγL t ⟨ht.1,h⟩]
      exact hαK (mem_image_of_mem _ ⟨ht.1,h⟩)
    · rw [hγR t ⟨h,ht.2⟩]
      exact hβK (mem_image_of_mem _ (hshift ⟨h,ht.2⟩))
  refine ⟨C,hC,hCK,⟨γ (1/2),mem_image_of_mem _ (by norm_num),?_⟩,
    ⟨γ (3/2),mem_image_of_mem _ (by norm_num),?_⟩,?_,?_⟩
  · rw [hγL _ (by norm_num)]; exact hαU _ (by norm_num)
  · rw [hγR _ (by norm_num)]; exact hβV _ (by norm_num)
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,⟨hu.1,by linarith [hu.2]⟩,hγL u hu⟩
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨u+1,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
    rw [hγR _ ⟨by linarith [hu.1],by linarith [hu.2]⟩]
    simp

/-- No finite chain of other physical Jordan Fatou closures can join
two different contact points of a fixed actual Fatou closure. This
is stronger than the no-simple-cycle property of the corresponding
bipartite component/contact incidence graph. -/
theorem no_actual_fatou_contact_chain {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c x : ℂ} (G : ClosedPhaseChart (fatouComponent d c x) x)
    (z a : ℕ→ℂ)
    (hcharts : ∀ j<n,Nonempty (ClosedPhaseChart (fatouComponent d c (z j)) (z j)))
    (hne : ∀ j<n,fatouComponent d c (z j)≠fatouComponent d c x)
    (ha : ∀ j<n,a j∈closure (fatouComponent d c (z j)) ∧
      a (j+1)∈closure (fatouComponent d c (z j)))
    (ha0 : a 0∈closure (fatouComponent d c x))
    (han : a n∈closure (fatouComponent d c x)) :
    a 0=a n := by
  by_contra! hpq
  let U := fatouComponent d c x
  let K := filledJuliaSet d c
  let V := ⋃ j : Fin n,closure (fatouComponent d c (z j))
  have hUo : IsOpen U := fatouComponent_isOpen d c x
  have hUK : closure U⊆K := closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset)
    (isClosed_filledJuliaSet hd c)
  have hDis (j : Fin n) : Disjoint (fatouComponent d c (z j)) U := by
    refine Set.disjoint_left.2 fun v hv hu=>hne j j.isLt ?_
    exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hu).symm
  have hVK : V⊆K := by
    intro v hv
    obtain ⟨j,hj⟩ := mem_iUnion.1 hv
    exact closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset)
      (isClosed_filledJuliaSet hd c) hj
  have hVU : V⊆Uᶜ := by
    intro v hv hvU
    obtain ⟨j,hj⟩ := mem_iUnion.1 hv
    obtain ⟨u,huU,huJ⟩ := mem_closure_iff_nhds.1 hj U (hUo.mem_nhds hvU)
    exact Set.disjoint_left.1 (hDis j) huJ huU
  have hVfinite : (V∩closure U).Finite := by
    rw [show V∩closure U=⋃ j : Fin n,closure (fatouComponent d c (z j))∩closure U by
      ext w; simp [V]]
    apply Set.finite_iUnion
    intro j
    obtain ⟨H⟩ := hcharts j j.isLt
    exact (actual_distinct_closed_fatou_contact hd H G (hne j j.isLt)).finite
  have hStep : ∀ j<n,JoinedIn V (a j) (a (j+1)) := by
    intro j hj
    obtain ⟨H⟩ := hcharts j hj
    have hJ : IsPathConnected (closure (fatouComponent d c (z j))) := by
      rw [← H.bijClosed.image_eq]
      exact ((convex_closedBall (0:ℂ) 1).isPathConnected
        ⟨0,mem_closedBall_self zero_le_one⟩).image' H.cont
    exact (hJ.joinedIn _ (ha j hj).1 _ (ha j hj).2).mono
      (fun w hw=>mem_iUnion.2 ⟨⟨j,hj⟩,hw⟩)
  have ha0V : a 0∈V := mem_iUnion.2 ⟨⟨0,hn⟩,(ha 0 hn).1⟩
  have hJoined : ∀ k≤n,JoinedIn V (a 0) (a k) := by
    intro k
    induction k with
    | zero=>intro _; exact JoinedIn.refl ha0V
    | succ k ih=>
      intro hk
      exact (ih (by omega)).trans (hStep k (by omega))
  have hpath := hJoined n le_rfl
  have hanV : a n∈V := hpath.mem.2
  let p := a 0
  let q := a n
  have hpU : p∉U := hVU ha0V
  have hqU : q∉U := hVU hanV
  obtain ⟨α,hα,hαi,hα0,hα1,hαU,hαK⟩ :=
    closed_phase_join_boundary G ha0 han hpU hqU hpq
  obtain ⟨B,hBV,γ,l,r,hlr,hγ,hγi,hγ0,hγ1,hγB⟩ := arc_of_path hpath.symm
  have hlr' : l<r := by
    by_contra! h
    have he : l=r := le_antisymm hlr h
    exact hpq (hγ1.symm.trans (he ▸ hγ0))
  let ψ := fun t : ℝ=>l+(r-l)*t
  have hψ : MapsTo ψ (Icc 0 1) (Icc l r) := by
    intro t ht
    dsimp [ψ]
    exact ⟨by nlinarith [ht.1,sub_nonneg.2 hlr],by nlinarith [ht.2,sub_nonneg.2 hlr]⟩
  let β := γ∘ψ
  have hβ : ContinuousOn β (Icc 0 1) := hγ.comp (by unfold ψ; fun_prop) hψ
  have hβi : InjOn β (Icc 0 1) := by
    intro u hu v hv he
    have h := hγi (hψ hu) (hψ hv) he
    dsimp [ψ] at h
    exact mul_left_cancel₀ (sub_ne_zero.2 hlr'.ne') (add_left_cancel h)
  have hβ0 : β 0=q := by simpa [β,ψ] using hγ0
  have hβ1 : β 1=p := by simpa [β,ψ,add_sub_cancel] using hγ1
  have hβV : β '' Icc 0 1⊆V := by
    rintro _ ⟨t,ht,rfl⟩
    apply hBV
    rw [←hγB]
    exact ⟨ψ t,hψ ht,rfl⟩
  let V' := (U∪{p,q})ᶜ
  have hDis' : Disjoint U V' := Set.disjoint_left.2 fun z hz h=>h (Or.inl hz)
  have hpV' : p∉V' := fun h=>h (Or.inr (by simp))
  have hqV' : q∉V' := fun h=>h (Or.inr (by simp))
  have hβV' : ∀ t∈Ioo (0:ℝ) 1,β t∈V' := by
    intro t ht
    intro hbad
    rcases hbad with hU|hEnd
    · exact hVU (hβV ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩) hU
    · simp only [mem_insert_iff,mem_singleton_iff] at hEnd
      rcases hEnd with h|h
      · have he := hβi ⟨ht.1.le,ht.2.le⟩ (by norm_num : (1:ℝ)∈Icc 0 1) (h.trans hβ1.symm)
        linarith [ht.2]
      · have he := hβi ⟨ht.1.le,ht.2.le⟩ (by norm_num : (0:ℝ)∈Icc 0 1) (h.trans hβ0.symm)
        linarith [ht.1]
  obtain ⟨C,hC,hCK,hCU,_,_,hβC⟩ :=
    two_phase_arcs_jordan_full hDis' hpU hpV' hqU hqV' hα hβ hαi hβi
      hα0 hα1 hβ0 hβ1 hαU hβV' (hαK.trans hUK) (hβV.trans hVK)
  let D := filledHull C\C
  have hD : IsPreconnected D := hC.isConnected_filledHull_sdiff.isPreconnected
  have hDK : D⊆interior K := actual_jordan_inside_filled hd hC hCK
  obtain ⟨u,huC,huU⟩ := hCU
  have huCl : u∈closure D := (show u∈frontier D from hC.frontier_filledHull_sdiff ▸ huC).1
  obtain ⟨u',hu'U,hu'D⟩ := mem_closure_iff_nhds.1 huCl U (hUo.mem_nhds huU)
  have hDU : D⊆U := by
    have h := hD.subset_connectedComponentIn hu'D hDK
    rwa [← connectedComponentIn_eq hu'U] at h
  have hCU : C⊆closure U := by
    rw [←hC.frontier_filledHull_sdiff]
    exact (show frontier D⊆closure D from fun _ hz=>hz.1).trans (closure_mono hDU)
  have hβfin : (β '' Icc (0:ℝ) 1).Finite :=
    hVfinite.subset fun u hu=>⟨hβV hu,hCU (hβC hu)⟩
  have hβpre : IsPreconnected (β '' Icc 0 1) := isPreconnected_Icc.image _ hβ
  exact (hβpre.infinite_of_nontrivial
    ⟨p,⟨1,by norm_num,hβ1⟩,q,⟨0,by norm_num,hβ0⟩,hpq⟩) hβfin

end GeneralMultibrot.CenterContactChain
