module

public import GeneralMultibrot.CenterPhaseJordan
public import GeneralMultibrot.ActualJuliaJordanHull

@[expose] public section

open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.CenterBasinJordan GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.ActualJuliaJordanHull GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPhaseContact

set_option maxHeartbeats 2000000

/-- The physical chord of a genuine closed Fatou phase chart joins
two distinct boundary points by a simple arc whose interior lies
in the open phase. -/
theorem closed_phase_join_boundary {U : Set ℂ} {z p q : ℂ}
    (G : ClosedPhaseChart U z) (hp : p∈closure U) (hq : q∈closure U)
    (hpU : p∉U) (hqU : q∉U) (hne : p≠q) :
    ∃ α : ℝ→ℂ,ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧
      α 0=p ∧ α 1=q ∧ (∀ t∈Ioo (0:ℝ) 1,α t∈U) ∧
      α '' Icc 0 1⊆closure U := by
  obtain ⟨x,hx,hxp⟩ := G.bijClosed.surjOn hp
  obtain ⟨y,hy,hyq⟩ := G.bijClosed.surjOn hq
  have hxy : x≠y := by intro he; exact hne (hxp.symm.trans (he ▸ hyq))
  have hxN : ‖x‖=1 := by
    have hx1 := mem_closedBall_zero_iff.1 hx
    by_contra h
    have hxb : x∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne hx1 h)
    exact hpU (hxp ▸ G.bijInner.mapsTo hxb)
  have hyN : ‖y‖=1 := by
    have hy1 := mem_closedBall_zero_iff.1 hy
    by_contra h
    have hyb : y∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne hy1 h)
    exact hqU (hyq ▸ G.bijInner.mapsTo hyb)
  let α := G.H∘chord x y
  have hch : MapsTo (chord x y) (Icc 0 1) (closedBall 0 1) :=
    chord_closed_ball hxN hyN hxy
  have hα : ContinuousOn α (Icc 0 1) := G.cont.comp (show Continuous (chord x y) from by unfold chord;fun_prop).continuousOn hch
  have hαi : InjOn α (Icc 0 1) := by
    intro t ht s hs he
    exact chord_inj hxy (G.bijClosed.injOn (hch ht) (hch hs) he)
  refine ⟨α,hα,hαi,by simpa [α,chord] using hxp,by simpa [α,chord] using hyq,?_,?_⟩
  · intro t ht
    exact G.bijInner.mapsTo ((chord_open_ball_iff hxN hyN hxy).2 ht)
  · rintro _ ⟨t,ht,rfl⟩
    exact G.bijClosed.mapsTo (hch ht)

/-- Two physical interior arcs joining the same distinct endpoints
through disjoint open phases make a true Jordan loop. Its interior
contacts both phases. -/
theorem two_phase_arcs_jordan {U V K : Set ℂ} (hDis : Disjoint U V)
    {p q : ℂ} (hpU : p∉U) (hpV : p∉V) (hqU : q∉U) (hqV : q∉V)
    {α β : ℝ→ℂ} (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαi : InjOn α (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    (hα0 : α 0=p) (hα1 : α 1=q) (hβ0 : β 0=q) (hβ1 : β 1=p)
    (hαU : ∀ t∈Ioo (0:ℝ) 1,α t∈U) (hβV : ∀ t∈Ioo (0:ℝ) 1,β t∈V)
    (hαK : α '' Icc 0 1⊆K) (hβK : β '' Icc 0 1⊆K) :
    ∃ C : Set ℂ,IsJordanCurve C ∧ C⊆K ∧ (C∩U).Nonempty ∧ (C∩V).Nonempty := by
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
    ⟨γ (3/2),mem_image_of_mem _ (by norm_num),?_⟩⟩
  · rw [hγL _ (by norm_num)]; exact hαU _ (by norm_num)
  · rw [hγR _ (by norm_num)]; exact hβV _ (by norm_num)

/-- Distinct actual Jordan Fatou phases share at most one closure
point. If they shared two, their two physical chords would form
a Jordan curve whose inside meets both components of int K,
contradicting connectedness of that inside. -/
theorem actual_distinct_closed_fatou_contact {d : ℕ} (hd : 2≤d) {c x y : ℂ}
    (G : ClosedPhaseChart (fatouComponent d c x) x)
    (H : ClosedPhaseChart (fatouComponent d c y) y)
    (hne : fatouComponent d c x≠fatouComponent d c y) :
    (closure (fatouComponent d c x)∩closure (fatouComponent d c y)).Subsingleton := by
  let U := fatouComponent d c x
  let V := fatouComponent d c y
  have hUo : IsOpen U := fatouComponent_isOpen d c x
  have hVo : IsOpen V := fatouComponent_isOpen d c y
  have hDis : Disjoint U V := by
    refine Set.disjoint_left.2 fun z hzU hzV=>hne ?_
    exact (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
  have hUVK : closure U⊆filledJuliaSet d c ∧ closure V⊆filledJuliaSet d c :=
    ⟨closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c),
      closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)⟩
  have hAwayU : ∀ p∈closure V,p∉U := by
    intro p hp hpU
    obtain ⟨z,hzU,hzV⟩ := mem_closure_iff_nhds.1 hp U (hUo.mem_nhds hpU)
    exact Set.disjoint_left.1 hDis hzU hzV
  have hAwayV : ∀ p∈closure U,p∉V := by
    intro p hp hpV
    obtain ⟨z,hzV,hzU⟩ := mem_closure_iff_nhds.1 hp V (hVo.mem_nhds hpV)
    exact Set.disjoint_left.1 hDis hzU hzV
  intro p hp q hq
  by_contra! hpq
  obtain ⟨α,hα,hαi,hα0,hα1,hαU,hαK⟩ := closed_phase_join_boundary G hp.1 hq.1
    (hAwayU p hp.2) (hAwayU q hq.2) hpq
  obtain ⟨β,hβ,hβi,hβ0,hβ1,hβV,hβK⟩ := closed_phase_join_boundary H hq.2 hp.2
    (hAwayV q hq.1) (hAwayV p hp.1) hpq.symm
  obtain ⟨C,hC,hCK,hCU,hCV⟩ := two_phase_arcs_jordan hDis
    (hAwayU p hp.2) (hAwayV p hp.1) (hAwayU q hq.2) (hAwayV q hq.1)
    hα hβ hαi hβi hα0 hα1 hβ0 hβ1 hαU hβV
    (hαK.trans hUVK.1) (hβK.trans hUVK.2)
  let D := filledHull C\C
  have hD : IsPreconnected D := hC.isConnected_filledHull_sdiff.isPreconnected
  have hDK : D⊆interior (filledJuliaSet d c) := actual_jordan_inside_filled hd hC hCK
  obtain ⟨u,huC,huU⟩ := hCU
  obtain ⟨v,hvC,hvV⟩ := hCV
  have huCl : u∈closure D := (show u∈frontier D from hC.frontier_filledHull_sdiff ▸ huC).1
  have hvCl : v∈closure D := (show v∈frontier D from hC.frontier_filledHull_sdiff ▸ hvC).1
  obtain ⟨u',hu'U,hu'D⟩ := mem_closure_iff_nhds.1 huCl U (hUo.mem_nhds huU)
  obtain ⟨v',hv'V,hv'D⟩ := mem_closure_iff_nhds.1 hvCl V (hVo.mem_nhds hvV)
  have hDU : D⊆U := by
    have h := hD.subset_connectedComponentIn hu'D hDK
    rwa [← connectedComponentIn_eq hu'U] at h
  exact Set.disjoint_left.1 hDis (hDU hv'D) hv'V

/-- In particular distinct phases of every actual superattracting
unicritical center have at most one physical contact. -/
theorem center_phase_closures_subsingleton_intersection {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) {i j : ℕ} (hi : i<p) (hj : j<p) (hij : i≠j) :
    (closure (fatouComponent d c ((criticalIter d c)^[i] 0))∩
      closure (fatouComponent d c ((criticalIter d c)^[j] 0))).Subsingleton := by
  obtain ⟨G⟩ := actual_center_all_phase_charts hd hc i hi
  obtain ⟨H⟩ := actual_center_all_phase_charts hd hc j hj
  exact actual_distinct_closed_fatou_contact hd G H (center_actual_phase_distinct hd hc hi hj hij)

end GeneralMultibrot.CenterPhaseContact
