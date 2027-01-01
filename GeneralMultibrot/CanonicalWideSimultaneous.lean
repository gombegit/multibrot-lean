/-
Private general-degree Multibrot. Actual wide marked side classes
on a complete ordinary side partition have simultaneous simple
disjoint geodesic representatives. Nonlinking is derived from the
genuine interlacing width product and deck-equivariant side midpoint
choice; the only distinctness hypothesis is inequivalence of classes
under actual deck transport, exactly AL §5.2/4.1.
-/
module
public import GeneralMultibrot.CanonicalCoherentSideMarkers
public import GeneralMultibrot.CanonicalSimultaneousGeodesics
public import GeneralMultibrot.CanonicalMarkedOverflowWidth

@[expose] public section
open Set Filter Topology Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open FoliatedRectangleFlow (Bx)

lemma flip_vertical {W s y : ℝ} :
    rt W ((s:ℂ)+y*I)=((W-s:ℝ):ℂ)+((1-y:ℝ):ℂ)*I := by
  unfold rt
  push_cast
  ring

lemma approach_flip_zero : Tendsto (fun y : ℝ=>1-y) (𝓝[>] (0:ℝ)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((by fun_prop : Continuous (fun y : ℝ=>1-y)).continuousAt.tendsto :
      Tendsto (fun y : ℝ=>1-y) (𝓝 (0:ℝ)) (𝓝 (1-0))).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change 0<y at hy
    change 1-y<1
    linarith
lemma approach_flip_one : Tendsto (fun y : ℝ=>1-y) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((by fun_prop : Continuous (fun y : ℝ=>1-y)).continuousAt.tendsto :
      Tendsto (fun y : ℝ=>1-y) (𝓝 (1:ℝ)) (𝓝 (1-1))).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change y<1 at hy
    change 0<1-y
    linarith

/-- Actual same rectangle with reversed orientation of the two marked
boundary sides. The conformal coordinate uses a holomorphic half-turn. -/
theorem MarkedHPRectangle.reverse {W : ℝ} {A B : Set ℝ} {F G : ℂ→ℂ}
    (H : MarkedHPRectangle W A B F G) :
    MarkedHPRectangle W B A (F∘rt W) (rt W∘G) := by
  refine ⟨H.pos,H.d.comp (rt_diff W).differentiableOn (fun _ hz=>rt_bx hz),
    (rt_diff W).comp_differentiableOn H.d',H.m.comp (fun _ hz=>rt_bx hz),
    (fun _ hz=>rt_bx (H.m' hz)),?_,?_,?_,?_⟩
  · intro z hz;dsimp [Function.comp_def];rw [H.l _ (rt_bx hz),rt_rt]
  · intro z hz;dsimp [Function.comp_def];rw [rt_rt,H.r z hz]
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := H.fin (W-s) (by constructor <;> linarith [hs.1,hs.2])
    refine ⟨x,hx,?_⟩
    have he := hlim.comp approach_flip_zero
    refine he.congr' ?_
    filter_upwards with y
    change F (((W-s:ℝ):ℂ)+((1-y:ℝ):ℂ)*I)=F (rt W ((s:ℂ)+y*I))
    rw [flip_vertical]
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := H.start (W-s) (by constructor <;> linarith [hs.1,hs.2])
    refine ⟨x,hx,?_⟩
    have he := hlim.comp approach_flip_one
    refine he.congr' ?_
    filter_upwards with y
    change F (((W-s:ℝ):ℂ)+((1-y:ℝ):ℂ)*I)=F (rt W ((s:ℂ)+y*I))
    rw [flip_vertical]

/-- Actual marked side rectangle transported through the genuine deck.
The width is exactly unchanged and both interval marks are their true
deck-composed ordinary intervals. -/
theorem actual_deck_marked_rectangle {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {S₀ : MarkedSidePartition ι} {base : ι} (A B : LiftedHPSide H S₀ base)
    {W : ℝ} {F G : ℂ→ℂ} (R : MarkedHPRectangle W A.ideal B.ideal F G)
    {T T' : ℂ→ℂ} (Dk : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    ∃ F' G',MarkedHPRectangle W (A.transport Dk).ideal (B.transport Dk).ideal F' G' := by
  let M₀ := realMobius a b c d
  let V := se (h base)∘T'∘sl (h base)
  have hh := H.pos base
  have hdet : 0<a*d-b*c := by rw [M.det];norm_num
  have hcd : c≠0∨d≠0 := by
    by_contra! e
    obtain ⟨hc,hd⟩ := e
    have he := M.det
    simp [hc,hd] at he
  have Mmap := realMobius_maps hdet
  have Md : DifferentiableOn ℂ M₀ upperHP := fun z hz=>by
    have hn := realMobius_den hcd hz
    have hd : DifferentiableAt ℂ M₀ z := by
      change DifferentiableAt ℂ (fun w : ℂ=>((a:ℂ)*w+b)/((c:ℂ)*w+d)) z
      fun_prop (disch:=assumption)
    exact hd.differentiableWithinAt
  have Vmap : MapsTo V upperHP upperHP := (se_maps hh).comp (Dk.m'.comp (sl_maps hh))
  have Vd : DifferentiableOn ℂ V upperHP := (se_diff _).differentiableOn.comp
    (Dk.d'.comp (sl_diff _) (sl_maps hh)) (Dk.m'.comp (sl_maps hh))
  have hM : ∀ z∈upperHP,M₀ z=se (h base) (T (sl (h base) z)) := by
    intro z hz
    have e := M.eq _ (sl_maps hh hz)
    change se (h base) (T (sl (h base) z))*((c:ℂ)*se (h base) (sl (h base) z)+d)=
      (a:ℂ)*se (h base) (sl (h base) z)+b at e
    rw [se_sl hh hz] at e
    exact (div_eq_iff (realMobius_den hcd hz)).mpr e.symm
  have hL : ∀ z∈upperHP,V (M₀ z)=z := by
    intro z hz
    dsimp [V]
    rw [hM z hz,sl_se hh (Dk.m (sl_maps hh hz)),Dk.l _ (sl_maps hh hz),se_sl hh hz]
  have hR : ∀ z∈upperHP,M₀ (V z)=z := by
    intro z hz
    rw [hM _ (Vmap hz)]
    dsimp [V]
    rw [sl_se hh (Dk.m' (sl_maps hh hz)),Dk.r _ (sl_maps hh hz),se_sl hh hz]
  let F' := M₀∘F
  let G' := G∘V
  have transfer {S : LiftedHPSide H S₀ base} {k : ℝ} (hk : k∈S.ideal) :
      ∃ k'∈(S.transport Dk).ideal,Tendsto M₀ (𝓝 (k:ℂ)) (𝓝 (k':ℂ)) := by
    obtain ⟨x,hx,rfl⟩ := hk
    have hn := hpEndMark_deck_eq H S.L Dk M x
    let k' := hpEndMark H (S.L.trans Dk) x
    have hnc : (c:ℂ)*hpEndMark H S.L x+d≠0 := by exact_mod_cast hn.1
    have hc : ContinuousAt M₀ (hpEndMark H S.L x:ℂ) := by
      unfold M₀ realMobius
      fun_prop (disch:=assumption)
    have eq : M₀ (hpEndMark H S.L x:ℂ)=(k':ℂ) := by
      change realMobius a b c d (hpEndMark H S.L x:ℂ)=((hpEndMark H (S.L.trans Dk) x:ℝ):ℂ)
      unfold realMobius
      exact_mod_cast hn.2.symm
    have he := hc.tendsto
    rw [eq] at he
    exact ⟨k',⟨x,hx,rfl⟩,he⟩
  refine ⟨F',G',⟨R.pos,Md.comp R.d R.m,R.d'.comp Vd Vmap,Mmap.comp R.m,R.m'.comp Vmap,?_,?_,?_,?_⟩⟩
  · intro z hz;dsimp [F',G'];rw [hL _ (R.m hz),R.l z hz]
  · intro z hz;dsimp [F',G'];rw [R.r _ (Vmap hz),hR z hz]
  · intro s hs
    obtain ⟨k,hk,hlim⟩ := R.start s hs
    obtain ⟨k',hk',hm⟩ := transfer hk
    exact ⟨k',hk',hm.comp hlim⟩
  · intro s hs
    obtain ⟨k,hk,hlim⟩ := R.fin s hs
    obtain ⟨k',hk',hm⟩ := transfer hk
    exact ⟨k',hk',hm.comp hlim⟩

/-- If two chosen midpoint markers are strictly ordered, their lifted
actual ordinary side intervals are in that same strict order. Distinct
markers force disjoint intervals, not merely different labels. -/
lemma actual_mark_order_intervals {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {S₀ : MarkedSidePartition ι} {base : ι} (A B : LiftedHPSide H S₀ base)
    (hAB : A.chosen<B.chosen) :
    ∀ x∈A.ideal,∀ y∈B.ideal,x<y := by
  have hdis := actual_lifted_sides_distinct_mark_disjoint A B hAB.ne
  have hA := A.chosen_mem
  have hB := B.chosen_mem
  rw [A.interval] at hA
  rw [B.interval] at hB
  rw [A.interval,B.interval] at hdis
  have hEnds : A.right≤B.left := by
    by_contra! hn
    have h1 : max A.left B.left<min A.right B.right := by
      exact max_lt (lt_min A.left_lt_right (by linarith [hA.1,hB.2])) 
        (lt_min hn B.left_lt_right)
    obtain ⟨z,hz₁,hz₂⟩ := exists_between h1
    exact disjoint_left.mp hdis ⟨(le_max_left _ _).trans_lt hz₁,hz₂.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hz₁,hz₂.trans_le (min_le_right _ _)⟩
  intro x hx y hy
  rw [A.interval] at hx
  rw [B.interval] at hy
  exact hx.2.trans (hEnds.trans_lt hy.1)

structure WideMarkedSideClass {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) (S₀ : MarkedSidePartition ι) (base : ι) where
  left : LiftedHPSide H S₀ base
  right : LiftedHPSide H S₀ base
  ord : left.chosen<right.chosen
  W : ℝ
  wide : 1<W
  F : ℂ→ℂ
  G : ℂ→ℂ
  rectangle : MarkedHPRectangle W left.ideal right.ideal F G

/-- Actual lifted copies of two wide classes cannot have interlacing
chosen marks. If the real HP deck crosses infinity between the two
sides, reverse the genuine transported rectangle first. -/
theorem actual_wide_deck_nonlinked {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {S₀ : MarkedSidePartition ι} {base : ι}
    (R S : WideMarkedSideClass H S₀ base)
    {T T' : ℂ→ℂ} (Dk : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    HPNonlinked ((a*R.left.chosen+b)/(c*R.left.chosen+d))
      ((a*R.right.chosen+b)/(c*R.right.chosen+d)) S.left.chosen S.right.chosen := by
  obtain ⟨F',G',R'⟩ := actual_deck_marked_rectangle H R.left R.right R.rectangle Dk M
  let L := R.left.transport Dk
  let U := R.right.transport Dk
  rw [←(R.left.transported_chosen Dk M).2,←(R.right.transported_chosen Dk M).2]
  change HPNonlinked L.chosen U.chosen S.left.chosen S.right.chosen
  have nonlink : ∀ (A B : LiftedHPSide H S₀ base) (Rm : MarkedHPRectangle R.W A.ideal B.ideal F' G'),
      A.chosen≤B.chosen→
      ¬(A.chosen<S.left.chosen ∧ S.left.chosen<B.chosen ∧ B.chosen<S.right.chosen) ∧
      ¬(S.left.chosen<A.chosen ∧ A.chosen<S.right.chosen ∧ S.right.chosen<B.chosen) := by
    intro A B Rm hAB
    constructor
    · rintro ⟨h1,h2,h3⟩
      have o1 := actual_mark_order_intervals A S.left h1
      have o2 := actual_mark_order_intervals S.left B h2
      have o3 := actual_mark_order_intervals B S.right h3
      have hw := actual_linked_rectangle_width Rm S.rectangle
        (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
          fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
      nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
    · rintro ⟨h1,h2,h3⟩
      have o1 := actual_mark_order_intervals S.left A h1
      have o2 := actual_mark_order_intervals A S.right h2
      have o3 := actual_mark_order_intervals S.right B h3
      have hw := actual_linked_rectangle_width S.rectangle Rm
        (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
          fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
      nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
  rcases le_total L.chosen U.chosen with hLU|hUL
  · simpa [HPNonlinked,min_eq_left hLU,max_eq_right hLU,min_eq_left S.ord.le,max_eq_right S.ord.le] using
      nonlink L U R' hLU
  · have R'' := R'.reverse
    -- the same two length-area inequalities hold in reversed rectangle coordinates
    have nn : ¬(U.chosen<S.left.chosen∧S.left.chosen<L.chosen∧L.chosen<S.right.chosen) ∧
        ¬(S.left.chosen<U.chosen∧U.chosen<S.right.chosen∧S.right.chosen<L.chosen) := by
      constructor
      · rintro ⟨h1,h2,h3⟩
        have o1 := actual_mark_order_intervals U S.left h1
        have o2 := actual_mark_order_intervals S.left L h2
        have o3 := actual_mark_order_intervals L S.right h3
        have hw := actual_linked_rectangle_width R'' S.rectangle
          (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
            fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
        nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
      · rintro ⟨h1,h2,h3⟩
        have o1 := actual_mark_order_intervals S.left U h1
        have o2 := actual_mark_order_intervals U S.right h2
        have o3 := actual_mark_order_intervals S.right L h3
        have hw := actual_linked_rectangle_width S.rectangle R''
          (fun x hx y hy z hz w hw=>⟨o1 x hx z hz,o2 z hz y hy,
            fun he=>not_le_of_gt (o3 y hy w hw) he.2⟩)
        nlinarith [R.wide,S.wide,mul_pos (sub_pos.mpr R.wide) (sub_pos.mpr S.wide)]
    simpa [HPNonlinked,min_eq_right hUL,max_eq_left hUL,min_eq_left S.ord.le,max_eq_right S.ord.le] using nn


/-- For the genuine system of ordinary marked sides, any family of
distinct actual wide side classes has simultaneous simple disjoint
geodesic representatives. Distinctness concerns the entire lifted
side pair under physical deck transport, not selected points. -/
theorem actual_simultaneous_wide_side_representatives {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {S₀ : MarkedSidePartition ι} {base : ι} {κ : Type*}
    (R : κ→WideMarkedSideClass H S₀ base)
    (hDistinct : ∀ i j, i≠j→∀ (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T'),
      ¬(((R i).left.transport L).ideal=(R j).left.ideal ∧
         ((R i).right.transport L).ideal=(R j).right.ideal ∨
        ((R i).left.transport L).ideal=(R j).right.ideal ∧
         ((R i).right.transport L).ideal=(R j).left.ideal)) :
    (∀ i,InjOn (P base∘sl (h base)) (hpGeodesic (R i).left.chosen (R i).right.chosen)) ∧
      Pairwise (fun i j=>Disjoint
        ((P base∘sl (h base)) '' hpGeodesic (R i).left.chosen (R i).right.chosen)
        ((P base∘sl (h base)) '' hpGeodesic (R j).left.chosen (R j).right.chosen)) := by
  let Q : κ→PickedHPArc H base := fun i=>⟨(R i).left.chosen,(R i).right.chosen,(R i).ord,
    (R i).left.chosenPoint,(R i).right.chosenPoint⟩
  change (∀ i,InjOn (P base∘sl (h base)) (hpGeodesic (Q i).a (Q i).b)) ∧
    Pairwise (fun i j=>Disjoint ((P base∘sl (h base)) '' hpGeodesic (Q i).a (Q i).b)
      ((P base∘sl (h base)) '' hpGeodesic (Q j).a (Q j).b))
  apply actual_simultaneous_geodesic_representatives H base Q
  · intro i j T T' L a b c d M
    exact actual_wide_deck_nonlinked (R i) (R j) L M
  · intro i j hij T T' L a b c d M hEq
    apply hDistinct i j hij T T' L
    change HPEndsSame ((a*(R i).left.chosen+b)/(c*(R i).left.chosen+d))
      ((a*(R i).right.chosen+b)/(c*(R i).right.chosen+d)) (R j).left.chosen (R j).right.chosen at hEq
    rw [←((R i).left.transported_chosen L M).2,←((R i).right.transported_chosen L M).2] at hEq
    have same (A B : LiftedHPSide H S₀ base) (he : A.chosen=B.chosen) : A.ideal=B.ideal :=
      (actual_lifted_sides_overlap A B ⟨A.chosen,A.chosen_mem,he.symm ▸ B.chosen_mem⟩).1
    rcases hEq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨same _ _ h₁,same _ _ h₂⟩
    · exact Or.inr ⟨same _ _ h₁,same _ _ h₂⟩

end GeneralMultibrot.CanonicalIdeal
