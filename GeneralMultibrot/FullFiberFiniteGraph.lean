/-
Finite cut bridge for ordinary parameter fibers. Invert the actual
unbounded closed cuts through a point off the cut family: they become
compact cuts with a common infinity point. The existing checked
Janiszewski theorem then gives the finite same-component criterion.
This is not a claim about arbitrary finite physical cuts.
-/
module
public import GeneralMultibrot.FullParameterFiber
public import GeneralMultibrot.ActualRationalFibers
public import GeneralMultibrot.ActualStarCellIntersection
public import GeneralMultibrot.ActualAnchoredFinitePairCuts
public import GeneralMultibrot.ActualDynamicalSectorSeparation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualStarCellIntersection
open GeneralMultibrot.ActualAnchoredFinitePairCuts
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.PlanarTopologyFacts
open GeneralMultibrot.FullParameterFiber

namespace GeneralMultibrot.FullFiberFiniteGraph
set_option maxHeartbeats 2500000

/-- Choose an inversion pole in an open complement, away from both
specified points. The elementary two-candidate argument is the one
already used in ActualStarCellIntersection.component_union_iff. -/
private theorem exists_pole {S : Set ℂ} (hS : IsClosed S)
    {a b : ℂ} (ha : a ∉ S) :
    ∃ p : ℂ, p ≠ a ∧ p ≠ b ∧ p ∉ S := by
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.1 (hS.isOpen_compl.mem_nhds ha)
  let p₀ := a+(r/3:ℝ)
  let p₁ := a+(2*r/3:ℝ)
  have hp₀a : p₀≠a := by
    intro h
    have h' := congrArg Complex.re h
    dsimp [p₀] at h'
    simp at h'
    linarith
  have hp₁a : p₁≠a := by
    intro h
    have h' := congrArg Complex.re h
    dsimp [p₁] at h'
    simp at h'
    linarith
  have hp₀p₁ : p₀≠p₁ := by
    intro h
    have h' := congrArg Complex.re h
    dsimp [p₀,p₁] at h'
    simp at h'
    linarith
  have hp₀B : p₀∈ball a r := by
    rw [mem_ball_iff_norm]
    dsimp [p₀]
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have hp₁B : p₁∈ball a r := by
    rw [mem_ball_iff_norm]
    dsimp [p₁]
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  by_cases h : p₀=b
  · exact ⟨p₁,hp₁a,fun he=>hp₀p₁ (h.trans he.symm),hrSub hp₁B⟩
  · exact ⟨p₀,hp₀a,h,hrSub hp₀B⟩

/-- Finite unbounded closed cuts whose pair intersections are either
empty or connected and unbounded. Their pairwise intersections after
inversion are connected and all meet the common compactification point.
This covers both disjoint stars and cuts with one common unbounded arm. -/
theorem component_biUnion_iff {ι : Type*} (s : Finset ι) (D : ι → Set ℂ)
    (hD : ∀ i ∈ s, IsClosed (D i))
    (hU : ∀ i ∈ s, ¬ IsBounded (D i))
    (hI : ∀ i ∈ s, ∀ j ∈ s, D i ∩ D j = ∅ ∨
      (IsPreconnected (D i ∩ D j) ∧ ¬ IsBounded (D i ∩ D j)))
    {a b : ℂ} :
    b ∈ connectedComponentIn (⋃ i ∈ s, D i)ᶜ a ↔
      ∀ i ∈ s, b ∈ connectedComponentIn (D i)ᶜ a := by
  classical
  constructor
  · intro h i hi
    exact connectedComponentIn_mono _ (compl_subset_compl.2
      (fun z hz => mem_iUnion₂.2 ⟨i,hi,hz⟩)) h
  · intro hall
    by_cases hs : s = ∅
    · subst s
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,compl_empty]
      exact isPreconnected_univ.subset_connectedComponentIn (mem_univ a)
        subset_rfl (mem_univ b)
    have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.2 hs
    let U := ⋃ i ∈ s,D i
    have hUc : IsClosed U := isClosed_biUnion_finset hD
    have ha : a ∉ U := by
      intro h
      obtain ⟨i,hi,hai⟩ := mem_iUnion₂.1 h
      have he := hall i hi
      rw [connectedComponentIn_eq_empty (show a ∉ (D i)ᶜ from fun h=>h hai)] at he
      exact Set.notMem_empty _ he
    obtain ⟨p,hpa,hpb,hp⟩ := exists_pole hUc ha
    have hpD : ∀ i ∈ s,p ∉ D i := fun i hi h => hp (mem_iUnion₂.2 ⟨i,hi,h⟩)
    let I : ι → Set ℂ := fun i => invertedCut p (D i)
    have hIc : ∀ i ∈ s, IsCompact (I i) :=
      fun i hi => invertedCut_compact (hD i hi) (hU i hi) (hpD i hi)
    have h0 : ∀ i ∈ s,(0:ℂ) ∈ I i := fun i _ => mem_insert _ _
    have hIp : ∀ i ∈ s,∀ j ∈ s,IsPreconnected (I i ∩ I j) := by
      intro i hi j hj
      change IsPreconnected (invertedCut p (D i) ∩ invertedCut p (D j))
      rw [invertedCut_inter]
      rcases hI i hi j hj with he|⟨he,hu⟩
      · rw [he]
        simpa [invertedCut] using (isPreconnected_singleton : IsPreconnected ({0}:Set ℂ))
      · exact invertedCut_connected ((hD i hi).inter (hD j hj)) he hu
          (fun h => hpD i hi h.1)
    have hSame : ∀ i ∈ s,(b-p)⁻¹ ∈ connectedComponentIn (I i)ᶜ ((a-p)⁻¹) :=
      fun i hi => invert_component (hD i hi) hpa.symm hpb.symm (hall i hi)
    have hUnion : (⋃ i ∈ s,I i) = invertedCut p U := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,hz⟩ := mem_iUnion₂.1 hz
        rcases mem_invertedCut_iff.1 hz with he|he
        · exact mem_invertedCut_iff.2 (Or.inl he)
        · exact mem_invertedCut_iff.2 (Or.inr (mem_iUnion₂.2 ⟨i,hi,he⟩))
      · intro hz
        rcases mem_invertedCut_iff.1 hz with he|he
        · obtain ⟨i,hi⟩ := hs'
          exact mem_iUnion₂.2 ⟨i,hi,mem_invertedCut_iff.2 (Or.inl he)⟩
        · obtain ⟨i,hi,he⟩ := mem_iUnion₂.1 he
          exact mem_iUnion₂.2 ⟨i,hi,mem_invertedCut_iff.2 (Or.inr he)⟩
    have hComp := (finite_cut_union_same_component_iff s I hIc h0 hIp).2 hSame
    rw [hUnion] at hComp
    exact un_invert_component hpa.symm hpb.symm hComp

/-- Adding finitely many algebraic exceptions to a closed cut cannot
disconnect any of its open planar complementary components when
both endpoints avoid the exceptions. -/
theorem finite_exceptions_do_not_separate {S P : Set ℂ}
    (hS : IsClosed S) (hP : P.Finite) {a b : ℂ}
    (ha : a ∉ P) (hb : b ∉ P)
    (h : b ∈ connectedComponentIn Sᶜ a) :
    b ∈ connectedComponentIn (S ∪ P)ᶜ a := by
  let W := connectedComponentIn Sᶜ a
  have haW : a ∈ W := mem_connectedComponentIn (by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at h
    exact Set.notMem_empty _ h)
  have hW : IsPreconnected (W\P) :=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
      (E:=ℂ) (by simp [Complex.rank_real_complex])
      hS.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
      hP.isClosed hP.isDiscrete
  refine hW.subset_connectedComponentIn ⟨haW,ha⟩ ?_ ⟨h,hb⟩
  intro z hz hh
  rcases hh with hzS|hzP
  · exact (connectedComponentIn_subset _ _ hz.1) hzS
  · exact hz.2 hzP

/-- The actual positive-potential ray escapes every bounded set
as its Green-height coordinate tends to infinity. -/
theorem rayPt_tendsto_cobounded {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)
    {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (rayPt E u) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_gt_atTop (Real.log (1+max B 0)),
    eventually_gt_atTop (0:ℝ)] with t ht ht0
  by_contra! hbad
  let c := rayPt E u t
  have he := greenPotential_error d hd c 0
  have hG : greenPotential d c 0 ≤ Real.log (1+‖c‖) := by
    have hh : |-(greenPotential d c 0)| ≤ Real.log (1+‖c‖) := by
      simpa [logPlus] using he
    rw [abs_neg,abs_of_nonneg (greenPotential_nonneg d hd c 0)] at hh
    exact hh
  have hLog : Real.log (1+‖c‖) ≤ Real.log (1+max B 0) :=
    Real.log_le_log (by positivity) (by dsimp [c]; linarith [le_max_left B 0])
  rw [show greenPotential d c 0=t from rayPt_green hd E hu ht0] at hG
  exact not_lt_of_ge (hG.trans hLog) ht

theorem closedRay_unbounded {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)
    {u r : ℂ} (hu : ‖u‖ = 1) : ¬ IsBounded (closedRay E u r) := by
  intro h
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.1 h
  have hT := tendsto_norm_atTop_iff_cobounded.2 (rayPt_tendsto_cobounded hd E hu)
  have he : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [hT.eventually_gt_atTop B,eventually_gt_atTop (0:ℝ)] with t ht ht0
    exact not_lt_of_ge (hB _ (Or.inr ⟨t,ht0,rfl⟩)) ht
  exact he.exists.elim (fun _ h=>h)

/-- A single physical landed ray cannot separate any two points
outside it. The compactification by inversion is a simple arc. -/
theorem single_ray_same_component {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)
    {u r a b : ℂ} (hu : ‖u‖ = 1)
    (hL : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 r))
    (ha : a ∉ closedRay E u r) (hb : b ∉ closedRay E u r) :
    b ∈ connectedComponentIn (closedRay E u r)ᶜ a := by
  let R := closedRay E u r
  have hRc := isClosed_closedRay hd E hu hL
  obtain ⟨p,hpa,hpb,hp⟩ := exists_pole (b:=b) hRc ha
  let γ := extendLanding (rayPt E u) r
  have hγC := continuous_extendLanding (continuousOn_rayPt hd E hu) hL
  have hγ0 : γ 0 = r := by simp [γ,extendLanding]
  have hγR (t : ℝ) : γ t ∈ R := by
    by_cases ht : 0<t
    · exact Or.inr ⟨t,ht,by simp [γ,extendLanding,ht]⟩
    · exact Or.inl (by simp [γ,extendLanding,ht])
  have hγM : γ '' Ici 0 = R := by
    ext z
    constructor
    · rintro ⟨t,_,rfl⟩
      exact hγR t
    · rintro (hr|⟨t,ht,rfl⟩)
      · exact ⟨0,le_rfl,hγ0.trans hr.symm⟩
      · have htpos : 0<t := ht
        exact ⟨t,htpos.le,by simp [γ,extendLanding,htpos]⟩
  have hγG (t : ℝ) (ht : 0≤t) : greenPotential d (γ t) 0=t := by
    rcases ht.eq_or_lt with ht|ht
    · rw [←ht,hγ0,greenPotential_zero_of_mem hd (ray_landing_mem hd E hu hL)]
    · rw [show γ t=rayPt E u t from if_pos ht,rayPt_green hd E hu ht]
  have hγI : InjOn γ (Ici (0:ℝ)) := fun s hs t ht he => by
    rw [←hγG s hs,←hγG t ht,he]
  have hγT : Tendsto γ atTop (cobounded ℂ) :=
    (rayPt_tendsto_cobounded hd E hu).congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      simp [γ,extendLanding,ht])
  let f : ℝ → ℂ := fun s => (γ (s⁻¹-1)-p)⁻¹
  have hfc : ContinuousOn f (Ioi 0) := by
    apply ContinuousOn.inv₀
    · exact (hγC.continuousOn.comp
        ((continuousOn_id.inv₀ (fun t ht=>ne_of_gt ht)).sub continuousOn_const)
        (mapsTo_univ _ _)).sub continuousOn_const
    · exact fun t _ => sub_ne_zero.2 (fun h=>hp (h ▸ hγR (t⁻¹-1)))
  have ht : Tendsto (fun s : ℝ=>s⁻¹-1) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun B=>?_
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop (B+1)] with s hs
    linarith
  have hfT : Tendsto f (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded p).comp (hγT.comp ht))
  let ψ := extendLanding f 0
  have hψc := continuous_extendLanding hfc hfT
  have hψpos (s : ℝ) (hs : 0<s) : ψ s=f s := if_pos hs
  have hψ0 : ψ 0=0 := by simp [ψ,extendLanding]
  have hψI : InjOn ψ (Icc (0:ℝ) 1) := by
    intro s hs t ht he
    rcases hs.1.eq_or_lt with hs0|hs0 <;> rcases ht.1.eq_or_lt with ht0|ht0
    · linarith
    · rw [←hs0,hψ0,hψpos t ht0] at he
      have hne : γ (t⁻¹-1)-p≠0 := by
        intro hzero
        have heq : γ (t⁻¹-1)=p := sub_eq_zero.1 hzero
        exact hp (show p∈R from heq ▸ hγR (t⁻¹-1))
      change 0=(γ (t⁻¹-1)-p)⁻¹ at he
      exact False.elim (inv_ne_zero hne he.symm)
    · rw [←ht0,hψ0,hψpos s hs0] at he
      have hne : γ (s⁻¹-1)-p≠0 := by
        intro hzero
        have heq : γ (s⁻¹-1)=p := sub_eq_zero.1 hzero
        exact hp (show p∈R from heq ▸ hγR (s⁻¹-1))
      change (γ (s⁻¹-1)-p)⁻¹=0 at he
      exact False.elim (inv_ne_zero hne he)
    · rw [hψpos s hs0,hψpos t ht0] at he
      have hEq : γ (s⁻¹-1)=γ (t⁻¹-1) := by
        have h' := congrArg (fun z : ℂ => z⁻¹) he
        dsimp [f] at h'
        simpa [inv_inv] using h'
      have hs' : s⁻¹-1∈Ici (0:ℝ) := by
        change 0≤s⁻¹-1
        rw [inv_eq_one_div]
        have := (le_div_iff₀ hs0).2 (by simpa using hs.2 : (1:ℝ)*s≤1)
        linarith
      have ht' : t⁻¹-1∈Ici (0:ℝ) := by
        change 0≤t⁻¹-1
        rw [inv_eq_one_div]
        have := (le_div_iff₀ ht0).2 (by simpa using ht.2 : (1:ℝ)*t≤1)
        linarith
      have h := sub_left_inj.1 (hγI hs' ht' hEq)
      exact inv_injective h
  have hImage : ψ '' Icc (0:ℝ) 1 = invertedCut p R := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      rcases hs.1.eq_or_lt with he|he
      · rw [←he,hψ0]
        exact mem_insert _ _
      · rw [hψpos s he]
        exact mem_insert_of_mem _ ⟨γ (s⁻¹-1),hγR _,rfl⟩
    · rintro (hz|⟨w,hw,rfl⟩)
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,hψ0.trans hz.symm⟩
      · obtain ⟨t,ht,hγt⟩ := hγM.symm ▸ hw
        let s : ℝ := (t+1)⁻¹
        have ht0 : 0≤t := ht
        have ht1 : 0<t+1 := by linarith
        have hs0 : 0<s := inv_pos.mpr ht1
        have hs1 : s≤1 := by
          dsimp [s]
          rw [inv_eq_one_div]
          exact (div_le_iff₀ ht1).2 (by have := ht; simp only [mem_Ici] at this; linarith)
        refine ⟨s,⟨hs0.le,hs1⟩,?_⟩
        rw [hψpos s hs0]
        dsimp [f,s]
        rw [inv_inv,add_sub_cancel_right,hγt]
  have hConn : IsPreconnected (invertedCut p R)ᶜ := by
    rw [←hImage]
    exact simple_arc_full _ _ _ zero_le_one hψc.continuousOn hψI
  have hA := inv_image_off ha hpa.symm
  have hB := inv_image_off hb hpb.symm
  exact un_invert_component hpa.symm hpb.symm
    (hConn.subset_connectedComponentIn hA subset_rfl hB)

/-- Distinct actual phases' closed landed rays meet only at their
actual common endpoint, if any. -/
theorem closed_ray_inter_subset {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)
    {u v r s : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hne : u≠v)
    (hLu : Tendsto (rayPt E u) (𝓝[>]0) (𝓝 r))
    (hLv : Tendsto (rayPt E v) (𝓝[>]0) (𝓝 s)) :
    closedRay E u r ∩ closedRay E v s ⊆ ({r}∩{s}) := by
  have hr := ray_landing_mem hd E hu hLu
  have hs := ray_landing_mem hd E hv hLv
  rintro z ⟨hz,hz'⟩
  rcases hz with he|⟨t,ht,rfl⟩
  · rcases hz' with he'|⟨t,ht,he'⟩
    · exact ⟨he,he'⟩
    · exact False.elim (rayPt_not_mem hd E hv ht (he'.symm ▸ he.symm ▸ hr))
  · rcases hz' with he|⟨t',ht',he⟩
    · exact False.elim (rayPt_not_mem hd E hu ht (he.symm ▸ hs))
    · exact False.elim (disjoint_left.1 (rayPt_disjoint hd E hu hv hne)
        ⟨t,ht,rfl⟩ ⟨t',ht',he⟩)

/-- The weaker relation needed for finite ray graphs. All distinct
actual rational common-landing pairs avoiding the endpoints put them
on one physical complementary side. -/
def PairEquivalent {d : ℕ} (E : ExteriorData d) (a b : ℂ) : Prop :=
  ∀ u v r : ℂ, u ≠ v → RationalLanded E u r → RationalLanded E v r →
    a ∉ closedRay E u r ∪ closedRay E v r →
    b ∉ closedRay E u r ∪ closedRay E v r →
    b ∈ connectedComponentIn (closedRay E u r ∪ closedRay E v r)ᶜ a

theorem pairEquivalent_of_fullFiber {d : ℕ} {E : ExteriorData d}
    {a b : ℂ} (h : b ∈ fullFiber E a) : PairEquivalent E a b := by
  intro u v r hne hu hv ha hb
  by_contra hNo
  exact h.2 ⟨_,separationLine_rationalPair hne hu hv,ha,hb,hNo⟩

/-- For finitely many genuinely landed rational phases, common-side
equivalence for actual ray pairs forces two points avoiding the ray
family to lie in the same component of its complement.
No arbitrary finite physical cut is used. -/
theorem actual_finite_rational_ray_graph_same_component {d : ℕ}
    (hd : 2 ≤ d) (E : ExteriorData d) (Q : Finset ℂ) (r : ℂ → ℂ)
    (hL : ∀ u ∈ Q, RationalLanded E u (r u)) {a b : ℂ}
    (hPair : PairEquivalent E a b)
    (ha : a ∉ ⋃ u ∈ Q, closedRay E u (r u))
    (hb : b ∉ ⋃ u ∈ Q, closedRay E u (r u)) :
    b ∈ connectedComponentIn (⋃ u ∈ Q, closedRay E u (r u))ᶜ a := by
  classical
  let R : ℂ → Set ℂ := fun u => closedRay E u (r u)
  -- Choose one actual named anchor from each finite landing star.
  let anchor : ℂ → ℂ := fun z =>
    if h : ∃ v ∈ Q,r v=z then Classical.choose h else 0
  let base : ℂ → ℂ := fun u => anchor (r u)
  have hBase (u : ℂ) (hu : u ∈ Q) : base u∈Q ∧ r (base u)=r u := by
    have h : ∃v∈Q,r v=r u := ⟨u,hu,rfl⟩
    simpa [base,anchor,h] using Classical.choose_spec h
  have hSame (u v : ℂ) (he : r u=r v) : base u=base v :=
    congrArg anchor he
  let D : ℂ → Set ℂ := fun u => R u ∪ R (base u)
  have hRc (u : ℂ) (hu : u ∈ Q) : IsClosed (R u) :=
    isClosed_closedRay hd E (hL u hu).2.1 (hL u hu).2.2
  have hRu (u : ℂ) (hu : u ∈ Q) : ¬ IsBounded (R u) :=
    closedRay_unbounded hd E (hL u hu).2.1
  have hRp (u : ℂ) (hu : u ∈ Q) : IsPreconnected (R u) :=
    (connected_closedRay hd E (hL u hu).2.1 (hL u hu).2.2).isPreconnected
  have hDc (u : ℂ) (hu : u ∈ Q) : IsClosed (D u) :=
    (hRc u hu).union (hRc _ (hBase u hu).1)
  have hDu (u : ℂ) (hu : u ∈ Q) : ¬ IsBounded (D u) :=
    fun h => hRu u hu (h.subset subset_union_left)
  have hDp (u : ℂ) (hu : u ∈ Q) : IsPreconnected (D u) := by
    exact (hRp u hu).union (r u) (Or.inl rfl)
      (Or.inl (hBase u hu).2.symm) (hRp _ (hBase u hu).1)
  have hMeet (u v : ℂ) (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) :
      R u ∩ R v ⊆ ({r u}∩{r v}) :=
    closed_ray_inter_subset hd E (hL u hu).2.1 (hL v hv).2.1 hne
      (hL u hu).2.2 (hL v hv).2.2
  have hInter (u : ℂ) (hu : u ∈ Q) (v : ℂ) (hv : v ∈ Q) :
      D u ∩ D v = ∅ ∨
        (IsPreconnected (D u ∩ D v) ∧ ¬ IsBounded (D u ∩ D v)) := by
    by_cases he : r u=r v
    · right
      by_cases huv : u=v
      · subst v
        rw [inter_self]
        exact ⟨hDp u hu,hDu u hu⟩
      have hB := hSame u v he
      have hInt : D u ∩ D v=R (base u) := by
        change (R u ∪ R (base u))∩(R v ∪ R (base v))=R (base u)
        rw [←hB]
        ext z
        constructor
        · rintro ⟨h|h,h'|h'⟩
          · have hz : z=r u := (hMeet u v hu hv huv ⟨h,h'⟩).1
            exact Or.inl (hz.trans (hBase u hu).2.symm)
          · exact h'
          · exact h
          · exact h
        · intro h
          exact ⟨Or.inr h,Or.inr h⟩
      rw [hInt]
      exact ⟨hRp _ (hBase u hu).1,hRu _ (hBase u hu).1⟩
    · left
      have hDis (x y : ℂ) (hx : x ∈ Q) (hy : y ∈ Q) (hne : r x ≠ r y)
          (z : ℂ) (hz : z ∈ R x) (hz' : z ∈ R y) : False := by
        have h := hMeet x y hx hy (fun e=>hne (congrArg r e)) ⟨hz,hz'⟩
        exact hne ((show z=r x from h.1).symm.trans (show z=r y from h.2))
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      rcases hz with ⟨h|h,h'|h'⟩
      · exact hDis u v hu hv he z h h'
      · exact hDis u (base v) hu (hBase v hv).1 (by rw [(hBase v hv).2];exact he) z h h'
      · exact hDis (base u) v (hBase u hu).1 hv (by rw [(hBase u hu).2];exact he) z h h'
      · exact hDis (base u) (base v) (hBase u hu).1 (hBase v hv).1
          (by rw [(hBase u hu).2,(hBase v hv).2];exact he) z h h'
  have hUnion : (⋃u∈Q,D u)=(⋃u∈Q,R u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,h|h⟩ := mem_iUnion₂.1 hz
      · exact mem_iUnion₂.2 ⟨u,hu,h⟩
      · exact mem_iUnion₂.2 ⟨base u,(hBase u hu).1,h⟩
    · intro hz
      obtain ⟨u,hu,h⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨u,hu,Or.inl h⟩
  have hA (u : ℂ) (hu : u∈Q) : a ∉ D u := by
    intro h
    have hZ : a∈⋃v∈Q,D v := mem_iUnion₂.2 ⟨u,hu,h⟩
    exact ha (hUnion ▸ hZ)
  have hB (u : ℂ) (hu : u∈Q) : b ∉ D u := by
    intro h
    have hZ : b∈⋃v∈Q,D v := mem_iUnion₂.2 ⟨u,hu,h⟩
    exact hb (hUnion ▸ hZ)
  have hCut : ∀ u∈Q,b∈connectedComponentIn (D u)ᶜ a := by
    intro u hu
    by_cases he : u=base u
    · have hEq : D u=R u := by simp only [D,←he,union_self]
      rw [hEq]
      exact single_ray_same_component hd E (hL u hu).2.1 (hL u hu).2.2
        (fun h=>hA u hu (Or.inl h)) (fun h=>hB u hu (Or.inl h))
    · have h' := hL (base u) (hBase u hu).1
      rw [(hBase u hu).2] at h'
      have hEq : D u=closedRay E u (r u) ∪ closedRay E (base u) (r u) := by
        simp only [D,R,(hBase u hu).2]
      rw [hEq]
      exact hPair u (base u) (r u) he (hL u hu) h'
        (hEq ▸ hA u hu) (hEq ▸ hB u hu)
  have h := (component_biUnion_iff Q D hDc hDu hInter).2 hCut
  rwa [hUnion] at h

/-- The full ordinary fiber is included in the exact previously defined
same-landing rational fiber; the previous family also permits degenerate
pairs, which are harmless by actual single-ray nonseparation. -/
theorem fullFiber_subset_actualRationalFiber {d : ℕ} (hd : 2 ≤ d)
    (E : ExteriorData d) (a : ℂ) :
    fullFiber E a ⊆ GeneralMultibrot.ActualRationalFibers.actualRationalFiber E a := by
  intro b hb
  refine ⟨hb.1,mem_iInter₂.2 fun L hL => ?_⟩
  obtain ⟨u,v,r,huq,hvq,hu,hv,hLu,hLv,rfl,ha⟩ := hL
  by_cases hOff : b∈closedRay E u r∪closedRay E v r
  · exact Or.inr hOff
  · apply Or.inl
    by_cases he : u=v
    · subst v
      rw [union_self] at ha hOff ⊢
      exact single_ray_same_component hd E hu hLu ha hOff
    · exact pairEquivalent_of_fullFiber hb u v r he
        ⟨huq,hu,hLu⟩ ⟨hvq,hv,hLv⟩ ha hOff

end GeneralMultibrot.FullFiberFiniteGraph
