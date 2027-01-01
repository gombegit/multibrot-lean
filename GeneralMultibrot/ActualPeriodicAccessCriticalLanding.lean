/-
Private general-degree Multibrot. A genuine vertical access may land
at the critical VALUE, even though its open arc avoids the filled
obstacle. All d true inverse arcs exist anyway: lift on the open
positive-time interval, extend each continuously to 0 by the actual
identity ‖z‖^d=‖w−c‖. The d inverse curves remain distinct at every
positive time although their physical critical endpoints coincide.
No hidden finite postcritical orbit assumption.
-/
module
public import GeneralMultibrot.ActualPeriodicPathLiftReduction
public import GeneralMultibrot.ActualDynamicalSectorSeparation

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open scoped BigOperators
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarFiber
noncomputable section
namespace GeneralMultibrot.ActualPeriodicLiftCrossingCount
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding continuous_extendLanding)

/-- Genuine closed lifts of a noncritical open access whose physical
inner endpoint IS the critical value. -/
theorem actual_d_access_lifts_critical_end {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα0 : α 0=c) (hα : ∀ t : I,0<t→α t≠c) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t)∧
      (∀ j,β j 0=0)∧(∀ t : I,0<t→Injective (fun j=>β j t)) := by
  let γ : Path (α 0) (α 1) := ⟨α,rfl,rfl⟩
  let D : Set ℝ := Ioi 0
  letI : ContractibleSpace D := (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,one_pos⟩
  letI : SimplyConnectedSpace D := inferInstance
  letI : LocallyPathConnectedSpace D := (show IsOpen D from isOpen_Ioi).locallyPathConnectedSpace
  have hγ (t : ℝ) (ht : 0<t) : γ.extend t≠c := by
    by_cases h : t≤1
    · rw [γ.extend_apply ⟨ht.le,h⟩]
      exact hα _ (show (0:ℝ)<t from ht)
    · rw [γ.extend_of_one_le (le_of_not_ge h)]
      exact hα 1 zero_lt_one
  let f : C(D,{z : ℂ // z≠c}) := ⟨fun t=>⟨γ.extend t,hγ t t.2⟩,
    (γ.continuous_extend.comp continuous_subtype_val).subtype_mk _⟩
  let t₀ : D := ⟨1,one_pos⟩
  have cov := criticalIter_punctured_isCovering d hd c
  obtain ⟨z₀,hz₀⟩ := criticalIter_punctured_surjective d hd c (f t₀)
  obtain ⟨L,⟨hL₀,hL⟩,_⟩ := cov.existsUnique_continuousMap_lifts f t₀ z₀ hz₀
  have hL' (t : D) : criticalIter d c (L t:ℂ)=γ.extend t :=
    congrArg Subtype.val (congrFun hL t)
  let S := {z : ℂ // z^d=1}
  have hCard : Nat.card S=d := powerFiber_natCard d hd 1 one_ne_zero
  let e : S≃Fin d := (Nat.equivFinOfCardPos (show Nat.card S≠0 by rw [hCard];exact hd.ne')).trans (finCongr hCard)
  let m (j : Fin d) (t : ℝ) : ℂ := if ht:0<t then (e.symm j:ℂ)*(L ⟨t,ht⟩:ℂ) else 0
  have hm (j : Fin d) (t : ℝ) (ht : 0<t) :
      criticalIter d c (m j t)=γ.extend t := by
    rw [show m j t=(e.symm j:ℂ)*(L ⟨t,ht⟩:ℂ) by simp [m,ht],
      criticalIter_rotation d c _ _ (e.symm j).2,hL']
  have hc (j : Fin d) : ContinuousOn (m j) (Ioi (0:ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun t : D=>m j t)
    have he : (fun t : D=>m j t)=(fun t : D=>(e.symm j:ℂ)*(L t:ℂ)) := by
      funext t
      simp only [m,dif_pos (show 0<(t:ℝ) from t.2)]
    rw [he]
    exact continuous_const.mul (continuous_subtype_val.comp L.continuous)
  have hlim (j : Fin d) : Tendsto (m j) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    have hγl : Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝 c) := by
      have ht := γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      simpa [hα0,γ] using ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hE : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (γ.extend t) c<ε^d :=
      hγl.eventually (ball_mem_nhds c (pow_pos hε d))
    filter_upwards [hE,self_mem_nhdsWithin] with t ht ht0
    rw [dist_eq_norm,sub_zero]
    apply lt_of_pow_lt_pow_left₀ d hε.le
    rw [←norm_pow,show m j t^d=γ.extend t-c from by
      have he := hm j t ht0
      change m j t^d+c=γ.extend t at he
      exact (eq_sub_iff_add_eq).mpr he]
    simpa [dist_eq_norm] using ht
  have hmCont (j : Fin d) : Continuous (m j) := by
    have he : extendLanding (m j) 0=m j := by
      funext t
      by_cases ht : 0<t <;> simp [extendLanding,m,ht]
    rw [←he]
    exact continuous_extendLanding (hc j) (hlim j)
  let β : Fin d→C(I,ℂ) := fun j=>⟨fun t=>m j t,(hmCont j).comp continuous_subtype_val⟩
  have hβ0 (j : Fin d) : β j 0=0 := by simp [β,m]
  refine ⟨β,?_,hβ0,?_⟩
  · intro j t
    by_cases ht : t=0
    · subst t;rw [hβ0,hα0];simp [criticalIter,zero_pow hd.ne']
    · have ht' : 0<t := by
        change 0<(t:ℝ)
        exact lt_of_le_of_ne t.2.1 (fun h=>ht (Subtype.ext h.symm))
      change criticalIter d c (m j t)=α t
      rw [hm j t ht',γ.extend_extends' t];rfl
  · intro t ht i j he
    have ht' : 0<(t:ℝ) := ht
    change m i t=m j t at he
    simp only [m,dif_pos ht'] at he
    exact e.symm.injective (Subtype.ext (mul_right_cancel₀ (L ⟨(t:ℝ),ht'⟩).2 he))

/-- True all-d inverse access arcs even if the critical value occurs
at the inner endpoint. At every positive time all d are distinct. -/
theorem actual_d_access_lifts {d : ℕ} (hd : 0<d) (c : ℂ)
    (α : C(I,ℂ)) (hα : ∀ t : I,0<t→α t≠c) :
    ∃ β : Fin d→C(I,ℂ),(∀ j t,criticalIter d c (β j t)=α t)∧
      (∀ t : I,0<t→Injective (fun j=>β j t)) := by
  by_cases h : α 0=c
  · obtain ⟨β,hβ,_,hInj⟩ := actual_d_access_lifts_critical_end hd c α h hα
    exact ⟨β,hβ,hInj⟩
  · have he : ∀ t : I,α t≠c := by
      intro t
      by_cases ht : t=0
      · rwa [ht]
      · exact hα t (by
          change 0<(t:ℝ)
          exact lt_of_le_of_ne t.2.1 (fun h=>ht (Subtype.ext h.symm)))
    obtain ⟨β,hβ,hi⟩ := actual_d_path_lifts hd c α he
    exact ⟨β,hβ,fun t _=>hi t⟩


/-- Only actual old-star crossing times need distinct noncritical
fiber lifts. Coalescence at the genuine critical end is harmless
because the marked old cuts miss that landing. -/
theorem actual_periodic_lift_crossing_sum_at_crossings {T : Type*} [DecidableEq T]
    {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {X : Set ℂ} (hX : BijOn (criticalIter d c) X X) (hcX : c∉X)
    (α : T→ℂ) (β : Fin d→T→ℂ)
    (hβ : ∀ j t,criticalIter d c (β j t)=α t)
    (B : Finset T) (hB : ∀ t,t∈B↔α t∈oldCuts d hd c X)
    (hα : ∀ t∈B,α t≠c) (hi : ∀ t∈B,Injective (fun j=>β j t)) :
    ∑ j : Fin d,(crossingTimes B (oldCuts d hd c X) (β j)).card=B.card := by
  classical
  let Γ := oldCuts d hd c X
  let C : Fin d→Finset T := fun j=>crossingTimes B Γ (β j)
  have hC : ∀ j t,t∈C j↔t∈B∧β j t∈Γ := by
    intro j t
    exact Finset.mem_filter
  have hDis : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint C := by
    intro i hi' j hj' hij
    apply Finset.disjoint_left.mpr
    intro t ht_i ht_j
    have e : β i t=β j t := old_cut_injOn hd hc hX hcX
      ((hC i t).mp ht_i).2 ((hC j t).mp ht_j).2 ((hβ i t).trans (hβ j t).symm)
    exact hij (hi t ((hC i t).mp ht_i).1 e)
  have hU : Finset.univ.biUnion C=B := by
    ext t
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j,_,hj⟩; exact ((hC j t).mp hj).1
    · intro ht
      obtain ⟨z,hz,_⟩ := unique_old_star_preimage hd hc hX hcX ((hB t).mp ht)
      obtain ⟨j,hj⟩ := actual_d_distinct_fiber_exhaust (by omega : 0<d) c (α t) (hα t ht)
        (fun j=>β j t) (hi t ht) (fun j=>hβ j t) z hz.2
      exact ⟨j,Finset.mem_univ j,(hC j t).mpr ⟨ht,hj.symm ▸ hz.1⟩⟩
  have he := Finset.card_biUnion (s:=Finset.univ) hDis
  rw [hU] at he
  exact he.symm

/-- Exact local-degree reduction, even for a genuinely accessible
vertical arc whose inner endpoint is the critical value. -/
theorem actual_access_lift_crossing_reduction {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : BijOn (criticalIter d c) X X) (hcX : c∉X)
    (α : C(I,ℂ)) (hα : ∀ t : I,0<t→α t≠c)
    (hStart : α 0∉oldCuts d hd c X)
    (B : Finset I) (hB : ∀ t,t∈B↔α t∈oldCuts d hd c X) :
    ∃ β : C(I,ℂ),(∀ t,criticalIter d c (β t)=α t)∧
      ∃ B' : Finset I,(∀ t,t∈B'↔β t∈oldCuts d hd c X)∧d*B'.card≤B.card := by
  classical
  obtain ⟨β,hβ,hi⟩ := actual_d_access_lifts (by omega : 0<d) c α hα
  have hPos (t : I) (ht : t∈B) : 0<t := by
    apply lt_of_le_of_ne (unitInterval.nonneg t)
    intro he
    have he' : t=0 := Subtype.ext he.symm
    exact hStart ((hB 0).mp (he' ▸ ht))
  let C := fun j : Fin d=>(crossingTimes B (oldCuts d hd c X) (β j)).card
  have he := actual_periodic_lift_crossing_sum_at_crossings hd hc hX hcX α (fun j=>β j) hβ B hB
    (fun t ht=>hα t (hPos t ht)) (fun t ht=>hi t (hPos t ht))
  change ∑ j,C j=B.card at he
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Finset.univ C hne
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun (_ : Fin d)=>C j) (g:=C)
    (fun k hk=>hmin k hk)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,he] at h
  let B' := crossingTimes B (oldCuts d hd c X) (β j)
  refine ⟨β j,hβ j,B',?_,h⟩
  intro t
  have he : t∈B'↔t∈B∧β j t∈oldCuts d hd c X := Finset.mem_filter
  rw [he]
  constructor
  · exact And.right
  · intro ht
    refine ⟨(hB t).mpr ?_,ht⟩
    rw [←hβ j t]
    exact old_cut_forward hd hc hX.mapsTo ht

end GeneralMultibrot.ActualPeriodicLiftCrossingCount
