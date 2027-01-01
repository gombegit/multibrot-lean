/-
Actual polynomial-like return domains from finitely marked ray pieces.
The repelling-contact correction does not assume a compactly nested
return domain, and makes no assumption of MLC, straightening or rigidity.
-/
module

public import GeneralMultibrot.LittleCycleDensity
public import GeneralMultibrot.RepellingRayStability
public import GeneralMultibrot.TauCeti.Topology.FilledHull
public import GeneralMultibrot.TauCeti.Topology.Frontier
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.RepellingRayStability
open GeneralMultibrot
open Classical

namespace GeneralMultibrot.ActualMarkedLittleReturn

set_option maxHeartbeats 1500000

/-- The actual derivative-zero criterion, as opposed to a criterion on
    formal polynomial derivatives. -/
theorem iterate_deriv_zero_iff {d : ℕ} (hd : 2 ≤ d) (c z : ℂ) (n : ℕ) :
    deriv ((criticalIter d c)^[n]) z = 0 ↔
      ∃ i < n, (criticalIter d c)^[i] z = 0 := by
  have he : deriv ((criticalIter d c)^[n]) z = ((iteratedPolynomial d c n).derivative).eval z := by
    rw [show (criticalIter d c)^[n] = (iteratedPolynomial d c n).eval from
      funext (fun w => (iteratedPolynomial_eval d c w n).symm)]
    exact ((iteratedPolynomial d c n).hasDerivAt z).deriv
  rw [he,iteratedPolynomial_derivative_eq_zero_iff hd]

/-- A compactly nested component of the actual return preimage is a genuine
    return in the precise sense used by the little-cycle density theorem.
    The frontier and sole critical point conditions are derived. -/
noncomputable def returnOfComponent {d n : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hnest : closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0) ⊆ V)
    (hskip : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0) :
    LittleReturn d c n := by
  let F := (criticalIter d c)^[n]
  let U := connectedComponentIn (F ⁻¹' V) 0
  have hpre : IsOpen (F ⁻¹' V) := hV.preimage (return_continuous d c n)
  have hU : IsOpen U := hpre.connectedComponentIn
  have hsub : U ⊆ F ⁻¹' V := connectedComponentIn_subset _ _
  refine ⟨U,V,hU,hV,?_,hnest,hsub,?_,?_⟩
  · exact hVb.isCompact_closure.of_isClosed_subset isClosed_closure
      (hnest.trans subset_closure)
  · intro z hz hF
    have hcl : closure U ⊆ U ∪ (F ⁻¹' V)ᶜ := by
      simpa [U] using CutTopology.closure_comp hpre.isClosed_compl (0:ℂ)
    have hzU := (hcl hz.1).resolve_right (fun h => h hF)
    exact hz.2 (hU.interior_eq.symm ▸ hzU)
  · intro z hz hne hder
    obtain ⟨i,hi,he⟩ := (iterate_deriv_zero_iff hd c z n).1 hder
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · exact hne (by simpa using he)
    · exact hskip z hz i hi0 hi he

/-- There is a genuine local strict expansion near a repelling fixed
    vertex of the actual iterate, in Euclidean distance. -/
theorem local_repelling_mark {d n : ℕ} {c q : ℂ}
    (hfix : orbitPoint d c q n = q) (hrep : 1 < ‖cycleMultiplier d c q n‖) :
    ∃ O : Set ℂ, IsOpen O ∧ q ∈ O ∧
      ∀ z ∈ O, z ≠ q → dist z q < dist ((criticalIter d c)^[n] z) q := by
  let O : Set ℂ := {z | 1 < ‖secant d c z q n‖}
  have hc : Continuous (fun z : ℂ => secant d c z q n) := by
    exact (continuous_secant_joint d n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hO : IsOpen O := isOpen_lt continuous_const hc.norm
  have hq : q ∈ O := by
    change 1 < ‖secant d c q q n‖
    simpa [secant_diagonal] using hrep
  refine ⟨O,hO,hq,fun z hz hne => ?_⟩
  have he := secant_sub_identity d c z q n
  rw [hfix] at he
  have hz' : 1 < ‖secant d c z q n‖ := hz
  rw [dist_eq_norm,dist_eq_norm,← show orbitPoint d c z n = (criticalIter d c)^[n] z from rfl,
    he,norm_mul]
  exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hz'

/-- Finite competing marked vertices can be excluded locally by choosing
    a neighborhood where the image is nearest to the specified fixed vertex.
    This avoids introducing any uniform separation assumption about marks. -/
theorem local_nearest_fixed_mark {F : ℂ → ℂ} (hF : Continuous F)
    {E : Finset ℂ} {q : ℂ} (_hq : q ∈ E) (hfix : F q = q) :
    ∃ O : Set ℂ, IsOpen O ∧ q ∈ O ∧
      ∀ z ∈ O, ∀ p ∈ E, dist (F z) q ≤ dist (F z) p := by
  let A : ℂ → Set ℂ := fun p => {z | dist (F z) q < dist (F z) p}
  let O := ⋂ p ∈ E.erase q, A p
  have hO : IsOpen O := by
    exact (E.erase q).finite_toSet.isOpen_biInter (fun p _ =>
      isOpen_lt (hF.dist continuous_const) (hF.dist continuous_const))
  have hqO : q ∈ O := by
    simp only [O,mem_iInter]
    intro p hp
    change dist (F q) q < dist (F q) p
    rw [hfix,dist_self]
    exact dist_pos.mpr (Finset.ne_of_mem_erase hp).symm
  refine ⟨O,hO,hqO,?_⟩
  intro z hz p hp
  by_cases h : p=q
  · rw [h]
  · exact (mem_iInter₂.mp hz p (Finset.mem_erase.mpr ⟨h,hp⟩) : dist (F z) q < dist (F z) p).le


/-- Satellite contact correction. Start with a bounded unthickened target V,
    an isolated actual closed preimage piece C in a bounded open W, and a
    finite set E of shared repelling fixed boundary vertices. By thickening
    only these vertices in the target, the preimage component at 0 becomes
    genuinely compactly nested. No expansion of the old global puzzle domain
    and no a priori modulus are assumed.

    The orbit hypothesis is an actual connected trapped mark A ⊆ C, for
    example the open source puzzle piece containing the marked return orbit;
    its images need only lie in V ∪ E. The closed-preimage isolation is the
    exact incidence condition required of the raw ray pieces.
-/
theorem exists_regularized_marked_return {d n : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {V C W A : Set ℂ} {E : Finset ℂ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hC : IsCompact C) (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hCW : C ⊆ W) (hCE : C ⊆ V ∪ (E : Set ℂ))
    (hEV : (E : Set ℂ) ⊆ closure V)
    (hIso : ∀ z ∈ closure W, (criticalIter d c)^[n] z ∈ closure V → z ∈ C)
    (hFix : ∀ q ∈ E, orbitPoint d c q n = q)
    (hRep : ∀ q ∈ E, 1 < ‖cycleMultiplier d c q n‖)
    (hSkip : ∀ z ∈ W, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0)
    (hA : IsPreconnected A) (hAC : A ⊆ C)
    (hAmap : MapsTo ((criticalIter d c)^[n]) A (V ∪ (E : Set ℂ)))
    (hOrbit : ∀ j : ℕ, (((criticalIter d c)^[n])^[j]) 0 ∈ A) :
    ∃ L : LittleReturn d c n,
      0 ∈ littleFill L ∧ L.U ⊆ W ∧
      ∀ z ∈ L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0 := by
  let F := (criticalIter d c)^[n]
  have hF : Continuous F := return_continuous d c n
  have hLoc (q : (E : Set ℂ)) : ∃ O : Set ℂ, IsOpen O ∧ (q:ℂ) ∈ O ∧
      (∀ z ∈ O, z ≠ (q:ℂ) → dist z q < dist (F z) q) ∧
      (∀ z ∈ O, ∀ p ∈ E, dist (F z) q ≤ dist (F z) p) := by
    obtain ⟨J,hJo,hqJ,hJ⟩ := local_repelling_mark (hFix q q.2) (hRep q q.2)
    obtain ⟨K,hKo,hqK,hK⟩ := local_nearest_fixed_mark hF q.2 (hFix q q.2)
    exact ⟨J ∩ K,hJo.inter hKo,⟨hqJ,hqK⟩,fun z hz => hJ z hz.1,fun z hz => hK z hz.2⟩
  choose O hOo hqO hExp hNear using hLoc
  let B := V ∪ ⋃ q : (E : Set ℂ), O q
  have hBo : IsOpen B := hV.union (isOpen_iUnion hOo)
  have hCB : C ⊆ B := by
    intro z hz
    rcases hCE hz with hv|he
    · exact Or.inl hv
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z,he⟩,hqO ⟨z,he⟩⟩)
  obtain ⟨δ,hδ,hδW⟩ := hC.exists_cthickening_subset_open (hW.inter hBo)
    (subset_inter hCW hCB)
  let W' := thickening δ C
  have hW'o : IsOpen W' := isOpen_thickening
  have hCW' : C ⊆ W' := self_subset_thickening hδ C
  have hW'cl : closure W' ⊆ W ∩ B := (closure_thickening_subset_cthickening _ _).trans hδW
  have hW'clC : IsCompact (closure W') := hWb.isCompact_closure.of_isClosed_subset
    isClosed_closure ((hW'cl.trans inter_subset_left).trans subset_closure)
  have hFrC : IsCompact (frontier W') :=
    hW'clC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hImC := hFrC.image hF
  have hFrAvoid : Disjoint (F '' frontier W') (closure V) := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨z,hz,rfl⟩ hy
    have hzW : z ∈ closure W := subset_closure (hW'cl hz.1).1
    have hzC := hIso z hzW hy
    exact hz.2 (hW'o.interior_eq.symm ▸ hCW' hzC)
  obtain ⟨ε,hε,hεavoid⟩ := E.finite_toSet.isCompact.exists_cthickening_subset_open
    hImC.isClosed.isOpen_compl
    (fun z hz hbad => Set.disjoint_left.mp hFrAvoid hbad (hEV hz))
  let V' := V ∪ thickening ε (E : Set ℂ)
  have hV'o : IsOpen V' := hV.union isOpen_thickening
  have hV'b : Bornology.IsBounded V' := hVb.union (E.finite_toSet.isBounded.thickening)
  have hCV' : C ⊆ V' := hCE.trans (union_subset_union_right _ (self_subset_thickening hε _))
  have hEV' : (E : Set ℂ) ⊆ V' := (self_subset_thickening hε _).trans subset_union_right
  have hclV' : closure V' ⊆ closure V ∪ cthickening ε (E : Set ℂ) := by
    rw [show V'=V ∪ thickening ε (E : Set ℂ) from rfl,closure_union]
    exact union_subset_union_right _ (closure_thickening_subset_cthickening _ _)
  have hFrV' : ∀ z ∈ frontier W', F z ∉ closure V' := by
    intro z hz hf
    rcases hclV' hf with hfv|hfE
    · exact Set.disjoint_left.mp hFrAvoid ⟨z,hz,rfl⟩ hfv
    · exact hεavoid hfE ⟨z,hz,rfl⟩
  let U := connectedComponentIn (F ⁻¹' V') 0
  have h00 : (0:ℂ) ∈ A := by simpa using hOrbit 0
  have h0W' : (0:ℂ) ∈ W' := hCW' (hAC h00)
  have hAV' : A ⊆ F ⁻¹' V' :=
    fun z hz => (union_subset_union_right _ (self_subset_thickening hε _)) (hAmap hz)
  have hAU : A ⊆ U := hA.subset_connectedComponentIn h00 hAV'
  have hmap : MapsTo F U V' := connectedComponentIn_subset _ _
  have hUavoid : Disjoint U (frontier W') := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzfr
    exact hFrV' z hzfr (subset_closure (hmap hz))
  have hUW' : U ⊆ W' :=
    (isPreconnected_connectedComponentIn : IsPreconnected U).subset_of_disjoint_frontier
      hUavoid ⟨0,hAU h00,h0W'⟩
  have hUclW' : closure U ⊆ closure W' := closure_mono hUW'
  have hUclV' : closure U ⊆ V' := by
    intro z hz
    have hzWB := hW'cl (hUclW' hz)
    have hfV' : F z ∈ closure V' := hmap.closure hF hz
    rcases hzWB.2 with hzV|hzO
    · exact Or.inl hzV
    obtain ⟨q,hzq⟩ := mem_iUnion.mp hzO
    rcases hclV' hfV' with hzFV|hzFE
    · exact hCV' (hIso z (subset_closure hzWB.1) hzFV)
    · rw [E.finite_toSet.isCompact.cthickening_eq_biUnion_closedBall hε.le] at hzFE
      obtain ⟨p,hp,hFz⟩ := mem_iUnion₂.mp hzFE
      have hFzq : dist (F z) q ≤ ε := (hNear q z hzq p hp).trans hFz
      by_cases hq : z=(q:ℂ)
      · exact hEV' (hq.symm ▸ q.2)
      · exact Or.inr (by
          rw [thickening_eq_biUnion_ball]
          exact mem_iUnion₂.mpr ⟨(q:ℂ),q.2,(hExp q z hzq hq).trans_le hFzq⟩)
  let L := returnOfComponent hd c hV'o hV'b hUclV'
    (fun z hz => hSkip z (hW'cl (subset_closure (hUW' hz))).1)
  refine ⟨L,?_,?_,?_⟩
  · intro j
    exact hAU (hOrbit j)
  · intro z hz
    exact (hW'cl (subset_closure (hUW' hz))).1
  · intro z hz
    exact hSkip z (hW'cl (subset_closure (hUW' hz))).1

end GeneralMultibrot.ActualMarkedLittleReturn
