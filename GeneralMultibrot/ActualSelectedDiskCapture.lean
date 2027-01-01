/-
The true inverse fiber disk is chosen before any larger raw filled
target. Earlier selected roots have neighborhoods missing the compact
reference path. Final selected roots are either strictly in the
characteristic sector, or the repelling marked vertex whose inverse
neighborhood contracts by a strict factor.
-/
module
public import GeneralMultibrot.ActualMonotoneDiskCapture
public import GeneralMultibrot.ActualFiniteRootNeighborhood
public import GeneralMultibrot.ActualRawSectorTarget
@[expose] public section
open Set Filter Topology Metric Function Complex Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualMonotoneDiskCapture
open GeneralMultibrot.ActualFiniteRootNeighborhood
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualSelectedDiskCapture
set_option maxHeartbeats 1200000

/-- Every fiber of the actual iterate is finite, including critical
values. The polynomial evaluated at a point over a different target
witnesses nonzero difference polynomial. -/
theorem actual_iterate_fiber_finite {d : ℕ} (hd : 2≤d) (c q : ℂ) (m : ℕ) :
    {z | (criticalIter d c)^[m] z=q}.Finite := by
  let P := iteratedPolynomial d c m - C q
  have hP : P≠0 := by
    obtain ⟨z,hz⟩ := ((criticalIter_surjective d (by omega : 0<d) c).iterate m) (q+1)
    intro he
    have hh := congrArg (fun p : ℂ[X]=>p.eval z) he
    have he' : P.eval z=1 := by simp [P,iteratedPolynomial_eval,hz]
    simp only [he,eval_zero] at he'
    norm_num at he'
  have hs := Polynomial.finite_setOfPred_isRoot hP
  apply hs.subset (fun z hz=>?_)
  change P.eval z=0
  simp [P,iteratedPolynomial_eval,show (criticalIter d c)^[m] z=q from hz]

/-- Uniform earlier disk avoidance, with all possible larger targets and
all smaller thickening radii explicitly quantified. -/
theorem earlier_selected_disk_capture {d m : ℕ} (hd : 2≤d) (c q : ℂ)
    {S P : Set ℂ} (hP : IsClosed P) (hSP : Disjoint S P) :
    ∃ ε>0,∀ ρ,0<ρ→ρ≤ε→∀ (V : Set ℂ) (a : ℂ),
      ball q ρ⊆V →
      (∀ p∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a,
        (criticalIter d c)^[m] p=q→p∈S) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a,
        (criticalIter d c)^[m] z∈ball q ρ→z∉P := by
  classical
  let F := (criticalIter d c)^[m]
  let E := (actual_iterate_fiber_finite hd c q m).toFinset
  have hE (p : ℂ) : p∈E↔F p=q := by simp [E,F]
  let G := fun p : ℂ=>if p∈S then Pᶜ else univ
  have hGo (p : ℂ) (hp : p∈E) : IsOpen (G p) := by
    dsimp [G];split_ifs <;> simp [hP.isOpen_compl]
  have hGp (p : ℂ) (hp : p∈E) : p∈G p := by
    dsimp [G];split_ifs with hh
    · exact fun h=>Set.disjoint_left.mp hSP hh h
    · exact mem_univ p
  obtain ⟨O,hOo,hOp,hOG,hODis⟩ := finite_root_disjoint_neighborhoods G hGo hGp
  obtain ⟨ε,hε,hcap⟩ := actual_marked_disk_component_capture_monotone hd c m q O
    (fun p hp=>hOo p ((hE p).2 hp)) (fun p hp=>hOp p ((hE p).2 hp))
    (fun p r hp hr hne=>hODis p ((hE p).2 hp) r ((hE r).2 hr) hne)
  refine ⟨ε,hε,?_⟩
  intro ρ hρ hρε V a hBV hRoot z hz hzB
  obtain ⟨p,hpW,hpq,hzO⟩ := hcap ρ hρ hρε V a z hBV hz hzB
  have hpS := hRoot p hpW hpq
  have hzG := hOG p ((hE p).2 hpq) hzO
  simpa [G,hpS] using hzG

/-- Final disk neighborhood capture. The off-vertex selected roots lie
within a fixed open interior region R, and the common vertex contracts.
The compact covering is inside R∪ball(q,ρ) and is chosen after ρ but
before V. -/
theorem final_selected_disk_capture {d m : ℕ} (hd : 2≤d) {c q : ℂ}
    (hFix : orbitPoint d c q m=q)
    (hRep : 1<‖cycleMultiplier d c q m‖)
    {S R : Set ℂ} (hRo : IsOpen R)
    (hInterior : ∀ p∈S,(criticalIter d c)^[m] p=q→p≠q→p∈R) :
    ∃ ε>0,∀ ρ,0<ρ→ρ≤ε→
      ∃ C' : Set ℂ,IsCompact C'∧ C'⊆R∪ball q ρ ∧
      ∀ (V : Set ℂ) (a : ℂ),ball q ρ⊆V →
      (∀ p∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a,
        (criticalIter d c)^[m] p=q→p∈S) →
      ∀ z∈connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a,
        (criticalIter d c)^[m] z∈ball q ρ→z∈C' := by
  classical
  let F := (criticalIter d c)^[m]
  let E := (actual_iterate_fiber_finite hd c q m).toFinset
  let J := E.filter (fun p=>p∈S ∧ p≠q)
  have hE (p : ℂ) : p∈E↔F p=q := by simp [E,F]
  obtain ⟨L,hL,Oq,hOqo,hOqq,hContr⟩ := actual_repelling_disk_contraction hFix hRep
  have hL0 : 0<L := zero_lt_one.trans hL
  have hNbr : ∀ p∈J,∃ r>0,closedBall p r⊆R := by
    intro p hp
    obtain ⟨hpE,hpS,hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hRo.mem_nhds (hInterior p hpS ((hE p).1 hpE) hpq))
    exact ⟨r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hrsub⟩
  let r : ℂ→ℝ := fun p=>if h : p∈J then (hNbr p h).choose else 1
  have hr (p : ℂ) (hp : p∈J) : 0<r p := by simpa [r,hp] using (hNbr p hp).choose_spec.1
  have hrR (p : ℂ) (hp : p∈J) : closedBall p (r p)⊆R := by
    simpa [r,hp] using (hNbr p hp).choose_spec.2
  let G := fun p : ℂ=>if p=q then Oq else if p∈J then ball p (r p) else univ
  have hGo (p : ℂ) (hp : p∈E) : IsOpen (G p) := by
    dsimp [G];split_ifs <;> simp [hOqo,isOpen_ball]
  have hGp (p : ℂ) (hp : p∈E) : p∈G p := by
    dsimp [G];split_ifs with h1 h2
    · exact h1.symm ▸ hOqq
    · exact mem_ball_self (hr p h2)
    · exact mem_univ p
  obtain ⟨O,hOo,hOp,hOG,hODis⟩ := finite_root_disjoint_neighborhoods G hGo hGp
  obtain ⟨ε,hε,hcap⟩ := actual_marked_disk_component_capture_monotone hd c m q O
    (fun p hp=>hOo p ((hE p).2 hp)) (fun p hp=>hOp p ((hE p).2 hp))
    (fun p r hp hr hne=>hODis p ((hE p).2 hp) r ((hE r).2 hr) hne)
  refine ⟨ε,hε,?_⟩
  intro ρ hρ hρε
  let C' : Set ℂ := closedBall q (ρ/L) ∪ ⋃ p∈J,closedBall p (r p)
  have hC' : IsCompact C' := (isCompact_closedBall _ _).union (Finset.isCompact_biUnion _ (fun p _=>isCompact_closedBall p (r p)))
  have hC'sub : C'⊆R∪ball q ρ := by
    apply union_subset
    · exact (closedBall_subset_ball ((div_lt_iff₀ hL0).mpr (by nlinarith))).trans subset_union_right
    · intro z hz
      obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
      exact Or.inl (hrR p hp hz)
  refine ⟨C',hC',hC'sub,?_⟩
  intro V a hBV hRoot z hz hzB
  obtain ⟨p,hpW,hpq,hzO⟩ := hcap ρ hρ hρε V a z hBV hz hzB
  have hpS := hRoot p hpW hpq
  have hzG := hOG p ((hE p).2 hpq) hzO
  by_cases hpeq : p=q
  · have hzq : z∈Oq := by simpa [G,hpeq] using hzG
    exact Or.inl (hContr ρ hρ z hzq hzB)
  · have hpJ : p∈J := Finset.mem_filter.mpr ⟨(hE p).2 hpq,hpS,hpeq⟩
    have hzB' : z∈ball p (r p) := by simpa [G,hpeq,hpJ] using hzG
    exact Or.inr (mem_iUnion₂.mpr ⟨p,hpJ,ball_subset_closedBall hzB'⟩)

end GeneralMultibrot.ActualSelectedDiskCapture
