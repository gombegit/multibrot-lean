/-
Closed dynamical ray cuts and actual marked phase contacts.
A ray pair landing at q meets the true filled Julia set only at q.
Distinct complementary component closures meet within the cut itself.
-/
module
public import GeneralMultibrot.ActualMarkedRaySheet
public import GeneralMultibrot.RawMarkedDeepReturns
public import Mathlib.Topology.Sequences
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualMarkedRayCuts

set_option maxHeartbeats 1000000

noncomputable def closedRay (χ : ℂ × ℂ → ℂ) (c u q : ℂ) : Set ℂ :=
  {q} ∪ rayPt χ c u '' Ioi 0

/-- Closedness of a landed curve with a continuous nonnegative height
    inverse, isolated as a topological statement to avoid expensive
    unfolding of the actual Böttcher choice. -/
theorem closed_landed_height_curve {r : ℝ→ℂ} {g : ℂ→ℝ} {q : ℂ}
    (hg : Continuous g) (hgn : ∀ z,0≤g z)
    (hr : ContinuousOn r (Ioi 0)) (hgr : ∀ t>0,g (r t)=t)
    (hland : Tendsto r (𝓝[>] 0) (𝓝 q)) :
    IsClosed ({q} ∪ r '' Ioi 0) := by
  apply IsSeqClosed.isClosed
  intro x l hx hl
  by_cases hq : l=q
  · exact Or.inl hq
  have hne : ∀ᶠ n in atTop, x n≠q := hl.eventually_ne hq
  have hp : ∀ᶠ n in atTop, x n=r (g (x n)) ∧ 0<g (x n) := by
    filter_upwards [hne] with n hn
    rcases hx n with h|⟨t,ht,h⟩
    · exact False.elim (hn h)
    · rw [← h,hgr t ht]; exact ⟨rfl,ht⟩
  let t := fun n : ℕ => g (x n)
  have ht : Tendsto t atTop (𝓝 (g l)) := (hg.tendsto l).comp hl
  by_cases hzero : g l=0
  · rw [hzero] at ht
    have ht' : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨ht,hp.mono fun _ h => h.2⟩
    have hv' := (hland.comp ht').congr' (hp.mono fun _ h => h.1.symm)
    exact False.elim (hq (tendsto_nhds_unique hl hv'))
  · have hlt : 0<g l := lt_of_le_of_ne (hgn l) (Ne.symm hzero)
    have ht' : Tendsto t atTop (𝓝[Ioi (0:ℝ)] (g l)) :=
      tendsto_nhdsWithin_iff.2 ⟨ht,hp.mono fun _ h => h.2⟩
    have hr' := ((hr _ hlt).tendsto.comp ht').congr' (hp.mono fun _ h => h.1.symm)
    exact Or.inr ⟨g l,hlt,(tendsto_nhds_unique hl hr').symm⟩

/-- Actual landed dynamical rays are closed, by genuine Green potential
    convergence at every finite point. -/
theorem isClosed_closedRay {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u q : ℂ} (hu : ‖u‖=1) (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 q)) :
    IsClosed (closedRay χ c u q) :=
  closed_landed_height_curve (g:=greenPotential d c)
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
    (greenPotential_nonneg d hd c) (continuousOn_ray hd C hc hu)
    (fun t ht => ray_green hd C hc hu ht) hland

theorem closedRay_inter_filled {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u q : ℂ} (hu : ‖u‖=1) (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 q)) :
    filledJuliaSet d c ∩ closedRay χ c u q = {q} := by
  ext z; constructor
  · rintro ⟨hz,h|⟨t,ht,rfl⟩⟩
    · exact h
    · exact False.elim (ray_not_mem_filledJulia hd C hc hu ht hz)
  · intro hz
    rw [mem_singleton_iff.mp hz]
    exact ⟨(isClosed_filledJuliaSet hd c).frontier_subset
      (landing_mem_boundary hd C hc hu hland),Or.inl rfl⟩

theorem actual_dynamical_ray_pair_line {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u v q : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 q))
    (hland' : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 q)) :
    CutTopology.Line (filledJuliaSet d c) (closedRay χ c u q ∪ closedRay χ c v q) q := by
  refine ⟨(isClosed_closedRay hd C hc hu hland).union (isClosed_closedRay hd C hc hv hland'),?_⟩
  rw [inter_union_distrib_left,closedRay_inter_filled hd C hc hu hland,
    closedRay_inter_filled hd C hc hv hland',union_self]

/-- Actual distinct pieces of a closed one-point mark can meet inside the
    filled set only at the marked point. -/
theorem one_point_cut_phase_contact {K G A B : Set ℂ} {q a b : ℂ}
    (hG : CutTopology.Line K G q) (hA : A⊆K) (_hB : B⊆K)
    (hAc : A⊆closure (connectedComponentIn Gᶜ a))
    (hBc : B⊆closure (connectedComponentIn Gᶜ b))
    (hsep : connectedComponentIn Gᶜ a ≠ connectedComponentIn Gᶜ b) :
    ∀ z ∈ A ∩ B, z=q := by
  intro z hz
  have hzA := CutTopology.closure_comp hG.1 a (hAc hz.1)
  have hzB := CutTopology.closure_comp hG.1 b (hBc hz.2)
  have hzG : z∈G := by
    by_contra h
    have ha := hzA.resolve_right h
    have hb := hzB.resolve_right h
    exact hsep ((connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm)
  have hzq : z∈K∩G := ⟨hA hz.1,hzG⟩
  rw [hG.2] at hzq
  exact hzq

/-- True ray-cut incidence, with the two phase-containing pieces explicitly
    marked, suffices to establish the actual contact point. -/
theorem actual_ray_cut_phase_contact {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u v q a b : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 q))
    (hland' : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 q))
    {A B : Set ℂ} (hA : A⊆filledJuliaSet d c) (hB : B⊆filledJuliaSet d c)
    (hAc : A⊆closure (connectedComponentIn (closedRay χ c u q ∪ closedRay χ c v q)ᶜ a))
    (hBc : B⊆closure (connectedComponentIn (closedRay χ c u q ∪ closedRay χ c v q)ᶜ b))
    (hsep : connectedComponentIn (closedRay χ c u q ∪ closedRay χ c v q)ᶜ a ≠
       connectedComponentIn (closedRay χ c u q ∪ closedRay χ c v q)ᶜ b) :
    ∀ z∈A∩B,z=q :=
  one_point_cut_phase_contact (actual_dynamical_ray_pair_line hd C hc hu hv hland hland') hA hB hAc hBc hsep

end GeneralMultibrot.ActualMarkedRayCuts
