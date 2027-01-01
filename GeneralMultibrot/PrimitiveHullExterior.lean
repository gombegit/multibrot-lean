/-
SPDX-License-Identifier: Apache-2.0
Actual primitive finite-hull exterior charts from checked Riemann mapping
and the extracted Carathéodory continuity theorem. The only remaining
analytic-domain input in the first theorem is simple connectedness of
the actual inverted complement, discharged separately by no holes.
-/
module

public import GeneralMultibrot.PrimitiveHullInversion
public import GeneralMultibrot.PlanarTopologyFacts
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.CaratheodoryContinuity
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected

@[expose] public section

open Set Filter Topology Function Metric Bornology
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHullInversion
open scoped Classical

namespace GeneralMultibrot.PrimitiveHullExterior

noncomputable section

set_option linter.style.haveILetI false

/-- Normalized extended disk map with its actual inverse, from the
checked source Riemann mapping theorem and boundary-continuity theorem.
No injectivity on the boundary is asserted. -/
theorem normalized_extended_disk_exists {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩb : IsBounded Ω)
    (hLC : LocallyConnectedSpace (frontier Ω)) (h0 : 0∈Ω) :
    Nonempty (ExtendedDiskMap Ω) := by
  have hΩne : Ω≠univ := by
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ ℂ hΩb
  obtain ⟨f,hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hΩo hΩs hΩne h0
  let g := Function.invFunOn f Ω
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hf.differentiableOn hΩo hf.injOn
    rw [hf.image_eq] at h
    exact h
  have hgb : BijOn g (ball 0 1) Ω := hf.bijOn.symm hf.bijOn.invOn_invFunOn.symm
  have hinv : InvOn f g (ball 0 1) Ω := hf.bijOn.invOn_invFunOn.symm
  have hg0 : g 0=0 := hf.injOn (hgb.mapsTo (mem_ball_self one_pos)) h0
    (by rw [hf.map_base]; exact hf.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  have himg : g '' ball 0 1=Ω := hgb.image_eq
  have hb : IsBounded (g '' ball 0 1) := by rw [himg]; exact hΩb
  letI : LocallyConnectedSpace (frontier (g '' ball 0 1)) := by rw [himg]; exact hLC
  obtain ⟨G,hGc,hGeq⟩ :=
    TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
      hgd hgb.injOn hb
  have hGbij := hgb.congr (fun _ hz=>(hGeq hz).symm)
  have hGinv : InvOn f G (ball 0 1) Ω := by
    constructor
    · intro x hx
      rw [hGeq hx]
      exact hinv.1 hx
    · intro z hz
      rw [hGeq (hf.bijOn.mapsTo hz)]
      exact hinv.2 hz
  exact ⟨⟨G,f,hΩo,hGc,hf.differentiableOn.continuousOn,hGbij,hGinv,
    (hGeq (mem_ball_self one_pos)).trans hg0,hgd.congr (fun _ hz=>hGeq hz)⟩⟩

/-- Entire actual boundary-extended exterior chart and covering with
exact full fibers, onto, and onto-boundary landing. -/
structure ActualHullExterior (T : Set ℂ) where
  Ψ : ℝ×ℝ→ℂ
  strip : ExteriorStrip T Ψ
  onto : ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ Ψ q=z
  cover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
    (⟨Ψ q.val,strip.out _ _ q.property⟩ : ↥(Tᶜ)))
  fibers : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
    (Ψ (t,θ)=Ψ (t',θ') ↔ t=t' ∧ ∃ n : ℤ,θ'=θ+n)
  boundary_onto : ∀ z∈frontier T, ∃ θ : ℝ, Ψ (0,θ)=z

/-- The exterior chart of the actual geometric hull, before applying
the planar no-holes theorem. -/
theorem actual_hull_exterior_of_inverted_simplyConnected {T : Set ℂ} (hT : IsCompact T)
    {p : ℂ} (hp : p∈interior T) (hLC : LocallyConnectedSpace (frontier T))
    (hSC : IsSimplyConnected (invertedExterior T p)) :
    Nonempty (ActualHullExterior T) := by
  obtain ⟨G⟩ := normalized_extended_disk_exists (invertedExterior_open hT p) hSC
    (invertedExterior_bounded hp) (frontier_invertedExterior_locallyConnected hT hp hLC)
    (zero_mem_invertedExterior T p)
  exact ⟨⟨exteriorStripMap G,exterior_strip_of_disk_map hT hp G,
    exterior_strip_onto (interior_subset hp) G,exterior_strip_cover hT hp G,
    fun _ _ _ _ ht ht'=>exterior_strip_positive_fibers (interior_subset hp) G ht ht',
    exterior_strip_boundary_onto hT hp G⟩⟩

/-- Physical leaf access homotopy once an actual full hull exterior chart
has been constructed. Off-leaf angular gap follows from a physical
boundary point outside C and true boundary surjectivity. -/
theorem leaf_accesses_from_actual_exterior {T C D N : Set ℂ}
    (X : ActualHullExterior T) (A : PhysicalLowerCollar C D N)
    (hT : IsClosed T) (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCD : C⊆D) (hDT : D⊆T) (hConn : IsPreconnected (T\C))
    (hne : ∃ z∈frontier T, z∉C)
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : γ 0∈C) (h₁ : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1, γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1, γ' t∉T) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨z,hz,hNotC⟩ := hne
  obtain ⟨θ,hθ⟩ := X.boundary_onto z hz
  have hgap : θ∉boundaryAngles X.Ψ C := by
    change X.Ψ (0,θ)∉C
    rwa [hθ]
  exact GeneralMultibrot.PlanarTopologyFacts.leaf_accesses_homotopic X.strip A
    hT hC hCp hCD hDT hConn ⟨θ,hgap⟩ X.onto X.cover X.fibers g g' h₀ h₁ ha ha'

/-- For the actual bounded inversion of a compact full hull, a
preconnected physical frontier implies simple connectedness by the
proved planar no-holes theorem. -/
theorem inverted_hull_simplyConnected {T : Set ℂ} (hT : IsCompact T)
    {p : ℂ} (hp : p∈interior T) (hFull : IsPreconnected Tᶜ)
    (hFront : IsPreconnected (frontier T)) :
    IsSimplyConnected (invertedExterior T p) := by
  have hUb : ¬IsBounded (invertedExterior T p)ᶜ := fun h=>
    NormedSpace.unbounded_univ ℝ ℂ (by simpa using h.union (invertedExterior_bounded hp))
  exact TauCeti.isSimplyConnected_of_isPreconnected_frontier
    (invertedExterior_open hT p) (invertedExterior_connected hT hp hFull)
    (frontier_invertedExterior_preconnected hT hp hFront) hUb

/-- Genuine exterior strip of the whole compact full physical hull,
with no standalone conformal-map theorem assumptions. Both local
connectedness and connectedness are the hull's own frontier properties,
proved below for the finite regulated model, not for Multibrot's boundary. -/
theorem actual_hull_exterior {T : Set ℂ} (hT : IsCompact T) {p : ℂ}
    (hp : p∈interior T) (hFull : IsPreconnected Tᶜ)
    (hLC : LocallyConnectedSpace (frontier T)) (hFront : IsPreconnected (frontier T)) :
    Nonempty (ActualHullExterior T) :=
  actual_hull_exterior_of_inverted_simplyConnected hT hp hLC
    (inverted_hull_simplyConnected hT hp hFull hFront)

/-- Construct the true exterior chart of the actual compact connected
finite regulated hull from disjoint compact physical disks, actual
boundary parametrizations, and injective physical connectors.
No local-connectivity or simply-connectedness input remains.
Fullness of the hull and its connectedness are structural hypotheses
about that finite physical set, not about M. -/
theorem actual_finite_hull_exterior {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι→Set ℂ) (b : ι→unitInterval→ℂ) (γ : κ→unitInterval→ℂ)
    (hC : ∀ i,IsCompact (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hb : ∀ i,Continuous (b i)) (hbRange : ∀ i,range (b i)=frontier (C i))
    (hγ : ∀ j,Continuous (γ j)) (hi : ∀ j,Injective (γ j))
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j)))
    (hConn : IsPreconnected ((⋃ i,C i)∪⋃ j,range (γ j)))
    (hFull : IsPreconnected ((⋃ i,C i)∪⋃ j,range (γ j))ᶜ)
    {p : ℂ} (hp : p∈interior ((⋃ i,C i)∪⋃ j,range (γ j))) :
    Nonempty (ActualHullExterior ((⋃ i,C i)∪⋃ j,range (γ j))) := by
  have hT : IsCompact ((⋃ i,C i)∪⋃ j,range (γ j)) :=
    (isCompact_iUnion hC).union (isCompact_iUnion fun j=>isCompact_range (hγ j))
  have hLC := GeneralMultibrot.FiniteHullBoundary.locallyConnected_frontier_parametrized_hull
    C b γ (fun i=>(hC i).isClosed) hd hb hbRange hγ hi hAvoid
  have hBC (i : ι) : IsConnected (frontier (C i)) := by
    rw [←hbRange i]; exact isConnected_range (hb i)
  have hFront := GeneralMultibrot.FiniteHullBoundary.preconnected_frontier_disk_arc_hull
    C (fun j=>range (γ j)) (fun i=>(hC i).isClosed) hd
    (fun j=>(isCompact_range (hγ j)).isClosed)
    (fun j=>GeneralMultibrot.FiniteHullBoundary.simple_arc_interior_empty (hγ j) (hi j))
    hAvoid hBC (fun j=>isConnected_range (hγ j)) hConn
  exact actual_hull_exterior hT hp hFull hLC hFront

/-- Distinct physical orbit disks give a genuine off-leaf boundary
point: the other disk's boundary is part of the finite hull frontier. -/
theorem actual_finite_hull_off_disk_boundary {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι→Set ℂ) (b : ι→unitInterval→ℂ) (γ : κ→unitInterval→ℂ)
    (hC : ∀ i,IsCompact (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hbRange : ∀ i,range (b i)=frontier (C i))
    (hγ : ∀ j,Continuous (γ j)) (hi : ∀ j,Injective (γ j))
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j)))
    {i j : ι} (hij : i≠j) :
    ∃ z∈frontier ((⋃ k,C k)∪⋃ l,range (γ l)), z∉C i := by
  let z := b j 0
  have hz : z∈frontier (C j) := by rw [←hbRange j]; exact ⟨0,rfl⟩
  refine ⟨z,?_,fun hn=>disjoint_left.1 (hd i j hij) hn
    (frontier_subset_closure.trans (hC j).isClosed.closure_eq.subset hz)⟩
  rw [GeneralMultibrot.FiniteHullBoundary.frontier_finite_disk_arc_hull C
    (fun j=>range (γ j)) (fun i=>(hC i).isClosed) hd
      (fun j=>(isCompact_range (hγ j)).isClosed)
      (fun j=>GeneralMultibrot.FiniteHullBoundary.simple_arc_interior_empty (hγ j) (hi j)) hAvoid]
  exact Or.inl (mem_iUnion.mpr ⟨j,hz⟩)

/-- Actual primitive leaf access homotopy for the finite regulated
hull. The chart, angular connectedness, complete lifts, radial repair
and named topology/analytic facts are proved. The remaining physical
inputs are the finite disk/connector hull, its fullness and
connectedness, connected leaf-deleted remainder and actual collar. -/
theorem finite_hull_leaf_accesses_homotopic {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι→Set ℂ) (b : ι→unitInterval→ℂ) (γ : κ→unitInterval→ℂ)
    (hC : ∀ i,IsCompact (C i)) (hDisk : ∀ i,IsPreconnected (C i))
    (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hb : ∀ i,Continuous (b i)) (hbRange : ∀ i,range (b i)=frontier (C i))
    (hγ : ∀ j,Continuous (γ j)) (hi : ∀ j,Injective (γ j))
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j)))
    (hConn : IsPreconnected ((⋃ k,C k)∪⋃ l,range (γ l)))
    (hFull : IsPreconnected ((⋃ k,C k)∪⋃ l,range (γ l))ᶜ)
    {p : ℂ} (hp : p∈interior ((⋃ k,C k)∪⋃ l,range (γ l)))
    {i j : ι} (hij : i≠j) {N : Set ℂ}
    (A : PhysicalLowerCollar (C i) (⋃ k,C k) N)
    (hLeaf : IsPreconnected (((⋃ k,C k)∪⋃ l,range (γ l))\C i))
    {v v' : ℝ→ℂ} (g : VerticalArc (⋃ k,C k) v) (g' : VerticalArc (⋃ k,C k) v')
    (h₀ : v 0∈C i) (h₁ : v' 0∈C i)
    (ha : ∀ t∈Ioo (0:ℝ) 1, v t∉((⋃ k,C k)∪⋃ l,range (γ l)))
    (ha' : ∀ t∈Ioo (0:ℝ) 1, v' t∉((⋃ k,C k)∪⋃ l,range (γ l))) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨X⟩ := actual_finite_hull_exterior C b γ hC hd hb hbRange hγ hi hAvoid hConn hFull hp
  have hT : IsClosed ((⋃ k,C k)∪⋃ l,range (γ l)) :=
    ((isCompact_iUnion hC).union (isCompact_iUnion fun l=>isCompact_range (hγ l))).isClosed
  exact leaf_accesses_from_actual_exterior X A hT (hC i) (hDisk i)
    (subset_iUnion C i) subset_union_left hLeaf
    (actual_finite_hull_off_disk_boundary C b γ hC hd hbRange hγ hi hAvoid hij)
    g g' h₀ h₁ ha ha'

end
end GeneralMultibrot.PrimitiveHullExterior
