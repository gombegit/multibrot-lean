/-
Private general-degree Multibrot. Adjacent/trivial fine side paths
between nonperiodic material cannot change fan attachment. The
physical access landing implication uses the actual ordinary
sector chart and excludes only actual cusp contacts. At contact-time
level, no arbitrary infinity of trivial excursions may change the
finite physical fan label: closed-label first-change argument.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixContact
public import GeneralMultibrot.CanonicalActualAccessPhysicalSide
public import GeneralMultibrot.CanonicalFiniteEssentialGaps

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Actual side-to-petal assignment for an arbitrary completed
physical approach, not merely a radial accessible selection. This
uses the genuine full ordinary mark-circle sector classification. -/
theorem actual_landed_side_petal {A U L : Set ℂ} {ψ ξ : ℂ→ℂ} (E : ExteriorPair A ψ ξ)
    (hU : IsOpen U) {p l : ℂ} (hl : l∈A) (hlp : l≠p)
    (hGap : A∩U⊆L) (hBoundary : A∩frontier U⊆{p})
    {γ : ℝ→ℂ} (hγ : Continuous γ) (hγ0 : γ 0=l) (hγE : ∀ t∈Ioc 0 1,γ t∈Aᶜ)
    {q : ℂ} (hq : Tendsto (ξ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hSide : ∀ w : ℝ→ℂ,Tendsto w (𝓝[>] (0:ℝ)) (𝓝 q)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),ψ (w t)∈U) : l∈L := by
  have hγA : ∀ᶠ t:ℝ in 𝓝[>] 0,γ t∈Aᶜ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hγE t ⟨ht.1,ht.2.le⟩
  have hU' := hSide (ξ∘γ) hq (hγA.mono fun _ ht=>E.theta_maps ht)
  have hγU : ∀ᶠ t:ℝ in 𝓝[>] 0,γ t∈U := by
    filter_upwards [hγA,hU'] with t ht hu
    simpa [Function.comp_apply,E.right _ ht] using hu
  have hγL : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 l) := by
    simpa [hγ0] using ((hγ.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  have hcl : l∈closure U := mem_closure_of_tendsto hγL hγU
  have hlU : l∈U := by
    by_contra hn
    have he : l∈frontier U := by rw [frontier,hU.interior_eq];exact ⟨hcl,hn⟩
    exact hlp (hBoundary ⟨hl,he⟩)
  exact hGap ⟨hl,hlU⟩

/-- At each contact of a finite collection of disjoint compact
nonperiodic fans, the physical fan label is unique. If all actual
consecutive-contact gaps preserve it, a whole junction preserves
it, even if the original path makes infinitely many excursions. -/
theorem actual_contact_single_fan {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]
    (G : ι→Set X) (hG : ∀ i,IsClosed (G i)) (hDis : Pairwise fun i j=>Disjoint (G i) (G j))
    (γ : C(I,X)) {i : ι} (h0 : γ 0∈G i)
    (hGap : ∀ s t : I,γ s∈⋃ j,G j→γ t∈⋃ j,G j→s<t→
      (∀ u∈Ioo s t,γ u∉⋃ j,G j)→∃ j,γ s∈G j∧γ t∈G j) :
    ∀ t:I,γ t∈⋃ j,G j→γ t∈G i := by
  classical
  let C := γ ⁻¹' G i
  let D := γ ⁻¹' (⋃ j : {j : ι // j≠i},G j)
  have hC : IsClosed C := (hG i).preimage γ.continuous
  have hD : IsClosed D := (isClosed_iUnion_of_finite fun j : {j : ι//j≠i}=>hG j.1).preimage γ.continuous
  have hCD : Disjoint C D := disjoint_left.mpr fun t ht ht'=>by
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht'
    exact disjoint_left.mp (hDis j.2) hj ht
  have hCover : C∪D=γ ⁻¹' (⋃ j,G j) := by
    ext t
    constructor
    · rintro (ht|ht)
      · exact mem_iUnion.mpr ⟨i,ht⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
        exact mem_iUnion.mpr ⟨j.1,hj⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases he : j=i
      · have hh : γ t∈G i := by simpa [he] using hj
        exact Or.inl hh
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have hD0 := contact_constant hC hD hCD h0 (fun s hs t ht hst hNone=>by
    have hs' : γ s∈⋃ j,G j := hCover.subset (Or.inl hs)
    have ht' : γ t∈⋃ j,G j := hCover.subset (Or.inr ht)
    obtain ⟨j,hjs,hjt⟩ := hGap s t hs' ht' hst (fun u hu he=>hNone u hu (hCover.symm.subset he))
    have hj : j=i := by
      by_contra hn
      exact disjoint_left.mp (hDis hn) hjs hs
    have hh : γ t∈G i := by simpa [hj] using hjt
    exact disjoint_left.mp hCD hh ht)
  intro t ht
  have ht' : t∈C∪D := hCover.symm.subset ht
  rw [hD0,union_empty] at ht'
  exact ht'

/-- Physical singleton/trivial or adjacent/hop gaps cannot jump
between distinct fan tips. For endpoints lying in nonperiodic petal
material, each actual side has one attached physical petal label.
If the adjacent sides meet a common genuine cusp, their two attached
tips are the same physical point; injectivity of distinct fan tips
then gives the same label. This uses actual physical incidence,
not a binary fan counting convention. -/
theorem actual_trivial_or_hop_same_fan {ι κ : Type*} {G : ι→Set ℂ} {p : ι→ℂ}
    (hp : Injective p) {mark : κ→ℂ} {α β : ι} {x y : ℂ}
    (hx : x∈G α) (hy : y∈G β)
    (hTrivOrHop : α=β∨∃ m : κ,p α=mark m∧p β=mark m) : α=β := by
  rcases hTrivOrHop with h|⟨m,hα,hβ⟩
  · exact h
  · exact hp (hα.trans hβ.symm)

end GeneralMultibrot.CanonicalFullContinuum
