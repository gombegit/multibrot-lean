/-
Private general-degree Multibrot. Safe accessible ordinary selections
and accessible HP geodesic limits land on the ACTUAL designated
physical end, not merely at some point outside the open domain.
Uses true physicalF, proper compact-hole separation, and AF.low.
-/
module
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.CanonicalAccessibleSafeSelection
public import GeneralMultibrot.CanonicalCompletedMarkedArc

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore

/-- The actual closed boundary set of a marked end. -/
def actualPhysicalBoundary {p : ℕ} (U : Set ℂ) (K : Fin p→Set ℂ) (e : Option (Fin p)) : Set ℂ :=
  e.elim (frontier U) K

/-- Any genuine curve approaching the actual marked end and having
a physical finite limit lands in that compact hole, or on the outer
frontier for the outer end. This is independent of LC. -/
theorem PhysicalHoles.limit_mem_physical_end {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) {e : Option (Fin p)}
    {T : Type*} {F : Filter T} [F.NeBot] {g : T→ℂ} {l : ℂ}
    (hg : Tendsto g F (𝓝 l)) (he : Tendsto g F (physicalF U K e))
    (hY : ∀ᶠ t in F,g t∈physicalDomain U K) :
    l∈actualPhysicalBoundary U K e := by
  have hFalse (hD : Disjoint (physicalF U K e) (𝓝 l)) : False := by
    obtain ⟨O,hO,V,hV,hD⟩ := Filter.disjoint_iff.mp hD
    obtain ⟨t,ht,ht'⟩ := ((he.eventually hO).and (hg.eventually hV)).exists
    exact disjoint_left.mp hD ht ht'
  rcases e with _|i
  · change l∈frontier U
    have hNot : l∉U := by
      intro hl
      obtain ⟨C,c1,c2,c3⟩ := exists_compact_subset L.openU hl
      exact hFalse (Filter.disjoint_iff.mpr
        ⟨Cᶜ,⟨C,c3,c1,subset_rfl⟩,C,
          mem_of_superset (isOpen_interior.mem_nhds c2) interior_subset,disjoint_compl_left⟩)
    have hCl : l∈closure U := isClosed_closure.mem_of_tendsto hg (hY.mono fun t ht=>subset_closure ht.1)
    rw [frontier,L.openU.interior_eq]
    exact ⟨hCl,hNot⟩
  · change l∈K i
    by_contra hNot
    exact hFalse (by
      change Disjoint (𝓝ˢ (K i)) (𝓝 l)
      have hD := (SeparatedNhds.of_isCompact_isCompact (L.compact i)
        (isCompact_singleton (x:=l)) (disjoint_singleton_right.mpr hNot)).disjoint_nhdsSet
      rwa [nhdsSet_singleton] at hD)

/-- An actual radial AF endpoint limit belongs to its actual
designated physical boundary. -/
theorem actual_radial_limit_physical_end {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) {e : Option (Fin p)} {P : ℂ→ℂ} {h x : ℝ}
    (A : AF (physicalDomain U K) (physicalF U K e) P h) {l : ℂ}
    (hRad : Tendsto (fun t : ℝ=>P ((x:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 l)) :
    l∈actualPhysicalBoundary U K e := by
  apply L.limit_mem_physical_end (e:=e) hRad
  · intro O hO
    obtain ⟨δ,hδ,hLow⟩ := A.low O hO
    change ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),P ((x:ℂ)+t*Complex.I)∈O
    filter_upwards [Ioo_mem_nhdsGT (lt_min A.h_pos hδ)] with t ht
    exact hLow _ (by simp [S,ht.1,ht.2.trans_le (min_le_left _ _)])
      (by simpa using ht.2.trans_le (min_le_right _ _))
  · filter_upwards [Ioo_mem_nhdsGT A.h_pos] with t ht
    exact A.maps (by simpa [S] using ht)

/-- Actual safe chosen ordinary marks have genuine physical accessible
landings on their marked inner holes or outer frontier, with no
unspoken boundary-image hypothesis. -/
theorem actual_safe_selection_physical_ends {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) {P : Option (Fin p)→ℂ→ℂ} {h : Option (Fin p)→ℝ}
    (H : Sys (physicalDomain U K) (physicalF U K) P h)
    (hY : IsBounded (physicalDomain U K))
    (m : Option (Fin p)→ℕ) (r : Option (Fin p)→ℕ→ℝ)
    (hr : ∀ e i,i<m e→ r e i<r e (i+1)) (hm : ∀ e,r e (m e)=r e 0+1)
    {Bad : Option (Fin p)→Set ℂ} (hBad : ∀ e,(Bad e).Finite) :
    ∃ Q : OrdinarySidePick (actualRadialSidePartition m r hr hm),∀ e s,∃ l∉Bad e,
      (l∈actualPhysicalBoundary U K e) ∧
      Tendsto (fun y : ℝ=>P e ((Q.pick e s:ℂ)+y*Complex.I)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨Q,hLand⟩ := actual_accessible_safe_selection H hY m r hr hm hBad
  refine ⟨Q,?_⟩
  intro e s
  obtain ⟨l,hb,hl⟩ := hLand e s
  exact ⟨l,hb,actual_radial_limit_physical_end L (H.af e) hl,hl⟩

/-- The actual physical limit of an accessible marked HP geodesic
also lies on that ordinary point's true physical boundary. -/
theorem actual_HP_limit_physical_end {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) {P : Option (Fin p)→ℂ→ℂ} {h : Option (Fin p)→ℝ}
    (H : Sys (physicalDomain U K) (physicalF U K) P h)
    {base : Option (Fin p)} {x y : ℝ} (hxy : x≠y)
    (m : HPOrdinaryPoint H base x) {l : ℂ}
    (hRad : Tendsto (physicalHP (P base) (h base))
      (𝓝[hpGeodesic x y] (x:ℂ)) (𝓝 l)) :
    l∈actualPhysicalBoundary U K m.e := by
  obtain ⟨γ,hγ,_⟩ := actual_hp_path_any hxy
  have hγlim : Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝[hpGeodesic x y] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      rw [γ.extend_apply ⟨ht.1.le,ht.2.le⟩]
      exact hγ _ ht
  letI : (𝓝[hpGeodesic x y] (x:ℂ)).NeBot := hγlim.neBot
  apply L.limit_mem_physical_end (e:=m.e) hRad
  · intro O hO
    change ∀ᶠ z in 𝓝[hpGeodesic x y] (x:ℂ),P base (sl (h base) z)∈O
    exact (m.physical_approach hO).filter_mono (nhdsWithin_mono _ (show hpGeodesic x y⊆upperHP from fun _ hz=>hz.1))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact physicalHP_maps H base hz.1

end GeneralMultibrot.CanonicalCoreArea
