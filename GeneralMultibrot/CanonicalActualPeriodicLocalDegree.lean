/-
Private general-degree Multibrot. For the genuine periodic island
cover induced by z^d+c, the peripheral deck is exactly 1 on the
bijective island and d on the actual full critical inverse island.
Compare checked actual low-collar fiber count with all genuine
continuous inverse paths of a physically accessible radial marker.
No hypothesis excluding the critical value at the endpoint is made.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.ActualAccessiblePeriodicLift
public import GeneralMultibrot.CanonicalActualRayPetalLanding

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.ActualPeriodicLiftCrossingCount
set_option maxHeartbeats 1800000

/-- Actual positive-time target radial access and all its physical
inverse arcs identify the true local collar multiplicity. An
arbitrarily small source cutoff excludes all inverse endpoints
outside the selected compact island. -/
theorem actual_periodic_peripheral_local_degree {d : ℕ} (hd : 0<d) (c : ℂ)
    {K K' Y Y' : Set ℂ} (hK : IsCompact K) {P Q T R θ : ℂ→ℂ}
    {N' : Filter ℂ} {h k : ℝ} {e : ℤ} (he : 0<e)
    (A : UniversalEnd Y (𝓝ˢ K) θ P h) (B : AF Y' N' Q k)
    (hMap : MapsTo (criticalIter d c) K K')
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Te : ∀ z∈S h,Q (T z)=criticalIter d c (P z))
    (Re : ∀ z∈S k,criticalIter d c (P (R z))=Q z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε)
    (α : C(I,ℂ)) {x ρ : ℝ} (hρ : 0<ρ) (hρk : ρ<k)
    (hα0 : α 0∈K') (hαc : ∀ t : I,0<t→α t≠c)
    (hα : ∀ t : I,0<t→α t=Q ((x:ℂ)+(ρ*(t:ℝ))*Complex.I))
    (hIn : ∀ t : I,0<t→∀ y,criticalIter d c y=α t→y∈Y) :
    (c∉K'→BijOn (criticalIter d c) K K'→e=1)∧
      (K=(criticalIter d c) ⁻¹' K'→e=(d:ℤ)) := by
  classical
  obtain ⟨β,hβ,hβI,hNon,hCrit⟩ :=
    actual_periodic_access_lift_selection_all hd c α hαc hα0 hMap
  let Good : Set (Fin d) := {i|β i 0∈K}
  let Bad : Set ℂ := (fun i : Fin d=>β i 0) '' Goodᶜ
  have hBadF : Bad.Finite := (Set.toFinite Goodᶜ).image _
  have hKB : Disjoint K Bad := by
    rw [disjoint_left]
    rintro y hy ⟨i,hi,rfl⟩
    exact hi hy
  obtain ⟨U,V,hU,hV,hKU,hBV,hUV⟩ := normal_separation hK.isClosed hBadF.isClosed hKB
  obtain ⟨τ₀,hτ₀,hSourceU⟩ := A.af.low U (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨τ,hτ,hτh,hτ0,δ,hδ,hCount⟩ :=
    actual_peripheral_deck_eq_physical_fiber he A.af B Tm Rm hRT hTR Te Re Tp Tlow Rlow τ₀ hτ₀
  obtain ⟨O,hO,hOlow⟩ := A.onto τ hτ
  let U' := interior O
  have hKU' : K⊆U' := fun y hy=>mem_interior_iff_mem_nhds.mpr
    (mem_nhdsSet_iff_forall.mp hO y hy)
  have hEvent : ∀ᶠ t : I in 𝓝 (0:I),∀ i : Fin d,
      (i∈Good→β i t∈U')∧(i∉Good→β i t∈V) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i∈Good
    · have h := ((β i).continuous.continuousAt.tendsto).eventually
        (isOpen_interior.mem_nhds (hKU' hi))
      exact h.mono (fun t ht=>⟨fun _=>ht,fun h=>False.elim (h hi)⟩)
    · have h := ((β i).continuous.continuousAt.tendsto).eventually
        (hV.mem_nhds (hBV ⟨i,hi,rfl⟩))
      exact h.mono (fun t ht=>⟨fun h=>False.elim (hi h),fun _=>ht⟩)
  obtain ⟨η,hη,hηball⟩ := Metric.mem_nhds_iff.mp hEvent
  let u := min η (min 1 (δ/ρ))/2
  have huMin : 0<min η (min 1 (δ/ρ)) :=
    lt_min hη (lt_min one_pos (div_pos hδ hρ))
  have hu : 0<u := half_pos huMin
  have huη : u<η := (half_lt_self huMin).trans_le (min_le_left _ _)
  have hu1 : u<1 := (half_lt_self huMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huδ : u<δ/ρ := (half_lt_self huMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let t : I := ⟨u,hu.le,hu1.le⟩
  have ht : 0<t := hu
  have htball : t∈ball (0:I) η := by
    change dist u (0:ℝ)<η
    simpa [Real.dist_eq,abs_of_pos hu] using huη
  have hAll := hηball htball
  let w : ℂ := (x:ℂ)+(ρ*(t:ℝ))*Complex.I
  have hwi : w.im=ρ*u := by simp [w,t]
  have hw : w∈S k := by
    change 0<w.im∧w.im<k
    rw [hwi]
    exact ⟨mul_pos hρ hu,(mul_lt_of_lt_one_right hρ hu1).trans hρk⟩
  have hwδ : w.im<δ := by
    rw [hwi]
    rw [mul_comm]
    exact (lt_div_iff₀ hρ).mp huδ
  have hFiber : (fun i : Fin d=>β i t) '' Good =
      {y : ℂ|y∈P '' S τ∧criticalIter d c y=Q w} := by
    ext y;constructor
    · rintro ⟨i,hi,rfl⟩
      have hYi := hIn t ht _ (hβ i t)
      have hOi : β i t∈O := interior_subset ((hAll i).1 hi)
      have hLow := hOlow ⟨hOi,hYi⟩
      rw [min_eq_left hτh.le] at hLow
      exact ⟨hLow,(hβ i t).trans (hα t ht)⟩
    · rintro ⟨⟨z,hz,hzP⟩,hFy⟩
      have hyF : criticalIter d c y=α t := hFy.trans (hα t ht).symm
      obtain ⟨i,hi⟩ := actual_d_distinct_fiber_exhaust hd c (α t) (hαc t ht)
        (fun i=>β i t) (hβI t ht) (fun i=>hβ i t) y hyF
      refine ⟨i,?_,hi⟩
      by_contra hiBad
      have hVt := (hAll i).2 hiBad
      have hUy : y∈U := hzP ▸ hSourceU z ⟨hz.1,hz.2.trans hτh⟩
        (hz.2.trans hτ0)
      exact disjoint_left.mp hUV hUy (hi ▸ hVt)
  have hC : Good.ncard=e.toNat := by
    rw [←Set.ncard_image_of_injective Good (hβI t ht),hFiber,hCount w hw hwδ]
  refine ⟨?_,?_⟩
  · intro hc hBij
    obtain ⟨i,hi,hu⟩ := hNon hc hBij
    have hGood : Good={i} := by
      ext j
      constructor
      · intro hj;exact mem_singleton_iff.mpr (hu j hj)
      · intro hj
        have he := mem_singleton_iff.mp hj
        subst j
        exact hi
    rw [hGood,Set.ncard_singleton] at hC
    omega
  · intro hFull
    have hGood : Good=univ := eq_univ_of_forall (hCrit hFull)
    rw [hGood,Set.ncard_univ] at hC
    simp at hC
    omega

end GeneralMultibrot.CanonicalFullContinuum
