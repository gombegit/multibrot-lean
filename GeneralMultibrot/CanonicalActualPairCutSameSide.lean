/-
Private general-degree Multibrot. An actual proper strip path
whose positive-time physical image avoids a true cusp ray pair
has both real endpoint directions on the same entire ordinary
side of that pair. No extension to a non-locally-connected
physical boundary is asserted. The actual sector approach
classification and connectedness of the path are sufficient.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle
public import GeneralMultibrot.CanonicalOrdinaryGapIntervals
public import GeneralMultibrot.CanonicalActualGapSideLabels
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)

/-- A genuine proper lower-lower lift's positive physical image
has its actual endpoint phase limits. -/
theorem actual_lower_lower_endpoint_phases {θ P:ℂ→ℂ} {h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h) {J K:Set ℝ} (β:ProperIdealPath h 0 0 J K) :
    let ζ:= (actualProperPath β).extend
    Tendsto (θ∘P∘ζ) (𝓝[>] 0) (𝓝 (R.axisPhase (β.path 0).re)) ∧
    Tendsto (θ∘P∘ζ) (𝓝[<] 1) (𝓝 (R.axisPhase (β.path 1).re)) := by
  dsimp only
  let α:=actualProperPath β
  have h₀ : α.extend 0=((β.path 0).re:ℂ) := by
    rw [Path.extend_zero]
    exact Complex.ext (by rfl) (by simpa [α,actualProperPath] using β.start.2)
  have h₁ : α.extend 1=((β.path 1).re:ℂ) := by
    rw [Path.extend_one]
    exact Complex.ext (by rfl) (by simpa [α,actualProperPath] using β.finish.2)
  have hL : Tendsto α.extend (𝓝[>] (0:ℝ)) (𝓝[S h] ((β.path 0).re:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [←h₀]
      exact α.continuous_extend.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
  have hU : Tendsto α.extend (𝓝[<] (1:ℝ)) (𝓝[S h] ((β.path 1).re:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [←h₁]
      exact α.continuous_extend.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
  exact ⟨(actual_reflected_general_phase R _).comp hL,(actual_reflected_general_phase R _).comp hU⟩

/-- General actual two-side cut principle: if a genuine lower-lower
proper path by the actual physical cover avoids the cut, all its
physical positive-time image belongs to one open side. Its actual
two finite ordinary endpoint phases therefore belong to the same
circle side by true within-exterior approach. -/
theorem actual_lower_lower_same_pair_side {A Y:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair A φ θ) {N:Filter ℂ} (F:AF Y N P h) (hYA:Y⊆Aᶜ)
    (R:ReflectedOrdinaryEnd θ P h) {J K:Set ℝ} (β:ProperIdealPath h 0 0 J K)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    {U V:Set ℂ} (hU:IsOpen U) (hV:IsOpen V) (hUV:Disjoint U V)
    (hPhys:∀ t∈Ioo (0:I) 1,P (β.path t)∈U∪V)
    (hAppU:∀ x∈R.axisPhase '' Ioo a b,∀ w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 x)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U)
    (hAppV:∀ x∈R.axisPhase '' Ioo b (a+1),∀ w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 x)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈V)
    (h0:R.axisPhase (β.path 0).re∉({R.axisPhase a,R.axisPhase b}:Set ℂ))
    (h1:R.axisPhase (β.path 1).re∉({R.axisPhase a,R.axisPhase b}:Set ℂ)) :
    (R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b∧
       R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)∨
    (R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo b (a+1)∧
       R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo b (a+1)) := by
  let W := P '' (β.path '' Ioo (0:I) 1)
  have hW : IsPreconnected W := (isPreconnected_Ioo.image _ β.path.continuous.continuousOn).image _
    (F.diff.continuousOn.mono (by rintro z ⟨t,ht,rfl⟩;exact β.interior t ht))
  have hWsub : W⊆U∪V := by rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩;exact hPhys t ht
  have hWside := (isPreconnected_iff_subset_of_disjoint.mp hW) U V hU hV hWsub
    (by rw [hUV.inter_eq,inter_empty])
  let ζ := (actualProperPath β).extend
  have hζ0 := (actual_lower_lower_endpoint_phases R β).1
  have hζ1 := (actual_lower_lower_endpoint_phases R β).2
  have hIn (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) : ζ t∈S h := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht
  have hExt (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) : θ (P (ζ t))∈exterior :=
    E.theta_maps (hYA (F.maps (hIn t ht)))
  have hPW (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) : P (ζ t)∈W := by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact ⟨_,⟨_,ht,rfl⟩,rfl⟩
  have hev0 : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hev1 : ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hH {B U':Set ℂ} (hApp:∀ x∈B,∀ w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 x)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U') :
      (R.axisPhase (β.path 0).re∈B→(W∩U').Nonempty)∧
      (R.axisPhase (β.path 1).re∈B→(W∩U').Nonempty) := by
    refine ⟨fun hx=>?_,fun hx=>?_⟩
    · have hExt0 : ∀ᶠ t:ℝ in 𝓝[>] 0,θ (P (ζ t))∈exterior :=
        hev0.mono fun t ht=>hExt t ht
      have hA := hApp _ hx _ hζ0 hExt0
      obtain ⟨t,ht,he⟩ := (hev0.and hA).exists
      refine ⟨P (ζ t),hPW t ht,?_⟩
      change φ (θ (P (ζ t)))∈U' at he
      rwa [E.right _ (hYA (F.maps (hIn t ht)))] at he
    · have hExt1 : ∀ᶠ t:ℝ in 𝓝[<] 1,θ (P (ζ t))∈exterior :=
        hev1.mono fun t ht=>hExt t ht
      -- use the full exterior approach rather than reflected endpoint parameter
      have hfull : Tendsto (θ∘P∘ζ) (𝓝[<] 1) (𝓝[exterior] (R.axisPhase (β.path 1).re)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hζ1,hExt1⟩
      obtain ⟨t,he,ht⟩ := ((hfull.eventually (actual_sector_approach_filter (hApp _ hx))).and
        hev1).exists
      refine ⟨P (ζ t),hPW t ht,?_⟩
      change φ (θ (P (ζ t)))∈U' at he
      rwa [E.right _ (hYA (F.maps (hIn t ht)))] at he
  have hPart := (R.actual_axis_phase_interval_partition hab hb1).2.2.2.2.2
  have h0mem : R.axisPhase (β.path 0).re∈(R.axisPhase '' Ioo a b)∪(R.axisPhase '' Ioo b (a+1)) :=
    hPart.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr (R.axisPhase_norm _),h0⟩
  have h1mem : R.axisPhase (β.path 1).re∈(R.axisPhase '' Ioo a b)∪(R.axisPhase '' Ioo b (a+1)) :=
    hPart.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr (R.axisPhase_norm _),h1⟩
  rcases hWside with hh|hh
  · refine Or.inl ⟨h0mem.resolve_right (fun he=>?_),h1mem.resolve_right (fun he=>?_)⟩
    · obtain ⟨z,hz,hv⟩ := (hH hAppV).1 he
      exact disjoint_left.mp hUV (hh hz) hv
    · obtain ⟨z,hz,hv⟩ := (hH hAppV).2 he
      exact disjoint_left.mp hUV (hh hz) hv
  · refine Or.inr ⟨h0mem.resolve_left (fun he=>?_),h1mem.resolve_left (fun he=>?_)⟩
    · obtain ⟨z,hz,hu⟩ := (hH hAppU).1 he
      exact disjoint_left.mp hUV hu (hh hz)
    · obtain ⟨z,hz,hu⟩ := (hH hAppU).2 he
      exact disjoint_left.mp hUV hu (hh hz)

end GeneralMultibrot.CanonicalFullContinuum
