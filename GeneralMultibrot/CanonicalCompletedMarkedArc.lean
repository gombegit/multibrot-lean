/-
Private general-degree Multibrot. Complete actual marked HP
geodesics at their *genuine* accessible physical endpoint limits.
No boundary extension of the universal cover is presumed. The
physical open interior is preserved exactly; when it was injective
and endpoints are outside the open physical domain and distinct,
the complete path is simple too.
-/
module
public import GeneralMultibrot.CanonicalAccessibleGeodesicLanding
public import GeneralMultibrot.CanonicalActualFirstVertical
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

theorem actual_completed_marked_geodesic {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (base : ι)
    {a b : ℝ} (hab : a≠b) {l r : ℂ}
    (hl : Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic a b] (a:ℂ)) (𝓝 l))
    (hr : Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic a b] (b:ℂ)) (𝓝 r)) :
    ∃ η : Path l r,η '' Ioo (0:I) 1=physicalHP (P base) (h base) ''hpGeodesic a b ∧
      (∀ t∈Ioo (0:I) 1,η t∈Y) ∧
      (InjOn (physicalHP (P base) (h base)) (hpGeodesic a b)→ l∉Y → r∉Y → l≠r → Injective η) := by
  have hex : ∃ γ : Path (a:ℂ) (b:ℂ),Injective γ∧
      (∀ t∈Ioo (0:I) 1,γ t∈hpGeodesic a b)∧ γ '' Ioo (0:I) 1=hpGeodesic a b := by
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · exact actual_hp_geodesic_path hlt
    · obtain ⟨γ,hI,hm,he⟩ := actual_hp_geodesic_path hlt
      rw [hpGeodesic_symm a b]
      have hS : ∀ t∈Ioo (0:I) 1,unitInterval.symm t∈Ioo (0:I) 1 := by
        intro t ht
        change (0:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<1
        have h0 : (0:ℝ)<(t:ℝ) := ht.1
        have h1 : (t:ℝ)<1 := ht.2
        exact ⟨by linarith,by linarith⟩
      refine ⟨γ.symm,hI.comp unitInterval.symm_bijective.injective,fun t ht=>hm _ (hS t ht),?_⟩
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact hm _ (hS t ht)
      · intro hz
        obtain ⟨t,ht,rfl⟩ := (show z∈γ '' Ioo (0:I) 1 by rw [he];exact hz)
        refine ⟨unitInterval.symm t,hS t ht,?_⟩
        simp
  obtain ⟨γ,hγI,hγ,hγim⟩ := hex
  let F := physicalHP (P base) (h base)
  let g := F∘γ.extend
  have hγm : ∀ t∈Ioo (0:ℝ) 1,γ.extend t∈hpGeodesic a b := by
    intro t ht
    rw [γ.extend_apply ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  have hgc : ContinuousOn g (Ioo (0:ℝ) 1) :=
    (physicalHP_cont H base).comp γ.continuous_extend.continuousOn
      (fun t ht=>(hγm t ht).1)
  have hγl : Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝[hpGeodesic a b] (a:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact hγm t ht
  have hγr : Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝[hpGeodesic a b] (b:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using γ.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
      exact hγm t ht
  have hgl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 l) := hl.comp hγl
  have hgr : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 r) := hr.comp hγr
  let η := Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) hgc hgl hgr
  have hη (t : I) (ht : t∈Ioo (0:I) 1) : η t=F (γ t) := by
    rw [show η t=g (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [g,AffineMap.lineMap_apply_ring,Path.extend_apply]
  have hηm (t : I) (ht : t∈Ioo (0:I) 1) : η t∈Y := by
    rw [hη t ht];exact physicalHP_maps H base (hγ t ht).1
  refine ⟨η,?_,hηm,?_⟩
  · calc η '' Ioo (0:I) 1 = (F∘γ) '' Ioo (0:I) 1 :=
        (show EqOn η (F∘γ) (Ioo (0:I) 1) from hη).image_eq
      _ = F ''hpGeodesic a b := by rw [image_comp,hγim]
  · intro hi hl' hr' hne s t he
    rcases eq_or_ne s 0 with rfl|hs0
    · rcases eq_or_ne t 0 with rfl|ht0
      · rfl
      rcases eq_or_ne t 1 with rfl|ht1
      · exact False.elim (hne (by simpa [η.source,η.target] using he))
      · exact False.elim (hl' (by rw [←η.source,he];exact hηm _ ⟨lt_of_le_of_ne (unitInterval.nonneg _) ht0.symm,lt_of_le_of_ne (unitInterval.le_one _) ht1⟩))
    rcases eq_or_ne s 1 with rfl|hs1
    · rcases eq_or_ne t 0 with rfl|ht0
      · exact False.elim (hne (by simpa [η.source,η.target] using he.symm))
      rcases eq_or_ne t 1 with rfl|ht1
      · rfl
      · exact False.elim (hr' (by rw [←η.target,he];exact hηm _ ⟨lt_of_le_of_ne (unitInterval.nonneg _) ht0.symm,lt_of_le_of_ne (unitInterval.le_one _) ht1⟩))
    have hs : s∈Ioo (0:I) 1 := ⟨lt_of_le_of_ne (unitInterval.nonneg _) hs0.symm,lt_of_le_of_ne (unitInterval.le_one _) hs1⟩
    rcases eq_or_ne t 0 with rfl|ht0
    · exact False.elim (hl' (by rw [←η.source,←he];exact hηm _ hs))
    rcases eq_or_ne t 1 with rfl|ht1
    · exact False.elim (hr' (by rw [←η.target,←he];exact hηm _ hs))
    have ht : t∈Ioo (0:I) 1 := ⟨lt_of_le_of_ne (unitInterval.nonneg _) ht0.symm,lt_of_le_of_ne (unitInterval.le_one _) ht1⟩
    rw [hη s hs,hη t ht] at he
    exact hγI (hi (hγ s hs) (hγ t ht) he)

end GeneralMultibrot.CanonicalIdeal
