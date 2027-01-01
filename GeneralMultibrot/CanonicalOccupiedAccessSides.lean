/-
Private general-degree Multibrot. Proper-line separation of genuinely
landed simple access directions at an arbitrary contour point.
Two distinct intrinsic angular limits at the common physical end
force BOTH actual complementary half-plane sides to contain filled
continuum points. The proof is the checked empty-side argument from
CanonicalNoncutUniqueAccess, independent of any radial or LC assumption.
-/
module
public import GeneralMultibrot.CanonicalNoncutUniqueAccess

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal (upperHP hp_real_neBot)
open GeneralMultibrot.RouteSf

/-- Both sides of an actual completed proper line must meet the
continuum if the two intrinsic access directions are distinct. -/
theorem actual_distinct_access_pair_occupied_sides {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    {L : ℝ→ℂ} (hEmb : IsClosedEmbedding L) (hL0 : L 0=p)
    (hLK : ∀ {t : ℝ},t≠0→L t∈Kᶜ)
    {u v : ℂ} (hne : u≠v)
    (hU : Tendsto (θ ∘ (L ∘ (fun t : ℝ=>-t))) (𝓝[>] 0) (𝓝 u))
    (hV : Tendsto (θ ∘ L) (𝓝[>] 0) (𝓝 v)) :
    ∃ k : ℂ ≃ₜ ℂ,(∀ t : ℝ,k (L t)=(t:ℂ)) ∧
      (∃ z∈K,0<(k z).im) ∧ (∃ z∈K,(k z).im<0) := by
  have hLc := hEmb.continuous
  obtain ⟨k,hk⟩ := line_std hEmb
  have hkp : k p=0 := by simpa [hL0] using hk 0
  let Lower : Set ℂ := {z|z.im<0}
  have finish (W : Set ℂ) (hW : Convex ℝ W) (hWcl : ∀ t : ℝ,(t:ℂ)∈closure W)
      (hWK : k.symm '' W⊆Kᶜ) : False := by
    let D := k.symm '' W
    have hpD : p∈closure D := by
      have he := mem_closure_image k.symm.continuous.continuousAt (hWcl 0)
      simpa [D,show k.symm (0:ℂ)=p from k.symm_apply_eq.mpr hkp.symm] using he
    have hLD (t : ℝ) : L t∈closure D := by
      have he := mem_closure_image k.symm.continuous.continuousAt (hWcl t)
      simpa [D,show k.symm (t:ℂ)=L t from k.symm_apply_eq.mpr (hk t).symm] using he
    have hApp : TauCeti.IsPreconnectedApproachAt D p := by
      have e := (hW.isPreconnectedApproachAt (0:ℂ)).image
        k.symm.continuous.continuousAt k.symm.continuous.continuousOn
        k.continuous.continuousAt (k.apply_symm_apply _) (fun z _=>k.apply_symm_apply _)
      simpa [D,show k.symm (0:ℂ)=p from k.symm_apply_eq.mpr hkp.symm] using e
    obtain ⟨q,hq,hDir⟩ := unique_direction_of_connected_approach E hK hp hWK hpD hApp
    have hAlong (γ : ℝ→ℂ) (hc : Continuous γ) (hγ0 : γ 0=p)
        (hγD : ∀ t>0,γ t∈closure D) (hγK : ∀ t>0,γ t∈Kᶜ) :
        Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q) := by
      apply Metric.tendsto_nhdsWithin_nhds.mpr
      intro ε hε
      obtain ⟨δ,hδ,hde⟩ := Metric.tendsto_nhdsWithin_nhds.mp hDir (ε/2) (half_pos hε)
      have hγlim : Tendsto γ (𝓝 (0:ℝ)) (𝓝 p) := by rw [←hγ0];exact hc.continuousAt
      have he : γ ⁻¹' ball p δ∈𝓝 (0:ℝ) := hγlim.eventually (ball_mem_nhds p hδ)
      obtain ⟨r,hr,hγr⟩ := Metric.mem_nhds_iff.mp he
      refine ⟨r,hr,?_⟩
      intro t ht htd
      have hγb : γ t∈ball p δ := hγr htd
      have hCL : γ t∈closure (D∩ball p δ) := by
        rw [mem_closure_iff_nhds]
        intro O hO
        obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp (hγD t ht) _
          (inter_mem hO (isOpen_ball.mem_nhds hγb))
        exact ⟨w,hw.1,hw',hw.2⟩
      have hCL' := mem_closure_image (E.theta_diff.continuousOn.continuousAt
        (hK.isClosed.isOpen_compl.mem_nhds (hγK t ht))) hCL
      have hsub : θ '' (D∩ball p δ)⊆closedBall q (ε/2) := by
        rintro w ⟨z,hz,rfl⟩
        exact mem_closedBall.mpr (hde hz.1 hz.2).le
      exact ((mem_closedBall.mp (closure_minimal hsub isClosed_closedBall hCL')).trans_lt (half_lt_self hε))
    have hVq := hAlong L hLc hL0 (fun t _=>hLD t) (fun t ht=>hLK ht.ne')
    have hUq := hAlong (L ∘ (fun t : ℝ => -t)) (hLc.comp continuous_neg) (by simpa using hL0)
      (fun t _=>hLD (-t)) (fun t ht=>hLK (ne_of_lt (neg_neg_of_pos ht)))
    exact hne ((tendsto_nhds_unique hU hUq).trans (tendsto_nhds_unique hV hVq).symm)
  have hLowerCl : ∀ t : ℝ,(t:ℂ)∈closure Lower := by
    intro t
    have h : Tendsto (fun s : ℝ=>(t:ℂ)-s*I) (𝓝[>] (0:ℝ)) (𝓝[Lower] (t:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((by fun_prop : Continuous (fun s : ℝ=>(t:ℂ)-s*I)).tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with s hs;simpa [Lower] using hs
    exact mem_closure_iff_nhdsWithin_neBot.mpr h.neBot
  have hUpperCl : ∀ t : ℝ,(t:ℂ)∈closure upperHP :=
    fun t=>mem_closure_iff_nhdsWithin_neBot.mpr (hp_real_neBot t)
  refine ⟨k,hk,?_,?_⟩
  · by_contra! hh
    exact finish upperHP ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm) hUpperCl
      (fun z hz hzK=>by
        obtain ⟨w,hw,rfl⟩ := hz
        have hP := hh (k.symm w) hzK
        rw [k.apply_symm_apply] at hP
        exact (not_lt_of_ge hP) hw)
  · by_contra! hh
    exact finish Lower ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm) hLowerCl
      (fun z hz hzK=>by
        obtain ⟨w,hw,rfl⟩ := hz
        have hP := hh (k.symm w) hzK
        rw [k.apply_symm_apply] at hP
        exact (not_lt_of_ge hP) hw)

end GeneralMultibrot.CanonicalFullContinuum
