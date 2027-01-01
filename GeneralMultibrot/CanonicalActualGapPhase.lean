/-
Private general-degree Multibrot. Any actual physical completed gap
between true compact fine islands has both genuine ordinary endpoint
phases, obtained by shortening each end to avoid the other contact.
If it avoids the actual cusp marks, these phases exclude each actual
marked cusp-ray ordinary direction by genuine distinct physical
landing uniqueness. The checked actual marked proper-gap theorem
then assigns an actual fine real side class to every physical gap.
-/
module
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- The half-access genuine phase of a completed gap, independent
of whether the far endpoint returns to the same compact island. -/
theorem actual_completed_gap_start_phase {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {p q : ℂ} (γ : Path p q) (hp : p∈K)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Kᶜ) :
    ∃ x : ℂ,‖x‖=1∧Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  let r : ℝ→ℂ := fun t=>γ.extend (t/2)
  have rc : Continuous r := γ.continuous_extend.comp (continuous_id.div_const _)
  have r0 : r 0=p := by simp [r,Path.extend_zero]
  have rout : ∀ t∈Ioc (0:ℝ) 1,r t∈Kᶜ := by
    intro t ht
    have ht2 : t/2∈Ioo (0:ℝ) 1 := ⟨div_pos ht.1 (by norm_num),by linarith [ht.2]⟩
    change γ.extend (t/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨ht2.1.le,ht2.2.le⟩]
    exact hγ _ ht2
  obtain ⟨x,hx,hLim,_⟩ := actual_landed_arc_direction E hK rc (r0.symm ▸ hp) rout
  refine ⟨x,hx,(hLim.comp (actual_positive_scale_lower_nhds (show (0:ℝ)<2 by norm_num))).congr ?_⟩
  intro t
  change θ (γ.extend ((2:ℝ)*t/2))=θ (γ.extend t)
  rw [show (2:ℝ)*t/2=t by ring]

/-- Same for the terminal genuine ordinary direction. -/
theorem actual_completed_gap_finish_phase {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {p q : ℂ} (γ : Path p q) (hq : q∈K)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Kᶜ) :
    ∃ x : ℂ,‖x‖=1∧Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 x) := by
  have hγ' (t : I) (ht : t∈Ioo (0:I) 1) : γ.symm t∈Kᶜ :=
    hγ (unitInterval.symm t) (by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  obtain ⟨x,hx,hLim⟩ := actual_completed_gap_start_phase E hK γ.symm hq hγ'
  let a : ℝ→ℝ := fun t=>1-t
  have ac : Continuous a := continuous_const.sub continuous_id
  have a1 : Tendsto a (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto a (𝓝[<] (1:ℝ)) (𝓝 (a 1)) := ac.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa [a] using ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  refine ⟨x,hx,(hLim.comp a1).congr ?_⟩
  intro t
  change θ (γ.symm.extend (1-t))=θ (γ.extend t)
  rw [Path.extend_symm_apply,show 1-(1-t)=t by ring]

/-- The starting phase of an actual gap avoiding a specified cusp
does not coincide with that cusp's marked ray phase. -/
theorem actual_gap_start_phase_not_cusp {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {p q : ℂ} (γ : Path p q) (hp : p∈K)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Kᶜ)
    {r : ℝ→ℂ} (hr : Continuous r) (hr0 : r 0∈K)
    (hrE : ∀ t∈Ioc 0 1,r t∈Kᶜ) (hne : p≠r 0)
    {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hxL : Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 x))
    (hyL : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 y)) : x≠y := by
  let σ₀ : ℝ→ℂ := fun t=>γ.extend (t/2)
  have σ₀c : Continuous σ₀ := γ.continuous_extend.comp (continuous_id.div_const _)
  have σ₀0 : σ₀ 0=p := by simp [σ₀,Path.extend_zero]
  have σ₀E : ∀ t∈Ioc 0 1,σ₀ t∈Kᶜ := by
    intro t ht
    have ht' : t/2∈Ioo (0:ℝ) 1 := ⟨div_pos ht.1 (by norm_num),by linarith [ht.2]⟩
    change γ.extend (t/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩]
    exact hγ _ ht'
  have hScale := actual_positive_scale_lower_nhds (show (0:ℝ)<1/2 by norm_num)
  have σ₀L : Tendsto (θ∘σ₀) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    refine (hxL.comp hScale).congr ?_
    intro t
    change θ (γ.extend ((1/2:ℝ)*t))=θ (γ.extend (t/2))
    rw [show (1/2:ℝ)*t=t/2 by ring]
  exact actual_landed_arcs_distinct_direction E σ₀c hr σ₀E hrE hx hy σ₀L hyL
    (σ₀0 ▸ hne) hK

/-- Every actual completed gap, with both endpoints on actual fine
islands and positive interval in their common fine domain, has
genuine ordinary real marks. No abstract assumption of phase
existence is needed. -/
theorem actual_completed_gap_real_marks {ι : Type*} {K : ι→Set ℂ} {Y : Set ℂ}
    {φ θ P : ι→ℂ→ℂ} {h : ι→ℝ}
    (E : ∀ i,ExteriorPair (K i) (φ i) (θ i)) (hK : ∀ i,IsCompact (K i))
    (hYK : ∀ i,Y⊆(K i)ᶜ)
    (R : ∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {i j : ι} {p q : ℂ} (γ : Path p q) (hp : p∈K i) (hq : q∈K j)
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈Y) :
    ∃ x y : ℝ,Tendsto (θ i∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 ((R i).axisPhase x))∧
      Tendsto (θ j∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 ((R j).axisPhase y)) := by
  obtain ⟨x,hx,hxL⟩ := actual_completed_gap_start_phase (E i) (hK i) γ hp
    (fun t ht=>hYK i (hγ t ht))
  obtain ⟨y,hy,hyL⟩ := actual_completed_gap_finish_phase (E j) (hK j) γ hq
    (fun t ht=>hYK j (hγ t ht))
  obtain ⟨a,ha⟩ := (R i).axisPhase_onto_sphere hx
  obtain ⟨b,hb⟩ := (R j).axisPhase_onto_sphere hy
  exact ⟨a,b,ha.symm ▸ hxL,hb.symm ▸ hyL⟩

end GeneralMultibrot.CanonicalFullContinuum
