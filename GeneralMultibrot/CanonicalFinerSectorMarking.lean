/-
Private general-degree Multibrot.
Exact two distinct ordinary marks of a finer genuine island: the two
physical cut arms land at the same old-fan cusp, but the finer island
has genuine compact material on both sides. Small ordinary collar
contains only initial portions of the cuts. The two marks cannot
collapse: closest-point landed witnesses in the opposite sectors and
the exact one-mark side lemma rule out collapse.
-/
module
public import GeneralMultibrot.CanonicalSectorAccessWitness

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

theorem actual_finer_island_two_marks {A U V C W : Set ℂ} {ψ ξ : ℂ→ℂ}
    (E : ExteriorPair A ψ ξ) (hA : IsCompact A)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V)
    (hUV : Disjoint U V) (hCover : U∪V=Cᶜ)
    (hUA : (A∩U).Nonempty) (hVA : (A∩V).Nonempty)
    (hUE : (Aᶜ∩U).Nonempty) (hVE : (Aᶜ∩V).Nonempty)
    {p : ℂ} (hp : p∈A) (hpC : p∈C)
    {γ η : ℝ→ℂ} (hγ : Continuous γ) (hη : Continuous η)
    (hγ0 : γ 0=p) (hη0 : η 0=p)
    (hγout : ∀ t∈Ioc 0 1,γ t∈Aᶜ) (hηout : ∀ t∈Ioc 0 1,η t∈Aᶜ)
    (hW : IsOpen W) (hAW : A⊆W)
    (hCutTail : (C∩W)\A⊆(γ '' Ioc 0 1)∪(η '' Ioc 0 1)) :
    ∃ q₁ q₂ u v : ℂ, ‖q₁‖=1 ∧ ‖q₂‖=1 ∧ q₁≠q₂ ∧
      ‖u‖=1 ∧ ‖v‖=1 ∧ u≠q₁ ∧ u≠q₂ ∧ v≠q₁ ∧ v≠q₂ ∧
      Tendsto (ξ∘γ) (𝓝[>] 0) (𝓝 q₁) ∧ Tendsto (ξ∘η) (𝓝[>] 0) (𝓝 q₂) ∧
      ∃ r>1, let O := {z : ℂ|1<‖z‖∧‖z‖<r}
      let U' := O∩ψ⁻¹' U
      let V' := O∩ψ⁻¹' V
      let C' := O∩ψ⁻¹' C
      IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧ U'∪V'=O\C' ∧
        (∀ z∈closure C',‖z‖=1→z=q₁∨z=q₂) ∧ u∈closure U' ∧ v∈closure V' ∧
        (∀ J : Set ℂ,IsCompact J→IsPreconnected J→
            (∀ z∈J,‖z‖=1 ∧ z≠q₁ ∧ z≠q₂)→u∈J→
          ∃ δ>0,∀ z∈J,∀ s : ℝ,1<s→s<1+δ→ψ ((s:ℂ)*z)∈U∩W) := by
  obtain ⟨q₁,h1,hγq,hγs⟩ := actual_landed_arc_direction E hA hγ (hγ0.symm ▸ hp) hγout
  obtain ⟨q₂,h2,hηq,hηs⟩ := actual_landed_arc_direction E hA hη (hη0.symm ▸ hp) hηout
  obtain ⟨α,hα,hα0,hαout⟩ := actual_access_inside_open_sector hA hU hUc hUA hUE
  obtain ⟨β,hβ,hβ0,hβout⟩ := actual_access_inside_open_sector hA hV hVc hVA hVE
  obtain ⟨u,hu,hαq,hαs⟩ := actual_landed_arc_direction E hA hα hα0.1
    (fun t ht=>(hαout t ht).1)
  obtain ⟨v,hv,hβq,hβs⟩ := actual_landed_arc_direction E hA hβ hβ0.1
    (fun t ht=>(hβout t ht).1)
  have hαp : α 0≠p := fun e=>by
    have he : α 0∈Cᶜ := hCover ▸ (Or.inl hα0.2 : α 0∈U∪V)
    exact he (e.symm ▸ hpC)
  have hβp : β 0≠p := fun e=>by
    have he : β 0∈Cᶜ := hCover ▸ (Or.inr hβ0.2 : β 0∈U∪V)
    exact he (e.symm ▸ hpC)
  have hu1 : u≠q₁ := actual_landed_arcs_distinct_direction E hα hγ
    (fun t ht=>(hαout t ht).1) hγout hu h1 hαq hγq (by rw [hγ0];exact hαp) hA
  have hu2 : u≠q₂ := actual_landed_arcs_distinct_direction E hα hη
    (fun t ht=>(hαout t ht).1) hηout hu h2 hαq hηq (by rw [hη0];exact hαp) hA
  have hv1 : v≠q₁ := actual_landed_arcs_distinct_direction E hβ hγ
    (fun t ht=>(hβout t ht).1) hγout hv h1 hβq hγq (by rw [hγ0];exact hβp) hA
  have hv2 : v≠q₂ := actual_landed_arcs_distinct_direction E hβ hη
    (fun t ht=>(hβout t ht).1) hηout hv h2 hβq hηq (by rw [hη0];exact hβp) hA
  obtain ⟨ε,hε,hLow⟩ := E.low hW hAW
  let r := Real.exp ε
  have hr : 1<r := Real.one_lt_exp_iff.mpr hε
  let O : Set ℂ := {z|1<‖z‖∧‖z‖<r}
  let U' := O∩ψ⁻¹' U
  let V' := O∩ψ⁻¹' V
  let C' := O∩ψ⁻¹' C
  have hOe : O⊆exterior := fun z hz=>hz.1
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hU' : IsOpen U' := (E.phi_diff.continuousOn.mono hOe).isOpen_inter_preimage hO hU
  have hV' : IsOpen V' := (E.phi_diff.continuousOn.mono hOe).isOpen_inter_preimage hO hV
  have hUV' : Disjoint U' V' := disjoint_left.mpr fun z hz hz'=>disjoint_left.mp hUV hz.2 hz'.2
  have hCover' : U'∪V'=O\C' := by
    ext z; constructor
    · rintro (h|h)
      · have he : ψ z∈Cᶜ := hCover ▸ (Or.inl h.2 : ψ z∈U∪V)
        exact ⟨h.1,fun hC=>he hC.2⟩
      · have he : ψ z∈Cᶜ := hCover ▸ (Or.inr h.2 : ψ z∈U∪V)
        exact ⟨h.1,fun hC=>he hC.2⟩
    · intro h
      have he : ψ z∈Cᶜ := fun hc=>h.2 ⟨h.1,hc⟩
      rcases hCover.symm ▸ he with hU|hV
      · exact Or.inl ⟨h.1,hU⟩
      · exact Or.inr ⟨h.1,hV⟩
  have hCuts : ∀ z∈closure C',‖z‖=1→z=q₁∨z=q₂ := by
    have hsub : C'⊆(ξ '' (γ '' Ioc 0 1))∪(ξ '' (η '' Ioc 0 1)) := by
      intro z hz
      have hze := hOe hz.1
      have he : ψ z∈(C∩W)\A := ⟨⟨hz.2,hLow z hze hz.1.2⟩,E.phi_maps hze⟩
      rcases hCutTail he with hγ'|hη'
      · exact Or.inl ⟨ψ z,hγ',E.left _ hze⟩
      · exact Or.inr ⟨ψ z,hη',E.left _ hze⟩
    intro z hz hn
    have hz' := closure_mono hsub hz
    rw [closure_union] at hz'
    exact hz'.elim (fun hh=>Or.inl (hγs _ hh hn)) (fun hh=>Or.inr (hηs _ hh hn))
  have huU : u∈closure U' := by
    apply mem_closure_of_tendsto hαq
    have hnear := hαq.norm.eventually (gt_mem_nhds (hu ▸ hr))
    filter_upwards [hnear,self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht0 ht1
    have he := hαout t ⟨ht0,ht1.le⟩
    have hx := E.theta_maps he.1
    refine ⟨⟨hx,ht⟩,?_⟩
    change ψ (ξ (α t))∈U; rw [E.right _ he.1]; exact he.2
  have hvV : v∈closure V' := by
    apply mem_closure_of_tendsto hβq
    have hnear := hβq.norm.eventually (gt_mem_nhds (hv ▸ hr))
    filter_upwards [hnear,self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht0 ht1
    have he := hβout t ⟨ht0,ht1.le⟩
    have hx := E.theta_maps he.1
    refine ⟨⟨hx,ht⟩,?_⟩
    change ψ (ξ (β t))∈V; rw [E.right _ he.1]; exact he.2
  have hq12 : q₁≠q₂ := by
    intro e
    have h := zero_angle_side hr h1 hv (Ne.symm hv1) hU' hV' hUV' hCover'
      (fun z hz hn=>(hCuts z hz hn).elim id (fun eq=>eq.trans e.symm)) hvV u huU hu
    exact hu1 h
  refine ⟨q₁,q₂,u,v,h1,h2,hq12,hu,hv,hu1,hu2,hv1,hv2,hγq,hηq,r,hr,
    hU',hV',hUV',hCover',hCuts,huU,hvV,?_⟩
  intro J hJc hJp hJN huJ
  have hJC : Disjoint J (closure C') := disjoint_left.mpr fun z hz hCut=>
    (hCuts z hCut (hJN z hz).1).elim (hJN z hz).2.1 (hJN z hz).2.2
  have hJu := circular_interval_label hr hU' hV' hUV' hCover' hJp (fun z hz=>(hJN z hz).1) hJC
    ⟨huJ,huU⟩
  have hJv : Disjoint J (closure V') := disjoint_left.mpr fun z hz h=>(hJu hz).2 h
  obtain ⟨δ,hδ,hh⟩ := compact_circular_interval_low hr hU' hV' hUV' hCover' hJc
    (fun z hz=>(hJN z hz).1) hJC hJv
  refine ⟨δ,hδ,fun z hz s hs hsd=>?_⟩
  have h := hh z hz s hs hsd
  exact ⟨h.2,hLow _ h.1.1 h.1.2⟩

end GeneralMultibrot.CanonicalFullContinuum
