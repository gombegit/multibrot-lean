/-
Private general-degree Multibrot.
Actual dynamic-ray formulation of the finer-island two-mark theorem.
The Green cutoff is genuine, so no remote cut tail enters the low
ordinary collar. This relates actual ray marking to the analytic
ordinary exterior coordinate of the finer island.
-/
module
public import GeneralMultibrot.CanonicalFinerSectorMarking

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ExteriorWinding (exterior)

theorem actual_finer_ray_marking {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {A : Set ℂ} {ψ ξ : ℂ→ℂ} (E : ExteriorPair A ψ ξ)
    (hA : IsCompact A) (hAF : A⊆filledJuliaSet d c) (hp : p∈A)
    (hAU : (A∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2))).Nonempty)
    (hAV : (A∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(b+a+1)/2))).Nonempty) :
    let U := connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2))
    ∃ q₁ q₂ u v : ℂ, ‖q₁‖=1 ∧ ‖q₂‖=1 ∧ q₁≠q₂ ∧
      ‖u‖=1 ∧ ‖v‖=1 ∧ u≠q₁ ∧ u≠q₂ ∧ v≠q₁ ∧ v≠q₂ ∧
      Tendsto (ξ∘completedRay hd c a p) (𝓝[>] 0) (𝓝 q₁) ∧
      Tendsto (ξ∘completedRay hd c b p) (𝓝[>] 0) (𝓝 q₂) ∧
      ∀ J : Set ℂ,IsCompact J→IsPreconnected J→
          (∀ z∈J,‖z‖=1 ∧ z≠q₁ ∧ z≠q₂)→u∈J→
        ∃ δ>0,∀ z∈J,∀ s : ℝ,1<s→s<1+δ→
          ψ ((s:ℂ)*z)∈U∩{z : ℂ|greenPotential d c z<1} := by
  dsimp only
  let C := actualClosedRay hd c a p∪actualClosedRay hd c b p
  let U := connectedComponentIn Cᶜ (physicalStrip hd c (1,(a+b)/2))
  let V := connectedComponentIn Cᶜ (physicalStrip hd c (1,(b+a+1)/2))
  let W := {z : ℂ|greenPotential d c z<1}
  let γ := completedRay hd c a p
  let η := completedRay hd c b p
  obtain ⟨hU,hV,hUV,hCover,hEU,hEV⟩ := dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  have hUE : (Aᶜ∩U).Nonempty := by
    let z := physicalStrip hd c (1,(a+b)/2)
    have hzE : z∈exteriorSector hd c a b :=
      ⟨(1,(a+b)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
    refine ⟨z,⟨fun he=>?_,hEU hzE⟩⟩
    have hG := greenPotential_zero_of_mem_filled hd (hAF he)
    rw [show z=physicalStrip hd c (1,(a+b)/2) from rfl,physicalStrip_green hd hc one_pos] at hG
    norm_num at hG
  have hVE : (Aᶜ∩V).Nonempty := by
    let z := physicalStrip hd c (1,(b+a+1)/2)
    have hzE : z∈exteriorSector hd c b (a+1) :=
      ⟨(1,(b+a+1)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
    refine ⟨z,⟨fun he=>?_,hEV hzE⟩⟩
    have hG := greenPotential_zero_of_mem_filled hd (hAF he)
    rw [show z=physicalStrip hd c (1,(b+a+1)/2) from rfl,physicalStrip_green hd hc one_pos] at hG
    norm_num at hG
  have hpC : p∈C := Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hγ : Continuous γ := completedRay_continuous hd hc ha
  have hη : Continuous η := completedRay_continuous hd hc hb
  have hγ0 : γ 0=p := by simp [γ,completedRay,extendLanding]
  have hη0 : η 0=p := by simp [η,completedRay,extendLanding]
  have hγout : ∀ t∈Ioc 0 1,γ t∈Aᶜ := by
    intro t ht he
    have hzG := greenPotential_zero_of_mem_filled hd (hAF he)
    have hgT := completedRay_green hd hc ha t ht.1.le
    change greenPotential d c (γ t)=t at hgT
    rw [hzG] at hgT
    exact ht.1.ne' hgT.symm
  have hηout : ∀ t∈Ioc 0 1,η t∈Aᶜ := by
    intro t ht he
    have hzG := greenPotential_zero_of_mem_filled hd (hAF he)
    have hgT := completedRay_green hd hc hb t ht.1.le
    change greenPotential d c (η t)=t at hgT
    rw [hzG] at hgT
    exact ht.1.ne' hgT.symm
  have hW : IsOpen W := isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
    continuous_const
  have hAW : A⊆W := fun z hz=>by
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (hAF hz)]; exact zero_lt_one
  have hCutTail : (C∩W)\A⊆(γ '' Ioc 0 1)∪(η '' Ioc 0 1) := by
    intro z hz
    rcases hz.1.1 with h|h
    · obtain ⟨t,ht,rfl⟩ := h
      have hgT := completedRay_green hd hc ha t ht
      change greenPotential d c (γ t)=t at hgT
      have ht0 : 0<t := lt_of_le_of_ne ht fun he=>hz.2 (by rw [←he]; simpa [completedRay,extendLanding] using hp)
      have ht1 : t<1 := by
        have h := hz.1.2
        change greenPotential d c (γ t)<1 at h
        rw [hgT] at h; exact h
      exact Or.inl ⟨t,⟨ht0,ht1.le⟩,rfl⟩
    · obtain ⟨t,ht,rfl⟩ := h
      have hgT := completedRay_green hd hc hb t ht
      change greenPotential d c (η t)=t at hgT
      have ht0 : 0<t := lt_of_le_of_ne ht fun he=>hz.2 (by rw [←he]; simpa [completedRay,extendLanding] using hp)
      have ht1 : t<1 := by
        have h := hz.1.2
        change greenPotential d c (η t)<1 at h
        rw [hgT] at h; exact h
      exact Or.inr ⟨t,⟨ht0,ht1.le⟩,rfl⟩
  obtain ⟨q₁,q₂,u,v,h1,h2,h12,hu,hv,hu1,hu2,hv1,hv2,hγq,hηq,r,hr,
    hU',hV',hUV',hcover',hCut',huU,hvV,hlow⟩ :=
    actual_finer_island_two_marks (A:=A) (U:=U) (V:=V) (C:=C) (W:=W) (γ:=γ) (η:=η) E hA hU hV isPreconnected_connectedComponentIn
      isPreconnected_connectedComponentIn hUV hCover hAU hAV hUE hVE hp hpC hγ hη hγ0 hη0
      hγout hηout hW hAW hCutTail
  exact ⟨q₁,q₂,u,v,h1,h2,h12,hu,hv,hu1,hu2,hv1,hv2,hγq,hηq,hlow⟩

end GeneralMultibrot.CanonicalFullContinuum
