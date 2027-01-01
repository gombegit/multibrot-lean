/-
Private general-degree Multibrot. Full actual ordinary phase
partition of a true global cusp-ray pair. Earlier checked
CanonicalActualFinerRayMarking gives distinct marks and a low
side label; here both connected components of the mark-free unit
circle are identified and arbitrary low approaches (not only
radial segments) stay in their exact physical sectors.
-/
module
public import GeneralMultibrot.CanonicalActualFinerRayMarking

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ExteriorWinding (exterior)

/-- The two exact ordinary components of a marked circle, with
complete approach classification at every mark-free phase. -/
theorem actual_circular_mark_pair_approach {r : ℝ} (hr : 1<r)
    {U V Cuts : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hCover : U∪V={z : ℂ|1<‖z‖∧‖z‖<r}\Cuts)
    {a b u v : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hab : a≠b)
    (hCuts : ∀ z∈closure Cuts,‖z‖=1→z=a∨z=b)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hua : u≠a) (hub : u≠b) (hva : v≠a) (hvb : v≠b)
    (huU : u∈closure U) (hvV : v∈closure V) :
    ∃ S T : Set ℂ,IsPathConnected S∧IsPathConnected T∧Disjoint S T∧
      S∪T=sphere (0:ℂ) 1\{a,b}∧
      (∀ J : Set ℂ,J⊆sphere (0:ℂ) 1\{a,b}→IsPreconnected J→J⊆S∨J⊆T)∧
      (∀ q∈S,∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),w t∈U)∧
      (∀ q∈T,∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),w t∈V) := by
  obtain ⟨S,T,hSc,hTc,hST,hFull,hComp⟩ :=
    TauCeti.exists_isPathConnected_union_eq_sphere_sdiff_pair (0:ℂ)
      (mem_sphere_zero_iff_norm.mpr ha) (mem_sphere_zero_iff_norm.mpr hb) hab
  have hsub : S∪T⊆sphere (0:ℂ) 1\{a,b} := hFull.subset
  have hSN : ∀ z∈S,‖z‖=1 := fun z hz=>mem_sphere_zero_iff_norm.mp (hsub (Or.inl hz)).1
  have hTN : ∀ z∈T,‖z‖=1 := fun z hz=>mem_sphere_zero_iff_norm.mp (hsub (Or.inr hz)).1
  have hCS : Disjoint S (closure Cuts) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (hsub (Or.inl hz)).2 ((hCuts z hz' (hSN z hz)).elim Or.inl Or.inr)
  have hCT : Disjoint T (closure Cuts) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (hsub (Or.inr hz)).2 ((hCuts z hz' (hTN z hz)).elim Or.inl Or.inr)
  have huSide : u∈S∪T := hFull.symm ▸
    (show u∈sphere (0:ℂ) 1\{a,b} from ⟨mem_sphere_zero_iff_norm.mpr hu,fun he=>he.elim hua hub⟩)
  have hvSide : v∈S∪T := hFull.symm ▸
    (show v∈sphere (0:ℂ) 1\{a,b} from ⟨mem_sphere_zero_iff_norm.mpr hv,fun he=>he.elim hva hvb⟩)
  have approach {L M J : Set ℂ} (hL : IsOpen L) (hM : IsOpen M) (hLM : Disjoint L M)
      (hCov : L∪M={z : ℂ|1<‖z‖∧‖z‖<r}\Cuts)
      (hJc : IsPreconnected J) (hJN : ∀ z∈J,‖z‖=1) (hJC : Disjoint J (closure Cuts))
      {q₀ : ℂ} (hq₀ : q₀∈J∩closure L) (q : ℂ) (hq : q∈J)
      (w : ℝ→ℂ) (hW : Tendsto w (𝓝[>] 0) (𝓝 q))
      (hExt : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior) :
      ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈L := by
    have hSide := circular_interval_label hr hL hM hLM hCov hJc hJN hJC hq₀ hq
    have hSmall : ∀ᶠ t in 𝓝[>] (0:ℝ),‖w t‖<r := hW.norm.eventually (gt_mem_nhds (hJN q hq ▸ hr))
    have hAwayM : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈(closure M)ᶜ :=
      hW.eventually (isClosed_closure.isOpen_compl.mem_nhds hSide.2)
    have hAwayC : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈(closure Cuts)ᶜ :=
      hW.eventually (isClosed_closure.isOpen_compl.mem_nhds (fun he=>disjoint_left.mp hJC hq he))
    filter_upwards [hSmall,hAwayM,hAwayC,hExt] with t hs hm hc he
    have hw : w t∈L∪M := hCov.symm ▸ ⟨⟨he,hs⟩,fun h=>hc (subset_closure h)⟩
    exact hw.resolve_right (fun h=>hm (subset_closure h))
  rcases huSide with hus|hut
  · have hvT : v∈T := hvSide.resolve_left (fun hvs=>
      (circular_interval_label hr hU hV hUV hCover hSc.isConnected.isPreconnected hSN hCS
        ⟨hus,huU⟩ hvs).2 hvV)
    exact ⟨S,T,hSc,hTc,hST,hFull,fun J hJ hJc=>hComp (S:=J) hJ hJc,
      approach hU hV hUV hCover hSc.isConnected.isPreconnected hSN hCS ⟨hus,huU⟩,
      approach hV hU hUV.symm (by rw [union_comm];exact hCover) hTc.isConnected.isPreconnected hTN hCT ⟨hvT,hvV⟩⟩
  · have hvS : v∈S := hvSide.resolve_right (fun hvt=>
      (circular_interval_label hr hU hV hUV hCover hTc.isConnected.isPreconnected hTN hCT
        ⟨hut,huU⟩ hvt).2 hvV)
    exact ⟨T,S,hTc,hSc,hST.symm,by rw [union_comm];exact hFull,
      fun J hJ hJc=>(hComp (S:=J) hJ hJc).elim Or.inr Or.inl,
      approach hU hV hUV hCover hTc.isConnected.isPreconnected hTN hCT ⟨hut,huU⟩,
      approach hV hU hUV.symm (by rw [union_comm];exact hCover) hSc.isConnected.isPreconnected hSN hCS ⟨hvS,hvV⟩⟩

/-- Full actual physical-ray pair ordinary side transfer, including
both mark-free circle components and all approaching ordinary paths. -/
theorem actual_finer_ray_marking_full {d : ℕ} (hd : 2≤d) {c p : ℂ}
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
    let V := connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(b+a+1)/2))
    ∃ q₁ q₂ : ℂ,∃ S T : Set ℂ,‖q₁‖=1∧‖q₂‖=1∧q₁≠q₂∧
      Tendsto (ξ∘completedRay hd c a p) (𝓝[>] 0) (𝓝 q₁)∧
      Tendsto (ξ∘completedRay hd c b p) (𝓝[>] 0) (𝓝 q₂)∧
      IsPathConnected S∧IsPathConnected T∧Disjoint S T∧S∪T=sphere (0:ℂ) 1\{q₁,q₂}∧
      (∀ J : Set ℂ,J⊆sphere (0:ℂ) 1\{q₁,q₂}→IsPreconnected J→J⊆S∨J⊆T)∧
      (∀ q∈S,∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),ψ (w t)∈U)∧
      (∀ q∈T,∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),ψ (w t)∈V) := by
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
  obtain ⟨S,T,hSc,hTc,hST,hFull,hComp,hApproachU,hApproachV⟩ :=
    actual_circular_mark_pair_approach hr hU' hV' hUV' hcover' h1 h2 h12 hCut'
      hu hv hu1 hu2 hv1 hv2 huU hvV
  refine ⟨q₁,q₂,S,T,h1,h2,h12,hγq,hηq,hSc,hTc,hST,hFull,hComp,?_,?_⟩
  · intro q hq w hw hExt
    exact (hApproachU q hq w hw hExt).mono fun _ hz=>hz.2
  · intro q hq w hw hExt
    exact (hApproachV q hq w hw hExt).mono fun _ hz=>hz.2

end GeneralMultibrot.CanonicalFullContinuum
