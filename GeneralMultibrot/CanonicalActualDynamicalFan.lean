/-
Private general-degree Multibrot.
Actual nonperiodic fan avoidance at an arbitrary-degree marked physical
ray pair. The two physical arms, Jordan sector, exclusion of all other
attached fans, exact ordinary circular marking, and distinct vertical
trace exclusion are genuine derived objects. The remaining geometric
inputs are actual marked incidence and true compact full petals; no
small-scale local connectivity is assumed.
-/
module
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.ActualFanSectorExclusion
public import GeneralMultibrot.ActualSectorJordanApproach

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualFanSectorExclusion
open GeneralMultibrot.ExteriorWinding (exterior)

theorem actual_marked_dynamical_fan_avoidance {d k : ℕ} (hd : 2≤d)
    {c p : ℂ} (hc : c∈multibrotSet d) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {K W : Set ℂ} {F : Fin k→Set ℂ} {pVec : Fin k→ℂ} {i : Fin k}
    {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c) (hKfull : IsPreconnected Kᶜ)
    (hpi : pVec i=p) (hKnoncut : IsPreconnected (K\{p}))
    (hF : ∀ j,F j⊆filledJuliaSet d c) (hFc : ∀ j,IsPreconnected (F j))
    (hFi : IsCompact (F i)) (hFifull : IsPreconnected (F i)ᶜ)
    (hFin : (F i).Nontrivial)
    (hAttach : ∀ j,K∩F j={pVec j}) (hDis : Pairwise fun j l=>Disjoint (F j) (F l))
    {y : ℂ} (hy : y∈K\{p})
    (hyW : y∈connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(b+a+1)/2)))
    (hFanSide : F i\{p}⊆connectedComponentIn
      (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2)))
    (hW : IsOpen W) (hKW : K⊆W) (hFW : F i⊆W)
    {η : ℝ→ℂ} (hη : Continuous η) (hη0 : η 0∈K) (hηp : η 0≠p)
    (hηout : ∀ t∈Ioc 0 1,η t∈Kᶜ)
    (hηF : Disjoint (F i) (η '' Icc 0 1)) :
    let B := connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2)) ∩ {z : ℂ|greenPotential d c z<2}
    let A := K∪⋃ j,F j
    ∃ q D, ‖q‖=1 ∧ IsOpen D ∧ IsSimplyConnected D ∧ F i\{p}⊆D ∧
      D⊆(W\K)\(η '' Icc 0 1) ∧
      (∀ w∈closure (θ '' B),‖w‖=1→w=q) ∧
      (∀ ψ ξ : ℂ→ℂ, ExteriorPair A ψ ξ→∃ ε>0,
        ∀ w∈exterior,‖w‖<Real.exp ε→ψ w∈B→ψ w∈D) := by
  dsimp only
  let G := actualClosedRay hd c a p∪actualClosedRay hd c b p
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(a+b)/2))
  let B := U∩{z : ℂ|greenPotential d c z<2}
  let A := K∪⋃ j,F j
  obtain ⟨hKU,hAU⟩ := actual_fan_side_excludes_other_fans hd hc hab hb1 ha hb
    hpi hKF hKnoncut hF hFc hAttach hDis hy hyW
  have hpK : p∈K := by
    have he : p∈K∩F i := by rw [hAttach i,hpi]; exact mem_singleton p
    exact he.1
  have hpG : p∈G := Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hBK : B⊆Kᶜ := by
    intro z hz hzk
    have he : z∈{p} := hKU ⟨subset_closure hz.1,hzk⟩
    exact connectedComponentIn_subset _ _ hz.1 (he.symm ▸ hpG)
  have hBcontact : ∀ z∈closure B,z∈K→z=p := fun z hz hzk=>hKU
    ⟨closure_mono inter_subset_left hz,hzk⟩
  have hAcontact : A∩closure B⊆K∪F i := fun z hz=>hAU
    ⟨closure_mono inter_subset_left hz.2,hz.1⟩
  have hBJ : TauCeti.IsJordanDomain B :=
    actual_truncated_sector_jordan_domain hd hc (by norm_num : 0<(2:ℝ)) hab hb1 ha hb
  have hFB : F i\{p}⊆B := by
    intro z hz
    refine ⟨hFanSide hz,?_⟩
    change greenPotential d c z<2
    rw [greenPotential_zero_of_mem_filled hd (hF i hz.1)]; norm_num
  let γ := completedRay hd c a p
  have hγ : Continuous γ := completedRay_continuous hd hc ha
  have hγ0 : γ 0=p := by simp [γ,completedRay,extendLanding]
  obtain ⟨_,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  have hγcl : ∀ t∈Ioc 0 1, γ t∈closure B := by
    intro t ht
    have hf : Continuous (fun s : ℝ=>physicalStrip hd c (t,s)) :=
      (continuousOn_physicalStrip hd hc).comp_continuous (by fun_prop) (fun _=>ht.1)
    have hAcl : a∈closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl,hab.le⟩
    have hsub : (fun s : ℝ=>physicalStrip hd c (t,s)) '' Ioo a b⊆B := by
      rintro z ⟨s,hs,rfl⟩
      refine ⟨hEU ⟨(t,s),⟨ht.1,hs⟩,rfl⟩,?_⟩
      change greenPotential d c (physicalStrip hd c (t,s))<2
      rw [physicalStrip_green hd hc ht.1]
      linarith [ht.2]
    have hcl := closure_mono hsub (mem_closure_image hf.continuousAt hAcl)
    change γ t∈closure B
    simpa [γ,completedRay,extendLanding,ht.1] using hcl
  have hpB : p∈closure B := by
    apply isClosed_closure.mem_of_tendsto ha
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    have ht' : 0<t := ht
    simpa [γ,completedRay,extendLanding,ht'] using hγcl t ⟨ht,ht1.le⟩
  obtain ⟨q,hq,hqLim,hside⟩ :=
    actual_bounded_sector_one_circular_attachment E hK hpK hBJ.isBounded hBK hpB hBcontact
      hBJ.isPreconnectedApproachAt
  have hγout : ∀ t∈Ioc 0 1,γ t∈Kᶜ := by
    intro t ht hz
    have hK0 := greenPotential_zero_of_mem_filled hd (hKF hz)
    have hgT := completedRay_green hd hc ha t ht.1.le
    change greenPotential d c (γ t)=t at hgT
    rw [hK0] at hgT
    exact ht.1.ne' hgT.symm
  have hqtrace := distinct_vertical_trace_avoids_fan_mark E hK hγ hη
    (hγ0.symm ▸ hpK) hη0 hγout hηout hγcl hBK (by rw [hγ0]; exact Ne.symm hηp) hq hside
  have hAF : K∩F i={p} := by rw [hAttach i,hpi]
  have hfull := attached_union_full hK hFi hKfull hFifull hAF
  have hClosedη : IsClosed (η '' Icc 0 1) := (isCompact_Icc.image hη).isClosed
  obtain ⟨D,hDo,hDs,hFD,hDavoid,δ,hδ,hcap⟩ :=
    physical_fan_avoiding_domain_with_cap E hK hFi (hFc i) hFin hfull hAF hq
      (U:=θ '' B) (image_mono hFB) hside hW hKW hFW hClosedη hηF hqtrace
  refine ⟨q,D,hq,hDo,hDs,hFD,hDavoid,hside,?_⟩
  intro ψ ξ E'
  exact marked_sector_actual_low E E' hpK hBJ.isBounded hBK subset_rfl hside hDo hFD hδ hcap hAcontact

end GeneralMultibrot.CanonicalFullContinuum
