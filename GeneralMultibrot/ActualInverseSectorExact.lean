/-
Private GeneralMultibrot research development.
Actual inverse complementary sector of a marked ray pair.
The exact inverse branch image, not just its two boundary ray limits,
is one whole physical sector. This is the source of the distinct
attachment-vertex separation in the general degree refinement.
-/
module
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.ActualOldCriticalGate
public import GeneralMultibrot.ActualOldStarPullback

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestSectorInverse
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualInverseSectorExact
set_option maxHeartbeats 2000000

/-- Every physical exterior point in the first ray-pair sector is in
its correct open angular interval. -/
theorem exterior_mem_sector_iff {d : ℕ} (hd : 2≤d) {c y z : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y))
    (hB : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y))
    (hzG : 0<greenPotential d c z) :
    z∈connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ↔ z∈exteriorSector hd c A B := by
  obtain ⟨_,_,hDis,_,hL,hR⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  refine ⟨fun hz=>?_,fun hz=>hL hz⟩
  rcases exterior_point_on_one_side hd hc hAB hB1 hA hB hzG (connectedComponentIn_subset _ _ hz) with he|he
  · exact he
  · exact (Set.disjoint_left.1 hDis hz (hR he)).elim

/-- Given a ray-pair sector avoiding the critical value, the exact
analytic inverse branch image is the whole sector of its lifted pair.
Every branch has this property, including branches normalized at each
actual boundary preimage. -/
theorem actual_inverse_sector_of_branch {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hyc : y≠c) {g : ℂ→ℂ}
    (hcS : c∉connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) :
    let S := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))
    ContinuousOn g S → (∀ z∈S,criticalIter d c (g z)=z) →
      ∃ w : ℂ,∃ j : ℤ,
        criticalIter d c w=y ∧
        let α := (A+(j:ℝ))/d
        let β := (B+(j:ℝ))/d
        let U := connectedComponentIn (actualClosedRay hd c α w∪actualClosedRay hd c β w)ᶜ
          (physicalStrip hd c (1,(α+β)/2))
        α∈landingAngles d hd c w ∧ β∈landingAngles d hd c w ∧
        U=g '' S ∧ BijOn (criticalIter d c) U S := by
  dsimp only at *
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  intro hg hInv
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hSo,_,_,_,hLeft,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hStrip : ∀ t>0,∀ θ∈Ioo A B,physicalStrip hd c (t,θ)∈S :=
    fun t ht θ hθ=>hLeft ⟨(t,θ),⟨ht,hθ⟩,rfl⟩
  have hApproach := actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  obtain ⟨j,hSheet⟩ := inverse_sheet_angle_on_strip hd hc hAB hg hInv hStrip
  let α := (A+(j:ℝ))/d
  let β := (B+(j:ℝ))/d
  have hPa : phaseAngle α^d=phaseAngle A := by
    rw [←phaseAngle_pow,show (d:ℝ)*α=A+j from by dsimp [α];field_simp,phaseAngle_add_int]
  have hPb : phaseAngle β^d=phaseAngle B := by
    rw [←phaseAngle_pow,show (d:ℝ)*β=B+j from by dsimp [β];field_simp,phaseAngle_add_int]
  have hPullA : Tendsto (rayPt (chi d hd) c (phaseAngle α^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPa];exact hA
  have hPullB : Tendsto (rayPt (chi d hd) c (phaseAngle β^d)) (𝓝[>] 0) (𝓝 y) := by rw [hPb];exact hB
  obtain ⟨w,hwy,_,hw⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle α) hPullA
  obtain ⟨w',hw'y,_,hw'⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle β) hPullB
  have hClusterA := inverse_boundary_landing_in_cluster hd hc hAB
    (show A∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨le_rfl,hAB.le⟩)
    hStrip hSheet hA hw
  have hClusterB := inverse_boundary_landing_in_cluster hd hc hAB
    (show B∈closure (Ioo A B) by rw [closure_Ioo hAB.ne];exact ⟨hAB.le,le_rfl⟩)
    hStrip hSheet hB hw'
  have he := inverse_cluster_subsingleton hd hg hInv hApproach hClusterA hClusterB
  subst w'
  have hαβ : α<β := (div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hβ1 : β<α+1 := by
    have he : β-α=(B-A)/(d:ℝ) := by dsimp [α,β];ring
    have hh : (B-A)/(d:ℝ)<1 := (div_lt_iff₀ hdR).2 (by
      have hh' : (2:ℝ)≤d := by exact_mod_cast hd
      linarith)
    linarith
  let G' := actualClosedRay hd c α w∪actualClosedRay hd c β w
  let U := connectedComponentIn (G')ᶜ (physicalStrip hd c (1,(α+β)/2))
  have hαL : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 w) := by
    simp only [physicalStrip_eq_angle_ray];exact hw
  have hβL : Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 w) := by
    simp only [physicalStrip_eq_angle_ray];exact hw'
  obtain ⟨hUo,_,_,_,hUL,_⟩ := dynamical_ray_pair_two_components hd hc hαβ hβ1 hαL hβL
  have hMapPos (z : ℂ) (hz : z∈U) (hgZ : 0<greenPotential d c z) :
      criticalIter d c z∈S := by
    have hz' := (exterior_mem_sector_iff hd hc hαβ hβ1 hαL hβL hgZ).1 hz
    obtain ⟨⟨t,φ⟩,⟨ht,hφ⟩,rfl⟩ := hz'
    rw [physicalStrip_map hd hc ht]
    have hDa : (d:ℝ)*α=A+j := by dsimp [α];field_simp
    have hDb : (d:ℝ)*β=B+j := by dsimp [β];field_simp
    let φ' := (d:ℝ)*φ-j
    have hφ' : φ'∈Ioo A B := by
      have h₁ := mul_lt_mul_of_pos_left hφ.1 hdR
      have h₂ := mul_lt_mul_of_pos_left hφ.2 hdR
      rw [hDa] at h₁;rw [hDb] at h₂
      exact ⟨by dsimp [φ'];linarith,by dsimp [φ'];linarith⟩
    have hturn := physical_turn hd c ((d:ℝ)*t) φ' j
    rw [show φ'+(j:ℝ)=(d:ℝ)*φ by dsimp [φ'];ring] at hturn
    rw [hturn]
    exact hStrip _ (mul_pos hdR ht) _ hφ'
  have hMapK (z : ℂ) (hz : z∈U) : criticalIter d c z∉G := by
    by_cases h : 0<greenPotential d c z
    · exact connectedComponentIn_subset _ _ (hMapPos z hz h)
    · have hz0 : greenPotential d c z=0 := le_antisymm (le_of_not_gt h) (greenPotential_nonneg d hd c z)
      have hF0 : greenPotential d c (criticalIter d c z)=0 := by rw [greenPotential_step d hd,hz0,mul_zero]
      intro hzG
      have hFy : criticalIter d c z=y := by
        rcases hzG with ⟨t,ht,he⟩|⟨t,ht,he⟩
        · have hg := completedRay_green hd hc hAL t ht
          rw [he,hF0] at hg
          have ht0 : t=0 := hg.symm
          subst t;simpa [completedRay,extendLanding] using he.symm
        · have hg := completedRay_green hd hc hBL t ht
          rw [he,hF0] at hg
          have ht0 : t=0 := hg.symm
          subst t;simpa [completedRay,extendLanding] using he.symm
      have hReg : y∉criticalValueSet d c 1 := by
        apply not_mem_criticalValueSet_iff.2
        intro k hk hk1;have : k=1 := by omega
        subst k;simpa [criticalOrbit,criticalIter,show d≠0 by omega] using hyc
      obtain ⟨e,he⟩ := exact_iterate_landing_preimages hd (globalChart d hd) hc (norm_phaseAngle A) 1 hReg hA
      let u := e.symm ⟨z,by simpa using hFy⟩
      have huz : (e u:ℂ)=z := congrArg Subtype.val (e.apply_symm_apply _)
      have hu : ‖(u:ℂ)‖=1 := by
        apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_ne_zero 1 (by omega : d≠0))).1
        rw [←norm_pow,u.2,norm_phaseAngle,one_pow]
      have hL : Tendsto (rayPt (chi d hd) c (u:ℂ)) (𝓝[>] 0) (𝓝 z) := huz ▸ he u
      obtain ⟨t,ht,htU⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
        (hL.eventually (hUo.mem_nhds hz))).exists
      have hf := hMapPos _ htU (by rw [ray_green hd (globalChart d hd) hc hu ht];exact ht)
      rw [map_ray hd (globalChart d hd) hc hu ht,show (u:ℂ)^d=phaseAngle A from by simpa using u.2] at hf
      exact connectedComponentIn_subset _ _ hf (Or.inl (by
        rw [closedRay_phase_eq];exact Or.inr ⟨(d:ℝ)*t,mul_pos hdR ht,rfl⟩))
  let b := physicalStrip hd c (1,(A+B)/2)
  have hb : b∈S := hStrip 1 one_pos _ ⟨by linarith,by linarith⟩
  have hgb : g b∈U := by
    rw [show g b=physicalStrip hd c (1/d,((A+B)/2+j)/d) from hSheet 1 one_pos _ ⟨by linarith,by linarith⟩]
    apply hUL
    refine ⟨(1/(d:ℝ),((A+B)/2+j)/d),⟨div_pos one_pos hdR,?_⟩,rfl⟩
    dsimp [α,β]
    constructor <;> apply (div_lt_div_iff_of_pos_right hdR).2 <;> linarith
  have hF : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
  have hm : MapsTo (criticalIter d c) U S := by
    have hC : IsPreconnected (criticalIter d c '' U) := isPreconnected_connectedComponentIn.image _ hF.continuousOn
    have hSub : criticalIter d c '' U⊆Gᶜ := by rintro _ ⟨z,hz,rfl⟩;exact hMapK z hz
    have hbImg : b∈criticalIter d c '' U := ⟨g b,hgb,hInv b hb⟩
    have h := hC.subset_connectedComponentIn hbImg hSub
    exact fun z hz=>h (mem_image_of_mem _ hz)
  have hG' : MapsTo (criticalIter d c) G' G := by
    intro z hz
    rcases hz with hz|hz
    · rw [closedRay_phase_eq] at hz
      rcases hz with hz|⟨t,ht,rfl⟩
      · change z=w at hz
        rw [hz,hwy];exact Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      · rw [map_ray hd (globalChart d hd) hc (norm_phaseAngle α) ht,hPa]
        exact Or.inl (by rw [closedRay_phase_eq];exact Or.inr ⟨_,mul_pos hdR ht,rfl⟩)
    · rw [closedRay_phase_eq] at hz
      rcases hz with hz|⟨t,ht,rfl⟩
      · change z=w at hz
        rw [hz,hwy];exact Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      · rw [map_ray hd (globalChart d hd) hc (norm_phaseAngle β) ht,hPb]
        exact Or.inr (by rw [closedRay_phase_eq];exact Or.inr ⟨_,mul_pos hdR ht,rfl⟩)
  have hgSub : g '' S⊆U := by
    have hSub : g '' S⊆G'ᶜ := by
      rintro _ ⟨z,hz,rfl⟩ hzG
      have he' := hG' hzG
      rw [hInv z hz] at he'
      exact connectedComponentIn_subset _ _ hz he'
    have h := (isPreconnected_connectedComponentIn.image _ hg).subset_connectedComponentIn
      (mem_image_of_mem _ hb) hSub
    change g '' S⊆connectedComponentIn G'ᶜ (physicalStrip hd c (1,(α+β)/2))
    rw [connectedComponentIn_eq hgb]
    exact h
  let R : ℂ→ℂ := fun z=>z/g (criticalIter d c z)
  have hgz0 (z : ℂ) (hz : z∈U) : g (criticalIter d c z)≠0 := by
    intro he'
    have hf := hInv _ (hm hz)
    rw [he',criticalIter_zero (by omega : 0<d)] at hf
    have heS := hm hz
    rw [←hf] at heS
    exact hcS heS
  have hRc : ContinuousOn R U := continuousOn_id.div (hg.comp hF.continuousOn hm) hgz0
  have hRp (z : ℂ) (hz : z∈U) : R z^d=1 := by
    have h := hInv (criticalIter d c z) (hm hz)
    have he' : (g (criticalIter d c z))^d=z^d := add_right_cancel (by
      convert h using 1 <;> rfl)
    dsimp [R]
    rw [div_pow,←he',div_self]
    exact pow_ne_zero _ (hgz0 z hz)
  have hEq : U=g '' S := by
    apply subset_antisymm _ hgSub
    intro z hz
    have hR := isPreconnected_connectedComponentIn.constant_of_mapsTo
      (powerFiber_finite d (by omega) 1 one_ne_zero).isDiscrete hRc hRp hz hgb
    have hRb : R (g b)=1 := by
      dsimp [R];rw [hInv b hb,div_self]
      have h := hgz0 (g b) hgb
      rwa [hInv b hb] at h
    rw [hRb] at hR
    exact ⟨criticalIter d c z,hm hz,by
      have h := (div_eq_iff (hgz0 z hz)).1 hR
      simpa using h.symm⟩
  refine ⟨w,j,hwy,hw,hw',hEq,hm,?_,?_⟩
  · intro z hz t ht he'
    change z∈U at hz
    change t∈U at ht
    rw [hEq] at hz ht
    obtain ⟨s,hs,rfl⟩ := hz
    obtain ⟨u,hu,rfl⟩ := ht
    rw [hInv _ hs,hInv _ hu] at he'
    rw [he']
  · intro z hz
    exact ⟨g z,hgSub (mem_image_of_mem _ hz),hInv z hz⟩

end GeneralMultibrot.ActualInverseSectorExact
