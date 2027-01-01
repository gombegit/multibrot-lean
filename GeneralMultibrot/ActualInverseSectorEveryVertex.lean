/-
Private GeneralMultibrot research development.
At each of the d actual preimages of a noncritical boundary vertex,
a genuine complementary inverse sector carries the exact marked ray
pair and maps one-to-one onto the target actual sector.
-/
module
public import GeneralMultibrot.ActualInverseSectorExact
public import GeneralMultibrot.ActualOldGateArc

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualInverseSectorEveryVertex
set_option maxHeartbeats 1800000

theorem pair_landing_in_sector_closure {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y) :
    y∈closure (connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) := by
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hJ := actual_truncated_sector_frontier_eq hd hc one_pos hAB hB1 hAL hBL
  have hyJ : y∈capJordan hd c A B 1 y := by
    rw [capJordan_eq_three_arcs hd c (q:=y) one_pos hAB]
    exact Or.inl (Or.inl ⟨0,⟨le_rfl,zero_le_one⟩,by simp [completedRay,extendLanding]⟩)
  rw [←hJ] at hyJ
  exact closure_mono inter_subset_left hyJ.1

theorem actual_inverse_sector_every_vertex {d : ℕ} (hd : 2≤d) {c y x : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hyc : y≠c) (hx : criticalIter d c x=y)
    (hcS : c∉connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) :
    let S := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))
    ∃ j : ℤ,∃ g : ℂ→ℂ,ContinuousOn g S ∧ (∀ z∈S,criticalIter d c (g z)=z) ∧
      let α := (A+(j:ℝ))/d
      let β := (B+(j:ℝ))/d
      let U := connectedComponentIn (actualClosedRay hd c α x∪actualClosedRay hd c β x)ᶜ
        (physicalStrip hd c (1,(α+β)/2))
      α∈landingAngles d hd c x ∧ β∈landingAngles d hd c x ∧
      U=g '' S ∧ BijOn (criticalIter d c) U S := by
  dsimp only
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hSo,_,_,_,hLeft,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hMid : physicalStrip hd c (1,(A+B)/2)∈S :=
    hLeft ⟨(1,(A+B)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hSC := actual_ray_pair_sector_simplyConnected hd hc hAL hBL
    (connectedComponentIn_subset _ _ hMid)
  obtain ⟨L,hLd,hLe⟩ := holomorphic_log hSo hSC
    ((differentiable_id.sub_const c).differentiableOn : DifferentiableOn ℂ (fun z=>z-c) S)
    (fun z hz he=>hcS (sub_eq_zero.1 he ▸ hz))
  let g₀ : ℂ→ℂ := fun z=>exp (L z/(d:ℂ))
  have hg₀ : ContinuousOn g₀ S := (hLd.div_const _).cexp.continuousOn
  have hdC : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hInv₀ (z : ℂ) (hz : z∈S) : criticalIter d c (g₀ z)=z := by
    unfold criticalIter g₀
    rw [←exp_nat_mul,show (d:ℂ)*(L z/(d:ℂ))=L z from by field_simp,hLe z hz]
    simp
  obtain ⟨w,j,hw,hα,hβ,hU₀,hBij₀⟩ :=
    actual_inverse_sector_of_branch hd hc hAB hB1 hA hB hyc (g:=g₀) hcS hg₀ hInv₀
  let α := (A+(j:ℝ))/d
  let β := (B+(j:ℝ))/d
  have hdR : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hαβ : α<β := (div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hβα : β<α+1 := by
    have he : β-α=(B-A)/(d:ℝ) := by dsimp [α,β];ring
    have hh : (B-A)/(d:ℝ)<1 := (div_lt_iff₀ hdR).2 (by
      have h : (2:ℝ)≤d := by exact_mod_cast hd
      linarith)
    linarith
  have hwCl := pair_landing_in_sector_closure hd hc hαβ hβα hα hβ
  rw [show connectedComponentIn (actualClosedRay hd c α w∪actualClosedRay hd c β w)ᶜ
      (physicalStrip hd c (1,(α+β)/2))=g₀ '' S from hU₀] at hwCl
  have hw0 : w≠0 := by
    intro he;rw [he,criticalIter_zero (by omega : 0<d)] at hw
    exact hyc hw.symm
  let ζ := x/w
  have hxe : ζ*w=x := div_mul_cancel₀ _ hw0
  have hζ : ζ^d=1 := by
    have h := hw.trans hx.symm
    have hpow : w^d=x^d := add_right_cancel h
    dsimp [ζ]
    rw [div_pow,←hpow,div_self (pow_ne_zero _ hw0)]
  let g : ℂ→ℂ := fun z=>ζ*g₀ z
  have hg : ContinuousOn g S := continuousOn_const.mul hg₀
  have hInv (z : ℂ) (hz : z∈S) : criticalIter d c (g z)=z := by
    change (ζ*g₀ z)^d+c=z
    rw [mul_pow,hζ,one_mul]
    exact hInv₀ z hz
  obtain ⟨w',k,hw',hα',hβ',hU,hBij⟩ :=
    actual_inverse_sector_of_branch hd hc hAB hB1 hA hB hyc (g:=g) hcS hg hInv
  let α' := (A+(k:ℝ))/d
  let β' := (B+(k:ℝ))/d
  let G' := actualClosedRay hd c α' w'∪actualClosedRay hd c β' w'
  let U := connectedComponentIn G'ᶜ (physicalStrip hd c (1,(α'+β')/2))
  have hXCl : x∈closure U := by
    have he := mem_closure_image (f := fun z : ℂ=>ζ*z)
      (continuous_const.mul continuous_id).continuousAt hwCl
    rw [hxe,show (fun z : ℂ=>ζ*z) '' (g₀ '' S)=g '' S from by rw [Set.image_image]] at he
    rw [show U=g '' S from hU]
    exact he
  have hXnot : x∉U := fun hz=> connectedComponentIn_subset _ _
    (hBij.mapsTo hz) (by rw [←hx];exact Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩)
  have hαL : Tendsto (fun t=>physicalStrip hd c (t,α')) (𝓝[>] 0) (𝓝 w') := by
    simp only [physicalStrip_eq_angle_ray];exact hα'
  have hβL : Tendsto (fun t=>physicalStrip hd c (t,β')) (𝓝[>] 0) (𝓝 w') := by
    simp only [physicalStrip_eq_angle_ray];exact hβ'
  have hLine := actual_closed_pair_line hd hc hαL hβL
  have hXG : x∈G' := (CutTopology.closure_comp hLine.1 _ hXCl).resolve_left hXnot
  have hyK : y∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A) hA)
  have hxK : x∈filledJuliaSet d c := by
    rw [←preimage_filledJuliaSet hd c]
    change criticalIter d c x∈filledJuliaSet d c;rw [hx];exact hyK
  have hwx : x=w' := mem_singleton_iff.1 (hLine.2 ▸ (show x∈filledJuliaSet d c∩G' from ⟨hxK,hXG⟩))
  subst w'
  exact ⟨k,g,hg,hInv,hα',hβ',hU,hBij⟩

end GeneralMultibrot.ActualInverseSectorEveryVertex
