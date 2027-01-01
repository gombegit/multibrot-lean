/-
Private GeneralMultibrot research development.
A connected preimage piece attached at a marked noncritical ray-pair
preimage belongs to its unique actual inverse sector. This provides
actual inverse fan placement and old attachment separation.
-/
module
public import GeneralMultibrot.ActualInverseSectorEveryVertex

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualInverseFanSectorIncidence
set_option maxHeartbeats 1800000

/-- A boundary fiber over y in the closure of an actual inverse sector
contains just its marked landing vertex, irrespective of the topology
of the filled Julia set. -/
theorem sector_closure_unique_vertex {d : ℕ} (hd : 2≤d) {c y x z : ℂ}
    (hc : c∈multibrotSet d) {A B α β : ℝ}
    (hA : A∈landingAngles d hd c y)
    (hα : α∈landingAngles d hd c x) (hβ : β∈landingAngles d hd c x)
    (hzf : criticalIter d c z=y)
    (hm : MapsTo (criticalIter d c)
      (connectedComponentIn (actualClosedRay hd c α x∪actualClosedRay hd c β x)ᶜ
        (physicalStrip hd c (1,(α+β)/2)))
      (connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))))
    (hz : z∈closure (connectedComponentIn (actualClosedRay hd c α x∪actualClosedRay hd c β x)ᶜ
        (physicalStrip hd c (1,(α+β)/2)))) : z=x := by
  let G := actualClosedRay hd c α x∪actualClosedRay hd c β x
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(α+β)/2))
  have hαL : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 x) := by
    simp only [physicalStrip_eq_angle_ray];exact hα
  have hβL : Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 x) := by
    simp only [physicalStrip_eq_angle_ray];exact hβ
  have hLine := actual_closed_pair_line hd hc hαL hβL
  have hznot : z∉U := by
    intro he
    have hy := hm he
    rw [hzf] at hy
    exact connectedComponentIn_subset _ _ hy (Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩)
  have hzG := (CutTopology.closure_comp hLine.1 _ hz).resolve_left hznot
  have hyK : y∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A) hA)
  have hzK : z∈filledJuliaSet d c := by
    rw [← preimage_filledJuliaSet hd c]
    change criticalIter d c z∈filledJuliaSet d c;rw [hzf];exact hyK
  exact mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩G from ⟨hzK,hzG⟩))

/-- Actual connected fan-side incidence. If D maps into the noncritical
target sector S and accumulates on the marked preimage x, all of D lies
in the unique actual inverse sector at x. The proof uses the invariant
root-of-unity quotient on D and uniqueness of the marked boundary
fiber in a sector closure. -/
theorem connected_lift_in_inverse_sector {d : ℕ} (hd : 2≤d) {c y x : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hyc : y≠c) (hx : criticalIter d c x=y) {j : ℤ} {g : ℂ→ℂ}
    (hcS : c∉connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) :
    let S := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    let α := (A+(j:ℝ))/d
    let β := (B+(j:ℝ))/d
    let U := connectedComponentIn (actualClosedRay hd c α x∪actualClosedRay hd c β x)ᶜ
        (physicalStrip hd c (1,(α+β)/2))
    ContinuousOn g S → (∀ z∈S,criticalIter d c (g z)=z) →
    α∈landingAngles d hd c x → β∈landingAngles d hd c x →
    U=g '' S →
    ∀ D : Set ℂ,IsPreconnected D → x∈closure D → D⊆(criticalIter d c) ⁻¹' S → D⊆U := by
  dsimp only
  let S := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
    (physicalStrip hd c (1,(A+B)/2))
  let α := (A+(j:ℝ))/d
  let β := (B+(j:ℝ))/d
  let U := connectedComponentIn (actualClosedRay hd c α x∪actualClosedRay hd c β x)ᶜ
    (physicalStrip hd c (1,(α+β)/2))
  intro hg hInv hα hβ hU D hD hxD hDm
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hαβ : α<β := (div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hβα : β<α+1 := by
    have he : β-α=(B-A)/(d:ℝ) := by dsimp [α,β];ring
    have hh : (B-A)/(d:ℝ)<1 := (div_lt_iff₀ hdR).2 (by
      have h : (2:ℝ)≤d := by exact_mod_cast hd
      linarith)
    linarith
  have hxU : x∈closure U := pair_landing_in_sector_closure hd hc hαβ hβα hα hβ
  have hx0 : x≠0 := by
    intro h;rw [h,criticalIter_zero (by omega : 0<d)] at hx;exact hyc hx.symm
  have hF : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
  have hgn (z : ℂ) (hz : z∈D) : g (criticalIter d c z)≠0 := by
    intro he
    have h := hInv _ (hDm hz)
    rw [he,criticalIter_zero (by omega : 0<d)] at h
    have hS := hDm hz
    change criticalIter d c z∈S at hS
    rw [←h] at hS
    exact hcS hS
  let R := fun z : ℂ=>z/g (criticalIter d c z)
  have hRc : ContinuousOn R D := continuousOn_id.div (hg.comp hF.continuousOn hDm) hgn
  have hRp (z : ℂ) (hz : z∈D) : R z^d=1 := by
    have h := hInv _ (hDm hz)
    have he : (g (criticalIter d c z))^d=z^d := add_right_cancel (by convert h using 1 <;> rfl)
    dsimp [R];rw [div_pow,←he,div_self];exact pow_ne_zero _ (hgn z hz)
  have hDne : D.Nonempty := by
    by_contra h;rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hxD;exact hxD
  obtain ⟨a,ha⟩ := hDne
  let ζ := R a
  let k := fun z : ℂ=>ζ*g z
  have hk : ContinuousOn k S := continuousOn_const.mul hg
  have hζ : ζ^d=1 := hRp a ha
  have hInvk (z : ℂ) (hz : z∈S) : criticalIter d c (k z)=z := by
    change (ζ*g z)^d+c=z
    rw [mul_pow,hζ,one_mul];exact hInv z hz
  obtain ⟨w,l,hw,hα',hβ',hU',hBij'⟩ :=
    actual_inverse_sector_of_branch hd hc hAB hB1 hA hB hyc (g:=k) hcS hk hInvk
  let V := connectedComponentIn (actualClosedRay hd c ((A+(l:ℝ))/d) w∪actualClosedRay hd c ((B+(l:ℝ))/d) w)ᶜ
    (physicalStrip hd c (1,(((A+(l:ℝ))/d)+((B+(l:ℝ))/d))/2))
  have heV : V=k '' S := hU'
  have hDsub : D⊆V := by
    intro z hz
    have h := hD.constant_of_mapsTo (powerFiber_finite d (by omega) 1 one_ne_zero).isDiscrete hRc hRp hz ha
    rw [heV]
    refine ⟨criticalIter d c z,hDm hz,?_⟩
    have h' := (div_eq_iff (hgn z hz)).1 h
    exact h'.symm
  have hxV : x∈closure V := closure_mono hDsub hxD
  have hwEq := sector_closure_unique_vertex hd hc hA hα' hβ' hx hBij'.mapsTo hxV
  have hRot : ζ*x∈closure V := by
    have h := mem_closure_image (f:=fun z : ℂ=>ζ*z)
      (continuous_const.mul continuous_id).continuousAt hxU
    rw [show U=g '' S from hU,show (fun z : ℂ=>ζ*z) '' (g '' S)=k '' S by rw [Set.image_image],←heV] at h
    exact h
  have hRotF : criticalIter d c (ζ*x)=y := by
    change (ζ*x)^d+c=y
    rw [mul_pow,hζ,one_mul];exact hx
  have he' := sector_closure_unique_vertex hd hc hA hα' hβ' hRotF hBij'.mapsTo hRot
  have hζ1 : ζ=1 := mul_right_cancel₀ hx0 (by rw [one_mul,he',hwEq])
  intro z hz
  have hzV := hDsub hz
  rw [heV] at hzV
  obtain ⟨s,hs,he⟩ := hzV
  rw [show z=g s by simpa [k,hζ1] using he.symm,hU]
  exact ⟨s,hs,rfl⟩

end GeneralMultibrot.ActualInverseFanSectorIncidence
