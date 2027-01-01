/- Exact metric and universal-cover correspondence between the actual
based disk and the upper-halfplane coordinates of Section 9. -/
module
public import GeneralMultibrot.UnboundedShortenPacking
public import GeneralMultibrot.UnboundedDiskMetric
public import GeneralMultibrot.UnboundedCenterInjectivityMetric
public import GeneralMultibrot.UnboundedCenterAreaSum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane ComplexConjugate
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedCuspTheory (Univ)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPuncturedHalfplaneArea
namespace GeneralMultibrot.UnboundedShortenDiskAdapter
set_option maxHeartbeats 1600000
variable [Deg:DynamicsDegree]

lemma dk_diff_ycay (o a:ℍ):DifferentiableOn ℂ (fun u=>ycay o (UpperHalfPlane.ofComplex (cay a u))) (ball 0 1):=by
  intro u hu
  let z:ℍ:=⟨cay a u,cay_im a (mem_ball1.1 hu)⟩
  have h: DifferentiableAt ℂ (fun v:ℂ=>(cay a v-(o:ℂ))/(cay a v-conj (o:ℂ))) u:=
    show DifferentiableAt ℂ ((fun w:ℂ=>(w-(o:ℂ))/(w-conj (o:ℂ))) ∘ cay a) u from
      (hd_ycay o z).differentiableAt.comp u (diff_cay a (mem_ball1.1 hu))
  refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  rw [ycay,UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im a (mem_ball1.1 hv))]

lemma dk_maps_ycay (o a:ℍ):MapsTo (fun u=>ycay o (UpperHalfPlane.ofComplex (cay a u))) (ball 0 1) (ball 0 1):=
  fun u _=>mem_ball1.2 (norm_ycay_lt _ _)

lemma dd_zero_ycay (a z:ℍ):dd 0 (ycay a z)=dist z a:=by
  apply Real.exp_injective
  rw [exp_dd_zero (norm_ycay_lt _ _)]
  exact GeneralMultibrot.UnboundedCenterInjectivityMetric.E_ycay a z

/-- Exact hyperbolic metric, not a multiplicative comparison. -/
theorem dd_ycay (o z w:ℍ):dd (ycay o z) (ycay o w)=dist z w:=by
  have h1:=dd_map (dk_diff_ycay o z) (dk_maps_ycay o z) (a:=0) (b:=ycay z w) (by simp) (norm_ycay_lt _ _)
  simp only [cay_zero,cay_ycay,UpperHalfPlane.ofComplex_apply] at h1
  rw [dd_zero_ycay,dist_comm w z] at h1
  have h2:=dd_map (dk_diff_ycay z o) (dk_maps_ycay z o) (norm_ycay_lt o z) (norm_ycay_lt o w)
  simp only [cay_ycay,UpperHalfPlane.ofComplex_apply,ycay_self] at h2
  rw [dd_zero_ycay,dist_comm w z] at h2
  exact le_antisymm h1 h2

/-- Actual disk/half-plane chart homeomorphism. -/
def diskHomeomorph (o:ℍ):ℍ≃ₜ ball (0:ℂ) 1 where
  toFun z:=⟨ycay o z,mem_ball1.2 (norm_ycay_lt o z)⟩
  invFun u:=⟨cay o u,cay_im o (mem_ball1.1 u.2)⟩
  left_inv z:=UpperHalfPlane.ext (cay_ycay o z)
  right_inv u:=Subtype.ext (GeneralMultibrot.UnboundedShorten.ycay_cay o (mem_ball1.1 u.2))
  continuous_toFun:=by
    have h:Continuous (fun z:ℍ=>ycay o z):=
      (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (UpperHalfPlane.continuous_coe.sub continuous_const) (fun z=>conj_sub_ne z o)
    exact h.subtype_mk _
  continuous_invFun:=by
    have h:Continuous (fun u:ball (0:ℂ) 1=>cay o (u:ℂ)):=continuous_iff_continuousAt.2 (fun u=>
      (diff_cay o (mem_ball1.1 u.2)).continuousAt.comp (x:=u) continuous_subtype_val.continuousAt)
    exact h.upperHalfPlaneMk _

lemma diskHomeomorph_zero (o:ℍ):((diskHomeomorph o o:ball (0:ℂ) 1):ℂ)=0:=ycay_self _

/-- Reparametrization of any actual normalized universal disk cover
as the genuine half-plane cover used by the area packing. -/
theorem cov_of_univ {Y:Set ℂ} (hY:IsOpen Y) (hYc:IsPreconnected Y) {Q:ℂ→ℂ}
    (hQ:Univ Y Q) (o:ℍ):Cov Y (fun z=>Q (ycay o z)):=by
  refine ⟨hol_ycay hQ.diff o,?_,fun z=>hQ.maps (mem_ball1.2 (norm_ycay_lt _ _)),?_⟩
  · apply IsCoveringMapOn.of_isCoveringMap_subtype hY (fun z=>hQ.maps (mem_ball1.2 (norm_ycay_lt _ _)))
    exact (hQ.toDCov.isCov isOpen_ball hY).comp_homeomorph (diskHomeomorph o)
  · intro y hy
    obtain ⟨u,hu,hue⟩:=hQ.surj hY hYc y hy
    obtain ⟨z,rfl⟩:=ycay_surj o (mem_ball1.1 hu)
    exact ⟨z,hue⟩

end GeneralMultibrot.UnboundedShortenDiskAdapter
