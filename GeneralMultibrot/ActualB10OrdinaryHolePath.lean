/- The physical terminal portion of the B10 side path. Use two
actual ordinary filled collars of the same continuum, with a genuinely
computed annular height and chart centered at the specified orbit
mark. No independent puncture phase or winding is chosen. -/
module
public import GeneralMultibrot.ActualB10RoundHolePath
public import GeneralMultibrot.ActualDLOldHoleClamp
public import GeneralMultibrot.ActualPrimitiveInnerCollarTransport
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.ActualExteriorScaleUpper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualB10RoundHolePath
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDLOldHoleClamp GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualB10RoundHolePath
set_option maxHeartbeats 5000000

/-- The true annular height between two concentric ordinary
equipotentials is their actual logarithmic difference. -/
theorem actual_ordinary_collar_height {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)
    (E:ExteriorPair K φ θ){R₁ R₂:ℝ}(h₁:1<R₁)(h₂:R₁<R₂):
    let C:=closedOrdinaryDisk K θ R₁
    let U:=roundInside K θ R₂
    ∃A:RingCoordinates U C,A.h=Real.log (R₂/R₁)/(2*π):=by
  intro C U
  have hR₁:0<R₁:=one_pos.trans h₁
  have hR₂:0<R₂:=hR₁.trans h₂
  obtain ⟨J1,_,hCl,_⟩:=actual_round_disk_jordan hK hKc hKn.nonempty E h₁
  obtain ⟨J2,_,_,_⟩:=actual_round_disk_jordan hK hKc hKn.nonempty E (h₁.trans h₂)
  have hGeo:=jordan_closure_full_nontrivial J1
  rw[hCl] at hGeo
  have hCU:C⊆U:=by
    intro z hz
    change ordinaryNorm K θ z≤R₁ at hz
    change z∈roundInside K θ R₂
    rw[ordinaryNorm_roundInside_eq (h₁.trans h₂)]
    exact hz.trans_lt h₂
  obtain ⟨A⟩:=actual_ring_coordinates_exists J2.isOpen J2.isSimplyConnected J2.isBounded
    hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2 hCU
  let h:=Real.log (R₂/R₁)/(2*π)
  have hh:0<h:=div_pos (Real.log_pos ((one_lt_div hR₁).2 h₂)) Real.two_pi_pos
  have hExp:Real.exp (2*π*h)=R₂/R₁:=by
    rw[show 2*π*h=Real.log (R₂/R₁) by dsimp[h];field_simp <;> ring,Real.exp_log (div_pos hR₂ hR₁)]
  let F:=fun w:ℂ=>φ ((R₁:ℂ)*w)
  have hN(w:ℂ):‖(R₁:ℂ)*w‖=R₁*‖w‖:=by
    rw[norm_mul,norm_real,Real.norm_of_nonneg hR₁.le]
  have hm:MapsTo (fun w:ℂ=>(R₁:ℂ)*w) (roundAnnulus h) exterior:=by
    intro w hw
    change 1<‖(R₁:ℂ)*w‖
    rw[hN]
    exact h₁.trans (lt_mul_of_one_lt_right hR₁ hw.1)
  have hFd:DifferentiableOn ℂ F (roundAnnulus h):=E.phi_diff.comp (by fun_prop) hm
  have hFb:BijOn F (roundAnnulus h) (U\C):=by
    refine ⟨?_,?_,?_⟩
    · intro w hw
      have he:θ (F w)=(R₁:ℂ)*w:=E.left _ (hm hw)
      have ho:F w∉K:=E.phi_maps (hm hw)
      refine ⟨Or.inr ⟨ho,?_⟩,?_⟩
      · rw[he,hN];have H:=hw.2;rw[hExp] at H
        have H':‖w‖*R₁<R₂:=(lt_div_iff₀ hR₁).1 H
        simpa only [mul_comm R₁] using H'
      · intro H
        change ordinaryNorm K θ (F w)≤R₁ at H
        rw[ordinaryNorm,if_neg ho,he,hN] at H
        exact (not_le_of_gt (lt_mul_of_one_lt_right hR₁ hw.1)) H
    · intro u hu v hv he
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hR₁.ne') (E.phi_inj (hm hu) (hm hv) he)
    · intro z hz
      have hzK:z∉K:=by
        intro h
        exact hz.2 (by change ordinaryNorm K θ z≤R₁;rw[ordinaryNorm,if_pos h];exact h₁.le)
      have hz1:R₁<‖θ z‖:=by
        by_contra! H
        exact hz.2 (by change ordinaryNorm K θ z≤R₁;rw[ordinaryNorm,if_neg hzK];exact H)
      have hz2:‖θ z‖<R₂:=(hz.1.resolve_left hzK).2
      refine ⟨θ z/(R₁:ℂ),?_,?_⟩
      · change 1<‖θ z/(R₁:ℂ)‖∧‖θ z/(R₁:ℂ)‖<Real.exp (2*π*h)
        rw[norm_div,norm_real,Real.norm_of_nonneg hR₁.le,hExp]
        exact ⟨(one_lt_div hR₁).2 hz1,div_lt_div_of_pos_right hz2 hR₁⟩
      · dsimp[F];rw[mul_div_cancel₀ _ (ofReal_ne_zero.2 hR₁.ne'),E.right z hzK]
  exact ⟨A,actual_ring_height_of_round_chart A J2.isOpen hGeo.1 hh hFd hFb⟩

/-- Uniform normalized compact radius and derivative scale, entirely
in the actual larger ordinary collar. -/
theorem actual_ordinary_collar_disk_geometry {R₁ R₂:ℝ}(h₁:1<R₁)(h₂:R₁<R₂):
    ∃ R C c:ℝ,0<R∧R<1∧0<C∧0<c∧
      ∀{K:Set ℂ}{φ θ:ℂ→ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)
        (E:ExteriorPair K φ θ){a:ℂ}(ha:a∈K),
        ∃D:DiskCoordinates (roundInside K θ R₂) a,
          (∀z∈closedOrdinaryDisk K θ R₁,‖D.ψ z‖≤R)∧
          c*Metric.diam K≤‖deriv D.φ 0‖∧‖deriv D.φ 0‖≤C*Metric.diam K:=by
  let m:=Real.log (R₂/R₁)/(2*π)
  have hm:0<m:=div_pos (Real.log_pos ((one_lt_div (one_pos.trans h₁)).2 h₂)) Real.two_pi_pos
  let R:=1-Real.exp (-(2*π*(m⁻¹+1)+1))
  have hPos:0<2*π*(m⁻¹+1)+1:=by positivity
  have hR:0<R:=sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hPos))
  have hR1:R<1:=by dsimp[R];linarith [Real.exp_pos (-(2*π*(m⁻¹+1)+1))]
  let C:=4*R₂
  let c:=(1-R)^2/2
  have hC:0<C:=by dsimp[C];positivity [show 0<R₂ from one_pos.trans (h₁.trans h₂)]
  have hc:0<c:=div_pos (sq_pos_of_pos (sub_pos.2 hR1)) (by norm_num)
  refine ⟨R,C,c,hR,hR1,hC,hc,?_⟩
  intro K φ θ hK hKc hKn E a ha
  let U:=roundInside K θ R₂
  let C1:=closedOrdinaryDisk K θ R₁
  obtain ⟨J,hKU,_,_⟩:=actual_round_disk_jordan hK hKc hKn.nonempty E (h₁.trans h₂)
  obtain ⟨D⟩:=actual_disk_coordinates J.isOpen J.isSimplyConnected J.isBounded (hKU ha)
  obtain ⟨A,hA⟩:=actual_ordinary_collar_height hK hKc hKn E h₁ h₂
  have hmA:m≤A.h:=by rw[hA]
  have H:=actual_closed_ordinary_disk hK hKc hKn.nonempty E h₁
  have hCU:C1⊆U:=by
    intro z hz
    change ordinaryNorm K θ z≤R₁ at hz
    rw[show U=roundInside K θ R₂ from rfl,ordinaryNorm_roundInside_eq (h₁.trans h₂)]
    exact hz.trans_lt h₂
  have hRbound:=actual_disk_target_cutoff_from_ring_height J.isOpen J.isBounded H.1 H.2.1 hCU
    (H.2.2 ha) A D hm hmA
  let q:=‖deriv D.φ 0‖
  have q0:0<q:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn (mem_ball_self one_pos))
  have hDiam:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hKU':K⊆closedBall a (Metric.diam K):=fun z hz=>mem_closedBall.2 (Metric.dist_le_diam_of_mem hK.isBounded hz ha)
  have hScale:∀z∈U,dist z a≤R₂*Metric.diam K:=by
    intro z hz
    rcases hz with hz|hz
    · exact (Metric.dist_le_diam_of_mem hK.isBounded hz ha).trans (le_mul_of_one_le_left hDiam.le (h₁.trans h₂).le)
    · have hh:=actual_exterior_radius_upper hK E hDiam hKU' (E.theta_maps hz.1)
      rw[E.right _ hz.1] at hh
      exact hh.trans (by rw[mul_comm R₂];gcongr;exact hz.2.le)
  have hUpper:q≤C*Metric.diam K:=by
    by_contra! h
    let v:ℝ:=(R₂*Metric.diam K+q/4)/2
    have hlt:R₂*Metric.diam K<q/4:=by dsimp[C] at h;linarith
    have hv:0<v:=by dsimp[v];positivity [show 0<R₂ from one_pos.trans (h₁.trans h₂)]
    have hB:a+(v:ℂ)∈ball a (q/4):=by
      rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_of_nonneg hv.le]
      dsimp[v];linarith
    have hQ:=KoebeQuarter.quarter D.φd D.φb.injOn
    rw[D.φ0] at hQ
    have hV:=hScale _ (D.φb.mapsTo.image_subset (hQ hB))
    rw[dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_of_nonneg hv.le] at hV
    dsimp[v] at hV;linarith
  have hRad:∀z∈K,dist z a≤q/(1-R)^2:=by
    intro z hz
    have hN:=hRbound z (H.2.2 hz)
    have hM:=UnboundedKoebeGrowth.growth D.φd D.φb.injOn (hN.trans_lt hR1)
    rw[D.left _ (hKU hz),D.φ0] at hM
    rw[dist_eq_norm]
    apply hM.trans
    apply div_le_div₀ q0.le
    · exact mul_le_of_le_one_right q0.le (hN.trans hR1.le)
    · exact sq_pos_of_pos (sub_pos.2 hR1)
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hD:Metric.diam K≤2*(q/(1-R)^2):=Metric.diam_le_of_forall_dist_le (by positivity)
    (fun x hx y hy=>by have H':=dist_triangle_right x y a;linarith [hRad x hx,hRad y hy])
  have hLower:c*Metric.diam K≤q:=by
    dsimp[c]
    have H':=mul_le_mul_of_nonneg_left hD (sq_nonneg (1-R))
    have e:(1-R)^2*(2*(q/(1-R)^2))=2*q:=by field_simp [show 1-R≠0 by linarith] <;> ring
    rw[e] at H';linarith
  exact ⟨D,hRbound,hLower,hUpper⟩

/-- The literal physical path joining the selected ordinary point
to the specified real-direction round-hole mark, inside the actual
ordinary outer disk and avoiding the physical hole. The radial
completion to the actual orbit mark is in the same disk. -/
theorem actual_uniform_ordinary_hole_path {S R₁ R₂ r Ls:ℝ}
    (hS:1<S)(hS1:S≤R₁)(h₂:R₁<R₂)(hr:1<r)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃ cMax:ℝ,0<cMax∧∀c₁:ℝ,0<c₁→c₁≤cMax→∃Lb≥(0:ℝ),
      ∀{K:Set ℂ}{φ θ:ℂ→ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)
        (hKn:K.Nontrivial)(E:ExteriorPair K φ θ){a:ℂ}(ha:a∈K){w:ℂ}
        (hw₁:S≤‖w‖)(hw₂:‖w‖≤R₁),
        let ρ:=c₁*Metric.diam K
        closedBall a ρ⊆roundInside K θ R₁∧
        Jn (roundInside K θ R₂ \ closedBall a (ρ/r)) Lb (φ w) (a+(ρ:ℂ)):=by
  have h₁:1<R₁:=hS.trans_le hS1
  obtain ⟨R,C,c,hR,hR1,hC,hc,hChart⟩:=actual_ordinary_collar_disk_geometry h₁ h₂
  obtain ⟨δ₁,hδ₁,hJ⟩:=actual_jn_round_hole hr hR hR1
  let aS:=Real.exp (-(2*π*roundEnergyBound S Ls+1))/2
  let aI:=Real.exp (-(2*π*roundEnergyBound R₁ Ls+1))/2
  have hAS:0<aS:=half_pos (Real.exp_pos _)
  have hAI:0<aI:=half_pos (Real.exp_pos _)
  let cMax:=min (aI/2) (min aS (δ₁*c))
  have hMax:0<cMax:=lt_min (half_pos hAI) (lt_min hAS (mul_pos hδ₁ hc))
  refine ⟨cMax,hMax,?_⟩
  intro c₁ hc1 hcMax
  have hcI:c₁<aI:=(hcMax.trans (min_le_left _ _)).trans_lt (half_lt_self hAI)
  have hcS:c₁≤aS:=hcMax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcδ:c₁≤δ₁*c:=hcMax.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Lb,hLb,hLaw⟩:=hJ (c₁/C) (div_pos hc1 hC)
  refine ⟨Lb,hLb,?_⟩
  intro K φ θ hK hKc hKn E a ha w hw₁ hw₂ ρ
  obtain ⟨D,hRadius,hLo,hHi⟩:=hChart hK hKc hKn E ha
  have hDiam:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hρ:0<ρ:=mul_pos hc1 hDiam
  have hδlo:(c₁/C)*‖deriv D.φ 0‖≤ρ:=by
    change _≤c₁*Metric.diam K
    have H:‖deriv D.φ 0‖/C≤Metric.diam K:=(div_le_iff₀ hC).2 (by rw[mul_comm];exact hHi)
    calc _=c₁*(‖deriv D.φ 0‖/C):=by ring
       _≤_:=mul_le_mul_of_nonneg_left H hc1.le
  have hδhi:ρ≤δ₁*‖deriv D.φ 0‖:=by
    change c₁*Metric.diam K≤_
    calc _≤(δ₁*c)*Metric.diam K:=mul_le_mul_of_nonneg_right hcδ hDiam.le
       _=δ₁*(c*Metric.diam K):=by ring
       _≤_:=mul_le_mul_of_nonneg_left hLo hδ₁.le
  have hBall:closedBall a ρ⊆roundInside K θ R₁:=by
    intro z hz
    by_contra hoff
    have hSep:=actual_round_inside_metric_separation hK hKc hKn.nonempty E h₁ hLs0 hLs
    have H:=actual_collar_external_center_separation (Real.exp_pos _) hSep ha hoff
    change aI*Metric.diam K≤dist a z at H
    have H':dist z a≤ρ:=mem_closedBall.1 hz
    rw[dist_comm] at H'
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hcI hDiam)) (H.trans H')
  have hw: w∈exterior:=hS.trans_le hw₁
  have hφOff:φ w∉roundInside K θ S:=by
    rintro (H|H)
    · exact E.phi_maps hw H
    · change φ w∉K∧‖θ (φ w)‖<S at H
      rw[E.left w hw] at H
      exact not_lt_of_ge hw₁ H.2
  have hDist:ρ≤‖φ w-a‖:=by
    have hSep:=actual_round_inside_metric_separation hK hKc hKn.nonempty E hS hLs0 hLs
    have H:=actual_collar_external_center_separation (Real.exp_pos _) hSep ha hφOff
    rw[dist_comm,dist_eq_norm] at H
    exact (mul_le_mul_of_nonneg_right hcS hDiam.le).trans H
  let z₁:=a+(ρ:ℂ)
  have hzDist:‖z₁-a‖=ρ:=by dsimp[z₁];rw[add_sub_cancel_left,norm_real,Real.norm_of_nonneg hρ.le]
  have hzBall:z₁∈closedBall a ρ:=by rw[mem_closedBall,dist_eq_norm,hzDist]
  have hψ0:φ w∈closedOrdinaryDisk K θ R₁:=by
    change ordinaryNorm K θ (φ w)≤R₁
    rw[ordinaryNorm,if_neg (E.phi_maps hw),E.left w hw];exact hw₂
  have hψ1:z₁∈closedOrdinaryDisk K θ R₁:=by
    have H:=hBall hzBall
    rw[ordinaryNorm_roundInside_eq h₁] at H
    exact (show ordinaryNorm K θ z₁<R₁ from H).le
  let U:=roundInside K θ R₂
  have hSub:closedOrdinaryDisk K θ R₁⊆U:=by
    intro z hz
    change z∈roundInside K θ R₂
    rw[ordinaryNorm_roundInside_eq (h₁.trans h₂)]
    exact hz.trans_lt h₂
  have hU:IsOpen U:=actual_round_inside_open hK E (h₁.trans h₂)
  have haU:a∈U:=Or.inl ha
  have hh:=hLaw hU haU D (U\closedBall a (ρ/r)) ρ hδlo hδhi
    (fun z hz hf=>⟨D.φb.mapsTo (mem_ball_zero_iff.2 hz),fun h=>not_lt_of_ge (mem_closedBall.1 h) (by simpa [dist_eq_norm] using hf)⟩)
    (D.ψ (φ w)) (D.ψ z₁) (hRadius _ hψ0) (hRadius _ hψ1)
  rw[D.left _ (hSub hψ0),D.left _ (hSub hψ1)] at hh
  exact ⟨hBall,hh hDist hzDist.ge⟩

end GeneralMultibrot.ActualB10RoundHolePath
