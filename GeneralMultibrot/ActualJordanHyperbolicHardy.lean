/- Transfer of the actual compact-support hyperbolic Hardy inequality
from the disk to every physical Jordan domain by explicit Riemann
coordinates and exact complex Jacobian covariance. -/
module
public import GeneralMultibrot.ActualDiskHyperbolicHardy
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ContDiff
namespace GeneralMultibrot.ActualJordanHyperbolicHardy
open GeneralMultibrot.UnboundedCuspTheory (lam lintegral_image_holo)
open GeneralMultibrot.UnboundedPuncturedArea (lam_comp_le)
open GeneralMultibrot.ActualDiskPunctureCurvature (D)
open GeneralMultibrot.ActualDiskHyperbolicHardy
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 3000000

private structure HardyDiskCoordinates (U : Set ℂ) (z : ℂ) where
  ψ : ℂ→ℂ
  φ : ℂ→ℂ
  ψd : DifferentiableOn ℂ ψ U
  φd : DifferentiableOn ℂ φ (ball 0 1)
  ψb : BijOn ψ U (ball 0 1)
  φb : BijOn φ (ball 0 1) U
  left : ∀ x∈U,φ (ψ x)=x
  right : ∀ w∈ball (0:ℂ) 1,ψ (φ w)=w
  ψ0 : ψ z=0
  φ0 : φ 0=z

private theorem hardy_disk_coordinates {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUb : Bornology.IsBounded U)
    (hz : z∈U) : Nonempty (HardyDiskCoordinates U z) := by
  have hUproper : U≠univ := fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  obtain ⟨ψ,hψ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hUo hUs hUproper hz
  let φ := Function.invFunOn ψ U
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hψ.differentiableOn hUo hψ.injOn
    rwa [hψ.image_eq] at h
  have hφb : BijOn φ (ball 0 1) U := hψ.bijOn.symm hψ.bijOn.invOn_invFunOn.symm
  have hφ0 : φ 0=z := hψ.injOn (hφb.mapsTo (mem_ball_self one_pos)) hz
    (by rw [hψ.map_base]; exact hψ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  exact ⟨⟨ψ,φ,hψ.differentiableOn,hφd,hψ.bijOn,hφb,
    hψ.injOn.leftInvOn_invFunOn,hψ.bijOn.surjOn.rightInvOn_invFunOn,hψ.map_base,hφ0⟩⟩


private theorem hardy_lam_biholo {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    {f g:ℂ→ℂ}(hfd:DifferentiableOn ℂ f U)(hgd:DifferentiableOn ℂ g V)
    (hfm:MapsTo f U V)(hgm:MapsTo g V U)(hgf:∀z∈U,g (f z)=z)
    {z:ℂ}(hz:z∈U):
    lam V (f z)*‖deriv f z‖=lam U z:=by
  have h1:=lam_comp_le hU hfd hfm hz
  have h2:=lam_comp_le hV hgd hgm (hfm hz)
  have hder:deriv g (f z)*deriv f z=1:=by
    have H:=((hgd.differentiableAt (hV.mem_nhds (hfm hz))).hasDerivAt.comp z
      (hfd.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    have heq:(g∘f)=ᶠ[𝓝 z] id:=by
      filter_upwards [hU.mem_nhds hz] with w hw using hgf w hw
    exact (H.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id z)
  have hnorm:‖deriv g (f z)‖*‖deriv f z‖=1:=by rw [←norm_mul,hder,norm_one]
  rw [hgf z hz] at h2
  have h3:=mul_le_mul_of_nonneg_right h2 (norm_nonneg (deriv f z))
  rw [mul_assoc,hnorm,mul_one] at h3
  exact le_antisymm h1 h3


theorem actual_disk_hardy_lintegral {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)
    (hc:HasCompactSupport v)(hD:tsupport v⊆D):
    (∫⁻z in D,ENNReal.ofReal (v z^2*lam D z^2))≤
      4*(∫⁻z in D,ENNReal.ofReal (‖W v z‖^2)):=by
  have hC:HasCompactSupport (W v):=hc.mono' (subset_closure.trans (W_tsupport_subset v))
  have hCB:Continuous (fun z=>‖W v z‖^2):=(continuous_pow 2).comp (cont_W hv).norm
  have hpC:HasCompactSupport (fun z=>‖W v z‖^2):=hC.norm.comp_left (g:=fun x:ℝ=>x^2) (by simp)
  have hB:Integrable (fun z=>‖W v z‖^2):=hCB.integrable_of_hasCompactSupport hpC
  have hcv:HasCompactSupport (fun z=>v z^2):=hc.comp_left (g:=fun r:ℝ=>r^2) (by simp)
  have hs:tsupport (fun z=>v z^2)⊆tsupport v:=by
    apply closure_mono
    intro z hz
    exact fun h=>hz (by simp [h])
  have hv2:Continuous (fun z=>v z^2):=(continuous_pow 2).comp hv.continuous
  have hA:=compact_real_mul_disk_density hv2 hcv (hs.trans hD)
  have hAS:Function.support (fun z=>ENNReal.ofReal (v z^2*lam D z^2))⊆D:=by
    intro z hz
    by_contra hn
    have he:v z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hn (hD h))
    exact hz (by simp [he])
  have hBS:Function.support (fun z=>ENNReal.ofReal (‖W v z‖^2))⊆D:=by
    intro z hz
    by_contra hn
    have he:W v z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hn (hD (W_tsupport_subset v h)))
    exact hz (by simp [he])
  rw [setLIntegral_eq_of_support_subset hAS,setLIntegral_eq_of_support_subset hBS,
    ←ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ fun z=>by positivity),
    ←ofReal_integral_eq_lintegral_ofReal hB (ae_of_all _ fun z=>sq_nonneg _)]
  rw [←show ENNReal.ofReal (4:ℝ)=4 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  exact ENNReal.ofReal_le_ofReal (actual_disk_hyperbolic_hardy hv hc hD)

/-- Genuine conformally invariant Hardy inequality in an arbitrary
bounded simply connected Jordan disk, with no boundary differentiability
assumption. The pullback vanishes near the unit circle by compactness. -/
theorem actual_jordan_hyperbolic_hardy {U:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)(hc:HasCompactSupport v)(hUs:tsupport v⊆U):
    (∫⁻z in U,ENNReal.ofReal (v z^2*lam U z^2))≤
      4*(∫⁻z in U,ENNReal.ofReal (‖W v z‖^2)):=by
  classical
  obtain ⟨a,ha⟩:=hU.nonempty
  obtain ⟨C⟩:=hardy_disk_coordinates hU.isOpen hU.isSimplyConnected hU.isBounded ha
  let J:=C.ψ '' tsupport v
  have hJ:IsCompact J:=hc.image_of_continuousOn (C.ψd.continuousOn.mono hUs)
  have hJD:J⊆D:=by
    rintro _ ⟨z,hz,rfl⟩
    exact C.ψb.mapsTo (hUs hz)
  let w:ℂ→ℝ:=fun z=>if z∈D then v (C.φ z) else 0
  have hwS:Function.support w⊆J:=by
    intro z hz
    have hzD:z∈D:=by
      by_contra hn
      have h0:w z=0:=by change (if z∈D then v (C.φ z) else 0)=0;rw [if_neg hn]
      exact hz h0
    have hzV:v (C.φ z)≠0:=by
      intro he
      apply hz
      change (if z∈D then v (C.φ z) else 0)=0
      rw [if_pos hzD,he]
    exact ⟨C.φ z,subset_closure hzV,C.right z hzD⟩
  have hwCl:tsupport w⊆J:=closure_minimal hwS hJ.isClosed
  have hwc:HasCompactSupport w:=hJ.of_isClosed_subset (isClosed_tsupport _) hwCl
  have hwD:tsupport w⊆D:=hwCl.trans hJD
  have hw_eq(z:ℂ)(hz:z∈D):w=ᶠ[𝓝 z] fun y=>v (C.φ y):=by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    change (if y∈D then v (C.φ y) else 0)=v (C.φ y)
    rw [if_pos hy]
  have hw:ContDiff ℝ 1 w:=by
    refine contDiff_iff_contDiffAt.2 fun z=>?_
    by_cases hz:z∈D
    · have hφℂ:ContDiffAt ℂ 1 C.φ z:=((C.φd.analyticOnNhd isOpen_ball) z hz).contDiffAt
      have hφ:ContDiffAt ℝ 1 C.φ z:=hφℂ.restrict_scalars ℝ
      exact (hv.contDiffAt.comp z hφ).congr_of_eventuallyEq (hw_eq z hz)
    · have he:w=ᶠ[𝓝 z] fun _=>0:=by
        filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds (show z∉J from fun h=>hz (hJD h))] with y hy
        exact notMem_support.mp (fun hh=>hy (hwS hh))
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hCov(z:ℂ)(hz:z∈D):lam U (C.φ z)*‖deriv C.φ z‖=lam D z:=
    hardy_lam_biholo isOpen_ball hU.isOpen C.φd C.ψd C.φb.mapsTo C.ψb.mapsTo C.right hz
  have hW(z:ℂ)(hz:z∈D):W w z=W v (C.φ z)*deriv C.φ z:=by
    rw [W_congr (hw_eq z hz)]
    exact W_comp (C.φd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      (hv.differentiable one_ne_zero _)
  have hL:(∫⁻z in U,ENNReal.ofReal (v z^2*lam U z^2))=
      ∫⁻z in D,ENNReal.ofReal (w z^2*lam D z^2):=by
    have hMeasure:volume.restrict U=volume.restrict (C.φ '' D):=
      congrArg (fun Z:Set ℂ=>(volume:Measure ℂ).restrict Z) C.φb.image_eq.symm
    rw [hMeasure,lintegral_image_holo (S := D) (f := C.φ) isOpen_ball.measurableSet
      (fun z hz=>C.φd.differentiableAt (isOpen_ball.mem_nhds hz)) C.φb.injOn]
    apply setLIntegral_congr_fun (show MeasurableSet D from isOpen_ball.measurableSet)
    intro z hz
    change ENNReal.ofReal (‖deriv C.φ z‖^2)*
      ENNReal.ofReal (v (C.φ z)^2*lam U (C.φ z)^2)=ENNReal.ofReal (w z^2*lam D z^2)
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have he:w z=v (C.φ z):=by change (if z∈D then v (C.φ z) else 0)=_;rw [if_pos hz]
    rw [←hCov z hz,mul_pow,he]
    ring
  have hR:(∫⁻z in U,ENNReal.ofReal (‖W v z‖^2))=
      ∫⁻z in D,ENNReal.ofReal (‖W w z‖^2):=by
    have hMeasure:volume.restrict U=volume.restrict (C.φ '' D):=
      congrArg (fun Z:Set ℂ=>(volume:Measure ℂ).restrict Z) C.φb.image_eq.symm
    rw [hMeasure,lintegral_image_holo (S := D) (f := C.φ) isOpen_ball.measurableSet
      (fun z hz=>C.φd.differentiableAt (isOpen_ball.mem_nhds hz)) C.φb.injOn]
    apply setLIntegral_congr_fun (show MeasurableSet D from isOpen_ball.measurableSet)
    intro z hz
    change ENNReal.ofReal (‖deriv C.φ z‖^2)*
      ENNReal.ofReal (‖W v (C.φ z)‖^2)=ENNReal.ofReal (‖W w z‖^2)
    rw [←ENNReal.ofReal_mul (sq_nonneg _),hW z hz,norm_mul,mul_pow]
    congr 1
    ring
  rw [hL,hR]
  exact actual_disk_hardy_lintegral hw hwc hwD

end GeneralMultibrot.ActualJordanHyperbolicHardy
