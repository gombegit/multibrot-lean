/- The actual Drach puncture-area bound on arbitrary Jordan disks,
obtained from the genuine disk result by an actual Riemann chart and
the holomorphic Jacobian formula for the nonnegative density gain. -/
module
public import GeneralMultibrot.ActualDiskPunctureAreaGain
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualJordanRingHeight

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ENNReal
namespace GeneralMultibrot.ActualJordanPunctureAreaGain
open GeneralMultibrot.UnboundedCuspTheory (lam lintegral_image_holo)
open GeneralMultibrot.UnboundedPuncturedArea (lam_comp_le)
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.ActualDiskPunctureFrame
open GeneralMultibrot.ActualDiskPunctureAreaGain
open GeneralMultibrot.ActualReturnDiskNormalForm
set_option maxHeartbeats 4000000

/-- Exact density covariance under actual biholomorphic inverse
functions, directly from Schwarz-Pick on both sides. -/
theorem actual_lam_biholo {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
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

def jordanGain (U:Set ℂ)(Q:Finset ℂ)(z:ℂ):ℝ:=lam (U\(Q:Set ℂ)) z^2-lam U z^2

/-- Actual finite puncture hyperbolic area gain on any true Jordan disk.
This is not an inference from a statement about infinite area differences. -/
theorem actual_jordan_puncture_area_gain {U:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆U):
    (∫⁻z in U\(Q:Set ℂ),ENNReal.ofReal (jordanGain U Q z))≤
      ENNReal.ofReal (2*Real.pi*(Q.card:ℝ)):=by
  classical
  obtain ⟨a,ha⟩:=hU.nonempty
  obtain ⟨C⟩:=actual_disk_coordinates hU.isOpen hU.isSimplyConnected hU.isBounded ha
  let R:=Q.image C.ψ
  have hR:(R:Set ℂ)⊆D:=by
    intro z hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.1 hz
    exact C.ψb.mapsTo (hQ hq)
  have hφ:MapsTo C.φ (X R) (U\(Q:Set ℂ)):=by
    intro z hz
    refine ⟨C.φb.mapsTo hz.1,?_⟩
    intro h
    apply hz.2
    change z∈R
    exact Finset.mem_image.2 ⟨C.φ z,h,C.right z hz.1⟩
  have hψ:MapsTo C.ψ (U\(Q:Set ℂ)) (X R):=by
    intro z hz
    refine ⟨C.ψb.mapsTo hz.1,?_⟩
    intro h
    obtain ⟨q,hq,he⟩:=Finset.mem_image.1 h
    exact hz.2 ((C.ψb.injOn (hQ hq) hz.1 he) ▸ hq)
  have hImg:C.φ '' X R=U\(Q:Set ℂ):=by
    refine (image_subset_iff.2 hφ).antisymm ?_
    intro z hz
    exact ⟨C.ψ z,hψ hz,C.left z hz.1⟩
  have hxOpen:IsOpen (U\(Q:Set ℂ)):=hU.isOpen.sdiff Q.finite_toSet.isClosed
  have hCov(z:ℂ)(hz:z∈X R):lam (U\(Q:Set ℂ)) (C.φ z)*‖deriv C.φ z‖=lam (X R) z:=
    actual_lam_biholo (X_open R) hxOpen (C.φd.mono sdiff_subset) (C.ψd.mono sdiff_subset)
      hφ hψ (fun z hz=>C.right z hz.1) hz
  have hCov0(z:ℂ)(hz:z∈X R):lam U (C.φ z)*‖deriv C.φ z‖=lam D z:=
    actual_lam_biholo isOpen_ball hU.isOpen C.φd C.ψd C.φb.mapsTo C.ψb.mapsTo C.right hz.1
  have hEq(z:ℂ)(hz:z∈X R):
      ENNReal.ofReal (‖deriv C.φ z‖^2)*ENNReal.ofReal (jordanGain U Q (C.φ z))=
        ENNReal.ofReal (gain R z):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have H:=congrArg (fun r:ℝ=>r^2) (hCov z hz)
    have H0:=congrArg (fun r:ℝ=>r^2) (hCov0 z hz)
    simp only [mul_pow] at H H0
    dsimp [jordanGain,gain]
    nlinarith [H,H0]
  rw [←hImg,lintegral_image_holo (S:=X R) (f:=C.φ) (X_open R).measurableSet
    (fun z hz=>C.φd.differentiableAt (isOpen_ball.mem_nhds hz.1)) (C.φb.injOn.mono sdiff_subset)]
  rw [setLIntegral_congr_fun (X_open R).measurableSet hEq]
  refine (actual_finite_puncture_disk_area_gain R hR).trans (ENNReal.ofReal_le_ofReal ?_)
  have hCard:R.card≤Q.card:=Finset.card_image_le
  have hCast:(R.card:ℝ)≤Q.card:=by exact_mod_cast hCard
  exact mul_le_mul_of_nonneg_left hCast (by positivity)

theorem actual_jordan_subset_area_gain {U E:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆U)(hE:E⊆U\(Q:Set ℂ)):
    (∫⁻z in E,ENNReal.ofReal (jordanGain U Q z))≤ENNReal.ofReal (2*Real.pi*(Q.card:ℝ)):=
  (lintegral_mono_set hE).trans (actual_jordan_puncture_area_gain hU Q hQ)

end GeneralMultibrot.ActualJordanPunctureAreaGain
