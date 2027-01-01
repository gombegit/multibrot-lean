/-
Conformal transfer of physical annular crossing widths into the
actual target disk of a polynomial-like return. Outer ends use
compactness of actual bounded domains, not boundary LC. Combining
with the checked circle-length inner cutoff gives a normalized
critical-value bound from a true lower annular height.
-/
module
public import GeneralMultibrot.ActualPrimitiveDiskInnerCutoff
public import GeneralMultibrot.ActualPrimitiveReturnScale
public import GeneralMultibrot.LevinMeasure
public import GeneralMultibrot.UnboundedDelayBasinRatio
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhysicalAnnularWidth GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualSmoothSubsegmentLength GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualPrimitiveDiskInnerCutoff
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualPrimitiveReturnScale GeneralMultibrot.UnboundedDelayBasinRatio
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveInnerCollarTransport
set_option maxHeartbeats 5000000

/-- Genuine compact inner end after projecting to the actual
unit disk and back. -/
theorem actual_disk_inner_end {U K:Set ℂ} (hKU:K⊆U)
    {a:ℂ}(D:DiskCoordinates U a){g:ℝ→ℂ}{l:Filter ℝ}
    (hEnd:Tendsto g l (𝓝ˢ (D.ψ '' K))):
    Tendsto (D.φ∘g) l (𝓝ˢ K):=by
  intro O hO
  obtain ⟨V,hV,hKV,hVO⟩:=mem_nhdsSet_iff_exists.1 hO
  let B:=ball (0:ℂ) 1∩D.φ ⁻¹' V
  have hB:IsOpen B:=D.φd.continuousOn.isOpen_inter_preimage isOpen_ball hV
  have hTB:D.ψ '' K⊆B:=by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨D.ψb.mapsTo (hKU hx),?_⟩
    change D.φ (D.ψ x)∈V
    rw [D.left _ (hKU hx)];exact hKV hx
  exact (hEnd.eventually (hB.mem_nhdsSet.2 hTB)).mono fun s hs=>hVO hs.2

/-- Genuine disk-coordinate approach to the outer boundary
transports to the compact physical frontier, even if the Riemann
map does not have a pointwise boundary extension. -/
theorem actual_disk_outer_end {U:Set ℂ}(hU:IsOpen U)(hUb:Bornology.IsBounded U)
    {a:ℂ}(D:DiskCoordinates U a){g:ℝ→ℂ}{l:Filter ℝ}
    (hg:∀ᶠ s in l,g s∈ball (0:ℂ) 1)
    (hEnd:Tendsto g l (𝓝ˢ (frontier (ball (0:ℂ) 1)))):
    Tendsto (D.φ∘g) l (𝓝ˢ (frontier U)):=by
  intro O hO
  obtain ⟨V,hV,hFV,hVO⟩:=mem_nhdsSet_iff_exists.1 hO
  let Q:=closure U\V
  have hQc:IsCompact Q:=hUb.isCompact_closure.diff hV
  have hQU:Q⊆U:=by
    intro z hz
    by_contra hzU
    have hzF:z∈frontier U:=by rw [hU.frontier_eq];exact ⟨hz.1,hzU⟩
    exact hz.2 (hFV hzF)
  let T:=D.ψ '' Q
  have hTc:IsCompact T:=hQc.image_of_continuousOn (D.ψd.continuousOn.mono hQU)
  have hTD:T⊆ball (0:ℂ) 1:=by rintro _ ⟨z,hz,rfl⟩;exact D.ψb.mapsTo (hQU hz)
  have hF:frontier (ball (0:ℂ) 1)⊆Tᶜ:=by
    intro z hz hzt
    rw [isOpen_ball.frontier_eq] at hz
    exact hz.2 (hTD hzt)
  change ∀ᶠ s in l,D.φ (g s)∈O
  filter_upwards [hg,hEnd.eventually (hTc.isClosed.isOpen_compl.mem_nhdsSet.2 hF)] with s hs hst
  apply hVO
  by_contra hn
  have hx:D.φ (g s)∈Q:=⟨subset_closure (D.φb.mapsTo hs),hn⟩
  exact hst ⟨D.φ (g s),hx,D.right _ hs⟩

/-- Actual physical conformal pullback of crossing metrics. All
metric lengths and area are transferred through true analytic
disk charts; no quotient end is asserted to land pointwise. -/
theorem actual_disk_crossing_width_le {U K:Set ℂ}(hU:IsOpen U)(hUb:Bornology.IsBounded U)
    (hKU:K⊆U){a:ℂ}(D:DiskCoordinates U a):
    width volume (physicalCross (ball (0:ℂ) 1) (D.ψ '' K))≤
      width volume (physicalCross U K):=by
  classical
  let B:=ball (0:ℂ) 1
  let T:=D.ψ '' K
  unfold width
  refine le_iInf fun ρ=>?_
  let Q:=B.piecewise D.φ (fun _=>0)
  have hmQ:Measurable Q:=D.φd.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  let σ:=B.indicator (fun w=>ρ.1 (Q w)*‖deriv D.φ w‖ₑ)
  have hσ:Measurable σ:=((ρ.2.1.comp hmQ).mul (measurable_deriv D.φ).enorm).indicator measurableSet_ball
  have hσEq(w:ℂ)(hw:w∈B):σ w=ρ.1 (D.φ w)*‖deriv D.φ w‖ₑ:=by simp [σ,Q,hw]
  have hAdm:admissible (physicalCross B T) σ:=by
    refine ⟨hσ,?_⟩
    rintro _ ⟨g,gd,gm,rfl,hStart,hEnd⟩
    have hMap:MapsTo (D.φ∘g) Ipar (U\K):=by
      intro t ht
      refine ⟨D.φb.mapsTo (gm ht).1,?_⟩
      intro hK
      exact (gm ht).2 ⟨D.φ (g t),hK,D.right _ (gm ht).1⟩
    have hComp:DifferentiableOn ℝ (D.φ∘g) Ipar:=
      fun t ht=>((D.φd.differentiableAt (isOpen_ball.mem_nhds (gm ht).1)).hasDerivAt.scomp t
        (gd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).differentiableAt.differentiableWithinAt
    have hLo:=actual_disk_inner_end hKU D hStart
    have hHi:=actual_disk_outer_end hU hUb D
      ((show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>(gm ht).1)) hEnd
    have hLong:=ρ.2.2 _ (show smoothCurve (D.φ∘g) hComp.continuousOn∈physicalCross U K from
      ⟨D.φ∘g,hComp,hMap,rfl,hLo,hHi⟩)
    have hDer(t:ℝ)(ht:t∈Ipar):deriv (D.φ∘g) t=deriv g t*deriv D.φ (g t):=
      ((D.φd.differentiableAt (isOpen_ball.mem_nhds (gm ht).1)).hasDerivAt.scomp t
        (gd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).deriv
    rw [actual_smooth_length_integral hComp ρ.2.1] at hLong
    rw [actual_smooth_length_integral gd hσ]
    refine hLong.trans_eq ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ‖deriv (D.φ∘g) t‖ₑ*ρ.1 (D.φ (g t))=‖deriv g t‖ₑ*σ (g t)
    rw [hDer t ht,enorm_mul,hσEq _ (gm ht).1]
    ring
  have hArea:(∫⁻z,σ z^2)≤∫⁻z,ρ.1 z^2:=by
    have he:(fun z=>σ z^2)=B.indicator (fun w=>(ρ.1 (Q w)*‖deriv D.φ w‖ₑ)^2):=by
      funext w;by_cases hw:w∈B <;> simp [σ,hw]
    rw [he,lintegral_indicator measurableSet_ball]
    have hDer:∀w∈B,HasFDerivWithinAt D.φ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv D.φ w)).restrictScalars ℝ) B w:=
      fun w hw=>((D.φd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hJac:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hDer D.φb.injOn (fun z=>ρ.1 z^2)
    have hEq:(∫⁻w in B,(ρ.1 (Q w)*‖deriv D.φ w‖ₑ)^2)=∫⁻z in D.φ '' B,ρ.1 z^2:=by
      rw [hJac]
      apply setLIntegral_congr_fun measurableSet_ball
      intro w hw
      change (ρ.1 (Q w)*‖deriv D.φ w‖ₑ)^2=ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv D.φ w)).restrictScalars ℝ).det| * ρ.1 (D.φ w)^2
      rw [GeneralMultibrot.Levin.abs_det_complex_mul,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,mul_pow]
      simp [Q,(show w∈B from hw),mul_comm]
    exact hEq.le.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  exact (width_le_area hAdm).trans hArea

/-- A true lower annular height gives a period-independent inner
cutoff in the target Riemann coordinates of that same domain. -/
theorem actual_disk_target_cutoff_from_ring_height {U K:Set ℂ}
    (hU:IsOpen U)(hUb:Bornology.IsBounded U)(hK:IsCompact K)(hConn:IsPreconnected K)
    (hKU:K⊆U){a:ℂ}(ha:a∈K)
    (C:RingCoordinates U K)(D:DiskCoordinates U a)
    {m:ℝ}(hm:0 < m)(hHeight:m≤C.h):
    ∀z∈K,‖D.ψ z‖≤1-Real.exp (-(2*Real.pi*(m⁻¹+1)+1)):=by
  let T:=D.ψ '' K
  have hTc:IsCompact T:=hK.image_of_continuousOn (D.ψd.continuousOn.mono hKU)
  have hTconn:IsPreconnected T:=hConn.image _ (D.ψd.continuousOn.mono hKU)
  have hTD:T⊆ball (0:ℂ) 1:=by rintro _ ⟨z,hz,rfl⟩;exact D.ψb.mapsTo (hKU hz)
  have hT0:(0:ℂ)∈T:=⟨a,ha,D.ψ0⟩
  have hWidth:=actual_disk_crossing_width_le hU hUb hKU D
  rw [actual_physical_annular_width hU hUb.isCompact_closure hK hKU C] at hWidth
  have hW:width volume (physicalCross (ball (0:ℂ) 1) T)≤ENNReal.ofReal m⁻¹:=by
    rw [ENNReal.ofReal_inv_of_pos hm]
    exact hWidth.trans (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hHeight))
  intro z hz
  exact actual_disk_continuum_width_cutoff hTc hTconn hTD hT0 (inv_nonneg.mpr hm.le) hW _ ⟨z,hz,rfl⟩

end GeneralMultibrot.ActualPrimitiveInnerCollarTransport

namespace GeneralMultibrot.ActualPrimitiveInnerCollarTransport

/-- For every fixed degree and a true positive lower annular height,
the normalized critical-value polynomial is bounded by a constant
independent of the absolute period. The ring may surround the little
fill or any connected compact inner domain containing it. -/
theorem actual_normalized_value_bound_from_ring_height {d:ℕ}(hd:2≤d)
    {m:ℝ}(hm:0 < m):
    ∃C:ℝ,0 < C∧∀{n:ℕ}{c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
      (L:LittleReturn d c (n+1))
      (D₁:DiskCoordinates L.U 0)
      (D₂:DiskCoordinates L.V ((criticalIter d c)^[n+1] 0))
      {ω:ℂ},‖ω‖=1→
      (∀z∈ball (0:ℂ) 1,D₂.ψ ((criticalIter d c)^[n+1] (D₁.φ z))=ω*z^d)→
      (0:ℂ)∈littleFill L→
      Bornology.IsBounded L.V→
      ∀{K:Set ℂ},IsCompact K→IsPreconnected K→littleFill L⊆K→K⊆L.V→
      ∀A:RingCoordinates L.V K,m≤A.h→
      ‖(normalizedCriticalPolynomial d n σ).eval c‖ < C:=by
  let δ:=Real.exp (-(2*Real.pi*(m⁻¹+1)+1))
  have hδ:0 < δ:=Real.exp_pos _
  have hδ1:δ < 1:=Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (by have h:=inv_pos.mpr hm;positivity))
  have hdR:0 < (d:ℝ):=by exact_mod_cast (show 0 < d by omega)
  let ρ:=1-δ/(d:ℝ)
  have hρ:0≤ρ:=by
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    dsimp [ρ]
    have hh:δ/(d:ℝ)≤1:=(div_le_one hdR).2 (hδ1.le.trans hd1)
    linarith
  have hρ1:ρ<1:=by dsimp [ρ];linarith [div_pos hδ hdR]
  have hq:1-δ≤ρ^d:=by
    have hh:=one_sub_pow_le hρ hρ1.le d
    have he:(d:ℝ)*(1-ρ)=δ:=by dsimp [ρ];field_simp;ring
    rw [he] at hh
    linarith
  let L₀:=8*((1-ρ)^2)⁻¹^d
  let C:=max 2 (L₀+1)
  have hL:0≤L₀:=by dsimp [L₀];positivity
  have hC:0 < C:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n c σ hσ L D₁ D₂ ω hω hNormal h0 hVb K hK hConn hLK hKV A hHeight
  have hP:((criticalIter d c)^[n+1]) 0∈K:=hLK (littleFill_return_invariant L h0)
  have hT:=actual_disk_target_cutoff_from_ring_height L.Vopen hVb hK hConn hKV hP A D₂ hm hHeight
  have hh:=actual_normalized_value_bound_from_trapped_target hd hσ L D₁ D₂ hω hNormal h0 hρ hρ1
    (fun z hz=>(hT z (hLK hz)).trans hq)
  let t:=‖(normalizedCriticalPolynomial d n σ).eval c‖
  change t^(d-1)≤L₀ at hh
  change t<C
  by_cases ht:t≤1
  · exact ht.trans_lt ((by norm_num: (1:ℝ)<2).trans_le (le_max_left _ _))
  · have ht1:1≤t:=(lt_of_not_ge ht).le
    have htPow:t≤t^(d-1):=by
      conv_lhs=>rw [←pow_one t]
      exact pow_le_pow_right₀ ht1 (by omega)
    exact (htPow.trans hh).trans_lt ((lt_add_one L₀).trans_le (le_max_right _ _))

end GeneralMultibrot.ActualPrimitiveInnerCollarTransport
