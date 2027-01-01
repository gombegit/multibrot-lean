/- A genuine noncritical germ holomorphic only on an open neighborhood
has an exact smooth real global patch. This avoids the large
finite-phase QC interpolation dependency for ordinary local charts. -/
module
public import GeneralMultibrot.SmoothLocalPatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ContDiff
open GeneralMultibrot.SmoothLocalPatch
namespace GeneralMultibrot.ActualPrimitiveSmoothGermPatch
set_option maxHeartbeats 2200000

theorem actual_real_smooth_complex_jet_patch {f : ℂ → ℂ} {p : ℂ}
    (hf : ContDiff ℝ 1 f) (hfd:DifferentiableAt ℂ f p) (ha : deriv f p ≠ 0) :
    ∃ (r : ℝ) (h : ℂ → ℂ), 0 < r ∧ ContDiff ℝ 1 h ∧
      (∀ z, ‖fderiv ℝ h z‖ ≤ 1/4) ∧
      (∀ z : ℂ, ‖z-p‖ ≤ r →
        f p + (deriv f p * (r : ℂ)) *
          (((z-p)/(r : ℂ)) + h ((z-p)/(r : ℂ))) = f z) := by
  let a := deriv f p
  let g : ℂ → ℂ := fun w => (f (p+w)-f p)/a-w
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hzg : HasDerivAt g 0 0 := by
    have hp : HasDerivAt f a (p + id (0 : ℂ)) := by simpa [a] using hfd.hasDerivAt
    have hh := (((hp.comp 0 ((hasDerivAt_id 0).const_add p)).sub_const (f p)).div_const a).sub (hasDerivAt_id 0)
    convert hh using 1
    · ext w; rfl
    · dsimp [a]
      rw [mul_one,div_self ha,sub_self]
  have hg' : fderiv ℝ g 0 = 0 := by
    rw [(hzg.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext w
    simp
  obtain ⟨r,h,hr,hh,hEq,hD⟩ := exists_rescaled_small_extension hg hg0 hg'
  refine ⟨r,h,hr,hh,hD,?_⟩
  intro z hz
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let w := (z-p)/(r : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
    simpa using hz
  have hPw : r • w = z-p := by
    change (r : ℂ)*((z-p)/(r : ℂ)) = _
    field_simp
  change f p + (a*(r : ℂ))*(w+h w) = f z
  rw [hEq w hw, hPw]
  change f p + (a*(r : ℂ))*(w+ (↑r⁻¹ : ℂ)*g (z-p)) = f z
  have he : f (p+(z-p)) = f z := by congr 1; ring
  dsimp [g,w]
  rw [he]
  push_cast
  field_simp [show a ≠ 0 from ha]
  <;> ring

/-- Ordinary analytic germ is a globally C¹ real function in a
neighborhood of the marked point, by an actual compact bump. -/
theorem actual_holomorphic_germ_smooth_extension {f:ℂ→ℂ}{U:Set ℂ}
    (hU:IsOpen U)(hF:DifferentiableOn ℂ f U){p:ℂ}(hp:p∈U):
    ∃g:ℂ→ℂ,ContDiff ℝ 1 g∧g=ᶠ[𝓝 p]f:=by
  obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.1 hU p hp
  let χ:ContDiffBump p:=⟨r/4,r/2,by positivity,by linarith⟩
  let g:ℂ→ℂ:=fun z=>χ z•f z
  have hSupp:tsupport (χ:ℂ→ℝ)⊆U:=by
    rw[χ.tsupport_eq]
    exact (closedBall_subset_ball (show χ.rOut<r by dsimp[χ];linarith)).trans hR
  have hχ:ContDiff ℝ 1 χ:=χ.contDiff
  have hA:ContDiffOn ℝ 1 f U:=(show ContDiffOn ℂ 1 f U from (hF.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨g,contDiff_iff_contDiffAt.2 ?_,?_⟩
  · intro z
    by_cases hz:z∈U
    · exact hχ.contDiffAt.smul (hA.contDiffAt (hU.mem_nhds hz))
    · have hNot:z∉tsupport (χ:ℂ→ℝ):=fun h=>hz (hSupp h)
      have hOff:g=ᶠ[𝓝 z](fun _:ℂ=>0):=by
        filter_upwards [(isClosed_tsupport (f:=χ)).isOpen_compl.mem_nhds hNot] with w hw
        have hwχ:χ w=0:=notMem_support.1 (fun h=>hw (subset_tsupport _ h))
        simp[g,hwχ]
      exact (contDiffAt_const (c:=0)).congr_of_eventuallyEq hOff
  · filter_upwards [ball_mem_nhds p (show 0<χ.rIn by dsimp[χ];positivity)] with z hz
    simp[g,χ.one_of_mem_closedBall (ball_subset_closedBall hz)]

end GeneralMultibrot.ActualPrimitiveSmoothGermPatch
