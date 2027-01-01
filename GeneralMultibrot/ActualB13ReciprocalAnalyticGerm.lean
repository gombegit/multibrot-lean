/- Exact reciprocal chart of a genuine analytic exterior map.
Its derivative at zero comes from the actual principal exterior
normalization, rather than an unsupported removability claim. -/
module
public import GeneralMultibrot.RigidityExteriorNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

def reciprocalGerm (B:ℂ→ℂ)(z:ℂ):ℂ:=if z=0 then 0 else (B z⁻¹)⁻¹

theorem actual_reciprocal_analytic_germ {B:ℂ→ℂ}{R:ℝ}(hR:0<R)
    (hD:DifferentiableOn ℂ B {z:ℂ|R<‖z‖})(hI:InjOn B {z:ℂ|R<‖z‖})
    (hNe:∀z:ℂ,R<‖z‖→B z≠0)
    {k:ℂ}(hk:k≠0)(hRatio:Tendsto (fun z:ℂ=>B z/z) (cobounded ℂ) (𝓝 k)):
    HasDerivAt (reciprocalGerm B) k⁻¹ 0∧
    DifferentiableOn ℂ (reciprocalGerm B) (ball 0 R⁻¹)∧
    InjOn (reciprocalGerm B) (ball 0 R⁻¹):=by
  let g:=reciprocalGerm B
  have hg0:g 0=0:=by simp[g,reciprocalGerm]
  have hG:HasDerivAt g k⁻¹ 0:=by
    rw[hasDerivAt_iff_tendsto_slope]
    have h:= (tendsto_inv₀ hk).comp (hRatio.comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))
    refine h.congr' ?_
    filter_upwards[self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ) (a:=(0:ℂ))] with z hz
    have hz0:z≠0:=hz
    simp[g,reciprocalGerm,hz0,slope,div_eq_mul_inv,smul_eq_mul]
  have hInv(z:ℂ)(hz:z∈ball (0:ℂ) R⁻¹)(hz0:z≠0):R<‖z⁻¹‖:=by
    rw[norm_inv,lt_inv_comm₀ hR (norm_pos_iff.2 hz0)]
    exact mem_ball_zero_iff.1 hz
  have hOpen:IsOpen {z:ℂ|R<‖z‖}:=isOpen_lt continuous_const continuous_norm
  refine ⟨hG,?_,?_⟩
  · intro z hz
    by_cases hz0:z=0
    · subst z;exact hG.differentiableAt.differentiableWithinAt
    · have hf: DifferentiableAt ℂ B z⁻¹:=hD.differentiableAt (hOpen.mem_nhds (hInv z hz hz0))
      have hi: DifferentiableAt ℂ (fun w:ℂ=>w⁻¹) z:=(hasDerivAt_inv hz0).differentiableAt
      have hd: DifferentiableAt ℂ (fun w:ℂ=>(B w⁻¹)⁻¹) z:=
        (hf.comp z hi).inv (hNe _ (hInv z hz hz0))
      apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards[isOpen_ne.mem_nhds hz0] with w hw
      simp[g,reciprocalGerm,hw]
  · intro z hz w hw he
    by_cases hz0:z=0
    · subst z
      by_contra h
      have hw0:w≠0:=Ne.symm h
      exact inv_ne_zero (hNe _ (hInv w hw hw0))
        (by simpa[g,reciprocalGerm,hw0] using he.symm)
    · by_cases hw0:w=0
      · subst w
        exact False.elim (inv_ne_zero (hNe _ (hInv z hz hz0))
          (by simpa[g,reciprocalGerm,hz0] using he))
      · apply inv_injective
        exact hI (hInv z hz hz0) (hInv w hw hw0)
          (inv_injective (by simpa[g,reciprocalGerm,hz0,hw0] using he))

end GeneralMultibrot.ActualNormalizedFilledEnd
