/- Uniform genuine positive Green collar occupancy under the actual
moved hybrid family. Raw limit need agree with chosen H only outside
the filled model; no global continuity of the interior is used. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
namespace GeneralMultibrot.ActualPrimitiveMovingPositiveCollarRoom
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem actual_moving_positive_collar_room
    {d:ℕ}(hd:2≤d){y:ℂ}{a:ℕ→ℂ}(ha:Tendsto a atTop (𝓝 y))
    {J:ℕ→ℂ≃ₜℂ}{G H:ℂ≃ₜℂ}(hJ:∀z,Joint (fun j=>⇑(J j)) G z)
    (hExt:∀z∉filledJuliaSet d y,G z=H z)
    {t e:ℝ}(ht:0<t)(hte:t<e):
    ∀ᶠ j in atTop,cap d (a j) (J j) t⊆cap d y H e:=by
  let W:=cap d y H e
  let R:ℝ:=Real.exp (t+Real.log (2+‖y‖))
  let C:=closedBall (0:ℂ) R
  have hC:IsCompact C:=isCompact_closedBall _ _
  have hWo:IsOpen W:=isOpen_lt (matedGreen_continuous hd y H) continuous_const
  have hFill:=actual_equal_filled_image_from_exterior G H hExt
  have hLimRoom:∀z,greenPotential d y z≤t→G z∈W:=by
    intro z hz
    by_cases hk:z∈filledJuliaSet d y
    · have hmem:G z∈G ''filledJuliaSet d y:=mem_image_of_mem _ hk
      rw[hFill] at hmem
      obtain ⟨w,hw,hwEq⟩:=hmem
      change greenPotential d y (H.symm (G z))<e
      rw[←hwEq,H.symm_apply_apply,greenPotential_zero_of_mem_filled hd hw]
      exact ht.trans hte
    · rw[hExt _ hk]
      change greenPotential d y (H.symm (H z))<e
      rw[H.symm_apply_apply]
      exact hz.trans_lt hte
  have haB:∀ᶠ j in atTop,∀z,greenPotential d (a j) z≤t→z∈C:=by
    filter_upwards[(continuous_norm.continuousAt.tendsto.comp ha).eventually_mem
      (Iio_mem_nhds (show ‖y‖<‖y‖+1 by linarith))] with j hj
    intro z hz
    have he:logPlus z-greenPotential d (a j) z≤Real.log (1+‖a j‖):=
      (abs_le.1 (greenPotential_error d hd (a j) z)).2
    change ‖a j‖ < ‖y‖ + 1 at hj
    have hlog:Real.log (1+‖a j‖)≤Real.log (2+‖y‖):=
      Real.log_le_log (by positivity) (by linarith only [hj])
    have hle:Real.log (max 1 ‖z‖)≤t+Real.log (2+‖y‖):=by
      change logPlus z≤_
      linarith
    have hmax:max 1 ‖z‖≤R:=by
      change _≤Real.exp _
      rw[←Real.exp_log (show (0:ℝ)<max 1 ‖z‖ from lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      exact Real.exp_le_exp.2 hle
    exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hmax)
  have hEv:∀ᶠ j in atTop,∀z∈C,greenPotential d (a j) z≤t→J j z∈W:=by
    apply GeneralMultibrot.eventually_forall_on_compact hC
    intro z hz
    by_cases hP:greenPotential d y z≤t
    · exact ((hJ z).eventually_mem (hWo.mem_nhds (hLimRoom z hP))).mono
        (fun u hu _=>hu)
    · have hPot:Tendsto (fun u:ℕ × ℂ=>greenPotential d (a u.1) u.2) (atTop×ˢ𝓝 z)
          (𝓝 (greenPotential d y z)):=
        by
          have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
          have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
          have hp := (ha.comp hfst).prodMk_nhds hsnd
          have hg := ((continuous_greenPotential d hd).tendsto (y,z)).comp hp
          exact hg
      filter_upwards[hPot.eventually_mem (Ioi_mem_nhds (lt_of_not_ge hP))] with u hu hle
      exact (not_lt_of_ge hle hu).elim
  filter_upwards[haB,hEv] with j hj hje
  intro w hw
  let z:ℂ:=(J j).symm w
  have hP:greenPotential d (a j) z≤t:=hw.le
  have hz:=hje z (hj z hP) hP
  simpa[z] using hz
end GeneralMultibrot.ActualPrimitiveMovingPositiveCollarRoom
