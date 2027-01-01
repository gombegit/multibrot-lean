/- A true original Böttcher ray remains arbitrarily far after
the SAME globally extended hybrid homeomorphism. This chooses
the common original high reference point beyond the required
compact source and target-preimage obstacles. -/
module
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1300000

theorem actual_high_ray_cobounded {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)(A:ℝ):
    Tendsto (fun t:ℝ=>directPhysicalStrip hd c (t,A)) atTop (cobounded ℂ):=by
  let E:=actual_global_exterior_pair hd hc
  let w:=fun t:ℝ=>(Real.exp t:ℂ)*phaseAngle A
  have hN:Tendsto (fun t=>‖w t‖) atTop atTop:=by
    simpa only[w,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_phaseAngle,mul_one]
      using Real.tendsto_exp_atTop
  have hw:Tendsto w atTop (cobounded ℂ):=tendsto_norm_atTop_iff_cobounded.1 hN
  exact E.phi_far.comp hw

theorem actual_choose_outer_reference_point {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (J:ℂ≃ₜℂ)(A R H₀:ℝ):
    ∃H:ℝ,0<H∧H₀≤H∧R<‖J (directPhysicalStrip hd c (H,A))‖:=by
  have hT: Tendsto (fun t:ℝ=>J (directPhysicalStrip hd c (t,A))) atTop (cobounded ℂ):=
    (tendsto_homeomorph_cobounded J).comp (actual_high_ray_cobounded hd hc A)
  have hN:=tendsto_norm_atTop_iff_cobounded.2 hT
  obtain ⟨S,hS⟩:=eventually_atTop.1 (hN.eventually_gt_atTop R)
  let H:=max (max 1 H₀) S
  exact ⟨H,zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans (le_max_left _ _),hS H (le_max_right _ _)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
