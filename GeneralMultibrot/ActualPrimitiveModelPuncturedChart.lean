/- Literal Böttcher inverse on the punctured unit disk, plus the
bounded-annulus and nonzero-radius estimates needed by short cuts. -/
module
public import GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionCap
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.SatelliteActualAdmissibleRetraction
public import GeneralMultibrot.ActualNarrowGateDigit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.SatelliteActualAdmissibleRetraction GeneralMultibrot.ActualNarrowGateDigit
open GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionCap
open GeneralMultibrot.ActualPrimitivePuncturedDiskShortCrosscut
namespace GeneralMultibrot.ActualPrimitiveModelPuncturedChart
set_option maxHeartbeats 2500000

theorem actual_model_inverse_disk_data {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {C:Set ℂ}(hC:IsCompact C) :
    let f:ℂ→ℂ:=fun w=>globalChi d hd y w⁻¹
    let ψ:ℂ→ℂ:=fun z=>(globalPhi d hd y z)⁻¹
    DifferentiableOn ℂ f Disk∧InjOn f Disk∧f ''Disk=(filledJuliaSet d y)ᶜ∧
    ContinuousOn ψ (filledJuliaSet d y)ᶜ∧
    (∀z∈(filledJuliaSet d y)ᶜ,ψ z∈Disk∧f (ψ z)=z)∧
    IsBounded (f ''Ann)∧
    ∃δ>0,∀ w∈Disk,f w∈C→δ≤‖w‖:=by
  intro f ψ
  let E:=actual_global_exterior_pair hd hy
  have hDr(w:ℂ)(hw:w∈Disk):0<‖w‖:=norm_pos_iff.mpr hw.2
  have hInv(w:ℂ)(hw:w∈Disk):w⁻¹∈exterior:=by
    change 1<‖w⁻¹‖
    rw [norm_inv]
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ (hDr w hw)).2 (by simpa using mem_ball_zero_iff.1 hw.1)
  have hf:DifferentiableOn ℂ f Disk:=E.phi_diff.comp
    (differentiableOn_inv.mono (fun w hw=>hw.2)) hInv
  have hi:InjOn f Disk:=by
    intro v hv w hw he
    have he':v⁻¹=w⁻¹:=by
      rw [←E.left _ (hInv v hv),←E.left _ (hInv w hw)]
      exact congrArg (globalPhi d hd y) he
    exact inv_injective he'
  have hψMap(z:ℂ)(hz:z∈(filledJuliaSet d y)ᶜ):ψ z∈Disk:=by
    have h:=E.theta_maps hz
    change 1<‖globalPhi d hd y z‖ at h
    have hp:0<‖globalPhi d hd y z‖:=one_pos.trans h
    refine ⟨mem_ball_zero_iff.2 ?_,?_⟩
    · change ‖(globalPhi d hd y z)⁻¹‖<1
      rw [norm_inv]
      rw [inv_eq_one_div]
      exact (div_lt_iff₀ hp).2 (by simpa using h)
    · change (globalPhi d hd y z)⁻¹≠0
      exact inv_ne_zero (norm_pos_iff.mp hp)
  have hRight(z:ℂ)(hz:z∈(filledJuliaSet d y)ᶜ):f (ψ z)=z:=by
    change globalChi d hd y ((globalPhi d hd y z)⁻¹)⁻¹=z
    rw [inv_inv]
    exact E.right _ hz
  have hImg:f ''Disk=(filledJuliaSet d y)ᶜ:=by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      exact E.phi_maps (hInv w hw)
    · intro z hz
      exact ⟨ψ z,hψMap z hz,hRight z hz⟩
  have hψC:ContinuousOn ψ (filledJuliaSet d y)ᶜ:=by
    apply E.theta_diff.continuousOn.inv₀
    intro z hz
    exact norm_pos_iff.mp (one_pos.trans (E.theta_maps hz))
  have hGreen(w:ℂ)(hw:w∈Disk):greenPotential d y (f w)=Real.log ‖w⁻¹‖:=
    actual_green_exterior_log hd hy _ (hInv w hw)
  have hAD:Ann⊆Disk:=by
    intro w hw
    refine ⟨hw.1,?_⟩
    intro he
    exact hw.2 (he ▸ mem_closedBall_self (by norm_num:(0:ℝ)≤1/2))
  have hb:IsBounded (f ''Ann):=(green_sublevel_bounded hd y (Real.log 2)).subset (by
    rintro _ ⟨w,hw,rfl⟩
    have hbig:1/2<‖w‖:=lt_of_not_ge (fun h=>hw.2 (mem_closedBall_zero_iff.2 h))
    change greenPotential d y (f w)<Real.log 2
    rw [hGreen w (hAD hw),norm_inv]
    apply Real.log_lt_log (inv_pos.mpr (hDr w (hAD hw)))
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ (hDr w (hAD hw))).2 (by linarith))
  obtain ⟨M,hM⟩:=hC.exists_bound_of_continuousOn
    ((show Continuous (greenPotential d y) from (continuous_greenPotential d hd).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
  refine ⟨hf,hi,hImg,hψC,fun z hz=>⟨hψMap z hz,hRight z hz⟩,hb,Real.exp (-M),Real.exp_pos _,?_⟩
  intro w hw hwC
  have hb':greenPotential d y (f w)≤M:= (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM _ hwC)
  rw [hGreen w hw,norm_inv,Real.log_inv] at hb'
  have hlog:-M≤Real.log ‖w‖:=by linarith
  exact (Real.exp_le_exp.2 hlog).trans_eq (Real.exp_log (hDr w hw))
end GeneralMultibrot.ActualPrimitiveModelPuncturedChart
