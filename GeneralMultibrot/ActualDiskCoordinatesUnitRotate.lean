/- Re-mark a genuine Riemann coordinate by one unit rotation.
The exact inverse and prescribed center are retained. -/
module
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_disk_coordinates_unit_rotate {U:Set ℂ}{p:ℂ}(A:DiskCoordinates U p)
    {ω:ℂ}(hω:‖ω‖=1):
    ∃B:DiskCoordinates U p,
      (∀z:ℂ,B.ψ z=ω⁻¹*A.ψ z)∧(∀z:ℂ,B.φ z=A.φ (ω*z)):=by
  have hω0:ω≠0:=norm_pos_iff.1 (by rw [hω];exact one_pos)
  let D:=ball (0:ℂ) 1
  let R:ℂ→ℂ:=fun z=>ω*z
  let S:ℂ→ℂ:=fun z=>ω⁻¹*z
  have hRm:MapsTo R D D:=fun z hz=>mem_ball_zero_iff.2 (by
    dsimp[R];rw [norm_mul,hω,one_mul];exact mem_ball_zero_iff.1 hz)
  have hSm:MapsTo S D D:=fun z hz=>mem_ball_zero_iff.2 (by
    dsimp[S];rw [norm_mul,norm_inv,hω,inv_one,one_mul];exact mem_ball_zero_iff.1 hz)
  have hRS:∀z:ℂ,R (S z)=z:=fun z=>by dsimp[R,S];rw [←mul_assoc,mul_inv_cancel₀ hω0,one_mul]
  have hSR:∀z:ℂ,S (R z)=z:=fun z=>by dsimp[R,S];rw [←mul_assoc,inv_mul_cancel₀ hω0,one_mul]
  have hRb:BijOn R D D:=⟨hRm,fun u hu v hv he=>mul_left_cancel₀ hω0 he,
    fun v hv=>⟨S v,hSm hv,hRS v⟩⟩
  have hSb:BijOn S D D:=⟨hSm,fun u hu v hv he=>mul_left_cancel₀ (inv_ne_zero hω0) he,
    fun v hv=>⟨R v,hRm hv,hSR v⟩⟩
  let B:DiskCoordinates U p:={
    ψ:=S∘A.ψ, φ:=A.φ∘R,
    ψd:=(show DifferentiableOn ℂ S D by dsimp[S];fun_prop).comp A.ψd A.ψb.mapsTo,
    φd:=A.φd.comp (by dsimp[R];fun_prop) hRm,
    ψb:=hSb.comp A.ψb,φb:=A.φb.comp hRb,
    left:=fun z hz=>by rw [Function.comp_apply,Function.comp_apply,hRS,A.left z hz],
    right:=fun w hw=>by rw [Function.comp_apply,Function.comp_apply,A.right _ (hRm hw),hSR],
    ψ0:=by rw [Function.comp_apply,A.ψ0];simp[S],
    φ0:=by rw [Function.comp_apply];simp[R,A.φ0] }
  exact ⟨B,fun _=>rfl,fun _=>rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
