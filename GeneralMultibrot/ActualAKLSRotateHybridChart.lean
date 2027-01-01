/- Rotate a genuinely straightened marked model by a degree symmetry.
The physical chart, filled set, return conjugacy and all transferred
ray-coordinate limits survive as exact analytic identities. -/
module
public import GeneralMultibrot.ActualAKLSModelRotation
public import GeneralMultibrot.ActualAKLSPhaseRotationRigidity
public import GeneralMultibrot.RigidityLocalQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualAKLSModelRotation GeneralMultibrot.ActualAKLSPhaseRotationRigidity
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualAKLSRotateHybridChart
set_option maxHeartbeats 3500000

theorem actual_landed_phase_rotate_iff {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)
    {c u x:ℂ}(hc:c∈multibrotSet d)(hu:‖u‖=1):
    ω*u∈actualLandedPhases d hd (ω*c) (ω*x)↔u∈actualLandedPhases d hd c x:=by
  have hN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero)
  let X:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let Y:=rayPt (fun p=>globalChi d hd p.1 p.2) (ω*c) (ω*u)
  have hEq:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),Y t=ω*X t:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_model_ray_rotation hd hω hc hu ht
  constructor
  · intro h
    refine ⟨hu,?_⟩
    have he:(fun t=>ω⁻¹*Y t) =ᶠ[𝓝[>] (0:ℝ)] X:=hEq.mono (by
      intro t ht
      change ω⁻¹*Y t=X t
      rw [ht,←mul_assoc,inv_mul_cancel₀ hω0,one_mul])
    have hL:Tendsto (fun t=>ω⁻¹*Y t) (𝓝[>] (0:ℝ)) (𝓝 (ω⁻¹*(ω*x))):=tendsto_const_nhds.mul h.2
    rw [←mul_assoc,inv_mul_cancel₀ hω0,one_mul] at hL
    exact hL.congr' he
  · intro h
    refine ⟨by rw [norm_mul,hN,hu,mul_one],?_⟩
    have hL: Tendsto (fun t=>ω*X t) (𝓝[>] (0:ℝ)) (𝓝 (ω*x)):=tendsto_const_nhds.mul h.2
    exact hL.congr' (hEq.mono fun _ ht=>ht.symm)

def rotatedModelChart {d n:ℕ}{hd:2≤d}{c:ℂ}{T:TrackedReturn d hd c n}
    {ω:ℂ}(hω:ω^(d-1)=1)(C:ModelChart T):ModelChart T:=by
  have hN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero)
  refine {
    a:=ω*C.a
    ha:=actual_repellingInfinite_rotation hd hω C.ha
    J:=fun z=>ω*C.J z
    V0:=C.V0
    J0:=by rw [C.J0,mul_zero]
    Jc:=continuousOn_const.mul C.Jc
    Ji:=fun z hz w hw he=>C.Ji hz hw (mul_left_cancel₀ hω0 he)
    Vo:=C.Vo
    KV:=C.KV
    VU:=C.VU
    Conj:=?_
    Img:=?_
    OpenJ:=?_ }
  · intro z hz
    rw [C.Conj z hz]
    change ω*((C.J z)^d+C.a)=(ω*C.J z)^d+ω*C.a
    exact (rotation_step (by omega) hω C.a (C.J z)).symm
  · ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (actual_filled_rotation_iff hd hω C.a (C.J z)).2 (C.Img ▸ mem_image_of_mem C.J hz)
    · intro hw
      let v:=w/ω
      have he:ω*v=w:=by dsimp [v];rw [mul_comm,div_mul_cancel₀ _ hω0]
      have hv:v∈filledJuliaSet d C.a:=(actual_filled_rotation_iff hd hω C.a v).1 (he.symm ▸ hw)
      obtain ⟨z,hz,hzJ⟩:=C.Img.symm ▸ hv
      exact ⟨z,hz,by change ω*C.J z=w;rw [hzJ,he]⟩
  · intro U hU hUV
    have he:(fun z=>ω*C.J z) '' U=(Homeomorph.mulLeft₀ ω hω0) '' (C.J '' U):=by
      rw [image_image]
      rfl
    rw [he]
    exact (Homeomorph.mulLeft₀ ω hω0).isOpenMap _ (C.OpenJ U hU hUV)

theorem actual_rotated_model_QC {d n:ℕ}{hd:2≤d}{c:ℂ}{T:TrackedReturn d hd c n}
    {ω:ℂ}(hω:ω^(d-1)=1)(C:ModelChart T){b:NoWanderingDomains.BeltramiCoeff}
    (hC:NoWanderingDomains.IsQCAnalytic C.J b):
    ∃b':NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (rotatedModelChart hω C).J b':=by
  have hN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero)
  obtain ⟨b',h'⟩:=qc_affine hω0 0
  obtain ⟨b'',h''⟩:=qc_comp h' hC
  exact ⟨b'',by simpa [rotatedModelChart,Function.comp_def] using h''⟩

/-- The intrinsic ray-angle transfer itself changes by the same
root symmetry, not by a chart-dependent error. -/
theorem actual_rotated_model_phase_limit {d n:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(hn:0<n){T:TrackedReturn d hd c n}(C:ModelChart T)
    {ω:ℂ}(hω:ω^(d-1)=1)(hJ:IsHomeomorph C.J)
    {u v:ℂ}(hu:‖u‖=1)
    (hL:Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>]0) (𝓝 v)):
    Tendsto (fun t=>globalPhi d hd (rotatedModelChart hω C).a
      ((rotatedModelChart hω C).J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>]0) (𝓝 (ω*v)):=by
  have hK:littleFill T.L⊆filledJuliaSet d c:=tracked_fill_subset_global hn T
  have hEq:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),
      globalPhi d hd (rotatedModelChart hω C).a
        ((rotatedModelChart hω C).J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))=
      ω*globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change globalPhi d hd (ω*C.a) (ω*C.J (rayPt _ c u t))=ω*globalPhi d hd C.a (C.J (rayPt _ c u t))
    apply actual_globalPhi_model_rotation hd hω C.ha.1
    intro h
    obtain ⟨z,hz,hEq⟩:=C.Img.symm ▸ h
    have hzEq:=hJ.injective hEq
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht (hzEq ▸ hK hz)
  exact (tendsto_const_nhds.mul hL).congr' (hEq.mono fun _ ht=>ht.symm)

end GeneralMultibrot.ActualAKLSRotateHybridChart
