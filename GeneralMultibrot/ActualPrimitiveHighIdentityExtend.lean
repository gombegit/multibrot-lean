/- The affine zero-twist comparison supplies literal identity
on a sufficiently high exterior open subset. The actual high
domain of the moving projector is connected (Böttcher round
exterior), so its holomorphic quotient is identity throughout
the whole declared positive-height exterior. -/
module
public import GeneralMultibrot.ActualPrimitiveZeroTwistProductHighIdentity
public import GeneralMultibrot.DynamicalBoettcherGlobal
public import GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityExteriorNormalization (globalChi_holomorphic)
namespace GeneralMultibrot.ActualPrimitiveHighIdentityExtend
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_high_quotient_identity_extend
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{L:ℂ→ℂ}{s ell:ℝ}(hs:0<s)(hse:Real.exp s<ell)
    (hL:DifferentiableOn ℂ L (H '' {z:ℂ|s<greenPotential d y z}))
    (hHigh:∀z∉filledJuliaSet d y,ell<‖globalPhi d hd y z‖→L (H z)=H z):
    ∀z,s<greenPotential d y z→L (H z)=H z:=by
  let U:={z:ℂ|s<greenPotential d y z}
  let W:=H ''U
  have hGc:Continuous (greenPotential d y):=
    by
      have pair : Continuous (fun z:ℂ=>(y,z)) := continuous_const.prodMk continuous_id
      have h := (continuous_greenPotential d hd).comp pair
      exact h
  have hUo:IsOpen U:=isOpen_lt (continuous_const (y:=s)) hGc
  have hWo:IsOpen W:=H.isOpenMap U hUo
  have h1:1<Real.exp s:=Real.one_lt_exp_iff.mpr hs
  have hUconn:IsPreconnected U:=
    ActualAKLSNormalizedPolynomialLift.actual_green_high_preconnected hd hy hs.le
  have hWconn:IsPreconnected W:=hUconn.image H H.continuous.continuousOn
  let Uhigh:={z:ℂ|Real.log ell<greenPotential d y z}
  have hell:1<ell:=h1.trans hse
  have hsEll:s<Real.log ell:=by
    apply Real.exp_lt_exp.mp
    rwa[Real.exp_log (zero_lt_one.trans hell)]
  have hSub:Uhigh⊆U:=fun _ hz=>hsEll.trans hz
  have hHighOpen:IsOpen (H ''Uhigh):=H.isOpenMap Uhigh (isOpen_lt (continuous_const (y:=Real.log ell)) hGc)
  have hEqHigh:EqOn L id (H ''Uhigh):=by
    rintro _ ⟨z,hz,rfl⟩
    have hzpos : 0 < greenPotential d y z := hs.trans (hSub hz)
    have hZ : z ∉ filledJuliaSet d y := by
      intro hm
      exact (ne_of_gt hzpos) (greenPotential_zero_of_mem_filled hd hm)
    have hDom : (y,z) ∈ dynamicalDomain d := by
      change greenPotential d y 0 < greenPotential d y z
      rw [greenPotential_zero_of_mem hd hy]
      exact hzpos
    apply hHigh z hZ
    have hNorm : ‖globalPhi d hd y z‖ = Real.exp (greenPotential d y z) :=
      (globalChart d hd).phi_norm (y,z) hDom
    rw [hNorm]
    exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans hell)).1 hz
  let w:ℂ:=((ell+1:ℝ):ℂ)
  have hw:ell<‖w‖:=by
    dsimp[w]
    rw[Complex.norm_real,Real.norm_of_nonneg (add_nonneg (zero_le_one.trans hell.le) zero_le_one)]
    exact lt_add_one _
  let z:=globalChi d hd y w
  have hzUhigh:z∈Uhigh:=by
    have hR:(y,w)∈dynamicalRound d:=by
      change Real.exp (greenPotential d y 0)<‖w‖
      rw [greenPotential_zero_of_mem hd hy,Real.exp_zero]
      exact hell.trans hw
    have hD:=(globalChart d hd).chi_maps (y,w) hR
    have he:‖globalPhi d hd y z‖=Real.exp (greenPotential d y z):=
      (globalChart d hd).phi_norm (y,z) hD
    rw[show globalPhi d hd y z=w from (globalChart d hd).phi_chi (y,w) hR] at he
    exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans hell)).2 (hw.trans_eq he)
  have hzW:H z∈W:=mem_image_of_mem H (hSub hzUhigh)
  have hLocal:L=ᶠ[𝓝 (H z)]id:=
    Filter.eventually_of_mem (hHighOpen.mem_nhds (mem_image_of_mem H hzUhigh)) (fun _ h=>hEqHigh h)
  have hAll:EqOn L id W:=(hL.analyticOnNhd hWo).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_id hWconn hzW hLocal
  exact fun z hz=>hAll (mem_image_of_mem H hz)
end GeneralMultibrot.ActualPrimitiveHighIdentityExtend
