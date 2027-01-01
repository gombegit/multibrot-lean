/- Periodicity of the actual Full portrait follows from its verified
ray dynamics and period, not from a separate choice of angle labels. -/
module
public import GeneralMultibrot.UnboundedPhysicalDisksUnique
public import GeneralMultibrot.ActualMovingDepthFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot
open UnboundedNearRoot.Cyc (diskRad sJ)
open ParamRays (Full dp dp_re dp_mul)
open ActualDynamicalRayOrder ActualDynamicalBoettcher ActualLogRayDepth ActualMovingDepthFamily
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1900000

lemma exp_dp_phase (θ t:ℝ):Complex.exp (dp θ t)=(Real.exp ((Deg.d:ℝ)^(-t)):ℂ)*phaseAngle θ:=by
  unfold dp phaseAngle
  rw [Complex.exp_add,←Complex.ofReal_exp]
  congr 2 <;> push_cast <;> ring

lemma equal_depth_ray_phase {c:ℂ}(hc:c∈multibrotSet Deg.d) {θ φ t:ℝ}
    (h:logRay Deg.d Deg.hd c (dp θ t)=logRay Deg.d Deg.hd c (dp φ t)):
    phaseAngle θ=phaseAngle φ:=by
  have hg:=greenPotential_zero_of_mem Deg.hd hc
  have hD:0<(Deg.d:ℝ):=Nat.cast_pos.2 (by have:=Deg.hd;omega)
  have h1:greenPotential Deg.d c 0<(dp θ t).re:=by rw [hg,dp_re];positivity
  have h2:greenPotential Deg.d c 0<(dp φ t).re:=by rw [hg,dp_re];positivity
  have he:=congrArg (globalPhi Deg.d Deg.hd c) h
  rw [logRay_coordinate Deg.hd h1,logRay_coordinate Deg.hd h2,exp_dp_phase,exp_dp_phase] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') he

theorem actual_full_portrait_period (X:Full C Λ){c:ℂ}
    (A:HyperbolicMultiplierChart Deg.d X.n c)
    (hRad:∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))
    (hRay:∀ i t ζ,X.R.diskPt i t ζ=logRay Deg.d Deg.hd (A.ψ ζ) (dp (X.θ i) t)):
    ∀ i,(phaseAngle (X.θ i))^(Deg.d^X.n)=phaseAngle (X.θ i) := by
  obtain ⟨J₀,hJ₀,hCap⟩:=large_real_cap (Deg:=Deg) Λ
  let J:=J₀
  have hJ:0<J:=by dsimp [J];linarith
  have hs:(sJ J).re<Λ:=hCap J le_rfl
  let a:=A.ψ (diskRad J)
  have ha:a∈multibrotSet Deg.d:=
    attracting_mem_multibrotSet Deg.hd (connectedComponentIn_subset _ _ (A.ψ_maps (diskRad_mem_pos hJ)))
  have hcJ:X.Y.c (sJ J)=a:=by
    rw [X.Y.c_eq _ hs,(Cyc.one_add_exp_sJ hJ).1,hRad J hJ hs]
  have hR(i:ℤ)(t:ℝ):X.R.pt i t (1+exp (sJ J))=logRay Deg.d Deg.hd a (dp (X.θ i) t):=by
    rw [(Cyc.one_add_exp_sJ hJ).1,←X.R.disk_radial i t J hJ hs,hRay]
  have hStep(i:ℤ):phaseAngle (X.θ (i+1))=phaseAngle (X.θ i)^Deg.d:=by
    have he:=X.R.dyn i 1 (sJ J) hs (Cyc.one_add_exp_sJ hJ).2
    rw [hcJ,hR,hR] at he
    have h0:greenPotential Deg.d a 0<(dp (X.θ i) 1).re:=by
      rw [greenPotential_zero_of_mem Deg.hd ha,dp_re]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (by have:=Deg.hd;omega)) _
    have hIter:=logRay_iterate Deg.hd h0 1
    simp only [Function.iterate_one,pow_one] at hIter
    have hdp:=dp_mul (X.θ i) 1 1
    simp only [pow_one,Nat.cast_one,sub_self] at hdp
    rw [sub_self] at he
    change criticalIter Deg.d a (logRay Deg.d Deg.hd a (dp (X.θ i) 1))=logRay Deg.d Deg.hd a (dp (X.θ (i+1)) 0) at he
    rw [hIter,hdp] at he
    rw [←phaseAngle_pow]
    exact equal_depth_ray_phase ha he.symm
  have hPer(i:ℤ):phaseAngle (X.θ (i+X.n))=phaseAngle (X.θ i):=by
    have he:=congrFun (congrFun (X.R.per i) (0:ℝ)) (1+exp (sJ J))
    rw [hR,hR] at he
    exact equal_depth_ray_phase ha he
  have hInd (i:ℤ)(m:ℕ):phaseAngle (X.θ (i+m))=phaseAngle (X.θ i)^(Deg.d^m):=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [Nat.cast_succ,←add_assoc,hStep,ih,←pow_mul,←pow_succ]
  intro i
  exact (hInd i X.n).symm.trans (hPer i)
end GeneralMultibrot.ActualSibling19
