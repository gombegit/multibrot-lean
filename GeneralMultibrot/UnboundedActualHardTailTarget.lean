/- Uniform hard target placement at signed rotation 0<τ≤Q^(−θ).
All required numerical cutoff conditions are consequences of the true
record q=floor(Q^(θ/2)); root and sibling points are physically distinct. -/
module
public import GeneralMultibrot.UnboundedActualHardTarget
public import GeneralMultibrot.UnboundedPhysicalTailParentWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedParameterChart (T)
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

variable [Deg:CuspDegree]

/-- Actual old root, sibling root and hard target in the genuine physical
closed component chart. Distinctness is literal by the true Jordan chart,
not a formal coincidence in an abstract multiplier sheet. -/
theorem actual_named_hard_tail_target_placement {ε K C₂ B RT ρ l M t:ℝ}{Q₀ Q p k q pBase:ℕ}{a c cBase:ℂ}{Φ:ℂ→ℂ}
    (R:NamedTailParentRecord ε K C₂ B RT ρ l M t Q₀ Q p k pBase a c cBase Φ)
    (hq:2≤q){τ:ℝ}(hτ:0<τ)(hτq:τ<1/(q:ℝ)):
    let ξ:=phaseAngle (τ/((Deg.d-1:ℕ):ℝ))
    let η:=phaseAngle (1/((q:ℝ)*((Deg.d-1:ℕ):ℝ)))
    R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a)∧
    R.F η∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
    R.F ξ∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)∧
    R.F ξ≠R.F 1∧R.F η≠R.F 1∧R.F ξ≠R.F η:=by
  intro ξ η
  have hξ:ξ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (le_of_eq (norm_phaseAngle _))
  have hη:η∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (le_of_eq (norm_phaseAngle _))
  have h1:(1:ℂ)∈closedBall 0 1:=by simp
  have hAnc:R.F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a):=by
    rw [R.hAttach,←R.parComponent]
    have hcF:ContinuousOn R.FPar (closure (ball (0:ℂ) 1)):=by rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact R.hFPar
    have hI:=hcF.image_closure
    have hζ:R.ζ∈closure (ball (0:ℂ) 1):=by rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact mem_closedBall_zero_iff.2 R.hζ.le
    apply closure_mono _ (hI ⟨R.ζ,hζ,rfl⟩)
    rintro z ⟨w,hw,rfl⟩
    rw [R.hEqPar hw]
    exact R.APar.ψ_maps hw
  have hSib:R.F η∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=by rw [←R.hImg];exact ⟨η,hη,rfl⟩
  have hTarget:R.F ξ∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c):=by rw [←R.hImg];exact ⟨ξ,hξ,rfl⟩
  have hd1:1≤((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤Deg.d-1 by have:=Deg.hd;omega)
  have hd0:0<((Deg.d-1:ℕ):ℝ):=by linarith
  have hqR:(2:ℝ)≤q:=by exact_mod_cast hq
  have hq0:0<(q:ℝ):=by linarith
  let u:=τ/((Deg.d-1:ℕ):ℝ)
  let v:=1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))
  have hu:0<u:=by dsimp [u];positivity
  have hv:0<v:=by dsimp [v];positivity
  have huv:u<v:=by dsimp [u,v];rw [show 1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))=(1/(q:ℝ))/((Deg.d-1:ℕ):ℝ) by ring];exact div_lt_div_of_pos_right hτq hd0
  have hv1:v<1:=by dsimp [v];rw [div_lt_iff₀ (by positivity)];nlinarith [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤((Deg.d-1:ℕ):ℝ)-1 by linarith)]
  have hNo {x y:ℝ}(hx:0≤x)(hy:y<1)(hxy:x<y):phaseAngle x≠phaseAngle y:=by
    intro he
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
    have hj0:j<0:=by exact_mod_cast (show (j:ℝ)<0 by linarith)
    have hj1:(-1:ℤ)<j:=by exact_mod_cast (show (-1:ℝ)<(j:ℝ) by linarith)
    omega
  refine ⟨hAnc,hSib,hTarget,?_,?_,?_⟩
  · intro he
    have h:=R.hFInj hξ h1 he
    have h':phaseAngle 0=phaseAngle u:=by simpa [ξ,u,phaseAngle] using h.symm
    exact hNo (by norm_num) (huv.trans hv1) hu h'
  · intro he
    have h:=R.hFInj hη h1 he
    have h':phaseAngle 0=phaseAngle v:=by simpa [η,v,phaseAngle] using h.symm
    exact hNo (by norm_num) hv1 hv h'
  · intro he
    exact hNo hu.le hv1 huv (R.hFInj hξ hη he)

end GeneralMultibrot.ActualSibling21
