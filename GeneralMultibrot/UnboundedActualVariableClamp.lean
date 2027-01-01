/- Canonical parameter-component clamp at the actual available
capture radius, including mixed m-fold return. The q-relative
diameter follows from the true loop-bound witness, not from a
prior hypothetical copy diameter. -/
module
public import GeneralMultibrot.UnboundedCanonicalClampedCopy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedQuantitative GeneralMultibrot.UnboundedCanonicalMarkedMatch
open GeneralMultibrot.WholeCopy GeneralMultibrot.UnboundedPLYLoopWitness
namespace GeneralMultibrot.UnboundedActualVariableClamp
set_option maxHeartbeats 1600000

theorem actual_canonical_copy_variable_clamp {d p Q m:ℕ}(hd:2≤d)(hQ:0<Q){a:ℤ}
    {N:Set ℂ}(hN:IsCompact N)(hConn:IsPreconnected N){r ξ:ℂ}(hr:r∈N)
    (hξ:ξ=exp (2*π*I*(a/Q)))
    {Y P:ℂ→ℂ}(hY:ContinuousOn Y N)
    (hYr:cycleMultiplier d r (Y r) p=ξ)
    (hYP:∀x∈N,ExactPeriodicPoint d x (Y x) p)
    (hNe:∀x∈N,cycleMultiplier d x (Y x) p≠1)
    (hMatch:BranchMatch d p P Y r)
    {ρ t s M ℓ:ℝ}(hρ:0<ρ)(hρt:ρ<t)(hs:0≤s)(hM:0≤M)(hℓ:0≤ℓ)
    (hP:AnalyticOnNhd ℂ P (ball ξ t))
    (hDer:∀w∈closedBall ξ t,‖deriv P w‖≤M*s)
    (hSmall:PLYconstant d*(m:ℝ)*(1+ℓ)/Q≤1)
    (hMargin:2*PLYconstant d*(m:ℝ)*(1+ℓ)/Q<ρ)
    (hLoops:∀x∈connectedComponentIn {c∈N|‖cycleMultiplier d c (Y c) p-ξ‖≤ρ} r,x≠r→
      ∃n:ℕ,ActualLoopWitness d hd n m Q a x (cycleMultiplier d x (Y x) p) ℓ):
    (∀x∈N,P (cycleMultiplier d x (Y x) p)=x)∧
    ∀x∈N,∀y∈N,‖x-y‖≤4*M*s*PLYconstant d*(m:ℝ)*(1+ℓ)/Q:=by
  let C:=PLYconstant d
  have hC:0≤C:=PLYconstant_nonneg hd
  have hQ0:0<(Q:ℝ):=by exact_mod_cast hQ
  let σ:=2*C*(m:ℝ)*(1+ℓ)/Q
  have hσ:0≤σ:=by dsimp[σ];positivity
  have hσρ:σ<ρ:=hMargin
  let μ:=fun c=>cycleMultiplier d c (Y c) p
  let u:=fun c=>‖μ c-ξ‖
  have hu:ContinuousOn u N:=((continuous_cycleMultiplier_joint d p).continuousOn.comp
    (continuousOn_id.prodMk hY) (fun _ _=>mem_univ _)|>.sub continuousOn_const).norm
  have hu0:u r=0:=by unfold u μ;rw [hYr,sub_self,norm_zero]
  let X:=connectedComponentIn {c∈N|u c≤ρ} r
  have hrX:r∈X:=mem_connectedComponentIn ⟨hr,by rw [hu0];exact hρ.le⟩
  have hXN:X⊆N:=fun _ hx=>(connectedComponentIn_subset _ _ hx).1
  have hMap:∀x∈X,μ x∈ball ξ t:=fun x hx=>mem_ball_iff_norm.2 ((connectedComponentIn_subset _ _ hx).2.trans_lt hρt)
  have hBranch:=branch_identity_on_connected isPreconnected_connectedComponentIn (hY.mono hXN)
    (fun x hx=>hYP x (hXN hx)) (fun x hx=>hNe x (hXN hx)) isOpen_ball hP hMap hrX hMatch
  have hPC:∀x∈X,P (μ x)=x:=by
    intro x hx
    obtain ⟨γ,_,hγ0,_,hInv⟩:=hBranch x hx
    have hh:=hInv.self_of_nhds
    change P (cycleMultiplier d x (γ x) p)=x at hh
    rw [hγ0] at hh;exact hh
  have hImprove:∀x∈X,u x≤σ:=by
    intro x hx
    by_cases h:x=r
    · rw [h,hu0];exact hσ
    obtain ⟨n,hLoop⟩:=hLoops x hx h
    have hPly:=hLoop.bound
    rw [←hξ] at hPly
    have hPos:0≤C*(m:ℝ)*(1+ℓ)/Q:=by positivity
    have hI:=exp_displacement_le hPos hSmall hPly
    convert hI using 1 <;> dsimp [σ] <;> ring
  have hNo:∀x∈X,u x≠ρ:=fun x hx=>(hImprove x hx |>.trans_lt hσρ).ne
  obtain ⟨_,hEqX⟩:=lt_of_component hN hConn hu hr (by rw [hu0];exact hρ.le) hNo
  have hNX:N⊆X:=by intro x hx;change x∈connectedComponentIn {c∈N|u c≤ρ} r;rw [hEqX];exact hx
  have hPCN:∀x∈N,P (μ x)=x:=fun x hx=>hPC x (hNX hx)
  have hσt:σ<t:=hσρ.trans hρt
  refine ⟨hPCN,?_⟩
  intro x hx y hy
  have hMx:μ x∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove x (hNX hx))
  have hMy:μ y∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove y (hNX hy))
  have hXY:‖P (μ x)-P (μ y)‖≤(M*s)*‖μ x-μ y‖:=
    (convex_closedBall ξ σ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hP w (closedBall_subset_ball hσt hw)).differentiableAt)
      (fun w hw=>hDer w (closedBall_subset_closedBall hσt.le hw)) hMy hMx
  rw [hPCN x hx,hPCN y hy] at hXY
  have hDist:‖μ x-μ y‖≤2*σ:=by
    have h:=norm_sub_le (μ x-ξ) (μ y-ξ)
    rw [show μ x-ξ-(μ y-ξ)=μ x-μ y by ring] at h
    linarith [mem_closedBall_iff_norm.1 hMx,mem_closedBall_iff_norm.1 hMy]
  calc
    _≤M*s*‖μ x-μ y‖:=hXY
    _≤M*s*(2*σ):=mul_le_mul_of_nonneg_left hDist (by positivity)
    _=_:=by dsimp[σ,C];ring
end GeneralMultibrot.UnboundedActualVariableClamp
