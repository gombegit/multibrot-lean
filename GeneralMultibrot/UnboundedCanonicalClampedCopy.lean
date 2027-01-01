/- Ordinary record-copy shrinkage from the genuine selected older
divider, not an arbitrary preimage of a ramified inverse. Continuous
actual marked multiplier on the copy clamped at Q^-1/4/2; local chart
identity propagates along the tested root component. -/
module
public import GeneralMultibrot.UnboundedCanonicalMarkedMatch
public import GeneralMultibrot.UnboundedOrdinaryExponentBudget
public import GeneralMultibrot.WholeCopy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.UnboundedQuantitative GeneralMultibrot.UnboundedOrdinaryExponentBudget
open GeneralMultibrot.UnboundedCanonicalMarkedMatch GeneralMultibrot.WholeCopy
open GeneralMultibrot.UnboundedPLYLoopWitness
namespace GeneralMultibrot.UnboundedCanonicalClampedCopy
set_option maxHeartbeats 1800000

theorem actual_canonical_copy_nine_tenths {d:ℕ}(hd:2≤d){Cs t:ℝ}(hCs:1≤Cs)(ht:0<t):
    let A:=1+max ((2:ℝ)^Cs) ((d:ℝ)^Cs)
    ∃ Q₀:ℕ,1≤Q₀∧∀Q:ℕ,Q₀≤Q→∀a:ℤ,∀p:ℕ,∀N:Set ℂ,IsCompact N→IsPreconnected N→
      ∀P Y:ℂ→ℂ,ContinuousOn Y N→∀r∈N,∀ξ:ℂ,ξ=exp (2*π*I*(a/Q))→
      cycleMultiplier d r (Y r) p=ξ→
      (∀c∈N,ExactPeriodicPoint d c (Y c) p)→
      (∀c∈N,cycleMultiplier d c (Y c) p≠1)→
      BranchMatch d p P Y r→
      ∀s M:ℝ,0≤s→0≤M→AnalyticOnNhd ℂ P (ball ξ t)→
      (∀w∈closedBall ξ t,‖deriv P w‖≤M*s)→
      (∀c∈connectedComponentIn {c∈N|‖cycleMultiplier d c (Y c) p-ξ‖≤(Q:ℝ)^(-(1/4:ℝ))/2} r,c≠r→
        ∃n m:ℕ,∃ℓ:ℝ,
          ((m=1∧ℓ≤2^Cs*(Q:ℝ)^(1/10:ℝ))∨
            ((m:ℝ)≤(Q:ℝ)^(1/(30*Cs^2))∧ℓ≤(d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs))))∧
          ActualLoopWitness d hd n m Q a c (cycleMultiplier d c (Y c) p) ℓ)→
      (∀c∈N,P (cycleMultiplier d c (Y c) p)=c)∧
      N⊆P '' closedBall ξ (2*PLYconstant d*(1+A)*(Q:ℝ)^(-(9/10:ℝ)))∧
      (∀x∈N,∀y∈N,‖x-y‖≤4*M*s*PLYconstant d*(1+A)*(Q:ℝ)^(-(9/10:ℝ))):=by
  intro A
  let C:=PLYconstant d
  have hC:0≤C:=PLYconstant_nonneg hd
  have hA:0≤A:=by dsimp [A];have hh:=Real.rpow_nonneg (by norm_num:0≤(2:ℝ)) Cs;linarith [le_max_left ((2:ℝ)^Cs) ((d:ℝ)^Cs)]
  obtain ⟨N₁,hN₁⟩:=eventual_rpow_strict_comparison (K:=C*(1+A)) (α:=0) (β:=9/10) (by norm_num)
  obtain ⟨N₂,hN₂⟩:=eventual_rpow_strict_comparison (K:=4*C*(1+A)) (α:=1/4) (β:=9/10) (by norm_num)
  obtain ⟨N₃,hN₃⟩:=eventual_rpow_strict_comparison (K:=1/t) (α:=0) (β:=1/4) (by norm_num)
  let Q₀:=max 1 (max N₁ (max N₂ N₃))
  refine ⟨Q₀,le_max_left _ _,?_⟩
  intro Q hQ a p N hN hConn P Y hY r hr ξ hξ hRootμ hPer hNe hRoot s M hs hM hP hDer hLoops
  have hQ1:1≤Q:=(le_max_left 1 _).trans hQ
  have hQR:1≤(Q:ℝ):=by exact_mod_cast hQ1
  have hQ0:0<(Q:ℝ):=by linarith
  have hQ₁:N₁≤Q:=(le_max_left N₁ _).trans ((le_max_right 1 _).trans hQ)
  have hQ₂:N₂≤Q:=(le_max_left N₂ _).trans ((le_max_right N₁ _).trans ((le_max_right 1 _).trans hQ))
  have hQ₃:N₃≤Q:=(le_max_right N₂ _).trans ((le_max_right N₁ _).trans ((le_max_right 1 _).trans hQ))
  let ρ:=(Q:ℝ)^(-(1/4:ℝ))/2
  let σ:=2*C*(1+A)*(Q:ℝ)^(-(9/10:ℝ))
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hσ:0≤σ:=by dsimp [σ];positivity
  have hσρ:σ<ρ:=by
    have h:=hN₂ Q hQ₂;dsimp [σ,ρ];linarith
  have hρt:ρ<t:=by
    have h:=hN₃ Q hQ₃
    simp only [neg_zero,Real.rpow_zero,one_div,mul_comm t⁻¹ _] at h
    have hh:(Q:ℝ)^(-(1/4:ℝ))<t:=by
      have he:((Q:ℝ)^(-(1/4:ℝ)))/t<1:=by rw [div_eq_mul_inv];simpa only [one_div] using h
      simpa using (div_lt_iff₀ ht).1 he
    dsimp [ρ];linarith
  have hSmall:C*(1+A)*(Q:ℝ)^((0:ℝ)+1/10-1)≤1:=by
    have h:=hN₁ Q hQ₁
    simp only [neg_zero,Real.rpow_zero] at h
    rw [show (0:ℝ)+1/10-1=-(9/10:ℝ) by ring]
    exact h.le
  let μ:=fun c=>cycleMultiplier d c (Y c) p
  let u:=fun c=>‖μ c-ξ‖
  have hu:ContinuousOn u N:=((continuous_cycleMultiplier_joint d p).continuousOn.comp (continuousOn_id.prodMk hY) (fun _ _=>mem_univ _)|>.sub continuousOn_const).norm
  have hu0:u r=0:=by unfold u μ;rw [hRootμ,sub_self,norm_zero]
  let K: Set ℂ:= {c∈N|u c≤ρ}
  let V:=connectedComponentIn K r
  have hrK:r∈K:=⟨hr,by rw [hu0];exact hρ.le⟩
  have hV:V⊆K:=connectedComponentIn_subset _ _
  have hVN:V⊆N:=fun _ hc=>(hV hc).1
  have hMap:∀c∈V,μ c∈ball ξ t:=fun c hc=>mem_ball_iff_norm.2 ((hV hc).2.trans_lt hρt)
  have hBranch:=branch_identity_on_connected isPreconnected_connectedComponentIn (hY.mono hVN)
    (fun c hc=>hPer c (hVN hc)) (fun c hc=>hNe c (hVN hc)) isOpen_ball hP hMap (mem_connectedComponentIn hrK) hRoot
  have hPC:∀c∈V,P (μ c)=c:=by
    intro c hc
    obtain ⟨γ,_,hγ0,_,hInv⟩:=hBranch c hc
    have hI:=hInv.self_of_nhds
    change P (cycleMultiplier d c (γ c) p)=c at hI
    rw [hγ0] at hI
    exact hI
  have hImprove:∀c∈V,u c≤σ:=by
    intro c hc
    by_cases he:c=r
    · rw [he,hu0];exact hσ
    obtain ⟨n,m,ℓ,hCases,hW⟩:=hLoops c hc he
    have hBudget:=actual_ordinary_loop_budget hd hCs hQ1 hCases
    have hPly:=hW.bound
    rw [←hξ] at hPly
    let ℓ':ℝ:=(m:ℝ)*(1+ℓ)-1
    have hL:ℓ'≤A*(Q:ℝ)^(1/10:ℝ):=by dsimp [ℓ',A];linarith
    have hPly':u c≤Real.exp (C*1*(1+ℓ')/Q)-1:=by
      convert hPly using 1 <;> dsimp [u,μ,C,ℓ'] <;> ring
    have hI:=ply_record_displacement hQR hC hA (show 0≤(1/10:ℝ) by norm_num)
      (show 0≤(1:ℝ) by norm_num) (by simp: (1:ℝ)≤(Q:ℝ)^(0:ℝ)) hL hSmall hPly'
    change u c≤σ
    convert hI using 1 <;> dsimp [σ] <;> norm_num <;> ring
  have hNo:∀c∈V,u c≠ρ:=fun c hc=>(hImprove c hc |>.trans_lt hσρ).ne
  obtain ⟨hInside,hEqV⟩:=lt_of_component hN hConn hu hr (by rw [hu0];exact hρ.le) hNo
  have hNV:N⊆V:=by intro c hc;change c∈connectedComponentIn {c∈N|u c≤ρ} r;rw [hEqV];exact hc
  have hAll:∀c∈N,P (μ c)=c:=fun c hc=>hPC c (hNV hc)
  have hSub:N⊆P '' closedBall ξ σ:=by
    intro c hc
    refine ⟨μ c,mem_closedBall_iff_norm.2 (hImprove c (hNV hc)),hAll c hc⟩
  refine ⟨hAll,hSub,?_⟩
  intro x hx y hy
  have hMx:μ x∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove x (hNV hx))
  have hMy:μ y∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove y (hNV hy))
  have hσt:σ<t:=hσρ.trans hρt
  have hX:‖P (μ x)-P ξ‖≤(M*s)*‖μ x-ξ‖:=(convex_closedBall ξ σ).norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>(hP w (closedBall_subset_ball hσt hw)).differentiableAt)
    (fun w hw=>hDer w (closedBall_subset_closedBall hσt.le hw)) (mem_closedBall_self hσ) hMx
  have hY':‖P (μ y)-P ξ‖≤(M*s)*‖μ y-ξ‖:=(convex_closedBall ξ σ).norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>(hP w (closedBall_subset_ball hσt hw)).differentiableAt)
    (fun w hw=>hDer w (closedBall_subset_closedBall hσt.le hw)) (mem_closedBall_self hσ) hMy
  rw [hAll x hx] at hX
  rw [hAll y hy] at hY'
  have hxy:=norm_sub_le (x-P ξ) (y-P ξ)
  rw [show x-P ξ-(y-P ξ)=x-y by ring] at hxy
  calc
    ‖x-y‖≤‖x-P ξ‖+‖y-P ξ‖:=hxy
    _≤(M*s)*‖μ x-ξ‖+(M*s)*‖μ y-ξ‖:=add_le_add hX hY'
    _≤(M*s)*σ+(M*s)*σ:=add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hMx) (by positivity))
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hMy) (by positivity))
    _=_:=by dsimp [σ,C];ring

end GeneralMultibrot.UnboundedCanonicalClampedCopy
