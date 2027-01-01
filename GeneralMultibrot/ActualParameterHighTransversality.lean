/- Genuine simple diagonal intersection at an admissible high ray.
The forward Böttcher chart is locally uniformly Lipschitz in the
spatial coordinate, obtained from the actual chart and Cauchy's estimate. -/
module
public import GeneralMultibrot.ActualParameterDiagonalCount
public import GeneralMultibrot.ActualParameterPulledHighRay
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualParameterDiagonalCount GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.Slod GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualParameterHighTransversality
set_option maxHeartbeats 2000000

theorem actual_globalPhi_lipschitz_local {d:ℕ}(hd:2≤d){c₀ z₀:ℂ}
    (hDom:(c₀,z₀)∈dynamicalDomain d):
    ∃ r>0,∃ B>0,∀c∈ball c₀ r,∀z∈ball z₀ r,∀w∈ball z₀ r,
      ‖globalPhi d hd c z-globalPhi d hd c w‖≤B*‖z-w‖:=by
  let C:=globalChart d hd
  let F:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hg:Continuous (fun p:ℂ × ℂ=>greenPotential d p.1 0):=
    (continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)
  have hO:IsOpen (dynamicalDomain d):=isOpen_lt hg (continuous_greenPotential d hd)
  have hFc:ContinuousAt F (c₀,z₀):=C.phi_cont.continuousAt (hO.mem_nhds hDom)
  let M:=‖F (c₀,z₀)‖+1
  have hM:0<M:=by dsimp[M];positivity
  have hN:∀ᶠ p in 𝓝 (c₀,z₀),p∈dynamicalDomain d ∧ ‖F p‖<M:=by
    have hDomN:∀ᶠ p in 𝓝 (c₀,z₀),p∈dynamicalDomain d:=hO.mem_nhds hDom
    exact hDomN.and (hFc.norm.eventually_lt continuousAt_const (by dsimp[M];linarith))
  obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.1 hN
  let r:=s/3
  have hr:0<r:=by dsimp[r];positivity
  refine ⟨r,hr,M/r,div_pos hM hr,?_⟩
  intro c hc z hz w hw
  have hMem(v:ℂ)(hv:v∈ball z₀ (2*r)):(c,v)∈dynamicalDomain d ∧ ‖F (c,v)‖<M:=by
    apply hS
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_ball.1 hc).trans (by dsimp[r];linarith),(mem_ball.1 hv).trans (by dsimp[r];linarith)⟩
  let G:=fun v:ℂ=>globalPhi d hd c v
  have hG:DifferentiableOn ℂ G (ball z₀ (2*r)):=
    C.holo isOpen_ball (differentiableOn_const c) differentiableOn_id (fun v hv=>(hMem v hv).1)
  have hBound(v:ℂ)(hv:v∈ball z₀ r):‖deriv G v‖≤M/r:=by
    have hSub:closedBall v r⊆ball z₀ (2*r):=by
      intro t ht
      change dist t v≤r at ht
      change dist v z₀<r at hv
      change dist t z₀<2*r
      linarith [dist_triangle t v z₀]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hG.diffContOnCl_ball hSub)
      (fun v hv=>(hMem v (hSub (sphere_subset_closedBall hv))).2.le)
  have hD:∀v∈ball z₀ r,DifferentiableAt ℂ G v:=fun v hv=>
    hG.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hv))
  exact Convex.norm_image_sub_le_of_norm_deriv_le hD hBound (convex_ball z₀ r) hw hz

/-- No tangency to a fixed high dynamical angle is possible for the
actual critical-orbit graph. The proof compares spatial Böttcher
increments through a uniform local Lipschitz estimate. -/
theorem actual_high_ray_diagonal_simple {d k:ℕ}(hd:2≤d){c₀ u:ℂ}
    (hu:‖u‖=1){t:ℝ}(ht:greenPotential d c₀ 0<t)
    {Z:ℂ→ℂ}(hZ:DifferentiableAt ℂ Z c₀)
    (hMove:∀ᶠ c in 𝓝 c₀,greenPotential d c 0<t ∧
      Z c=rayPt (fun p=>globalChi d hd p.1 p.2) c u t)
    (hEq:((criticalIter d c₀)^[k]) c₀=Z c₀):
    deriv (fun c=>((criticalIter d c)^[k]) c-Z c) c₀≠0:=by
  let P:=fun c:ℂ=>((criticalIter d c)^[k]) c
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hZa:Z c₀=rayPt χ c₀ u t:=(Filter.Eventually.self_of_nhds hMove).2
  have hDom:(c₀,Z c₀)∈dynamicalDomain d:=by rw [hZa];exact ray_domain_any (globalChart d hd) hu ht
  have hPos:0<greenPotential d c₀ 0:=by
    by_contra! h
    have h0:=le_antisymm h (greenPotential_nonneg d hd c₀ 0)
    have hG:=ray_green_any (globalChart d hd) hu ht
    rw [←hZa,←hEq,greenPotential_iterate d hd,show greenPotential d c₀ c₀=(d:ℝ)*greenPotential d c₀ 0 from by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c₀ 0,h0,mul_zero,mul_zero] at hG
    linarith
  have hcE:c₀∈(multibrotSet d)ᶜ:=fun hc=>by rw [greenPotential_zero_of_mem hd hc] at hPos;linarith
  have hP:DifferentiableAt ℂ P c₀:=by
    have hEqP:P=fun c:ℂ=>criticalOrbit d c (k+1):=by
      funext c
      change orbitPoint d c c k=orbitPoint d c 0 (k+1)
      rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (show d≠0 by omega),zero_add]
    rw [hEqP]
    exact (differentiable_criticalOrbit d (k+1)).differentiableAt
  let G:=fun c:ℂ=>P c-Z c
  have hG0:G c₀=0:=sub_eq_zero.2 hEq
  change deriv G c₀≠0
  by_contra hn
  have hGd:DifferentiableAt ℂ G c₀:=hP.sub hZ
  have hDer:HasDerivAt G 0 c₀:=by rw [←hn];exact hGd.hasDerivAt
  have hSmall:G =o[𝓝 c₀] fun c=>c-c₀:=by simpa only [hG0,smul_zero,sub_zero] using hDer.isLittleO
  obtain ⟨r,hr,B,hB,hLip⟩:=actual_globalPhi_lipschitz_local hd hDom
  have hPclose:∀ᶠ c in 𝓝 c₀,P c∈ball (Z c₀) r:=by
    apply hP.continuousAt.eventually
    rw [show P c₀=Z c₀ from hEq]
    exact ball_mem_nhds _ hr
  have hZclose:∀ᶠ c in 𝓝 c₀,Z c∈ball (Z c₀) r:=hZ.continuousAt.eventually (ball_mem_nhds _ hr)
  have hExt:∀ᶠ c in 𝓝 c₀,c∈(multibrotSet d)ᶜ:=(isClosed_multibrotSet d).isOpen_compl.mem_nhds hcE
  let H:=fun c:ℂ=>parameterPhi d hd c^(d^k)-(Real.exp t:ℂ)*u
  have hHeq:∀ᶠ c in 𝓝 c₀,H c=globalPhi d hd c (P c)-globalPhi d hd c (Z c):=by
    filter_upwards [hMove,hExt] with c hc hce
    dsimp only [H,P]
    rw [globalPhi_iterate d hd (diagonal_mem_dynamicalDomain hd hce) k,hc.2,ray_phi_any (globalChart d hd) hu hc.1] <;> rfl
  have hH0:H c₀=0:=by rw [Filter.Eventually.self_of_nhds hHeq];exact sub_eq_zero.2 (congrArg (globalPhi d hd c₀) hEq)
  have hHsmall:H =o[𝓝 c₀] fun c=>c-c₀:=by
    rw [isLittleO_iff] at hSmall ⊢
    intro e he
    filter_upwards [hSmall (div_pos he hB),ball_mem_nhds c₀ hr,hPclose,hZclose,hHeq] with c hc hc0 hp hz heq
    rw [heq]
    exact (hLip c hc0 _ hp _ hz).trans (by change B*‖G c‖≤e*‖c-c₀‖; calc
      _ ≤ B*(e/B*‖c-c₀‖):=mul_le_mul_of_nonneg_left hc hB.le
      _ = _:=by field_simp)
  have hHder:HasDerivAt H 0 c₀:=HasDerivAt.of_isLittleO (by simpa only [hH0,smul_zero,sub_zero] using hHsmall)
  have hD:HasDerivAt (parameterPhi d hd) (deriv (parameterPhi d hd) c₀) c₀:=
    ((differentiableOn_parameterPhi d hd).differentiableAt ((isClosed_multibrotSet d).isOpen_compl.mem_nhds hcE)).hasDerivAt
  have hDH:HasDerivAt H ((↑(d^k):ℂ) * (parameterPhi d hd c₀)^(d^k-1)*deriv (parameterPhi d hd) c₀) c₀:=by
    simpa [H,mul_assoc] using (hD.pow (d^k)).sub_const ((Real.exp t:ℂ)*u)
  have hNon:deriv (parameterPhi d hd) c₀≠0:=
    ProperExterior.deriv_ne_zero_of_injOn (isClosed_multibrotSet d).isOpen_compl (differentiableOn_parameterPhi d hd)
      (actual_parameter_chart_bij_and_connected d hd).1.injOn hcE
  have hNZ:parameterPhi d hd c₀≠0:=norm_pos_iff.1 (by rw [norm_parameterPhi d hd hcE];positivity)
  have hNK:(↑(d^k):ℂ)≠0:=by exact_mod_cast (pow_ne_zero k (show d≠0 by omega))
  exact (mul_ne_zero (mul_ne_zero hNK (pow_ne_zero _ hNZ)) hNon) (hDH.unique hHder)

end GeneralMultibrot.ActualParameterHighTransversality
