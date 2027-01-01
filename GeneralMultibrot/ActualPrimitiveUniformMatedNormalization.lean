/- Uniform critical-anchor and d-jet normalization in the same actual
moving-reference family. The common parameter ball follows from a
mixed-filter limit, then all returns are normalized analytically there,
not via independently shrinking balls per label. SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
public import GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
open GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveUniformMatedNormalization
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_uniform_mated_normalization
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    {q₀:E}{d:ℕ}(hd:2≤d){a:ℕ→ℂ}{a₀:ℂ}(ha:Tendsto a atTop (𝓝 a₀))
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (hHi:∀z,Joint (fun j=>⇑((H j).symm)) H₀.symm z)
    (hH0:H₀ 0=0)
    {D:(ℕ×E)→ℂ≃ₜℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    {P:Set E}(hP:IsOpen P)(hq₀:q₀∈P)
    {U W Wplus:Set ℂ}(hU:IsOpen U)(hU0:(0:ℂ)∈U)
    (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hW0:(0:ℂ)∈W)
    (hWplus:IsOpen Wplus)(hWW:closure W⊆Wplus)(hWplusK:IsCompact (closure Wplus))
    (hWU:closure Wplus⊆U)
    (hJoint:∀ᶠ j in atTop,AnalyticOnNhd ℂ
      (fun q:E × ℂ=>D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))) (P×ˢU))
    (hBase:DifferentiableOn ℂ (conjugateIter d a₀ H₀) U)
    (hBaseJet:iteratedDeriv d (conjugateIter d a₀ H₀) 0=(d.factorial:ℂ)):
    let F(j:ℕ)(q:E × ℂ):ℂ:=D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))
    let A(i:ℕ×E):ℂ:=D i (H i.1 0)
    let jet(i:ℕ×E):ℂ:=iteratedDeriv d (fun z=>F i.1 (i.2,z)) (A i)/(d.factorial:ℂ)
    let u(i:ℕ×E):ℂ:=actualJetScale d (jet i)
    Tendsto A (atTop×ˢ𝓝 q₀) (𝓝 0)∧Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1)∧
      ∃r>0,ball q₀ r⊆P∧∀ᶠ j in atTop,
        AnalyticOnNhd ℂ (fun p=>A (j,p)) (ball q₀ r)∧
        AnalyticOnNhd ℂ (fun p=>u (j,p)) (ball q₀ r)∧
        (∀p∈ball q₀ r,u (j,p)≠0)∧
        (∀p∈ball q₀ r,‖u (j,p)‖≤2∧‖A (j,p)‖≤1∧
          ∀z∈closure Wplus,A (j,p)+(u (j,p))⁻¹*z∈U)∧
        ∃g:E→Tan d W,DifferentiableOn ℂ g (ball q₀ r)∧
        ∀p∈ball q₀ r,∀z∈closure W,
          fn (g p) z=normalizedReturn (F j) (fun q=>A (j,q)) (fun q=>u (j,q)) (p,z):=by
  dsimp only
  let l:Filter (ℕ×E):=atTop×ˢ𝓝 q₀
  let F(j:ℕ)(q:E × ℂ):ℂ:=D (j,q.1) (conjugateIter d (a j) (H j) ((D (j,q.1)).symm q.2))
  let A(i:ℕ×E):ℂ:=D i (H i.1 0)
  let Q:=conjugateIter d a₀ H₀
  let jet(i:ℕ×E):ℂ:=iteratedDeriv d (fun z=>F i.1 (i.2,z)) (A i)/(d.factorial:ℂ)
  let u(i:ℕ×E):ℂ:=actualJetScale d (jet i)
  have hMA:Tendsto (fun i:ℕ×E=>H i.1 0) l (𝓝 0):=by
    conv_rhs => rw[←hH0]
    exact ((hH 0).pt).comp tendsto_fst
  have hALim:Tendsto A l (𝓝 0):=(actual_near_identity_apply_filter hD hMA).1
  have hHol:∀ᶠ i in l,DifferentiableOn ℂ ((D i)∘conjugateIter d (a i.1) (H i.1)∘(D i).symm) U:=by
    filter_upwards[tendsto_fst.eventually hJoint,tendsto_snd.eventually (hP.mem_nhds hq₀)] with i hi hp
    intro z hz
    exact ((hi (i.2,z) ⟨hp,hz⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  have hDJet:=actual_joint_mated_return_jet_limit ha hH hHi hD hU hHol d
  have hQan:∀k:ℕ,AnalyticOnNhd ℂ (iteratedDeriv k Q) U:=by
    intro k;induction k with
    |zero=>simpa using hBase.analyticOnNhd hU
    |succ k ih=>simpa only[iteratedDeriv_succ] using ih.deriv
  have hJlim:Tendsto jet l (𝓝 1):=by
    have hNear:Tendsto A l (𝓝[U] 0):=by rwa[hU.nhdsWithin_eq hU0]
    have hVal:=hDJet.tendsto_comp ((hQan d 0 hU0).continuousAt.continuousWithinAt) hU0 hNear
    have he:=hVal.div_const (d.factorial:ℂ)
    simp only [hBaseJet,div_self (show (d.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero d)] at he
    exact he
  have hULim:Tendsto u l (𝓝 1):=by
    have h:=((actual_jetScale_analytic hd 1 Complex.one_mem_slitPlane).continuousAt.tendsto.comp hJlim)
    rw [actual_jetScale_one] at h
    exact h
  obtain ⟨ρ,hρ,hρU⟩:=Metric.mem_nhds_iff.1 (hU.mem_nhds hU0)
  let C:=closedBall (0:ℂ) (ρ/2)
  have hC:IsCompact C:=isCompact_closedBall _ _
  have hCU:C⊆U:=fun z hz=>hρU (mem_ball.2 ((mem_closedBall.1 hz).trans_lt (half_lt_self hρ)))
  have hAcap:∀ᶠ i in l,A i∈C:=hALim.eventually_mem
    (closedBall_mem_nhds _ (half_pos hρ))
  have hJetSlit:∀ᶠ i in l,jet i∈Complex.slitPlane:=hJlim.eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hTube:∀ᶠ i in l,∀z∈closure Wplus,A i+(u i)⁻¹*z∈U:=by
    apply GeneralMultibrot.eventually_forall_on_compact hWplusK
    intro z hz
    have hArg:Tendsto (fun q:(ℕ×E) × ℂ=>A q.1+(u q.1)⁻¹*q.2) (l×ˢ𝓝 z) (𝓝 z):=by
      have hfst:Tendsto Prod.fst (l×ˢ𝓝 z) l:=tendsto_fst
      have h1:=hALim.comp hfst
      have h2:=((hULim.comp hfst).inv₀ (one_ne_zero: (1:ℂ)≠0)).mul (show Tendsto Prod.snd (l×ˢ𝓝 z) (𝓝 z) from tendsto_snd)
      simpa only [inv_one,one_mul,zero_add,comp_apply,Function.comp_def] using h1.add h2
    exact hArg.eventually_mem (hU.mem_nhds (hWU hz))
  have hSize:∀ᶠ i in l,‖u i‖≤2∧‖A i‖≤1:=by
    filter_upwards[hULim.eventually_mem (ball_mem_nhds (1:ℂ) one_pos),
      hALim.eventually_mem (ball_mem_nhds (0:ℂ) one_pos)] with i hu ha
    have hu':‖u i-1‖<1:=by simpa[dist_eq_norm] using mem_ball.1 hu
    have ha':‖A i‖<1:=mem_ball_zero_iff.1 ha
    exact ⟨by linarith[norm_sub_norm_le (u i) (1:ℂ),norm_one (α:=ℂ)],ha'.le⟩
  obtain ⟨js,hjs,qs,hqs,hBoth⟩:=eventually_prod_iff.1 (hAcap.and (hJetSlit.and (hTube.and hSize)))
  obtain ⟨r,hr,hrQ⟩:=Metric.mem_nhds_iff.1 (hqs.and (hP.mem_nhds hq₀))
  have hrP:ball q₀ r⊆P:=fun p hp=>(hrQ hp).2
  refine ⟨hALim,hULim,r,hr,hrP,?_⟩
  filter_upwards[hjs,hJoint] with j hj hjAn
  have hN:=actual_common_ball_tan_normalize hd (a j) (H j) (fun p=>D (j,p))
    isOpen_ball hU hC hCU hW hWb hW0 hWplus hWW
      (hjAn.mono (prod_mono hrP subset_rfl))
      (fun p hp=>(hBoth hj (hrQ hp).1).1)
      (fun p hp=>(hBoth hj (hrQ hp).1).2.1)
      (fun p hp z hz=> (hBoth hj (hrQ hp).1).2.2.1 z (subset_closure hz))
  obtain ⟨hAA,hUA,hUn,g,hg,hEq⟩:=hN
  refine ⟨hAA,hUA,hUn,?_,g,hg,hEq⟩
  intro p hp
  have he:=hBoth hj (hrQ hp).1
  exact ⟨he.2.2.2.1,he.2.2.2.2,he.2.2.1⟩
end GeneralMultibrot.ActualPrimitiveUniformMatedNormalization
