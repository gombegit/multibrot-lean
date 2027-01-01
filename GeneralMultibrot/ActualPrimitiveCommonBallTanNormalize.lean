/- Normalize actual return on a fixed parameter ball using the literal
critical point and one common analytic root branch at d-jet 1. No
label-dependent shrinking in the normalization theorem. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveActualAnchorCommonBall
public import GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
public import GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
open GeneralMultibrot.ActualPrimitiveActualAnchorCommonBall
open GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveNormalizedTanFamily
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

def actualJetScale (d:ℕ)(w:ℂ):ℂ:=Complex.exp (Complex.log w/((d-1:ℕ):ℂ))

theorem actual_jetScale_analytic {d:ℕ}(hd:2≤d):
    AnalyticOnNhd ℂ (actualJetScale d) Complex.slitPlane:=by
  intro w hw
  exact analyticAt_cexp.comp ((analyticAt_clog hw).div analyticAt_const (by exact_mod_cast (show d-1≠0 by omega)))

theorem actual_jetScale_power {d:ℕ}(hd:2≤d){w:ℂ}(hw:w≠0):
    actualJetScale d w ^ (d-1)=w:=by
  have hn:((d-1:ℕ):ℂ)≠0:=by exact_mod_cast (show d-1≠0 by omega)
  rw[actualJetScale,←Complex.exp_nat_mul,mul_div_cancel₀ _ hn,Complex.exp_log hw]

theorem actual_jetScale_one(d:ℕ):actualJetScale d 1=1:=by simp[actualJetScale]

theorem actual_common_ball_tan_normalize
    {d:ℕ}(hd:2≤d)(y:ℂ)(H:ℂ≃ₜℂ)(D:E→ℂ≃ₜℂ)
    {P:Set E}{U C W Wplus:Set ℂ}(hP:IsOpen P)(hU:IsOpen U)
    (hC:IsCompact C)(hCU:C⊆U)
    (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hW0:(0:ℂ)∈W)
    (hWplus:IsOpen Wplus)(hWW:closure W⊆Wplus)
    (hJoint:AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1
       (conjugateIter d y H ((D q.1).symm q.2))) (P×ˢU))
    (hAnchor:∀p∈P,D p (H 0)∈C):
    let F(q:E × ℂ):ℂ:=D q.1 (conjugateIter d y H ((D q.1).symm q.2))
    let a(p:E):ℂ:=D p (H 0)
    let jet(p:E):ℂ:=iteratedDeriv d (fun z=>F (p,z)) (a p)/(d.factorial:ℂ)
    let u(p:E):ℂ:=actualJetScale d (jet p)
    (∀p∈P,jet p∈Complex.slitPlane)→
    (∀p∈P,∀z∈Wplus,a p+(u p)⁻¹*z∈U)→
    AnalyticOnNhd ℂ a P∧AnalyticOnNhd ℂ u P∧
    (∀p∈P,u p≠0)∧∃g:E→Tan d W,DifferentiableOn ℂ g P∧
    ∀p∈P,∀z∈closure W,fn (g p) z=normalizedReturn F a u (p,z):=by
  dsimp only
  let F(q:E × ℂ):ℂ:=D q.1 (conjugateIter d y H ((D q.1).symm q.2))
  let a(p:E):ℂ:=D p (H 0)
  let jet(p:E):ℂ:=iteratedDeriv d (fun z=>F (p,z)) (a p)/(d.factorial:ℂ)
  let u(p:E):ℂ:=actualJetScale d (jet p)
  intro hJet hRoom
  have hEq(p:E):(fun z=>F (p,z))=conjugateIter d y (H.trans (D p)):=by funext z;rfl
  have hSlice(p:E)(hp:p∈P)(z:ℂ)(hz:z∈U):AnalyticAt ℂ (fun z=>F (p,z)) z:=
    (hJoint (p,z) ⟨hp,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hUnique:∀p∈P,∀z∈C,iteratedDeriv 1 (fun w=>F (p,w)) z=0→z=a p:=by
    intro p hp z hz he
    rw[iteratedDeriv_one,hEq] at he
    exact actual_conjugate_unique_critical hd y (H.trans (D p)) (hEq p ▸ hSlice p hp z (hCU hz)) he
  have hOrder(p:E)(hp:p∈P):(∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun z=>F (p,z)) (a p)=0)∧
      iteratedDeriv d (fun z=>F (p,z)) (a p)≠0:=by
    have hS:=hSlice p hp (a p) (hCU (hAnchor p hp))
    rw[hEq p] at hS
    rw[hEq p]
    exact actual_conjugate_marked_derivatives hd y (H.trans (D p)) hS
  have hAA:=actual_anchor_analytic_on_common_ball hP hU hC hCU hJoint hd a hAnchor hUnique hOrder
  have hJetA:AnalyticOnNhd ℂ jet P:=by
    intro p hp
    have hA:AnalyticAt ℂ (fun q=>spatialJet F d (q,a q)/(d.factorial:ℂ)) p:=
      ((actual_spatial_jet_analytic hJoint d (p,a p) ⟨hp,hCU (hAnchor p hp)⟩).comp_of_eq
        (analyticAt_id.prod (hAA p hp)) rfl).div analyticAt_const (show (d.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero d)
    apply hA.congr
    filter_upwards[hP.mem_nhds hp] with q hq
    rw[actual_spatial_jet_eq hU hJoint hq d _ (hCU (hAnchor q hq))]
  have hUA:AnalyticOnNhd ℂ u P:=fun p hp=>(actual_jetScale_analytic hd (jet p) (hJet p hp)).comp (hJetA p hp)
  have hUN(p:E):u p≠0:=Complex.exp_ne_zero _
  have hUR(p:E)(hp:p∈P):u p^(d-1)=jet p:=
    actual_jetScale_power hd (fun he=>Complex.zero_notMem_slitPlane (he ▸ hJet p hp))
  have hJ:AnalyticOnNhd ℂ (normalizedReturn F a u) (P×ˢWplus):=by
    intro q hq
    have haA:AnalyticAt ℂ (fun q:E × ℂ=>a q.1) q:=(hAA q.1 hq.1).comp analyticAt_fst
    have huA:AnalyticAt ℂ (fun q:E × ℂ=>u q.1) q:=(hUA q.1 hq.1).comp analyticAt_fst
    have hM:AnalyticAt ℂ (fun q:E × ℂ=>(q.1,a q.1+(u q.1)⁻¹*q.2)) q:=
      analyticAt_fst.prod (haA.add ((huA.inv (hUN q.1)).mul analyticAt_snd))
    exact huA.mul (((hJoint (q.1,a q.1+(u q.1)⁻¹*q.2) ⟨hq.1,hRoom q.1 hq.1 q.2 hq.2⟩).comp_of_eq hM rfl).sub haA)
  have hNrm:∀p∈P,Nrm d (fun z=>normalizedReturn F a u (p,z)):=by
    intro p hp
    let L(z:ℂ):ℂ:=F (p,a p+z)-a p
    have hL:AnalyticAt ℂ L 0:=by
      have hArg:AnalyticAt ℂ (fun z:ℂ=>(p,a p+z)) 0:=analyticAt_const.prod (analyticAt_const.add analyticAt_id)
      have hTarget:AnalyticAt ℂ F (p,a p+0):=by simpa using hJoint (p,a p) ⟨hp,hCU (hAnchor p hp)⟩
      exact (hTarget.comp_of_eq hArg rfl).sub analyticAt_const
    have hD(i:ℕ)(hi:0 < i):iteratedDeriv i L 0=iteratedDeriv i (fun z=>F (p,z)) (a p):=by
      rw[show L=(fun z:ℂ=>-a p+F (p,a p+z)) from funext fun z=>by dsimp[L];ring,
        iteratedDeriv_const_add hi,iteratedDeriv_comp_const_add i (fun z=>F (p,z)) (a p)]
      simp only [add_zero]
    have hs:u p^(d-1)=iteratedDeriv d L 0/(d.factorial:ℂ):=by rw[hD d (by omega)];exact hUR p hp
    exact actual_scaling_normalizes_critical_jet hd hL
      (fun i hi hid=>(hD i hi).trans ((hOrder p hp).1 i hi hid)) (hUN p) hs
  obtain ⟨g,hg,hgE⟩:=actual_normalized_tan_family (by omega:0<d) hP hWplus
    hW hWb hW0 hWW hJ hNrm
  exact ⟨hAA,hUA,fun p _=>hUN p,g,hg,hgE⟩

end GeneralMultibrot.ActualPrimitiveCommonBallTanNormalize
