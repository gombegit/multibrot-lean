/- Common actual base and inverse-return coordinates for physical
Section 9 strands. Every composed map transports the original cover,
and the full d^m iterate relation is retained. -/
module
public import GeneralMultibrot.UnboundedActualShortenRadialDirection
public import GeneralMultibrot.UnboundedActualPairPath
public import GeneralMultibrot.UnboundedShortenLinkNumbers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedPuncturedHalfplaneArea
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

/-- The actual lifted internal arm in upper-half-plane coordinates. -/
def physicalArm (A:ℂ→ℂ)(v:ℍ):ℂ:=A (-(2*(π:ℂ)*I*(v:ℂ)))
lemma armArg_mem (v:ℍ):-(2*(π:ℂ)*I*(v:ℂ))∈H:=by
  change 0≤(-(2*(π:ℂ)*I*(v:ℂ))).re
  simp [mul_re,mul_im]
  exact mul_nonneg (by positivity) v.im_pos.le
lemma physicalArm_cont {A:ℂ→ℂ}(hAc:ContinuousOn A H):Continuous (physicalArm A):=
  hAc.comp_continuous (by fun_prop) armArg_mem
lemma physicalArm_mem {A:ℂ→ℂ}(hAm:∀y∈H,‖A y‖<1)(v:ℍ):‖physicalArm A v‖<1:=
  hAm _ (armArg_mem v)
lemma physicalArm_proj {d n:ℕ}{c:ℂ}(G:MarkedPhaseFamily d n c){i:ℕ}
    {Q A:ℂ→ℂ}(hAe:∀y∈H,Q (A y)=G.H i (exp (-y)))(v:ℍ):
    Q (physicalArm A v)=G.H i (ee v):=by
  unfold physicalArm ee
  rw [hAe _ (armArg_mem v),neg_neg]

lemma physicalArm_pt {A:ℂ→ℂ}{φ y:ℝ}(hy:0<y):
    physicalArm A (pt φ y)=A (((2*π*y:ℝ):ℂ)+angleLog φ):=by
  unfold physicalArm angleLog
  rw [pt_coe hy]
  congr 1
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

/-- Actual normalized path piece transferred by an analytic map which
preserves physical projection; source room belongs to the original
strand, not to the new normalized cover. -/
theorem actual_strand_iterated_piece {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H₀:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {Q R P T:ℂ→ℂ}(hQ:Univ (centerMarks d c)ᶜ Q)
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hRe:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)
    (hTd:DifferentiableOn ℂ T (ball 0 1))(hTm:MapsTo T (ball 0 1) (ball 0 1))
    (hTe:∀u∈ball (0:ℂ) 1,P (T u)=Q u)
    {m:ℕ}(hm:τ-1≤m){a b:ℍ}(γ:Path a b)(hv:eVariationOn γ univ≤ENNReal.ofReal (2*K))
    {z z':ℍ}{t t':unitInterval}(hz:dist z (γ t)<1)(hz':dist z' (γ t')<1)
    (hRoom:∀v,∀r:unitInterval,dist v (γ r)≤2→
      greenPotential d c (Q (ycay UpperHalfPlane.I v))≤C₀ ∧
      ∀j<n,∀b:ℂ,‖b‖<1→G.H j b=Q (ycay UpperHalfPlane.I v)→Real.exp (-C₀)≤‖b‖):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      (T (R^[m] (ycay UpperHalfPlane.I z))) (T (R^[m] (ycay UpperHalfPlane.I z'))) (96*ε₁*(2*K+2)):=by
  let B:=fun v:ℍ=>R^[m] (ycay UpperHalfPlane.I v)
  have hRm':MapsTo R^[m] (ball (0:ℂ) 1) (ball 0 1):=hRm.iterate m
  have hRd':DifferentiableOn ℂ R^[m] (ball (0:ℂ) 1):=hRd.iterate hRm m
  have hB:∀v,B v∈ball (0:ℂ) 1:=fun v=>hRm' (mem_ball_zero_iff.2 (norm_ycay_lt _ _))
  have hBh:Hol B:=hol_ycay hRd' UpperHalfPlane.I
  have hF:Continuous (T∘B):=(hBh.post (fun v=>hTd.differentiableAt (isOpen_ball.mem_nhds (hB v)))).continuous
  have hFB:∀v,‖T (B v)‖<1:=fun v=>mem_ball_zero_iff.1 (hTm (hB v))
  have hq:Hol (Q∘B):=hBh.post (fun v=>hQ.diff.differentiableAt (isOpen_ball.mem_nhds (hB v)))
  have hRetAll:∀ j:ℕ,∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[j*n] (Q (R^[j] u))=Q u:=by
    intro j
    induction j with
    | zero=>intro u hu;simp
    | succ j ih=>
      intro u hu
      rw [iterate_succ_apply',Nat.succ_mul,iterate_add_apply,hRe _ ((hRm.iterate j) hu)]
      exact ih u hu
  have hRet:=hRetAll m
  exact actual_good_strand hd hc H₀ hm γ hv hz hz' hF hFB hq
    (fun v=>hTe _ (hB v))
    (fun v=>hRet _ (mem_ball_zero_iff.2 (norm_ycay_lt _ _))) hRoom

end GeneralMultibrot.UnboundedShorten
