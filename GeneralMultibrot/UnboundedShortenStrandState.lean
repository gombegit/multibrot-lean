/- True strand state and exact physical return/deck anchors. -/
module
public import GeneralMultibrot.UnboundedShortenAngleCalibration
public import GeneralMultibrot.UnboundedShortenModifiedDeck
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualRayPairEnd
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

structure PhysicalStrand (d n:ℕ)(c:ℂ)(G:MarkedPhaseFamily d n c)
    (τ:ℕ)(K C₀:ℝ)(i:ℕ) where
  Q:ℂ→ℂ
  A:ℂ→ℂ
  R:ℂ→ℂ
  φ:ℝ
  a:ℍ
  b:ℍ
  path:Path a b
  cov:Univ (centerMarks d c)ᶜ Q
  Ac:ContinuousOn A H
  Am:∀y∈H,‖A y‖<1
  Ae:∀y∈H,Q (A y)=G.H i (exp (-y))
  A0:A 0=0
  mark:G.H i 1∈phaseContacts d c n i
  Rd:DifferentiableOn ℂ R (ball 0 1)
  Rm:MapsTo R (ball 0 1) (ball 0 1)
  Re:∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u
  RA:∀y∈H,R (A y)=A (y/(d:ℂ))
  small:|φ|≤1/2
  var:eVariationOn path univ≤ENNReal.ofReal (2*K)
  start:ycay UpperHalfPlane.I a=physicalArm A (pt ((d:ℝ)^τ*φ) sh)
  room:∀v,∀r:unitInterval,dist v (path r)≤2→
      greenPotential d c (Q (ycay UpperHalfPlane.I v))≤C₀ ∧
      ∀j<n,∀b:ℂ,‖b‖<1→G.H j b=Q (ycay UpperHalfPlane.I v)→Real.exp (-C₀)≤‖b‖

namespace PhysicalStrand
variable {d n:ℕ}{c:ℂ}{G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀:ℝ}{i:ℕ}
variable (S:PhysicalStrand d n c G τ K C₀ i)

def J (m:ℕ)(v:ℍ):ℂ:=S.R^[m] (ycay UpperHalfPlane.I v)
lemma J_mem (m:ℕ)(v:ℍ):S.J m v∈ball (0:ℂ) 1:=
  (S.Rm.iterate m) (mem_ball_zero_iff.2 (norm_ycay_lt _ _))
lemma J_proj (hd:2≤d)(m:ℕ)(v:ℍ):
    (criticalIter d c)^[m*n] (S.Q (S.J m v))=S.Q (ycay UpperHalfPlane.I v):=
  (actual_return_iterate hd S.Rm S.Am S.Re S.RA m).1 _ (mem_ball_zero_iff.2 (norm_ycay_lt _ _))
lemma J_succ (m:ℕ)(v:ℍ):S.J (m+1) v=S.R (S.J m v):=by
  unfold J
  rw [iterate_succ_apply']
lemma J_prev_proj (hd:2≤d)(hτ:1≤τ)(v:ℍ):
    (criticalIter d c)^[n] (S.Q (S.J τ v))=S.Q (S.J (τ-1) v):=by
  have he:S.J τ v=S.J ((τ-1)+1) v:=congrArg (fun m=>S.J m v) (by omega)
  rw [he,S.J_succ,S.Re _ (S.J_mem _ _)]

lemma anchor_rescale (hd:2≤d)(m:ℕ):
    S.J m S.a=physicalArm S.A (pt (((d:ℝ)^τ*S.φ)/(d:ℝ)^m) (sh/(d:ℝ)^m)):=by
  unfold J
  rw [S.start,physicalArm_pt sh_pos,physicalArm_pt (div_pos sh_pos (by positivity))]
  let y:ℂ:=((2*π*sh:ℝ):ℂ)+angleLog ((d:ℝ)^τ*S.φ)
  have hy:y∈H:=by
    change 0≤y.re
    dsimp [y];rw [angleLog_re,add_zero]
    exact mul_nonneg (by positivity) sh_pos.le
  rw [(actual_return_iterate hd S.Rm S.Am S.Re S.RA m).2 y hy]
  congr 1
  dsimp [y,angleLog]
  push_cast
  have hd0:(d:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  field_simp [pow_ne_zero _ hd0] <;> ring

lemma anchor_now (hd:2≤d):
    S.J τ S.a=physicalArm S.A (pt S.φ (sh/(d:ℝ)^τ)):=by
  rw [S.anchor_rescale hd τ]
  have h:(d:ℝ)^τ≠0:=by positivity
  rw [mul_comm ((d:ℝ)^τ) S.φ,mul_div_cancel_right₀ _ h]
lemma anchor_prev (hd:2≤d)(hτ:1≤τ):
    S.J (τ-1) S.a=physicalArm S.A (pt ((d:ℝ)*S.φ) ((d:ℝ)*(sh/(d:ℝ)^τ))) :=by
  rw [S.anchor_rescale hd (τ-1)]
  have hpow:(d:ℝ)^τ=(d:ℝ)^(τ-1)*(d:ℝ):=by
    nth_rw 1 [show τ=(τ-1)+1 by omega]
    rw [pow_succ]
  rw [hpow]
  congr 2 <;> field_simp <;> ring

lemma good_piece_transferred (hd:2≤d)(hc:IsCenter d c n)
    {s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}(H₀:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {P T:ℂ→ℂ}(hTd:DifferentiableOn ℂ T (ball 0 1))(hTm:MapsTo T (ball 0 1) (ball 0 1))
    (hTe:∀u∈ball (0:ℂ) 1,P (T u)=S.Q u)
    {m:ℕ}(hm:τ-1≤m){z z':ℍ}{t t':unitInterval}
    (hz:dist z (S.path t)<1)(hz':dist z' (S.path t')<1):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      (T (S.J m z)) (T (S.J m z')) (96*ε₁*(2*K+2)):=
  actual_strand_iterated_piece hd hc H₀ S.cov S.Rd S.Rm S.Re hTd hTm hTe hm S.path S.var hz hz' S.room

lemma good_piece_same (hd:2≤d)(hc:IsCenter d c n)
    {s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}(H₀:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {m:ℕ}(hm:τ-1≤m){z z':ℍ}{t t':unitInterval}
    (hz:dist z (S.path t)<1)(hz':dist z' (S.path t')<1):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) S.Q univ
      (S.J m z) (S.J m z') (96*ε₁*(2*K+2)):=
  S.good_piece_transferred hd hc H₀ (T:=id) differentiableOn_id (mapsTo_id _) (fun _ _=>rfl) hm hz hz'

end PhysicalStrand

lemma arm_deck_shift {A V:ℂ→ℂ}{a:ℤ}
    (hV:∀y∈H,V (A y)=A (y+angleLog (-(a:ℝ)))){θ y:ℝ}(hy:0<y):
    V (physicalArm A (pt θ y))=physicalArm A (pt (θ-a) y):=by
  rw [physicalArm_pt hy,physicalArm_pt hy,hV]
  · congr 1
    rw [sub_eq_add_neg,angleLog_add]
    ring
  · change 0≤((((2*π*y:ℝ):ℂ)+angleLog θ)).re
    rw [add_re,angleLog_re,ofReal_re,add_zero]
    positivity

end GeneralMultibrot.UnboundedShorten
