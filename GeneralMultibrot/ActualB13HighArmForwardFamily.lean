/- The calibrated common-real high arm is itself a genuine E
seed with the literal simultaneously chosen terminal connector.
Every E_j is its ACTUAL polynomial iterate, starts at the
required d^(j-1)-scaled high point, and is proper relative to
the whole finite positive orbit prefix. This supplies even the
strong pointwise E-step, independently of paired comparison. -/
module
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13TrueForwardAccessFromRayPt
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_high_arm_horizon_full_path {d N:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=(criticalIter d c)^[m] x)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c x):
    FullPath (horizonPunctures d c N)ᶜ (directPhysicalStrip hd c (H,A₀)) x
      (highPhysicalArm hd c x H A₀ A):=by
  have P:=actual_high_physical_arm_path hd hc.1 (A₀:=A₀) hH hA
  refine ⟨P.1,?_,P.2.2.1,P.2.2.2⟩
  intro t ht
  by_cases e:t=1
  · simpa[e,highPhysicalArm] using (actual_preperiodic_avoids_finite_horizon (N:=N) hc hn hper)
  · have ht':t<1:=lt_of_le_of_ne ht.2 e
    have hPos:0<(highLogArm H A₀ A t).re:=actual_highLogArm_pos hH ht'
    have hExp:1<‖exp (highLogArm H A₀ A t)‖:=by rw[norm_exp];exact Real.one_lt_exp_iff.2 hPos
    intro hBad
    have hZ:=horizonPunctures_subset_filled hd hc.1 hBad
    have h0:=greenPotential_zero_of_mem_filled hd hZ
    have hz:highPhysicalArm hd c x H A₀ A t=
      directPhysicalStrip hd c ((highLogArm H A₀ A t).re,(highLogArm H A₀ A t).im/(2*Real.pi)):=by
      rw[highPhysicalArm,if_neg e]
      dsimp[directPhysicalStrip,rayPt,phaseAngle]
      have hPi:2*Real.pi≠0:=by positivity
      rw[mul_div_cancel₀ _ hPi,ofReal_exp,←exp_add,re_add_im]
    rw[hz,directPhysicalStrip_green hd hc.1 hPos] at h0
    exact hPos.ne' h0

theorem actual_high_arm_forward_family {d N:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=(criticalIter d c)^[m] x)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c x)
    {g:ℝ→ℂ}(G:LandedPath (horizonPunctures d c N)ᶜ x (criticalOrbit d c 1) g):
    let γ:=cat (highPhysicalArm hd c x H A₀ A) g
    let E:=forwardAccess d c γ
    (∀j∈Icc (1:ℕ) N,LandedPath (finitePostcritical d c N)ᶜ
      (directPhysicalStrip hd c ((d:ℝ)^(j-1)*H,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d c j) (E j))∧
    (∀j,1≤j→j<N→E (j+1)=criticalIter d c∘E j)∧
    ∀j,1≤j→j<N→Lnd (finitePostcritical d c N)ᶜ (criticalIter d c∘E j) (E (j+1)):=by
  intro γ E
  let r:=highPhysicalArm hd c x H A₀ A
  have P:FullPath (horizonPunctures d c N)ᶜ (directPhysicalStrip hd c (H,A₀)) x r:=
    actual_high_arm_horizon_full_path hd hc hn hper hH hA
  have hγ:LandedPath (horizonPunctures d c N)ᶜ (directPhysicalStrip hd c (H,A₀)) (criticalOrbit d c 1) γ:=by
    refine ⟨join_continuous P.1 G.1 (P.2.2.2.trans G.2.2.1.symm),?_,?_,?_⟩
    · intro t ht
      change (if t≤1/2 then r (2*t) else g (2*t-1))∈(horizonPunctures d c N)ᶜ
      split_ifs with e
      · exact P.2.1 ⟨by linarith[ht.1],by linarith⟩
      · exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩
    · exact (join_zero _ _).trans P.2.2.1
    · exact (join_one _ _).trans G.2.2.2
  obtain ⟨hPath,hStep,hStepC⟩:=actual_forward_access_family hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2
  refine ⟨?_,hStep,hStepC⟩
  intro j hj
  simpa only[directPhysicalStrip_iterate hd hc.1 (q:=(H,A₀)) hH] using hPath j hj

end GeneralMultibrot.ActualNormalizedFilledEnd
