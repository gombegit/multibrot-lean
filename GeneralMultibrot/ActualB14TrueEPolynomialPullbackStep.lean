/- Exact dynamic consumer of the true forward E family.
The normalized QC lift has the same distortion bound and
lower exterior height. One genuine true E-step homotopy lifts
in the actual punctured polynomial covering, so the lifted
QC map matches all shorter-prefix orbit points and classes.
This step never uses the auxiliary metric Eaux dynamics. -/
module
public import GeneralMultibrot.ActualB14PuncturedPolynomialLiftClass
public import GeneralMultibrot.ActualB14GeneralSideInterface
public import GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
public import GeneralMultibrot.ActualAKLSMarkedSectorMap
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedSectorMap
open GeneralMultibrot.ActualDynamicalRayOrder (norm_phaseAngle)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4600000

theorem actual_true_E_polynomial_pullback_step
    {d M:ℕ}(hd:2≤d)(hM:2≤M){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {δ s:ℝ}(hδ:0<δ)(hs:0<s)(hsδ:s≤δ)
    (Ea Eb:ℕ→ℝ→ℂ)
    (hEa:∀k<M,LandedPath (finitePostcritical d a M)ᶜ (actualSideStart hd a δ k)
      (actualSideMark d a k) (Ea k))
    (hEb:∀k<M,LandedPath (finitePostcritical d b M)ᶜ (actualSideStart hd b δ k)
      (actualSideMark d b k) (Eb k))
    (hStepA:∀k,k+1<M→Ea (k+1)=criticalIter d a∘Ea k)
    (hStepB:∀k,k+1<M→Eb (k+1)=criticalIter d b∘Eb k)
    {H:ℂ→ℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)
    (hExt:ExteriorMark d hd a b s H)
    (hMark:∀k<M,H (actualSideMark d a k)=actualSideMark d b k)
    (hClass:∀k<M,Lnd (finitePostcritical d b M)ᶜ (H∘Ea k) (Eb k)):
    ∃J:ℂ→ℂ,∃βJ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J βJ∧βJ.K≤β.K∧ExteriorMark d hd a b (s/(d:ℝ)) J∧
      (∀k<M-1,J (actualSideMark d a k)=actualSideMark d b k)∧
      ∀k<M-1,Lnd (finitePostcritical d b (M-1))ᶜ (J∘Ea k) (Eb k):=by
  have hd0:0<d:=by omega
  have hValue:H a=b:=by
    have h:=hMark 0 (by omega)
    simpa[actualSideMark,criticalOrbit_one_of_pos hd0] using h
  obtain ⟨J,βJ,hJ,hJK,hJ0,hLift,hJExt⟩:=actual_normalized_polynomial_QC_lift hd ha.1 hb.1 hs hH hValue hExt
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hPos:0<(d:ℝ):=zero_lt_one.trans hdR
  have hs':0<s/(d:ℝ):=div_pos hs hPos
  have hSmall:s/(d:ℝ)<δ:=by
    apply (div_lt_iff₀ hPos).2
    nlinarith[mul_pos hδ (sub_pos.2 hdR)]
  have hClassJ(k:ℕ)(hk:k<M-1):Lnd (finitePostcritical d b (M-1))ᶜ (J∘Ea k) (Eb k):=by
    have hk0:k<M:=by omega
    have hk1:k+1<M:=by omega
    have hA:=hEa k hk0
    have hB:=hEb k hk0
    have ht: s/(d:ℝ)<(d:ℝ)^k*δ:=by
      exact hSmall.trans_le (le_mul_of_one_le_left hδ.le (one_le_pow₀ hdR.le))
    have hStartEq:(J∘Ea k) 0=Eb k 0:=by
      rw[Function.comp_apply,hA.2.2.1,hB.2.2.1]
      exact actual_exteriorMark_ray hd ha.1 hb.1 hs' hJExt (norm_phaseAngle 0) ht
    have hEnd:criticalIter d b ((J∘Ea k) 1)≠b:=by
      rw[Function.comp_apply,hLift,hA.2.2.2]
      rw[show criticalIter d a (actualSideMark d a k)=actualSideMark d a (k+1) by
        simp[actualSideMark,criticalOrbit_succ,Nat.add_assoc,criticalIter]]
      rw[hMark _ hk1]
      intro h
      have hv:criticalOrbit d b (k+1+1)=criticalOrbit d b 1:=by
        simpa[actualSideMark,criticalOrbit_one_of_pos hd0] using h
      have :=hb.2.2 hv
      omega
    have hS:Lnd (finitePostcritical d b M)ᶜ
        (criticalIter d b∘(J∘Ea k)) (criticalIter d b∘Eb k):=by
      have hLeft:criticalIter d b∘(J∘Ea k)=H∘Ea (k+1):=by
        rw[hStepA k hk1]
        funext t
        exact hLift (Ea k t)
      rw[hLeft,←hStepB k hk1]
      exact hClass _ hk1
    exact actual_lnd_lift_through_punctured_polynomial hd0 (by omega) b
      (hJ.1.1.continuous.comp_continuousOn hA.1) hB.1 hStartEq hEnd hS
  have hMarkJ(k:ℕ)(hk:k<M-1):J (actualSideMark d a k)=actualSideMark d b k:=by
    have h:= (hClassJ k hk).ends.2
    simpa[Function.comp_apply,(hEa k (by omega)).2.2.2,(hEb k (by omega)).2.2.2] using h
  exact ⟨J,βJ,hJ,hJK,hJExt,hMarkJ,hClassJ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
