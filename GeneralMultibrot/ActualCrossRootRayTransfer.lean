/- Actual source Lemma 10.4(b) length transfer for genuine physical
width-parameter arms with a fixed external phase and height. -/
module
public import GeneralMultibrot.ActualRootRayLogHeight
public import GeneralMultibrot.ActualSatelliteRootArms
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.SatelliteActualPairPathModels
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
theorem actual_cross_root_ray_transfer {d:ℕ}(hd:2≤d):
    ∃ C:ℝ,1≤C∧∃ E:ℕ,∀ n k:ℕ,2≤k→∀ cp cc:ℂ,
      cp∈attractingPeriodLocus d n→cc∈attractingPeriodLocus d (n*k)→
      ∀ (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
        (Fp Fc:ℂ→ℂ),ContinuousOn Fp (closedBall 0 1)→ContinuousOn Fc (closedBall 0 1)→
        EqOn Fp Ap.ψ (ball 0 1)→EqOn Fc Ac.ψ (ball 0 1)→∀η:ℂ,‖η‖=1→Fp η=Fc 1→
      ∀ J:ℕ,2≤J→k≤J→∀uRay:ℂ,‖uRay‖=1→∀h:ℝ,0<h→
        (d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^(k*n)<h→
        (d:ℝ)^(-((J*(n*k):ℕ):ℝ))*(d:ℝ)^(k*n)<h→
      ∀ (R:ℝ→ℝ→ℂ)(F G:ℝ→I→ℂ),
        let Q:=negativeWidth d k
        let c:=pairPath d Fp Fc η
        (∀s∈Icc (-Q) (1/3),∀t>0,R s t=rayPt (fun p=>globalChi d hd p.1 p.2) (c s) uRay (h*t))→
        ContinuousOn (fun z:ℝ × I=>F z.1 z.2) (Icc 0 Q×ˢuniv)→
        ContinuousOn (fun z:ℝ × I=>G z.1 z.2) (Icc 0 (1/3)×ˢuniv)→
        F 0=G 0→
        (∀ q∈Icc 0 Q,F q 0=orbitPoint d (c (-q)) 0 (k*n) ∧ F q 1=R (-q) 1 ∧
          ∀ t,F q t∉criticalPrefixSet d (c (-q)) (k*n))→
        (∀ q∈Icc (0:ℝ) (1/3),G q 0=orbitPoint d (c q) 0 (k*n) ∧ G q 1=R q 1 ∧
          ∀ t,G q t∉criticalPrefixSet d (c q) (k*n))→
        ∀ ℓ:ℝ,0≤ℓ→
        Cls (criticalPrefixSet d (c (-Q)) (k*n))ᶜ (ed (criticalPrefixSet d (c (-Q)) (k*n))) (F Q) ℓ→
        Cls (criticalPrefixSet d (c (1/3)) (k*n))ᶜ (ed (criticalPrefixSet d (c (1/3)) (k*n))) (G (1/3)) (C*(J:ℝ)^E*(1+ℓ)):=by
  obtain ⟨C,hC,E,hD⟩:=actual_cross_root_width_transfer hd
  refine ⟨C,hC,E,?_⟩
  intro n k hk cp cc hcp hcc Ap Ac Fp Fc hFp hFc hEp hEc η hη hAttach J hJ hkJ uRay huR h hh hζ hζ' R F G Q c hR hF hG hSame hFn hGn
  let ζ:=actualRayLog uRay h
  have hζre:ζ.re=h:=actualRayLog_re uRay h
  have hEnd(s:ℝ)(hs:s∈Icc (-Q) (1/3)):R s 1=logRay d hd (c s) ζ:=by
    rw [hR s hs 1 one_pos,mul_one,actual_rayPt_logRay hd huR]
  have hQ:0<Q:=(negativeWidth_props hd hk).1
  exact hD n k hk cp cc hcp hcc Ap Ac Fp Fc hFp hFc hEp hEc η hη hAttach J hJ hkJ ζ
    (by rwa [hζre]) (by rwa [hζre]) F G hF hG hSame
    (fun q hq=>⟨(hFn q hq).1,(hFn q hq).2.1.trans (hEnd (-q) ⟨by linarith [hq.2],by linarith [hq.1]⟩),(hFn q hq).2.2⟩)
    (fun q hq=>⟨(hGn q hq).1,(hGn q hq).2.1.trans (hEnd q ⟨by linarith [hq.1],hq.2⟩),(hGn q hq).2.2⟩)
end GeneralMultibrot.ActualMotionQuasisymmetry
