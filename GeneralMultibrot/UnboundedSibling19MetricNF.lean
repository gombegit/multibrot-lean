/- Actual uniform sibling center metric obtained from the verified
physical nonfixed Proposition 10.7 and genuine simultaneous §9.4.
Only actual bounded-denominator center chains and their marked phase
contact are required. -/
module
public import GeneralMultibrot.UnboundedSibling19CenterMetricFrame
public import GeneralMultibrot.ActualNFProp107Closed
public import GeneralMultibrot.UnboundedNonfixedChainSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Sat Disks)
open UnboundedActualCenterFrame UnboundedActualCenterWind UnboundedActualCenterCuspFamily
open UnboundedCenterIntegerIndex UnboundedActualCenterNetLift UnboundedActualRayPairEnd
open UnboundedDiskMetric CenterPhaseDynamics CenterContactDynamics CenterContactUniqueness
open ActualDynamicalRayOrder UnboundedActualDelayChain
open UnboundedNonfixedPairs UnboundedNonfixedLemma111
open ActualMotionQuasisymmetry ParameterRaysCore ActualDynamicalBoettcher
open SatelliteChains (UU)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

/-- Genuine physical class data for the bounded-chain center estimates.
The exact contact period is the previous satellite denominator marker. -/
def PhysicalChainMetricClass {𝓒:Set (Sat C Λ)}(D:∀Z∈𝓒,Disks Z)(Q₀:ℕ):Prop:=
    ∀ Z hZ,∃ Q:ℕ,Q₀≤Q∧2≤Q∧Z.U=UU Q∧
      Chain Deg.d Q Z.Z.n ((D Z hZ).W 1 0)∧
      (∀i:ℤ,(D Z hZ).W i 0=orbitPoint Deg.d ((D Z hZ).W 1 0) 0 (idx Z.Z.n i))∧
      ∃ p:ℕ,∃ b:ℂ,Z.Z.n=Z.Z.k*p∧
        b∈phaseContacts Deg.d ((D Z hZ).W 1 0) Z.Z.n 1∧
        ExactPeriodicPoint Deg.d ((D Z hZ).W 1 0) b p

lemma log10_sq_le_UU {Q:ℕ}(hQ:2≤Q): (Real.log (10*(Q:ℝ)))^2≤32*UU Q:=by
  have hq:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have h5:0≤Real.log 5:=Real.log_nonneg (by norm_num)
  have h5':Real.log 5≤4:=by linarith [Real.log_le_sub_one_of_pos (show 0<(5:ℝ) by norm_num)]
  have hlog:Real.log (10*(Q:ℝ))=Real.log 5+Real.log (2*(Q:ℝ)):=by
    rw [←Real.log_mul (by norm_num : (5:ℝ)≠0) (by positivity : (2*(Q:ℝ))≠0)];congr 1;ring
  have hA: (Real.log 5)^2≤16:=by nlinarith
  unfold UU
  rw [hlog]
  nlinarith [sq_nonneg (Real.log 5-Real.log (2*(Q:ℝ))),sq_nonneg (Real.log (2*(Q:ℝ)))]

/-- Proposition 10.7 has been proved for actual nonfixed pairs. This
adaptor discharges the genuine metric input to §19 center seeds on
every physical class above a uniform record cutoff. -/
theorem actual_metric_from_chain_NF (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ Q₀:ℕ,∀{𝓒:Set (Sat C Λ)}{D:∀Z∈𝓒,Disks Z},
      PhysicalChainMetricClass D Q₀→CenterMetricClass D:=by
  obtain ⟨C₁,D₀,L₀,hC₁,hD₀,hL₀,hExist,hInit⟩:=actual_nonfixed_prop_10_7 E hE
  obtain ⟨B₀,C₁₁,hB₀,hC₁₁,h94⟩:=UnboundedShorten.actual_lemma_9_4 (Deg:=Deg) hC₁ E hE
  obtain ⟨L₁,R,hL₁,hR,hRad⟩:=actual_nonfixed_radial_from_initial_length (Deg:=Deg) hC₁ hB₀ hC₁₁ (by linarith : 0<D₀)
  let Q₀:=max 2 ⌈Real.exp (max L₀ L₁)⌉₊
  refine ⟨Q₀,?_⟩
  intro 𝓒 D hClass
  refine ⟨C₁,R,32,hC₁,hR.le,by norm_num,?_⟩
  intro Z hZ
  let D':=D Z hZ
  let c:=D'.W 1 0
  obtain ⟨Q,hQ₀,hQ,hU,hChain,hW,p,b,hnp,hb,hPer⟩:=hClass Z hZ
  have hn2:2≤Z.Z.n:=Z.Z.two_le.trans (ActualSiblingFam.k_le_n Z.Z)
  obtain ⟨P⟩:=hExist (by omega:1<Z.Z.n) hChain
  have hn:P.F.n=Z.Z.n:=P.n_eq
  have hPer':ExactPeriodicPoint Deg.d c b p:=hPer
  have hb':b∈phaseContacts Deg.d c P.F.n 1:=by rwa [hn]
  have hidx:=idx_one (hn.symm ▸ hn2)
  have hPC:P.F.P 1 0∈phaseContacts Deg.d c P.F.n 1:=by rw [←hidx];exact P.hContact 1
  have hEq:P.F.P 1 0=b:=actual_center_phase_contacts_subsingleton Deg.hd P.hc 1 hPC hb'
  have hp':P.F.nm=p:=(P.hPer 1).2.symm.trans (hEq.symm ▸ hPer').2
  have hk:P.F.k=Z.Z.k:=by
    have h1:P.F.n=P.F.k*P.F.nm:=rfl
    have hEqN:Z.Z.k*p=P.F.k*p:=hnp.symm.trans (hn.symm.trans (h1.trans (congrArg (fun x=>P.F.k*x) hp')))
    exact (Nat.eq_of_mul_eq_mul_right hPer.1 hEqN).symm
  have hQmax:(Real.exp (max L₀ L₁):ℝ)≤Q:=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (max L₀ L₁)⌉₊≤Q from (le_max_right _ _).trans hQ₀))
  have hL:max L₀ L₁≤Real.log (10*(Q:ℝ)):=by
    have h:(0:ℝ)<Q:=by exact_mod_cast (show 0<Q by omega)
    have h0:0<(10*(Q:ℝ)):=mul_pos (by norm_num) h
    rw [←Real.exp_le_exp,Real.exp_log h0]
    linarith
  have hL0:L₀≤Real.log (10*(Q:ℝ)):=(le_max_left _ _).trans hL
  have hL1:L₁≤Real.log (10*(Q:ℝ)):=(le_max_right _ _).trans hL
  have hCh:Chain Deg.d Q P.F.n c:=by rwa [hn]
  have hInitial:=hInit Q hQ hL0 hChain P
  have hSim:=h94 P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ hCh
  have hW':∀ i:ℤ,D'.W i 0=orbitPoint Deg.d c 0 (idx P.F.n i):=by
    intro i;rw [hn];exact hW i
  exact center_metric_from_frame Z D' P.F hn hk P.hc hW' P.hS P.hContact P.G P.T P.hT P.hTau
    (hL₁.trans hL1) (by rw [hU];exact log10_sq_le_UU hQ)
    (fun hα hPair hNF hEnd hs=>hRad P.F c P.hc P.G P.T P.hS P.hT P.hTau _ hL1 hInitial hSim 1 hidx hα hPair hNF hEnd hs)

end GeneralMultibrot.ActualSibling19
