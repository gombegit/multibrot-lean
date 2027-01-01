/- Exact same-pair center side seed and Prop11.3 capture-ready rays. A common choice of the actual NF Frame constants supplies both the true center cap/curve/short loop and lifted actual rays for ANY same marked adjacent pair satisfying its physical characteristic conditions. -/
module
public import GeneralMultibrot.ActualContainChainEnclosure
public import GeneralMultibrot.UnboundedActualProp113
public import GeneralMultibrot.UnboundedActualMotionBoundaryProfile
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedNonfixedChainSideSeed
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualProp113
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualContainCenterEnclosure GeneralMultibrot.ActualContainChainEnclosure
namespace GeneralMultibrot.ActualContainCenterCaptureSeed
set_option maxHeartbeats 2400000
variable [Deg:CuspDegree]

/-- Actual normalized center ray lifts, true full-return shift, and
all three actual Prop11.3 radius regimes, collectively on one pair. -/
structure CenterRaySeed {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)
    (a b L C₁₇:ℝ)(V:Bool → ℝ → ℂ):Prop where
  ends:∀σ,End Deg.d Deg.hd c (P.F.P 1) (P.T 1).A 0 (pairAngle a b σ) (V σ)
  shift:∀σ m s,V σ (s+(m*P.F.n:ℕ))=(P.F.I 1 P.F.n)^[m] (V σ s)
  radial:∀σ s,
    ((P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L)≤s → ‖V σ s‖<1-1/(P.F.k:ℝ))∧
    (∀x:ℝ,1≤x → x < (P.F.k:ℝ)/2 → (P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*x)≤s → ‖V σ s‖<1-x/P.F.k)∧
    ∀x:ℝ,0 < x → x≤1/4 → (P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*P.F.k*Real.log (2/x))≤s → ‖V σ s‖≤x

/-- One common uniform Frame selects both exact center enclosure and
actual capture-seed rays for its same adjacent pair. No separate
choice of unrelated center or normalized based return is made. -/
theorem actual_chain_cap_and_ray_seed (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C B S Lmin C₁₇:ℝ,1≤C∧1≤B∧1≤S∧1≤Lmin∧1≤C₁₇∧
    (∀{Q p:ℕ}{c:ℂ},1 < p → Chain Deg.d Q p c → Nonempty (ActualNFProfile C Q p c))∧
    ∀{Q p:ℕ}{c:ℂ},2≤Q → Lmin≤Real.log (10*(Q:ℝ)) → Chain Deg.d Q p c → 
      ∀P:ActualNFProfile C Q p c,
      EnclosureWithCurve P B S∧
      ∀a b:ℝ,a < b → b < a+1 → 
      Tendsto (fun t=>physicalStrip Deg.hd c (t,a)) (𝓝[>]0) (𝓝 (P.G.H 1 1)) → 
      Tendsto (fun t=>physicalStrip Deg.hd c (t,b)) (𝓝[>]0) (𝓝 (P.G.H 1 1)) → 
      (phaseAngle a)^(Deg.d^P.F.n)=phaseAngle a → (phaseAngle b)^(Deg.d^P.F.n)=phaseAngle b → 
      (∀θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (P.G.H 1 1)) → 
      orbitPoint Deg.d c 0 1∈connectedComponentIn
        (actualClosedRay Deg.hd c a (P.G.H 1 1)∪actualClosedRay Deg.hd c b (P.G.H 1 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2)) → 
      ∃V:Bool → ℝ → ℂ,CenterRaySeed P a b (Real.log (10*(Q:ℝ))) C₁₇ V:=by
  obtain ⟨C,D,L₀,hC,hD,hL₀,hExist,hInitial⟩:=actual_nonfixed_prop_10_7 E hE
  obtain ⟨L₁,B,S,hL₁,hB,hS,hLoop⟩:=actual_nonfixed_frame_enclosing_loop_with_curve hC (show 0<D by linarith) E hE
  obtain ⟨L₂,X,hL₂,hX,hSide⟩:=actual_nonfixed_chain_side_seed hC (show 0<D by linarith) E hE
  obtain ⟨C₁₇,hC₁₇,hProp⟩:=actual_prop113 (Deg:=Deg) hC hX.le
  let Lmin:=max L₀ (max L₁ L₂)
  have hLmin:1≤Lmin:=hL₀.trans (le_max_left _ _)
  refine ⟨C,B,S,Lmin,C₁₇,hC,hB,hS,hLmin,hC₁₇,hExist,?_⟩
  intro Q p c hQ hL hChain P
  let L:=Real.log (10*(Q:ℝ))
  have hL0:L₀≤L:=(le_max_left L₀ _).trans hL
  have hL1:L₁≤L:=(le_max_left L₁ L₂).trans ((le_max_right L₀ _).trans hL)
  have hL2:L₂≤L:=(le_max_right L₁ L₂).trans ((le_max_right L₀ _).trans hL)
  have hChain':Chain Deg.d Q P.F.n c:=P.n_eq.symm ▸ hChain
  have hp:1<P.F.n:=by change 1<P.F.k*P.F.nm;have :=P.F.two_le;have :=P.F.nm_pos;nlinarith
  have hi:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp)];norm_num
  have hIL:=hInitial Q hQ hL0 hChain P
  refine ⟨hLoop P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ P.k_le hChain' hL1 hIL,?_⟩
  intro a b hab hb1 haLand hbLand haP hbP hGap hBase
  have haL:a∈landingAngles Deg.d Deg.hd c (P.G.H (idx P.F.n 1) 1):=by
    rw [hi];simpa only [landingAngles,Set.mem_ofPred_eq,physicalStrip_eq_angle_ray] using haLand
  have hbL:b∈landingAngles Deg.d Deg.hd c (P.G.H (idx P.F.n 1) 1):=by
    rw [hi];simpa only [landingAngles,Set.mem_ofPred_eq,physicalStrip_eq_angle_ray] using hbLand
  have hSeed:=hSide P.F c P.hc P.G P.T P.hS P.hT P.hw P.hF P.hContact P.hPer P.hTau Q hQ hChain' hL2 hIL 1 hi a b hab hb1 haL hbL
    (by simpa only [hi] using hGap) (by simpa only [hi] using hBase)
  have hQcov:=frame_cover P.F P.G P.T P.hS P.hT 1
  have hBoth:∀σ:Bool,pairAngle a b σ∈landingAngles Deg.d Deg.hd c (P.G.H (idx P.F.n 1) 1):=by
    intro σ;cases σ <;> simp only [pairAngle];exact haL;exact hbL
  have hBothP:∀σ:Bool,(phaseAngle (pairAngle a b σ))^(Deg.d^P.F.n)=phaseAngle (pairAngle a b σ):=by
    intro σ;cases σ <;> simp only [pairAngle];exact haP;exact hbP
  have hEnds:∀σ:Bool,∃V:ℝ → ℂ,End Deg.d Deg.hd c (P.F.P 1) (P.T 1).A 0 (pairAngle a b σ) V:=by
    intro σ
    apply actual_pair_end Deg.hd P.hc P.G hQcov (P.hT 1).A_maps (P.hT 1).A_eq
    simpa only [phaseAngle,ofReal_zero,mul_zero,zero_mul,exp_zero] using hBoth σ
  choose V hV using hEnds
  have hShift:∀σ m s,V σ (s+(m*P.F.n:ℕ))=(P.F.I 1 P.F.n)^[m] (V σ s):=fun σ m s=>
    actual_root_end_shift P.F P.hc P.G P.T P.hS P.hT P.hTau 1 (hBothP σ) (hV σ) m s
  refine ⟨V,⟨hV,hShift,?_⟩⟩
  intro σ s
  exact hProp P.F c P.hc P.G P.T P.hS P.hT P.hTau 1 L a b (hLmin.trans hL) hSeed (pairAngle a b σ)
    (by cases σ <;> simp [pairAngle]) (hBoth σ) (hBothP σ) (V σ) (hV σ) s

end GeneralMultibrot.ActualContainCenterCaptureSeed
