/- Actual center cap enclosing loop from the closed genuine NF Prop10.7.
No assumed pair length nor symbolic loop; every named center of a
non-main chain and every sufficiently large Q has the physical loop. -/
module
public import GeneralMultibrot.ActualNFProp107Closed
public import GeneralMultibrot.UnboundedNonfixedFrameShortLoop
public import GeneralMultibrot.ActualContainCenterEnclosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualCenterCapPhysical
open GeneralMultibrot.UnboundedActualFrameCharacteristicCap
open GeneralMultibrot.UnboundedActualShortLoopNumbers
open GeneralMultibrot.UnboundedActualFrameArmLength GeneralMultibrot.UnboundedActualBaseWireInj
open GeneralMultibrot.UnboundedActualArmMetric GeneralMultibrot.UnboundedActualBaseLogVariation
open GeneralMultibrot.UnboundedActualCenterShortLoop GeneralMultibrot.UnboundedActualCenterEnclosingLoop GeneralMultibrot.UnboundedActualCapLocalization
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.UnboundedFrameAllPhaseSpacing
open GeneralMultibrot.UnboundedActualChainSideSeed GeneralMultibrot.UnboundedActualLemma111
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualCapSideSeed
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedPLYNetLoop (S₀ Sh)
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.UnboundedActualCenterArmLength GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.CanonicalFullContinuum (exterior_pair_exists)
open GeneralMultibrot.UnboundedNonfixedChainSideSeed GeneralMultibrot.UnboundedNonfixedLemma111
open GeneralMultibrot.UnboundedNonfixedFrameEnclosingLoop GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualContainCenterEnclosure
open GeneralMultibrot.UnboundedActualCenterCurveLabel GeneralMultibrot.UnboundedActualCapJordanPower
namespace GeneralMultibrot.ActualContainChainEnclosure
set_option maxHeartbeats 3400000
variable [Deg:CuspDegree]


def EnclosureWithCurve {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)(B S:ℝ):Prop:=
  ∃ α β:ℝ,α<β∧β<α+1∧
        Tendsto (fun t=>physicalStrip Deg.hd c (t,α)) (𝓝[>]0) (𝓝 (P.G.H 1 1))∧
        Tendsto (fun t=>physicalStrip Deg.hd c (t,β)) (𝓝[>]0) (𝓝 (P.G.H 1 1))∧
        (phaseAngle α)^(Deg.d^P.F.n)=phaseAngle α∧(phaseAngle β)^(Deg.d^P.F.n)=phaseAngle β∧
        (∀θ∈Ioo α β,θ∉landingAngles Deg.d Deg.hd c (P.G.H 1 1))∧
        orbitPoint Deg.d c 0 1∈connectedComponentIn
          (actualClosedRay Deg.hd c α (P.G.H 1 1)∪actualClosedRay Deg.hd c β (P.G.H 1 1))ᶜ
          (physicalStrip Deg.hd c (1,(α+β)/2))∧
        let L:=Real.log (10*(Q:ℝ))
        let l:=⌈4*L^2⌉₊
        let Pl:=connectedComponentIn (((criticalIter Deg.d c)^[l*P.F.n])⁻¹'
          sectorBelow Deg.hd c α β 1 (P.G.H 1 1)) (orbitPoint Deg.d c 0 1)
        let D:Fin P.F.n→Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.val)
          (spacing (P.F.S:Set ℂ) (orbitPoint Deg.d c 0 j.val)/(16*S))
        (∀ j:Fin P.F.n,D j⊆P.G.H j.val '' ball 0 (1/2))∧
        P.G.H 1 '' ball 0 1⊆Pl∧
        IsOpen Pl∧Bornology.IsBounded Pl∧IsConnected Pl∧
        ((criticalIter Deg.d c)^[P.F.n] (P.G.H 1 1)=P.G.H 1 1)∧
        Nonempty (ClosedPowerChart Pl (sectorBelow Deg.hd c α β 1 (P.G.H 1 1)) ((criticalIter Deg.d c)^[l*P.F.n]) (orbitPoint Deg.d c 0 1) (Deg.d^l))∧
        (∃ J:ℝ→ℂ,∃ T':Set ℝ,CenterCurve Deg.hd c (l*P.F.n) α β (P.G.H 1 1) Pl J T')∧
        ∃ γ:ℝ→ℂ,PwSmooth γ∧γ 0=γ 1∧InjOn γ (Ico 0 1)∧
          (∀ t∈Icc (0:ℝ) 1,γ t∈(closure Pl∪⋃ j:{j:Fin P.F.n // j.val≠1},D j.1)ᶜ)∧
          (∀ z∈closure Pl,wind γ z=1∨wind γ z= -1)∧
          (∀ j:{j:Fin P.F.n // j.val≠1},∀z∈D j.1,wind γ z=0)∧
          len (closure Pl∪⋃ j:{j:Fin P.F.n // j.val≠1},D j.1)ᶜ γ≤ENNReal.ofReal (Real.exp (B*Real.sqrt L))

theorem actual_chain_cap_enclosure_with_curve (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C B S Lmin:ℝ,1≤C∧1≤B∧1≤S∧1≤Lmin∧
    (∀{Q p:ℕ}{c:ℂ},1<p→Chain Deg.d Q p c→Nonempty (ActualNFProfile C Q p c))∧
    ∀{Q p:ℕ}{c:ℂ},2≤Q→Lmin≤Real.log (10*(Q:ℝ))→Chain Deg.d Q p c→
      ∀P:ActualNFProfile C Q p c,EnclosureWithCurve P B S:=by
  obtain ⟨C,D,L₀,hC,hD,hL₀,hExist,hInitial⟩:=actual_nonfixed_prop_10_7 E hE
  obtain ⟨L₁,B,S,hL₁,hB,hS,hLoop⟩:=actual_nonfixed_frame_enclosing_loop_with_curve hC (show 0<D by linarith) E hE
  refine ⟨C,B,S,max L₀ L₁,hC,hB,hS,hL₀.trans (le_max_left _ _),hExist,?_⟩
  intro Q p c hQ hL hChain P
  have hChain':Chain Deg.d Q P.F.n c:=P.n_eq.symm ▸ hChain
  exact hLoop P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ P.k_le hChain'
    ((le_max_right _ _).trans hL) (hInitial Q hQ ((le_max_left _ _).trans hL) hChain P)

end GeneralMultibrot.ActualContainChainEnclosure
