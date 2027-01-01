/- Exact ready-to-transport center record extracted from same-pair actual enclosure: the excluded disk union and the interior phase-one disk are made explicit in the form used by the concrete physical loop theorem. -/
module
public import GeneralMultibrot.ActualContainChainEnclosure
public import GeneralMultibrot.UnboundedPLYEnclosingLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContainChainEnclosure
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterCurveLabel GeneralMultibrot.UnboundedActualCapJordanPower
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
set_option maxHeartbeats 1400000
variable [Deg:CuspDegree]

/-- The source enclosure already contains the exact pair and curve.
This projection packages its true geometric input for the ordinary
motion theorem with no re-selection of a characteristic pair. -/
theorem actual_prepare_center_enclosure {C B S:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)
    (H:EnclosureWithCurve P B S):
    ∃a b:ℝ,a < b∧b < a+1∧
      Tendsto (fun t=>physicalStrip Deg.hd c (t,a)) (𝓝[>]0) (𝓝 (P.G.H 1 1))∧
      Tendsto (fun t=>physicalStrip Deg.hd c (t,b)) (𝓝[>]0) (𝓝 (P.G.H 1 1))∧
      (phaseAngle a)^(Deg.d^P.F.n)=phaseAngle a∧(phaseAngle b)^(Deg.d^P.F.n)=phaseAngle b∧
      (∀θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (P.G.H 1 1))∧
      orbitPoint Deg.d c 0 1∈connectedComponentIn
        (actualClosedRay Deg.hd c a (P.G.H 1 1)∪actualClosedRay Deg.hd c b (P.G.H 1 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2))∧
      let X:=Real.log (10*(Q:ℝ))
      let l:=⌈4*X^2⌉₊
      let U:=connectedComponentIn (((criticalIter Deg.d c)^[l*P.F.n])⁻¹'
        sectorBelow Deg.hd c a b 1 (P.G.H 1 1)) (orbitPoint Deg.d c 0 1)
      let D:Fin P.F.n → Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.val)
        (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 j.val)/(16*S))
      let A₀:=⋃j:{j:Fin P.F.n//j.val≠1},D j.1
      IsOpen U∧Bornology.IsBounded U∧IsConnected U∧
      (∃J:ℝ → ℂ,∃T:Set ℝ,CenterCurve Deg.hd c (l*P.F.n) a b (P.G.H 1 1) U J T)∧
      ((criticalIter Deg.d c)^[P.F.n] (P.G.H 1 1)=P.G.H 1 1)∧
      closedBall (orbitPoint Deg.d c 0 1) (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 1)/(16*S))⊆U∧
      (∀i:Fin P.F.n,i.val≠1 → D i⊆A₀)∧IsOpen (closure U∪A₀)ᶜ∧
      ∃γ:ℝ → ℂ,Enclosing (closure U) A₀ γ∧PwSmooth γ∧len (closure U∪A₀)ᶜ γ≤ENNReal.ofReal (Real.exp (B*Real.sqrt X)):=by
  obtain ⟨a,b,hab,hb1,haLand,hbLand,haP,hbP,hGap,hBase,hDisk,hBasin,hUo,hUb,hUc,hαP,hChart,hCurve,γ,hγ,hγ0,hγI,hγOff,hγW,hγOut,hγLen⟩:=H
  have hn:1 < P.F.n:=by change 1 < P.F.k*P.F.nm;have :=P.F.two_le;have :=P.F.nm_pos;nlinarith
  let X:=Real.log (10*(Q:ℝ))
  let l:=⌈4*X^2⌉₊
  let U:=connectedComponentIn (((criticalIter Deg.d c)^[l*P.F.n])⁻¹'
        sectorBelow Deg.hd c a b 1 (P.G.H 1 1)) (orbitPoint Deg.d c 0 1)
  let D:Fin P.F.n → Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.val)
        (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 j.val)/(16*S))
  let A₀:=⋃j:{j:Fin P.F.n//j.val≠1},D j.1
  have hD1:D ⟨1,hn⟩⊆U:=by
    have he:=hDisk ⟨1,hn⟩
    rw [P.hS] at he
    have hSub:P.G.H 1 '' ball (0:ℂ) (1/2)⊆P.G.H 1 '' ball 0 1:=image_mono (ball_subset_ball (by norm_num))
    exact he.trans (hSub.trans hBasin)
  have hDi:∀i:Fin P.F.n,i.val≠1 → D i⊆A₀:=fun i hi=>subset_iUnion (fun j:{j:Fin P.F.n//j.val≠1}=>D j.1) ⟨i,hi⟩
  have hAclosed:IsClosed A₀:=isClosed_iUnion_of_finite fun j=>isClosed_closedBall
  have hOpen:IsOpen (closure U∪A₀)ᶜ:=(isClosed_closure.union hAclosed).isOpen_compl
  have hγOff':∀t∈Icc (0:ℝ) 1,γ t∈(closure U∪A₀)ᶜ:=by
    intro t ht;have h:=hγOff t ht;simpa only [P.hS] using h
  have hγOut':∀z∈A₀,wind γ z=0:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    exact hγOut j z (by simpa only [P.hS] using hj)
  have hγLen':len (closure U∪A₀)ᶜ γ≤ENNReal.ofReal (Real.exp (B*Real.sqrt X)):=by simpa only [P.hS] using hγLen
  exact ⟨a,b,hab,hb1,haLand,hbLand,haP,hbP,hGap,hBase,hUo,hUb,hUc,hCurve,hαP,hD1,hDi,hOpen,
    γ,⟨hγ.1,hγ0,hγI,hγOff',hγW,hγOut'⟩,hγ,hγLen'⟩

end GeneralMultibrot.ActualContainChainEnclosure
