/- Compose actual B–F for any genuinely nonfixed phase-zero pair and
any requested true universal cover of the child center. The sole
precondition is the actual physical Short path at the parent. -/
module
public import GeneralMultibrot.ActualCenterSatellitePassage
public import GeneralMultibrot.ActualNFLinkPair
public import GeneralMultibrot.ActualReferenceRayExistence
public import GeneralMultibrot.ActualReferenceRadialTransfer
public import GeneralMultibrot.ActualStageDepthChoice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedNonfixedPairs
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.SatelliteActualReferencePath GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterDynamicalLC
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2900000

def ParentPhysicalShort (d:ℕ)(hd:2≤d)(p:ℕ)(a:ℂ)(θ s K:ℝ):Prop:=
  ∀ B:ClosedBasinDisc (fatouComponent d a 0) 0,
    ∃ u:ℂ,∃ hu:‖u‖=1,∃ y:ℂ,∃ R:Path (B.Ψ u) y,
      (∀ t:unitInterval,0<t→R t=logRay d hd a (actualRayLog (phaseAngle θ) ((d:ℝ)^(-s)*t))) ∧
      (∀t,R t∉cycleMarkSet d a 0 p) ∧
      Short (cycleMarkSet d a 0 p)ᶜ (ed (cycleMarkSet d a 0 p)) ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) K

theorem actual_NF_phase_zero_passage {d:ℕ}(hd:2≤d):
    ∃ C:ℝ,1≤C∧∃ e:ℕ,∀{p k:ℕ}{a b:ℂ}(hLink:Link d p k a b),
      ∀ E:ExteriorData d,(∀c,E.chart c=parameterPhi d hd c)→
      ∀ (G:MarkedPhaseFamily d (p*k) b) {α θ:ℝ},
      Pair d (p*k) hd b G 0 α θ→NF d α→
      ∀ {Q A:ℂ→ℂ},Univ (centerMarks d b)ᶜ Q→ContinuousOn A H→
      (∀v∈H,‖A v‖<1)→(∀v∈H,Q (A v)=G.H 0 (exp (-v)))→
      ∀ {L:ℝ→ℂ},End d hd b Q A α θ L→∀ s:ℝ,0≤s→
      ∀ J:ℕ,2≤J→k≤J→
      (d:ℝ)^(-((J*p:ℕ):ℝ))*(d:ℝ)^(k*p)<(d:ℝ)^(-s)→
      (d:ℝ)^(-((J*(p*k):ℕ):ℝ))*(d:ℝ)^(k*p)<(d:ℝ)^(-s)→
      ∀ K:ℝ,0≤K→ParentPhysicalShort d hd p a θ s K→
      PairLen d (p*k) b G Q A α L s (C*(J:ℝ)^e*(1+K)):=by
  obtain ⟨C,hC,e,hPass⟩:=actual_center_satellite_passage hd
  let C':ℝ:=(4*(4000*(512/(1/2:ℝ)^4)))*C
  have hC':1≤C':=by dsimp [C'];norm_num;linarith
  refine ⟨C',hC',e,?_⟩
  intro p k a b hLink E hE G α θ hPair hNF Q A hQ hAc hAm hAe L hL s hs J hJ hkJ hζ hζ' K hK hStart
  have hp:=hLink.ha.periodic.1
  have hk:=hLink.hk
  have hpk:0<p*k:=Nat.mul_pos hp (by omega)
  let x:=G.H 0 (phaseAngle α)
  obtain ⟨hBd,hNFx,hNFθ,m,hm,hPhase,hPx⟩:=actual_nonfixed_pair_ray_data hd hLink.hb G hpk hPair hNF
  obtain ⟨a₀,b₀,ha₀,hb₀,Ap,Ac,Fp,Fc,η,z,hAp,hAcC,hFp,hEp,hFc,hEc,hη,hPrim,hAttach,hCl,hz,hzμ⟩:=hLink.mark
  have hxb:x∈frontier (fatouComponent d Ac.center 0):=by change G.H 0 (phaseAngle α)∈_ ;simpa [orbitPoint,hAcC] using hBd
  have hN':(criticalIter d Ac.center)^[p*k] x≠x:=by rw [hAcC];exact hNFx
  have hxR:Tendsto (GeneralMultibrot.DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) Ac.center (phaseAngle θ)) (𝓝[>] 0) (𝓝 x):=by rw [hAcC];exact hPair.lands
  have hPrim':IsPrimitiveRoot (cycleMultiplier d (Fc 1) z p) k:=by rwa [hzμ]
  obtain ⟨B,hP⟩:=hPass hk hm ha₀ hb₀ Ap Ac Fp Fc hFp hFc hEp hEc η z hη hAttach.symm hz hPrim' hzμ.symm E hE
  let B₀:ClosedBasinDisc (fatouComponent d a 0) 0:=hAp ▸ B
  have hB₀:B₀.Ψ=B.Ψ:=by
    dsimp [B₀]
    cases hAp
    rfl
  obtain ⟨u,hu,y,R,hR,hAvoid,hS⟩:=hStart B₀
  let R':Path (B.Ψ u) y:=R.cast (congrFun hB₀ u).symm rfl
  have hR':∀t:unitInterval,0<t→R' t=logRay d hd Ap.center (actualRayLog (phaseAngle θ) ((d:ℝ)^(-s)*t)):=by
    intro t ht
    exact (show R' t=R t from rfl).trans ((hR t ht).trans (congrArg (fun c=>logRay d hd c (actualRayLog (phaseAngle θ) ((d:ℝ)^(-s)*t))) hAp.symm))
  have hAvoid':∀t,R' t∉cycleMarkSet d Ap.center 0 p:=by
    intro t
    intro he
    apply hAvoid t
    exact (congrArg (fun c=>cycleMarkSet d c 0 p) hAp) ▸ he
  have hS':Short (cycleMarkSet d Ap.center 0 p)ᶜ (ed (cycleMarkSet d Ap.center 0 p)) ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R') K:=by
    rw [show cycleMarkSet d Ap.center 0 p=cycleMarkSet d a 0 p from congrArg (fun c=>cycleMarkSet d c 0 p) hAp]
    refine short_of_eq (γ:=((B₀.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R)) ?_ hS
    intro t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · change B₀.Ψ _=B.Ψ _
      rw [hB₀]
    · rfl
  obtain ⟨G₂,hGz,hGU,hGE,hGR,hGS⟩:=hP (phaseAngle θ) x (norm_phaseAngle θ) hPhase hNFθ hxR hxb hN' J hJ hkJ
    ((d:ℝ)^(-s)) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<d by omega)) _) hζ hζ' u hu y R' hR' hAvoid' K hK hS'
  have hbM:b∈multibrotSet d:=(center_finite_interiority hd hLink.hb).2.2
  obtain ⟨Rb,hRb,hRbLog⟩:=actual_reference_ray_exists hd hbM hPair.lands s
  obtain ⟨D,hD⟩:=G.chart 0 hpk.le
  have hChart:JordanChart (G.H 0):=actual_phase_jordan G hpk
  have hBo:BijOn (G.H 0) (ball 0 1) (fatouComponent d b 0):=by
    rw [hD]
    simpa [orbitPoint] using D.bijInner
  have hB0:G.H 0 0=0:=by rw [hD,D.base];simp [orbitPoint]
  have hGU':G₂.U=fatouComponent d b 0:=by rwa [hAcC] at hGU
  have hGR':∀t:unitInterval,0<t→G₂.R t=Rb t:=by
    intro t ht
    exact ((hGR t ht).trans (by rw [hAcC])).trans (hRbLog t ht).symm
  have hSout:=actual_frame_short_to_reference hChart hBo hB0 G₂ hGU' hGz (norm_phaseAngle α) Rb hGR' hGS
  have hEqMarks:criticalPrefixSet d Ac.center (p*k)=centerMarks d b:=by
    rw [hAcC,centerMarks_eq hLink.hb]
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [hGE,hEqMarks] at hSout
  have hOut:=actual_stage_F_reference hd hLink.hb G hpk hQ hAc hAm hAe hs hL Rb hRb hSout
  apply hOut.mono
  apply le_of_eq
  dsimp [C']
  ring

end GeneralMultibrot.ActualMotionQuasisymmetry
