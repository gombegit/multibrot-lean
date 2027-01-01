/- SPDX-License-Identifier: Apache-2.0
Match the actual Stage B frame and Stage C correction with the literal
negative-side root-pair arm. No independently chosen closed chart,
angular lift, or ray tail enters the length bound. -/
module
public import GeneralMultibrot.SatelliteStageEndpointAlignment

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.SatelliteStageEndpointAlignment
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.SatelliteAlignedNegativeStageC
noncomputable section
set_option maxHeartbeats 2300000

/-- Actual external-ray tail, including a physical critical-basin
landing endpoint, misses every immediate Fatou phase. -/
theorem actual_landed_ray_misses_phases {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){x y:ℂ}(hx:x∈frontier (fatouComponent d c 0))
    (R:Path x y)(ζ:unitInterval→ℂ)
    (hR:∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd c (ζ t)):
    ∀ (t:unitInterval)(i:ℕ),R t∉criticalPhase d c i := by
  intro t i hi
  have hInt:=connectedComponentIn_subset _ _ hi
  rcases eq_or_lt_of_le t.property.1 with ht|ht
  · have ht':t=0:=Subtype.ext ht.symm
    subst t
    rw [R.source] at hInt
    exact (TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior 0 hx) hInt
  · have hPos:(0:ℝ)<(ζ t).re:=(hR t ht).1
    have hZero:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hc
    have hPot:=logRay_potential hd (c:=c) (ζ:=ζ t) (by rwa [hZero])
    have hFilled:greenPotential d c (R t)=0:=greenPotential_zero_of_mem_filled hd (interior_subset hInt)
    rw [(hR t ht).2,hPot] at hFilled
    exact hPos.ne' hFilled

theorem actual_landed_ray_misses_prefix {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d)(h0:(0:ℂ)∈interior (filledJuliaSet d c))
    {x y:ℂ}(hx:x∈frontier (fatouComponent d c 0))
    (R:Path x y)(ζ:unitInterval→ℂ)
    (hR:∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd c (ζ t)):
    ∀ t:unitInterval,R t∉criticalPrefixSet d c n := by
  intro t ht
  obtain ⟨j,hj⟩:=ht
  have hInt:orbitPoint d c 0 j∈interior (filledJuliaSet d c):=criticalOrbit_interior_iter hd h0 _
  have hPh:orbitPoint d c 0 j∈criticalPhase d c j:=mem_connectedComponentIn hInt
  exact actual_landed_ray_misses_phases hd hc hx R ζ hR t j (hj ▸ hPh)

def transportDisc {U V:Set ℂ}{a b:ℂ}(hU:U=V)(ha:a=b)(D:ClosedBasinDisc U a):ClosedBasinDisc V b:=
  hU ▸ ha ▸ D

lemma transportDisc_Ψ {U V:Set ℂ}{a b:ℂ}(hU:U=V)(ha:a=b)(D:ClosedBasinDisc U a):
    (transportDisc hU ha D).Ψ=D.Ψ:=by subst V;subst b;rfl

theorem actual_negative_stage_C_aligned {d n k:ℕ}(hd:2≤d)(hk:2≤k)
    {c:ℂ}(hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c)
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1){ξ:ℂ}(hξ:IsPrimitiveRoot ξ k)
    {q:ℝ}(hq:0<q)(hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000)
    {Φ Ψ:ℂ→ℂ}(hΦ:Conf Φ (fatouComponent d (A.ψ μ) 0))(hΦ0:Φ I=0)
    (hConj:∀ z∈Hp,(criticalIter d (A.ψ μ))^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z))
    (hJ:JordanChart Ψ) (hEq:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1)):
    let p:=A.ψ μ
    let a:=Φ (toHalfPlane (radius q) 0)
    let δ:=δd d
    let K:=8192+32768*(7*π+21-2*Real.log δ)/δ+32
    ∀ (G:BasinRayFrame),G.U=criticalPhase d p 0→G.z=a→G.E=cycleMarkSet d p a n→
    ∀ {u:ℂ}(hu:‖u‖=1){y:ℂ}(R:Path (Ψ u) y),
      (∀ t:unitInterval,0<t→G.R t=R t)→
      (∀ t i,i<n→R t∉criticalPhase d p i)→
    ∀ θ:ℝ,exp (θ*I)=chi q u→|θ|≤10→∀ ℓ:ℝ,0≤ℓ→
      Short G.Eᶜ (ed G.E) G.path ℓ→
      Cls (criticalPrefixSet d p (k*n))ᶜ (ed (criticalPrefixSet d p (k*n)))
      (fun t:unitInterval=>if h:(t:ℝ)≤1/2 then Ψ (kap q (log (parentRootW d k ξ q)) θ (2*t))
        else R ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩) (K/q^4*(1+ℓ)) := by
  intro p a δ K G hGU hGz hGE u hu y R hRay hRout θ hθ hθ10 ℓ hℓ hShort
  have hq1:q<1:=(SatelliteFarCut.tiny_products hd hk hq hs).1
  have ht:=radius_in q hq hq1
  obtain ⟨B,hB,hBe,hBbo,L,hLog,hL,hLow,hHigh,hArg,hStage⟩:=actual_negative_stage_C hd hk hc A hμ hξ hq hs hΦ hΦ0 hConj
  have hEqB:EqOn (B 0) Ψ (closedBall 0 1):=actual_closed_chart_unique ht.1.le ht.2
    (fun _ _=>rfl) hB hJ hBe hEq
  have hLeq:=parent_log_unique (d:=d) (k:=k) (ξ:=ξ) hq hLog hArg
  let D:=transportDisc hGU hGz G.D
  have hDΨ:D.Ψ=G.D.Ψ:=transportDisc_Ψ hGU hGz G.D
  let R₀:Path (D.Ψ G.u) G.y:=G.R.cast (congrFun hDΨ G.u) rfl
  have hRmatch:∀t:unitInterval,R₀ t=R t:=
    path_eq_of_positive (fun t ht=>hRay t ht)
  have hR₀:∀t i,i<n→R₀ t∉criticalPhase d p i:=by
    intro t i hi
    rw [hRmatch];exact hRout t i hi
  have hShort':Short (cycleMarkSet d p a n)ᶜ (ed (cycleMarkSet d p a n))
      ((D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) G.u_norm).trans R₀) ℓ:=by
    rw [←hGE]
    apply short_of_eq (γ:=G.path) ?_ hShort
    intro t
    unfold BasinRayFrame.path
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · change G.D.Ψ _=D.Ψ _
      rw [hDΨ]
    · rfl
  obtain ⟨u',hu',hLanding,R',hR',hNext⟩:=hStage D G.u G.u_norm G.y R₀ hR₀ ℓ hℓ hShort'
  have hStart: D.Ψ G.u=Ψ u:=by
    have h:=hRmatch 0
    rwa [R₀.source,R.source] at h
  have hU':u'=u:=hJ.inj (mem_closedBall_zero_iff.2 hu'.le) (mem_closedBall_zero_iff.2 hu.le)
    ((hEqB (mem_closedBall_zero_iff.2 hu'.le)).symm.trans (hLanding.trans hStart))
  have hθ':exp (θ*I)=chi q u':=by rwa [hU']
  obtain ⟨γ,hAv,hShortC,hFirst,hSecond⟩:=hNext θ hθ' hθ10
  have hγ(t:unitInterval):γ t=(if h:(t:ℝ)≤1/2 then Ψ (kap q (log (parentRootW d k ξ q)) θ (2*t))
        else R ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩):=by
    split_ifs with h
    · rw [hFirst t (by linarith),←hLeq]
      exact hEqB (mem_closedBall_zero_iff.2 (kap_norm hq hq1.le hL (by linarith [t.property.1])))
    · rw [hSecond t (lt_of_not_ge h),hR',hRmatch]
  exact (cls_iff γ hγ).2 hShortC

end
end GeneralMultibrot.SatelliteAlignedNegativeStageC
