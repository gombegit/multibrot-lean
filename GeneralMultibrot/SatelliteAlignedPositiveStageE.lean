/- SPDX-License-Identifier: Apache-2.0
Stage E on the actual closed chart produced by the root-pair family,
not on a separately chosen conformal chart. Its endpoint kap path
and logarithm are literally identical, so the Stage D bound can be
passed to the actual child center. -/
module
public import GeneralMultibrot.SatelliteStageEndpointAlignment

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.SatelliteStageEndpointAlignment
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteAlignedPositiveStageE
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_positive_stage_E_aligned {d:ℕ}(hd:2≤d):
    ∃ K:ℝ,1≤K∧∀ {n:ℕ}{c:ℂ}(hc:c∈attractingPeriodLocus d n)
      (A:HyperbolicMultiplierChart d n c),
      let p:=A.ψ (chartRadius d (1/3):ℂ)
      ∀ {Φ Ψ:ℂ→ℂ},Conf Φ (fatouComponent d p 0)→Φ I=0→
      (∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d 1 (radius (1/3)) z))→
      ∀ hJ:JordanChart Ψ,
      EqOn Ψ (Φ∘toHalfPlane (radius (1/3))) (ball 0 1)→
      ∀ (u:ℂ)(hu:‖u‖=1)(θ:ℝ)(hθ:exp (θ*I)=chi (1/3) u),|θ|≤10→
      ∀ y:ℂ,∀ R:Path (Ψ u) y,∀ ζ:unitInterval→ℂ,
      (∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd p (ζ t))→
      (∀ t,R t∉criticalPrefixSet d p n)→∀ ℓ:ℝ,0≤ℓ→
      Cls (criticalPrefixSet d p n)ᶜ (ed (criticalPrefixSet d p n))
        (fun t:unitInterval=>if h:(t:ℝ)≤1/2 then Ψ (kap (1/3) (log (rootW d (1/3))) θ (2*t))
          else R ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩) ℓ→
      ∃ G:BasinRayFrame,G.z=0∧G.U=fatouComponent d A.center 0∧G.E=criticalPrefixSet d A.center n∧
        (∀ t:unitInterval,0<t→G.R t=logRay d hd A.center (ζ t))∧
        Short G.Eᶜ (ed G.E) G.path (K*(1+ℓ)) := by
  obtain ⟨K,hK,r,hr,hrLow,hrEq,hE⟩:=actual_positive_stage_E hd
  rw [hrEq] at hE
  refine ⟨K,hK,?_⟩
  intro n c hc A p Φ Ψ hΦ hΦ0 hRet hJ hEq u hu θ hθ hθ10 y R ζ hR hAvoid ℓ hℓ hShort
  obtain ⟨Φ',hΦ',hΦ0',hRet',B,hB,hBe,L,hL,hLog,hLim,hStage⟩:=hE hc A
  have hRad:radius (1/3)=(1/2:ℝ):=by norm_num [radius]
  have hRet0:∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d 1 (1/2) z):=by simpa only [hRad] using hRet
  have hEq0:EqOn Ψ (Φ∘toHalfPlane (1/2)) (ball 0 1):=by simpa only [hRad] using hEq
  have hΦeq:EqOn Φ' Φ Hp:=actual_anchored_chart_unique hd norm_one (by norm_num) (by norm_num)
    hΦ' hΦ0' hΦ hΦ0 hRet' hRet0
  have hEqB:EqOn B Ψ (closedBall 0 1):=actual_closed_chart_unique (by norm_num) (by norm_num) hΦeq hB hJ hBe hEq0
  have hU:B u=Ψ u:=hEqB (mem_closedBall_zero_iff.2 hu.le)
  have hL' := child_log_unique hd hLog hLim
  let R':Path (B u) y:=R.cast hU rfl
  have hb:‖(1/2:ℂ)^d‖≤1:=by rw [norm_pow];norm_num;exact pow_le_one₀ (by norm_num) (by norm_num)
  let γ:Path (B ((1/2:ℂ)^d)) y:=
    (mapOn (kapP (q:=1/3) (by norm_num) (by norm_num) hL hb hu.le hLog hθ)
      hB.cont (fun t=>mem_closedBall_zero_iff.2 (kap_norm (by norm_num) (by norm_num) hL t.property.1))).trans R'
  have hγ (t:unitInterval):γ t=(if h:(t:ℝ)≤1/2 then Ψ (kap (1/3) (log (rootW d (1/3))) θ (2*t))
          else R ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩):=by
    dsimp [γ]
    rw [Path.trans_apply]
    split_ifs with h
    · change B (kap (1/3) L θ (2*t))=Ψ (kap (1/3) (log (rootW d (1/3))) θ (2*t))
      rw [←hL']
      exact hEqB (mem_closedBall_zero_iff.2 (kap_norm (by norm_num) (by norm_num) hL (by linarith [t.property.1])))
    · rfl
  have hShort':Short (criticalPrefixSet d p n)ᶜ (ed (criticalPrefixSet d p n)) γ ℓ:=
    (cls_iff γ hγ).1 hShort
  exact hStage u hu θ hθ hθ10 y R' ζ (fun t ht=>hR t ht) hAvoid ℓ hℓ hShort'

end
end GeneralMultibrot.SatelliteAlignedPositiveStageE
