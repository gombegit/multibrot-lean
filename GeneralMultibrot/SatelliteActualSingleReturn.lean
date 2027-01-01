/- SPDX-License-Identifier: Apache-2.0
Exact single parent return of the actual two-mark normalized pair
chart, recovered by uniqueness from its verified p*k return. -/
module
public import GeneralMultibrot.SatelliteActualPairRayFollow

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteMovingJointChart
open GeneralMultibrot.SatelliteTwoMarkRootLimit GeneralMultibrot.SatelliteActualPairPathModels
open GeneralMultibrot.SatellitePrescribedAttractingModel GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.SatelliteActualParentReturn GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteActualSingleReturn
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_parent_single_return {d p k:ℕ} (hd:2≤d) (hk:0<k)
    {cp:ℂ} (hcp:cp∈attractingPeriodLocus d p) (Ap:HyperbolicMultiplierChart d p cp)
    {ξ ζ:ℂ} (hξ:IsPrimitiveRoot ξ k) (hζ:ζ∈ball (0:ℂ) 1)
    {s:ℝ} (hs:s∈Ioo (-1:ℝ) 0)
    (hζμ:ζ^(d-1)=ξ*(criticalMultiplier d (widthParam s):ℂ))
    {Φ:ℂ→ℂ} (hΦ:Conf Φ (fatouComponent d (Ap.ψ ζ) 0)) (hBase:Φ I=0)
    (hReturn:∀ z∈Hp,(criticalIter d (Ap.ψ ζ))^[p*k] (Φ z)=Φ (moving d k ξ s z)):
    ∀ z∈Hp,(criticalIter d (Ap.ψ ζ))^[p] (Φ z)=Φ (normalizedReturn d ξ (widthParam s) z) := by
  have ht:=widthParam_in (by rw [abs_of_neg hs.2];linarith [hs.1]) hs.2.ne
  have hs':s∈Ioo (-1:ℝ) 1:=⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨Ψ,hΨ,hΨ0,hΨret⟩:=actual_component_chart_prescribed hd hcp Ap hζ
    (hξ.norm'_eq_one (by omega)) ht.1 ht.2 hζμ
  let F:=(criticalIter d (Ap.ψ ζ))^[p]
  let B:=normalizedReturn d ξ (widthParam s)
  have hB:=normalizedReturn_maps (by omega:0<d) (hξ.norm'_eq_one (by omega)) ht.1.le ht.2
  have hI (z:ℂ) (hz:z∈Hp) (j:ℕ):F^[j] (Ψ z)=Ψ (B^[j] z) := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hΨret _ (hB.iterate j hz)
  let v:=moving d k ξ s I
  have hv:v∈Hp:=moving_maps (by omega) hk hξ hs' I_mem
  have hvI:v≠I:=moving_I_nonfixed hd hk hξ hs'
  have hV:Ψ v=Φ v:=by
    have h1:=hI I I_mem k
    change ((criticalIter d (Ap.ψ ζ))^[p])^[k] (Ψ I)=Ψ (B^[k] I) at h1
    rw [←Function.iterate_mul,hΨ0] at h1
    have h2:=hReturn I I_mem
    rw [hBase] at h2
    change (criticalIter d (Ap.ψ ζ))^[p*k] 0=Φ v at h2
    rw [←show v=B^[k] I from moving_neg_actual (by omega) hk hξ hs.2 hs.1 I_mem] at h1
    exact h1.symm.trans h2
  have hEq:EqOn Ψ Φ Hp:=halfplane_two_marks hΦ hΨ.diff (fun _ hz=>hΨ.mem hz) (hΨ0.trans hBase.symm) hv hvI hV
  intro z hz
  rw [←hEq hz,←hEq (hB hz)]
  exact hΨret z hz

theorem actual_pair_parent_single_return {d p k:ℕ} (hd:2≤d) (hk:0<k)
    {cp:ℂ} (hcp:cp∈attractingPeriodLocus d p) (Ap:HyperbolicMultiplierChart d p cp)
    {Fp Fc:ℂ→ℂ} (hEp:EqOn Fp Ap.ψ (ball 0 1))
    {η ξ:ℂ} (hη:‖η‖=1) (hξη:η^(d-1)=ξ) (hξ:IsPrimitiveRoot ξ k)
    {s:ℝ} (hs:s∈Ioo (-1:ℝ) 0) {Φ:ℂ→ℂ}
    (hΦ:Conf Φ (fatouComponent d (pairPath d Fp Fc η s) 0)) (hBase:Φ I=0)
    (hReturn:∀ z∈Hp,(criticalIter d (pairPath d Fp Fc η s))^[p*k] (Φ z)=Φ (moving d k ξ s z)):
    ∀ z∈Hp,(criticalIter d (pairPath d Fp Fc η s))^[p] (Φ z)=Φ (normalizedReturn d ξ (widthParam s) z) := by
  let r:=chartRadius d s
  have hr:=chartRadius_nonzero hd (by rw [abs_of_neg hs.2];linarith [hs.1]) hs.2.ne
  let ζ:=η*(r:ℂ)
  have hζ : ζ∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,show ζ=η*(r:ℂ) from rfl,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg hr.1.1.le]
    exact hr.1.2
  have hζμ:ζ^(d-1)=ξ*(criticalMultiplier d (widthParam s):ℂ):=by
    dsimp only [ζ];rw [mul_pow,hξη,←Complex.ofReal_pow,hr.2.1]
  have hPath:pairPath d Fp Fc η s=Ap.ψ ζ:=by
    rw [show pairPath d Fp Fc η s=Fp ζ by simp [pairPath,hs.2.not_ge,ζ,r],hEp hζ]
  rw [hPath] at hΦ hReturn ⊢
  exact actual_parent_single_return hd hk hcp Ap hξ hζ hs hζμ hΦ hBase hReturn

end
end GeneralMultibrot.SatelliteActualSingleReturn
