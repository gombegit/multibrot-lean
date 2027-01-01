/- Actual global normalized quasiconformal extension of a true hybrid
coordinate on a neighborhood of the compact little filled set. The
extension retains the principal slope at infinity and the actual
return conjugacy on a smaller open neighborhood. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
public import GeneralMultibrot.ActualAKLSNormalizedStraightening
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
public import GeneralMultibrot.ActualGRExteriorGreenCollar

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.ActualGRExteriorGreenCollar GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualAKLSNormalizedStraightening
namespace GeneralMultibrot.ActualAKLSGlobalHybridChart
set_option maxHeartbeats 3200000

theorem actual_global_normalized_model_chart_hybrid_exists {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c n):
    ∃C:ModelChart T,∃b:NoWanderingDomains.BeltramiCoeff,∃α:ℂ,
      NoWanderingDomains.IsQCAnalytic C.J b ∧ α≠0 ∧
      Tendsto (fun z:ℂ=>C.J z/z) (cobounded ℂ) (𝓝 α)∧
      (∀ᵐ z:ℂ,z∈littleFill T.L→DifferentiableAt ℂ C.J z):=by
  let L:=T.L
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,hOpen,hJV,
    ψ,E,b,α,u,hψd,hψb,hψne,hE,hα,hForm,hμ,hEn⟩:=
    actual_little_return_straightening_normalized hd hn L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0
  have hJ0:J 0=0:=(hχ ⟨0,T.h0⟩).symm.trans hχ0
  have hImg:J '' littleFill L=filledJuliaSet d a:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw [←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  have hKVL:littleFill L⊆L.V:=hKV.trans (hVU.trans (subset_closure.trans L.closureIn))
  have hRep:=actual_straightened_parameter_repellingInfinite hd hn hc ha L T.h0 hJ0 hJc hJi hVo hKV hVU hConj hImg hOpen
  obtain ⟨J',b',hJ',hSlope,W,hWo,hKW,hWV,hEquiv⟩:=
    actual_globalize_normalized_chart (littleFill_isCompact L) ⟨0,T.h0⟩ hKVL L.Vopen T.hVb hψd hψb hE hα hForm hEn
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V':Set ℂ:=V0∩W∩F⁻¹'W
  have hV'o:IsOpen V':=(hVo.inter hWo).inter (hWo.preimage (return_continuous d c n))
  have hV'K:littleFill L⊆V':=fun z hz=>⟨⟨hKV hz,hKW hz⟩,hKW (littleFill_return_invariant L hz)⟩
  have hV'U:V'⊆L.U:=inter_subset_left.trans (inter_subset_left.trans hVU)
  have hJ'0:J' 0=0:=(hEquiv (hKW T.h0)).trans hJ0
  have hC':∀z∈V',J' (F z)=criticalIter d a (J' z):=by
    intro z hz
    rw [hEquiv hz.2,hEquiv hz.1.2,hConj z hz.1.1]
  have hImg':J' '' littleFill L=filledJuliaSet d a:=
    ((hEquiv.mono hKW).image_eq).trans hImg
  have hHybrid:∀ᵐ z:ℂ,z∈littleFill L→DifferentiableAt ℂ J' z:=by
    filter_upwards[hAE] with z hz hzK
    have hEqLocal:J'=ᶠ[𝓝 z]J:=Filter.eventually_of_mem (hWo.mem_nhds (hKW hzK)) (fun w hw=>hEquiv hw)
    exact (hz hzK).congr_of_eventuallyEq hEqLocal
  exact ⟨⟨a,hRep,J',V',hJ'0,hJ'.1.1.continuous.continuousOn,hJ'.1.1.injective.injOn,
    hV'o,hV'K,hV'U,hC',hImg',fun Y hYo _=>hJ'.1.1.isOpenMap Y hYo⟩,b',α,hJ',hα,hSlope,hHybrid⟩

end GeneralMultibrot.ActualAKLSGlobalHybridChart
