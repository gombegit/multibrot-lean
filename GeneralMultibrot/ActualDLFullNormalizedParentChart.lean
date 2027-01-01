/- A true normalized full parent chart for the DL geometry.
No tracked-combinatorics hypothesis beyond the actual marked
polynomial-like return: globalize the genuine local hybrid
chart, shrink the physical return into its conjugacy domain
with EXACT same filled set, and calibrate the actual old
beta access to the normalized angle-zero ray. Retain nonzero
affine slope at infinity. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualDLNormalizeModelBeta
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualAKLSGlobalHybridChart GeneralMultibrot.ActualAKLSNormalizedStraightening
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualDLNormalizeModelBeta
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualDLFullNormalizedParentChart
set_option maxHeartbeats 3000000

theorem actual_full_parent_chart_exists {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d)(T:MarkedReturnData d n c):
    ∃P:MarkedReturnData d n c,∃a:ℂ,∃J:ℂ≃ₜℂ,∃α:ℂ,
      littleFill P.L=littleFill T.L∧a∈RepellingInfinite d∧J 0=0∧
      (∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))∧
      J ''littleFill P.L=filledJuliaSet d a∧α≠0∧
      Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α):=by
  let L:=T.L
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,hOpen,hJV,
    ψ,E,b,α,u,hψd,hψb,hψne,hE,hα,hForm,hμ,hEn⟩:=
    actual_little_return_straightening_normalized hd hn L T.component T.connected T.bounded T.full T.skip T.zero
  have hJ0:J 0=0:=(hχ ⟨0,T.zero⟩).symm.trans hχ0
  have hImg:J ''littleFill L=filledJuliaSet d a:=by
    ext w;constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw[←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  have hKVL:littleFill L⊆L.V:=hKV.trans (hVU.trans (subset_closure.trans L.closureIn))
  have hRep:=actual_straightened_parameter_repellingInfinite hd hn hc ha L T.zero hJ0 hJc hJi hVo hKV hVU hConj hImg hOpen
  obtain ⟨J',b',hJ',hSlope,W,hWo,hKW,hWV,hEquiv⟩:=
    actual_globalize_normalized_chart (littleFill_isCompact L) ⟨0,T.zero⟩ hKVL L.Vopen T.bounded hψd hψb hE hα hForm hEn
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V':Set ℂ:=V0∩W∩F⁻¹'W
  have hV'o:IsOpen V':=(hVo.inter hWo).inter (hWo.preimage (return_continuous d c n))
  have hV'K:littleFill L⊆V':=fun z hz=>⟨⟨hKV hz,hKW hz⟩,hKW (littleFill_return_invariant L hz)⟩
  have hJ'0:J' 0=0:=(hEquiv (hKW T.zero)).trans hJ0
  have hC':∀z∈V',J' (F z)=criticalIter d a (J' z):=by
    intro z hz
    rw[hEquiv hz.2,hEquiv hz.1.2,hConj z hz.1.1]
  have hImg':J' ''littleFill L=filledJuliaSet d a:=((hEquiv.mono hKW).image_eq).trans hImg
  obtain ⟨P,hP,_,hPV⟩:=actual_little_return_shrink_into_open hd hn T hV'o hV'K
  have hPU:P.L.U⊆V':=(subset_closure.trans P.L.closureIn).trans (subset_closure.trans hPV)
  have hImgP:J' ''littleFill P.L=filledJuliaSet d a:=by rw[hP];exact hImg'
  let JH:ℂ≃ₜℂ:=hJ'.1.1.homeomorph J'
  exact ⟨P,a,JH,α,hP,hRep,hJ'0,fun z hz=>hC' z (hPU hz),hImgP,hα,hSlope⟩

theorem actual_full_beta_normalized_parent_chart {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c β:ℂ}(hc:c∈RepellingInfinite d)(T:MarkedReturnData d n c)
    (hβ:β∈littleFill T.L){A:ℝ}(hA:A∈landingAngles d hd c β)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    ∃P:MarkedReturnData d n c,∃a:ℂ,∃J:ℂ≃ₜℂ,∃α:ℂ,
      littleFill P.L=littleFill T.L∧a∈RepellingInfinite d∧J 0=0∧
      (∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))∧
      J ''littleFill P.L=filledJuliaSet d a∧α≠0∧
      Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α)∧
      (0:ℝ)∈landingAngles d hd a (J β)∧criticalIter d a (J β)=J β:=by
  obtain ⟨P,a,J,α,hP,ha,h0,hConj,hImg,hα,hSlope⟩:=actual_full_parent_chart_exists hd hn hc T
  have hb:β∈littleFill P.L:=hP.symm ▸ hβ
  obtain ⟨a',J',ha',hJ'0,hC',hI',hβ',ω,hω,_,hJ'⟩:=actual_normalize_beta_model hd hn hc.1 ha P.L J h0 hConj hImg hb hA hAP
  have hω0:ω≠0:=by
    intro he
    rw[he,zero_pow (by omega:d-1≠0)] at hω
    exact zero_ne_one hω
  have hS':Tendsto (fun z:ℂ=>J' z/z) (cobounded ℂ) (𝓝 (ω*α)):=by
    have hconst:Tendsto (fun _:ℂ=>ω) (cobounded ℂ) (𝓝 ω):=tendsto_const_nhds
    exact (hconst.mul hSlope).congr (fun z=>by change ω*(J z/z)=J' z/z;rw[hJ',mul_div_assoc])
  have hFix':criticalIter d a' (J' β)=J' β:=by
    have h:=image_ray_lands hd (globalChart d hd) ha'.1 (norm_phaseAngle 0) 1 hβ'
    have he:(phaseAngle 0)^(d^1)=phaseAngle 0:=by simp[phaseAngle]
    rw[he] at h
    exact tendsto_nhds_unique h hβ'
  exact ⟨P,a',J',ω*α,hP,ha',hJ'0,hC',hI',mul_ne_zero hω0 hα,hS',hβ',hFix'⟩

end GeneralMultibrot.ActualDLFullNormalizedParentChart
