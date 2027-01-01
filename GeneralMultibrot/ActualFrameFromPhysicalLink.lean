/- Construct the genuine uniform finite-center Frame at each actual
satellite Link, with no extra multiplier-chart or angular-order
premises. The normalized chart is rebased to its actual center. -/
module
public import GeneralMultibrot.UnboundedActualUniformSatelliteFrame
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.ActualRootRadiusInverse
public import GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualUniformSatelliteFrame
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.CenterContactDynamics GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.ActualSatelliteNoSecondChildLimit GeneralMultibrot.UnboundedActualCenterPortraitRotation
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2300000

def actual_rebase_center_chart {d p:ℕ}{c:ℂ}(B:HyperbolicMultiplierChart d p c):
    HyperbolicMultiplierChart d p B.center:=by
  have he:connectedComponentIn (hyperbolicLocus d) c=connectedComponentIn (hyperbolicLocus d) B.center:=connectedComponentIn_eq B.center_mem
  exact ⟨B.center,he ▸ B.center_mem,B.center_exact,B.ψ,B.χ,B.ψ_zero,B.ψ_analytic,B.ψ_deriv_ne,
    he ▸ B.ψ_maps,he ▸ B.χ_analytic,he ▸ B.χ_maps,B.left_inverse,he ▸ B.right_inverse,B.normalize⟩

lemma actual_primitive_rotation_index {k:ℕ}(hk:2≤k){ξ:ℂ}(hξ:IsPrimitiveRoot ξ k):
    ∃ ν<k,∃ ν':ℤ,ξ=phaseAngle ((ν:ℝ)/k) ∧ (k:ℤ)∣(ν:ℤ)*ν'-1:=by
  letI:NeZero k:=⟨by omega⟩
  have hz:=phase_positive_primitive k (by omega:k>0)
  obtain ⟨ν,hν,hEq⟩:=hz.eq_pow_of_pow_eq_one hξ.pow_eq_one
  have hPow:IsPrimitiveRoot ((phaseAngle (1/(k:ℝ)))^ν) k:=hEq.symm ▸ hξ
  have hCo:Nat.Coprime ν k:=(hz.pow_iff_coprime (by omega) ν).1 hPow
  have hG:Int.gcd (ν:ℤ) (k:ℤ)=1:=by simpa [Nat.Coprime] using hCo
  have hBez:=Int.gcd_eq_gcd_ab (ν:ℤ) (k:ℤ)
  rw [hG,Int.ofNat_one] at hBez
  refine ⟨ν,hν,Int.gcdA (ν:ℤ) (k:ℤ),?_,?_⟩
  · rw [←hEq,←phaseAngle_pow]
    congr 1
    ring
  · exact ⟨-Int.gcdB (ν:ℤ) (k:ℤ),by linarith⟩

theorem actual_uniform_frame_from_physical_link {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):
    letI:CuspDegree:=⟨d,hd⟩
    ∃ C:ℝ,1≤C∧∀ {p k:ℕ}{a b:ℂ},Link d p k a b→
      ∃ F:Frame C,F.k=k∧F.nm=p∧
        (∀i:ℤ,F.w i=orbitPoint d b 0 (idx (k*p) i))∧
        ((F.S:Set ℂ)=centerMarks d b)∧
        (∀i:ℤ,F.P i 0∈phaseContacts d b (k*p) (idx (k*p) i))∧
        (∀i:ℤ,ExactPeriodicPoint d b (F.P i 0) p)∧
        ∃ (G:MarkedPhaseFamily d (k*p) b) (T:ℤ→CuspTuple),
          (∀i,GoodCusp d (k*p) b G (idx (k*p) i) (F.P i) (T i))∧
          (∀i,F.F i=G.H (idx (k*p) i))∧
          (∀i,(T i).η=F.η i ∧ (T i).y=F.y i ∧ (T i).τ=F.τ i):=by
  letI:CuspDegree:=⟨d,hd⟩
  obtain ⟨C,hC,hFrame⟩:=actual_uniform_physical_satellite_center_frame hd E hE
  refine ⟨C,hC,?_⟩
  intro p k a b hL
  obtain ⟨a₀,b₀,ha₀,hb₀,A,B,F,G,η,z,hA,hB,hF,hFEq,hG,hGEq,hη,hPrim,hAttach,hCl,hz,hzμ⟩:=hL.mark
  let hBC:=actual_rebase_center_chart B
  let B':HyperbolicMultiplierChart d (p*k) b:=hB ▸ hBC
  have hBψ:B'.ψ=B.ψ:=by
    dsimp only [B',hBC]
    cases hB
    rfl
  have hGEq':EqOn G B'.ψ (ball 0 1):=by rwa [hBψ]
  obtain ⟨F',hF',hFEq',hInj',_,_,_⟩:=B.continuous_injective_closedDisk_extension hd hb₀
  have hGG:EqOn G F' (closedBall (0:ℂ) 1):=actual_closed_chart_eqOn hG hF' fun z hz=>(hGEq hz).trans (hFEq' hz).symm
  have hGinj:InjOn G (closedBall (0:ℂ) 1):=fun u hu v hv h=>hInj' hu hv (by rwa [←hGG hu,←hGG hv])
  obtain ⟨ν,_,ν',hν,hInv⟩:=actual_primitive_rotation_index hL.hk hPrim
  obtain ⟨D,hk,hm,_,_,hw,hS,hContact,G',T,hT,hDF,hTau⟩:=
    hFrame p k hL.hk a₀ b ha₀ hL.hb A B' F G hF hFEq hG hGEq' hGinj hCl η hη hPrim hAttach ν ν' hν hInv
  have hPrimZ:IsPrimitiveRoot (cycleMultiplier d (G 1) z p) k:=by rwa [hzμ]
  have hCon:=actual_satellite_center_has_contact hd hL.hk E hE hL.hb hCl hz hPrimZ
  obtain ⟨q₀,g,hg,hgN,hgDiv,hgRep,hQ,_⟩:=actual_center_contact_classification hd hL.hb hCon
  obtain ⟨q₁,hq₁,hq₁M,hRot⟩:=actual_satellite_center_contact_rotation hd hL.hk E hE hL.hb hCon hCl hz hPrimZ (hzμ.trans hν) hInv
  have hq₁Eq:q₁=orbitPoint d b q₀ 1:=by rw [hQ 1] at hq₁;exact hq₁
  have hq₁P':ExactPeriodicPoint d b (orbitPoint d b q₀ 1) p:=hq₁Eq ▸ hq₁M
  have hgEq:g=p:=(exact_periodic_shift hg 1).2.symm.trans hq₁P'.2
  have hqM:ExactPeriodicPoint d b q₀ p:=hgEq ▸ hg
  have hPer(i:ℤ):ExactPeriodicPoint d b (D.P i 0) p:=by
    have hh:=hContact i
    rw [Nat.mul_comm k p,hQ] at hh
    have he:D.P i 0=orbitPoint d b q₀ (idx (k*p) i):=by simpa only [mem_singleton_iff,Nat.mul_comm] using hh
    exact he.symm ▸ exact_periodic_shift hqM _
  exact ⟨D,hk,hm,hw,hS,hContact,hPer,G',T,hT,hDF,hTau⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
