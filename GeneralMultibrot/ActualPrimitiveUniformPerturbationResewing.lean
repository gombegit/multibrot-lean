/- All larger-frame perturbation constants selected from degree-only
source radius and cutoff bounds, before any chart election. Compact
subframe and subsequent recentering use a fixed radius margin. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactSubframe
public import GeneralMultibrot.ActualPrimitiveTinyFixedLargerFrameRoom
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
open GeneralMultibrot.ActualPrimitiveCompactSubframe
namespace GeneralMultibrot.ActualPrimitiveUniformPerturbationResewing
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_uniform_perturbation_resewing_constants {d:ℕ}(hd:2≤d)
    {b B r₀ ρ:ℝ}(hb:0<b)(hB:0<B)(hr₀:0<r₀)(hr₀1:r₀<1)(hρ:0≤ρ)(hρ1:ρ<1):
    ∃s σ ρ₀ b₀ M₀ Δ ξ:ℝ,
      r₀<s∧(1:ℝ)/2<s∧s<1∧ρ<s^d∧0≤ρ₀∧(1:ℝ)/2<σ∧σ<1∧ρ₀<σ^d∧
      0<b₀∧0<M₀∧1≤Δ∧0<ξ∧
      (∀{G:ℂ→ℂ}(L:Frame d G)
        (hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
        (hFill:fill L⊆L.source.φ ''closedBall (0:ℂ) r₀)
        (hSrc:b≤‖deriv L.source.φ 0‖)(hTar:‖deriv L.target.φ 0‖≤B),
        ∃M:Frame d G,closure M.U⊆L.U∧closure M.V⊆L.V∧fill M=fill L∧
          (∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)∧
          b₀≤‖deriv M.source.φ 0‖∧
          (∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀))∧
      (∀{y:ℂ}(hy:y∈multibrotSet d){F:ℂ→ℂ}(M:Frame d F)(hZero:(0:ℂ)∈fill M)
        (hCut:∀z∈closure M.U,‖M.target.ψ z‖≤(1+ρ₀/σ^d)/2)
        (hRat:‖deriv M.target.φ 0‖≤(4*M₀/b₀)*‖deriv M.source.φ 0‖)
        (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
        (hJ₀Img:J₀ ''fill M=filledJuliaSet d y)
        {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)
        (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
        (hAE₀:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J₀ z),
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill M=filledJuliaSet d y∧
          (∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z))):=by
  have hPow:Continuous (fun t:ℝ=>t^d):=continuous_id.pow d
  have hsPow:∀ᶠ s:ℝ in 𝓝[<](1:ℝ),ρ<s^d:=
    (hPow.continuousAt.eventually (Ioi_mem_nhds (show ρ<(1:ℝ)^d by simpa using hρ1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hsρ⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (max_lt hr₀1 (by norm_num: (1:ℝ)/2<1)))).and hsPow).exists
  have hs0:0<s:=hr₀.trans ((le_max_left _ _).trans_lt hs.1)
  have hsr:r₀<s:=(le_max_left _ _).trans_lt hs.1
  have hsh:(1:ℝ)/2<s:=(le_max_right _ _).trans_lt hs.1
  let ρ₀:=ρ/s^d
  have hρ₀:0≤ρ₀:=div_nonneg hρ (pow_nonneg hs0.le _)
  have hρ₀1:ρ₀<1:=(div_lt_one (pow_pos hs0 _)).2 hsρ
  have hσPow:∀ᶠ σ:ℝ in 𝓝[<](1:ℝ),ρ₀<σ^d:=
    (hPow.continuousAt.eventually (Ioi_mem_nhds (show ρ₀<(1:ℝ)^d by simpa using hρ₀1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ,hσ,hσρ⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (by norm_num:(1:ℝ)/2<1))).and hσPow).exists
  let b₀:=b/2
  let M₀:=12*B
  have hb₀:0<b₀:=half_pos hb
  have hM₀:0<M₀:=by dsimp[M₀];positivity
  have hσ0:0<σ:=by linarith[hσ.1]
  have hρcut:0≤(1+ρ₀/σ^d)/2:=by positivity
  have hρcut1:(1+ρ₀/σ^d)/2<1:=by
    have h:ρ₀/σ^d<1:=(div_lt_one (pow_pos hσ0 _)).2 hσρ
    linarith
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_framed_hybrid_exact_connected_label hd hρcut hρcut1
    (by positivity:0<4*M₀/b₀) (by norm_num:0<(1:ℝ))
  let ξ:ℝ:=1/(d:ℝ)
  have hξ:0<ξ:=by dsimp[ξ];positivity
  refine ⟨s,σ,ρ₀,b₀,M₀,Δ,ξ,hsr,hsh,hs.2,hsρ,hρ₀,hσ.1,hσ.2,hσρ,hb₀,hM₀,hΔ,hξ,?_,?_⟩
  · intro G L hCut hFill hSrc hTar
    obtain ⟨M,hMU,hMV,hMK,hSM,hTM,hCutM,hSD,hTD⟩:=actual_compact_subframe (by omega:0<d)
      L hr₀.le hsr hs.2 hρ hsρ hCut hFill
    have hSDn:b₀≤‖deriv M.source.φ 0‖:=by
      rw[hSD,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs0.le]
      dsimp[b₀]
      exact (by nlinarith[hsh, hb, mul_nonneg (sub_nonneg.2 hSrc) hs0.le])
    have hTDn:‖deriv M.target.φ 0‖≤B:=by
      rw[hTD,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le]
      exact (mul_le_mul_of_nonneg_left hTar (pow_nonneg hs0.le _)).trans
        (mul_le_of_le_one_left hB.le (pow_le_one₀ hs0.le hs.2.le))
    refine ⟨M,hMU,hMV,hMK,hCutM,hSDn,?_⟩
    intro α hα
    have hαN:‖α‖≤1/2:=mem_closedBall_zero_iff.1 hα
    have hα1:‖α‖<1:=hαN.trans_lt (by norm_num)
    have hDist:‖deriv M.target.φ α‖≤‖deriv M.target.φ 0‖*(1+‖α‖)/(1-‖α‖)^3:=
      (UnboundedKoebeGrowth.distortion M.target.φd M.target.φb.injOn hα1).1
    have hDen:0<(1-‖α‖)^3:=by positivity
    have hDenLB:(1/2:ℝ)^3≤(1-‖α‖)^3:=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hNum:‖deriv M.target.φ 0‖*(1+‖α‖)≤B*(3/2):=
      mul_le_mul hTDn (by linarith) (by positivity) hB.le
    apply hDist.trans
    rw[div_le_iff₀ hDen]
    dsimp[M₀]
    have hAux:=mul_le_mul_of_nonneg_left hDenLB (show 0≤12*B by positivity)
    norm_num at hAux
    exact hNum.trans (by linarith)
  · intro y hy F M hZero hCut hRat J₀ β₀ hJ₀ hJ₀0 hMap O hO hKO hConj hAE
    obtain ⟨W,hW,hKW,hWU,J,β,hJ,hJΔ,hJ0,hMap',hConj',hAE',hRoom⟩:=
      hGen M hZero hCut hRat hy J₀ β₀ hJ₀ hJ₀0 hMap hO hKO hConj hAE
    refine ⟨J,β,hJ,hJΔ,hJ0,hMap',hAE',?_⟩
    intro z hz
    obtain ⟨w,hw,he⟩:=hRoom (show J z∈{w|greenPotential d y w<1/(d:ℝ)} from hz)
    exact hConj' z (J.injective he ▸ hw)
end GeneralMultibrot.ActualPrimitiveUniformPerturbationResewing
