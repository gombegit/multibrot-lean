/- A single actual global hybrid logarithm simultaneously
normalizes the complete finite (or arbitrary indexed) family
of genuinely marked preperiodic physical rays. Every cap between
the selected real endpoints transfers in its true proper class.
It does not require the normalized parameters to belong to
the same parameter fiber. -/
module
public import GeneralMultibrot.ActualB13HybridRealConeAccess
public import GeneralMultibrot.ActualB13HybridCapTrueClass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_common_rank_cap_classes {d n:ℕ}(hd:2≤d)(hn:0<n){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(K:LittleReturn d c n)
    (J:ℂ≃ₜℂ){V0:Set ℂ}(hVo:IsOpen V0)(hKV:littleFill K⊆V0)(hVU:V0⊆K.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill K=filledJuliaSet d a)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    {ι:Type*}(x:ι→ℂ)(A:ι→ℝ)(m q:ι→ℕ)
    (hx:∀i,x i∈littleFill K)(hA:∀i,A i∈landingAngles d hd c (x i))
    (hq:∀i,0<q i)(hPre:∀i,(phaseAngle (A i))^(d^(n*(m i+q i)))=(phaseAngle (A i))^(d^(n*m i))):
    ∃L:ℂ→ℂ,∃b:ℂ,∃B:ι→ℝ,
      ContinuousOn L exteriorLogHalf ∧
      (∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z)))) ∧
      (∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I) ∧
      (∀z∈exteriorLogHalf,0<(L z).re) ∧
      Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b) ∧
      (∀i,B i∈landingAngles d hd a (J (x i))) ∧
      (∀i,Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A i:ℝ)*I)) (𝓝[>]0)
        (𝓝 ((2*Real.pi*B i:ℝ)*I))) ∧
      (∀i j,J (x i)∉positivePostcritical d a→
        Lnd (positivePostcritical d a)ᶜ (J∘directPhysicalRankCap hd c (x i) (x j) (A i) (A j) 1)
          (directPhysicalRankCap hd a (J (x i)) (J (x j)) (B i) (B j) 1)):=by
  have hK:littleFill K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn K (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  obtain ⟨L,b,hL,hExp,hDeck,hPos,hFar⟩:=
    actual_hybrid_common_exterior_log hd hc ha hK J hImg hα hInf
  choose B r C hB hr hC hBL hCone using (fun i:ι=>
    actual_hybrid_real_cone_access hd hn (hq i) hc ha K J hVo hKV hVU hConj hImg hL hExp
      (hx i) (hA i) (hPre i))
  refine ⟨L,b,B,hL,hExp,hDeck,hPos,hFar,hB,hBL,?_⟩
  intro i j hi
  exact actual_hybrid_cap_true_class hd hc ha hK J hImg hL hExp hPos hi
    (hB i) (hB j) (hr i) (hr j) (hC i) (hC j) (hBL i) (hBL j)
    (fun t ht=>(hCone i t ht).2) (fun t ht=>(hCone j t ht).2)

end GeneralMultibrot.ActualNormalizedFilledEnd
