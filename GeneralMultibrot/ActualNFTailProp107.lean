/- Actual first-passage recurrence on arbitrary fixed-base satellite
tails, using the true Tail shortening supplied independently. -/
module
public import GeneralMultibrot.ActualNFTailFirstPassage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.UnboundedNonfixedProp95
open GeneralMultibrot.UnboundedNonfixedLemma111 GeneralMultibrot.UnboundedCenterPairRecurrence
open GeneralMultibrot.UnboundedActualProp95 GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree]

/-- Physical Tail shortening interface: one only invokes this for a
nonbase descendant with genuine satellite Frame. -/
def ActualNFTailShortening (C B Cs:ℝ)(p₀:ℕ)(c₀:ℂ):Prop:=
  ∀ {Q p:ℕ}{c:ℂ},2≤Q→p₀<p→Tail Deg.d Q p₀ c₀ p c→
    ∀ {K x₁ x₂:ℝ},2≤K→0≤x₁→
    (∀ x:ℝ,x₁≤x→x≤x₂→ActualNFBound C Q p c x K)→
    ∀ x:ℝ,x₁+2*tau B (Real.log (10*(Q:ℝ))) K+1≤x→x≤x₂→
    ActualNFBound C Q p c x (Cs*(Real.log (10*(Q:ℝ))+Real.sqrt K))

/-- The same contraction-in-depth recurrence as Prop10.7. Its base is
truly absent from the bound, not a vacuous claimed profile estimate. -/
theorem actual_nonfixed_tail_prop107_from_first {p₀:ℕ}{c₀:ℂ}{C C₁₅ B Cs:ℝ}
    (hC:1≤C)(hC₁₅:2≤C₁₅)(hB:2≤B)(hCs:1≤Cs)
    (hShort:ActualNFTailShortening C B Cs p₀ c₀):
    ∃ D Lmin:ℝ,1≤D∧1≤Lmin∧∀ Q:ℕ,2≤Q→
      let L:=Real.log (10*(Q:ℝ))
      Lmin≤L→ActualFirstNFTailPassage C D C₁₅ Q L p₀ c₀→
      ∀ {p:ℕ}{c:ℂ},Tail Deg.d Q p₀ c₀ p c→p₀<p→∀ x:ℝ,L^2≤x→ActualNFBound C Q p c x (D*L):=by
  let D:=(2*Cs)^4
  have hD:1≤D:=one_le_pow₀ (by linarith)
  let A:=4*(6*B+5)*(C₁₅*(D+2))
  have hA:0≤A:=by dsimp [A];positivity
  obtain ⟨Lmin,hLmin,hSurvive⟩:=survives A hA
  refine ⟨D,Lmin,hD,hLmin,?_⟩
  intro Q hQ L hL hPass p c hTail
  have hL1:1≤L:=hLmin.trans hL
  induction hTail with
  | base hc=>intro hnon;omega
  | @sat p k a b hPar hLink hkQ ih=>
    intro hnon x hx
    have hCh:Tail Deg.d Q p₀ c₀ (p*k) b:=Tail.sat hPar hLink hkQ
    have hk:=hLink.hk
    have hkR:2≤(k:ℝ):=by exact_mod_cast hk
    let P:=C₁₅*(D+2)*(L+Real.log (2+x))
    have hx0:0≤x:=(sq_nonneg _).trans hx
    have hP:0≤P:=by dsimp [P];have hh:0≤Real.log (2+x):=Real.log_nonneg (by linarith);positivity
    let Bd:ℝ→ℝ→Prop:=fun K x₁=>∀ y:ℝ,x₁≤y→y≤x→ActualNFBound C Q (p*k) b y K
    have hFirst:Bd (Real.exp P) (1+L^2/k):=fun y hy hy'=>hPass hPar hLink hkQ ih x y hx hy hy'
    have h01:0≤1+L^2/(k:ℝ):=by positivity
    have h1:1+L^2/(k:ℝ)≤1+L^2/2:=by gcongr
    obtain ⟨m,hm⟩:∃ m:ℕ,P≤(4/3)^m*Real.log 2:=by
      obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (P/Real.log 2) (show (1:ℝ)<4/3 by norm_num)
      exact ⟨m,by rw [←div_le_iff₀ (Real.log_pos one_lt_two)];exact hm.le⟩
    have hDis:4*(6*B+5)*P=A*(L+Real.log (2+x)):=by dsimp [P,A];ring
    obtain ⟨x₂,_,hx₂,hFinal⟩:=iterate (x:=x) hCs (by linarith [hB]:0≤B) hL1 (Bd:=Bd)
      (fun K x₁ hK h0 hlt h=>hShort hQ hnon hCh hK h0 h)
      (fun K K' x₁ hK h=>fun y hy hy'=>ActualNFBound.mono (h y hy hy') hK) m
      (Real.exp P) (1+L^2/k) (Real.exp_pos _) h01 hFirst
      (by rw [Real.log_exp];exact hm)
      (by rw [Real.log_exp,max_eq_right hP,hDis];linarith [hSurvive L x hL hx])
    rw [Real.log_exp,max_eq_right hP,hDis] at hx₂
    exact hFinal x (by linarith [hSurvive L x hL hx]) le_rfl

end GeneralMultibrot.ActualMotionQuasisymmetry
