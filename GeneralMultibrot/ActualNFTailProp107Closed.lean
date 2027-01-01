/- The arbitrary-base Prop10.7 composition. Its only explicit
interface is the true Tail version of Lemma9.4/Prop9.5, which is
provided in the separate actual Tail shortening module. -/
module
public import GeneralMultibrot.ActualNFTailProp107
public import GeneralMultibrot.UnboundedActualTailLemma94
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.UnboundedNonfixedLemma111 GeneralMultibrot.UnboundedCenterPairRecurrence
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2600000
variable [Deg:CuspDegree]

/-- A single length estimate on every nonbase center of a fixed physical
satellite tail. The initial center need not be a satellite center. -/
theorem actual_nonfixed_tail_prop_10_7_from_shorten {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (hShort:∀{C:ℝ},1≤C→∃ B Cs:ℝ,2≤B∧1≤Cs∧ActualNFTailShortening C B Cs p₀ c₀):
    ∃ C D Lmin:ℝ,1≤C∧1≤D∧1≤Lmin∧
      (∀ {Q p:ℕ}{c:ℂ},p₀<p→Tail Deg.d Q p₀ c₀ p c→Nonempty (ActualNFProfile C Q p c))∧
      ∀ Q:ℕ,2≤Q→let L:=Real.log (10*(Q:ℝ));
        Lmin≤L→∀{p:ℕ}{c:ℂ},Tail Deg.d Q p₀ c₀ p c→p₀<p→∀P:ActualNFProfile C Q p c,
        InitialLengthNF P.F P.G P.T D L:=by
  obtain ⟨C,C₁₅,hC,hC₁₅,hExist,hFirst⟩:=actual_first_nonfixed_tail_passage hc₀ E hE
  obtain ⟨B,Cs,hB,hCs,hS⟩:=hShort hC
  obtain ⟨D,Lmin,hD,hLmin,hBound⟩:=actual_nonfixed_tail_prop107_from_first hC hC₁₅ hB hCs hS
  refine ⟨C,D,Lmin,hC,hD,hLmin,hExist,?_⟩
  intro Q hQ L hL p c hTail hNon P
  exact actual_NF_bound_gives_initial P (hBound Q hQ hL (hFirst D hD Q hQ (hLmin.trans hL)) hTail hNon)
/-- All actual Tail shortening and first-passage geometry are supplied
from the already constructed actual source lemmas. -/
theorem actual_nonfixed_tail_prop_10_7 {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C D Lmin:ℝ,1≤C∧1≤D∧1≤Lmin∧
      (∀ {Q p:ℕ}{c:ℂ},p₀<p→Tail Deg.d Q p₀ c₀ p c→Nonempty (ActualNFProfile C Q p c))∧
      ∀ Q:ℕ,2≤Q→let L:=Real.log (10*(Q:ℝ));
        Lmin≤L→∀{p:ℕ}{c:ℂ},Tail Deg.d Q p₀ c₀ p c→p₀<p→∀P:ActualNFProfile C Q p c,
        InitialLengthNF P.F P.G P.T D L:=by
  apply actual_nonfixed_tail_prop_10_7_from_shorten hc₀ E hE
  intro C hC
  obtain ⟨B,Cs,hB,hCs,hShort⟩:=actual_tail_nonfixed_profile_shorten hC hc₀ E hE
  exact ⟨B,Cs,hB,hCs,fun hQ _ hTail=>hShort hQ hTail⟩
end GeneralMultibrot.ActualMotionQuasisymmetry
