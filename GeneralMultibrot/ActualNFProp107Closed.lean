/- Actual Proposition 10.7 for the genuinely nonfixed class needed
by the general-degree sibling/cap geometry. No passage axiom. -/
module
public import GeneralMultibrot.ActualNFFirstPassage
public import GeneralMultibrot.UnboundedNonfixedFrameEnclosingLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedNonfixedLemma111
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1000000
variable [Deg:CuspDegree]
theorem actual_nonfixed_prop_10_7 (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C D Lmin:ℝ,1≤C∧1≤D∧1≤Lmin∧
      (∀ {Q p:ℕ}{c:ℂ},1<p→Chain Deg.d Q p c→Nonempty (ActualNFProfile C Q p c))∧
      ∀ Q:ℕ,2≤Q→
        let L:=Real.log (10*(Q:ℝ))
        Lmin≤L→∀{p:ℕ}{c:ℂ},Chain Deg.d Q p c→∀P:ActualNFProfile C Q p c,
        InitialLengthNF P.F P.G P.T D L:=by
  obtain ⟨C,C₁₅,hC,hC₁₅,hExist,hFirst⟩:=actual_first_nonfixed_passage E hE
  obtain ⟨D,Lmin,hD,hLmin,hBound⟩:=actual_nonfixed_prop107_from_first hC hC₁₅ E hE
  refine ⟨C,D,Lmin,hC,hD,hLmin,hExist,?_⟩
  intro Q hQ L hL p c hCh P
  exact actual_NF_bound_gives_initial P (hBound Q hQ hL (hFirst D hD Q hQ (hLmin.trans hL)) hCh)
end GeneralMultibrot.ActualMotionQuasisymmetry
