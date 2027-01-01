/- Materialize one complete parent/child round from the checked
parent core, actual calibrated child marks, and true physical cross
return. Every child projection is the original filled chart, with
regularity proved there. No closing-turn bound is an input here. -/
module
public import GeneralMultibrot.ActualMarkedRoundChildAssembly
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_calibrated_round_assembly {d q r:ℕ}(hd:2≤d)(hq:2≤q)
    {c:ℂ}{a:Fin q→ℂ}{Y:Set ℂ}{K:Fin q→Set ℂ}{T:Fin q→Fin r→Set ℂ}
    {δ C₀ mOuter HOuter m H C Cmove:ℝ}
    (M:∀j:Fin q,ActualNextOuterAxisData hd c (a j) Y (K j) (T j) δ C₀ mOuter HOuter)
    {h:Fin q→ℝ}{R:Fin q→ℂ→ℂ}
    (J:∀j:Fin q,ActualNextAxisLink (M j) (h j) H C (R j))
    (P:ActualParentMarkedRoundCore d q m H C Cmove)
    (hH:∀i,P.h i=h (reverseChildIndex hq i))
    (hR:∀i≤q,∀z∈S (P.h i),P.R (P.A i z)=R (reverseChildIndex hq i) z)
    (θ:ℕ→ℝ)
    (Achild:∀i:ℕ,∀hi:i≤q,ActualSelectedChildAxisData (M (reverseChildIndex hq i))
      (J (reverseChildIndex hq i)) (θ i) (P.γ i))
    (G':ℕ→ℂ→ℂ)
    (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)
    (hCross:∀i<q,∀u∈ball (0:ℂ) 1,
      P.F (((M (reverseChildIndex hq (i+1))).B.Q∘(M (reverseChildIndex hq (i+1))).D.φ∘
        (M (reverseChildIndex hq (i+1))).p) (G' i u))=
      ((M (reverseChildIndex hq i)).B.Q∘(M (reverseChildIndex hq i)).D.φ∘(M (reverseChildIndex hq i)).p) u):
    ∃W:MarkedRoundPathData d q m H C Cmove,W.h=P.h∧W.A=P.A∧W.R=P.R∧
      ∀i:ℕ,∀hi:i≤q,W.B i=(Achild i hi).B:=by
  let B:=fun i:ℕ=>if hi:i≤q then (Achild i hi).B else id
  let y:=fun i:ℕ=>if hi:i≤q then (Achild i hi).y else 0
  let Rchild:=fun i:ℕ=>(M (reverseChildIndex hq i)).B.Q∘(M (reverseChildIndex hq i)).D.φ∘
    (M (reverseChildIndex hq i)).p
  have hB:∀i:ℕ,∀hi:i≤q,B i=(Achild i hi).B:=fun i hi=>dif_pos hi
  have hyEq:∀i:ℕ,∀hi:i≤q,y i=(Achild i hi).y:=fun i hi=>dif_pos hi
  have hE:∀i≤q,EmbeddedMarkedStrip (P.h i) H (B i):=by
    intro i hi
    rw[hH i,hB i hi]
    exact (Achild i hi).embed
  have hy:∀i≤q,(y i).im=P.h i/2:=by
    intro i hi
    rw[hyEq i hi,hH i]
    exact (Achild i hi).yMid
  have hyB:∀i≤q,dd 0 (B i (y i))≤C:=by
    intro i hi
    rw[hB i hi,hyEq i hi]
    exact (Achild i hi).yBound
  have hEnd:∀i≤q,Tendsto (fun t=>B i (P.γ i t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    intro i hi
    rw[hB i hi]
    exact (Achild i hi).low
  have hRchild:∀i≤q,DifferentiableOn ℂ (Rchild i) (ball 0 1)∧
      ∀u∈ball (0:ℂ) 1,deriv (Rchild i) u≠0:=by
    intro i hi
    exact actual_filled_projection_regular (M (reverseChildIndex hq i)).B
      (M (reverseChildIndex hq i)).D (M (reverseChildIndex hq i)).hp sdiff_subset
  have hRel:∀i≤q,∀z∈S (P.h i),P.R (P.A i z)=Rchild i (B i z):=by
    intro i hi z hz
    have hh:=hR i hi z hz
    have hz':z∈S (h (reverseChildIndex hq i)):=hH i ▸ hz
    rw[hh,hB i hi]
    exact ((Achild i hi).proj z hz').symm
  let W:=actual_marked_round_child_assembly P B hE y hy hyB Rchild G' hG' hRchild hCross hRel hEnd
  exact ⟨W,rfl,rfl,rfl,hB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
