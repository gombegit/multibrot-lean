/- Assemble the exact already-calibrated parent and child data for
the bounded-round theorem. The child marks are chosen for each
actual reverse time, while its physical model/link depends only on
the finite child index. The zeroth and last occurrences re-use the
same child ring and logarithm; no closing turn is assumed. -/
module
public import GeneralMultibrot.ActualRoundPathData
public import GeneralMultibrot.ActualSelectedChildRoundFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualParentMarkedRoundCore (d q:ℕ)(m H C Cmove:ℝ) where
  h:ℕ→ℝ
  hLo:∀i≤q,m≤h i
  hHi:∀i≤q,h i≤H
  hCyc:h q=h 0
  A:ℕ→ℂ→ℂ
  EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i)
  x:ℕ→ℂ
  hx:∀i≤q,(x i).im=h i/2
  hAx:∀i≤q,dd 0 (A i (x i))≤C
  e:ℕ→ℕ
  he:∀i<q,0<e i
  hed:∀i<q,e i≤d
  hCrit:∃i<q,2≤e i
  Φ:ℕ→ℂ→ℂ
  G:ℕ→ℂ→ℂ
  hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧dd 0 (G i 0)≤Cmove
  hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
    ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1
  hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z)
  F:ℂ→ℂ
  R:ℂ→ℂ
  hFd:Differentiable ℂ F
  hParent:∀i<q,∀u∈ball (0:ℂ) 1,F (R (G i u))=R u
  γ:ℕ→ℝ→ℂ
  hγ:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈S (h i)
  hγStep:∀i<q,∀ᶠ t in 𝓝[>] (0:ℝ),γ (i+1) t=Φ i (γ i t)
  hAclose:∀z∈S (h 0),A q z=A 0 z

def actual_marked_round_child_assembly {d q:ℕ}{m H C Cmove:ℝ}
    (P:ActualParentMarkedRoundCore d q m H C Cmove)
    (B:ℕ→ℂ→ℂ)(EB:∀i≤q,EmbeddedMarkedStrip (P.h i) H (B i))
    (y:ℕ→ℂ)(hy:∀i≤q,(y i).im=P.h i/2)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
    (Rchild G':ℕ→ℂ→ℂ)
    (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)
    (hRchild:∀i≤q,DifferentiableOn ℂ (Rchild i) (ball 0 1)∧
      ∀u∈ball (0:ℂ) 1,deriv (Rchild i) u≠0)
    (hCross:∀i<q,∀u∈ball (0:ℂ) 1,P.F (Rchild (i+1) (G' i u))=Rchild i u)
    (hRel:∀i≤q,∀z∈S (P.h i),P.R (P.A i z)=Rchild i (B i z))
    (hEnd:∀i≤q,Tendsto (fun t=>B i (P.γ i t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    MarkedRoundPathData d q m H C Cmove where
  h:=P.h
  hLo:=P.hLo
  hHi:=P.hHi
  hCyc:=P.hCyc
  A:=P.A
  B:=B
  EA:=P.EA
  EB:=EB
  x:=P.x
  y:=y
  hx:=P.hx
  hy:=hy
  hAx:=P.hAx
  hBy:=hBy
  e:=P.e
  he:=P.he
  hed:=P.hed
  hCrit:=P.hCrit
  Φ:=P.Φ
  G:=P.G
  G':=G'
  hG:=P.hG
  hG':=hG'
  hΦ:=P.hΦ
  hEqA:=P.hEqA
  F:=P.F
  R:=P.R
  Rchild:=Rchild
  hFd:=P.hFd
  hRchild:=hRchild
  hParent:=P.hParent
  hCross:=hCross
  hRel:=hRel
  γ:=P.γ
  hγ:=P.hγ
  hγStep:=P.hγStep
  hEnd:=hEnd
  hAclose:=P.hAclose

end GeneralMultibrot.ActualNormalizedFilledEnd
