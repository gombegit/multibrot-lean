/- Genuine marked round-cycle geometry from the actual selected
low paths. The exact child-side pin is derived from literal
physical projections and both based limits, not an extra premise. -/
module
public import GeneralMultibrot.ActualRoundsBoundedMove
public import GeneralMultibrot.ActualTwoSideRoundLimitPin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_physical_round_cycle_from_path_limits {d bound:ℕ}{m H C M b Cmove:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hM0:0≤M)(hb:0≤b)(hMove:0≤Cmove):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)
      (h:ℕ→ℝ)(hLo:∀i≤q,m≤h i)(hHi:∀i≤q,h i≤H)(hCyc:h q=h 0)
      (A B:ℕ→ℂ→ℂ)
      (EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i))
      (EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i))
      (x y:ℕ→ℂ)(hx:∀i≤q,(x i).im=h i/2)(hy:∀i≤q,(y i).im=h i/2)
      (hAx:∀i≤q,dd 0 (A i (x i))≤C)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
      (e:ℕ→ℕ)(he:∀i<q,0<e i)(hed:∀i<q,e i≤d)(hCrit:∃i<q,2≤e i)
      (Φ G G':ℕ→ℂ→ℂ)
      (hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧dd 0 (G i 0)≤Cmove)
      (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)
      (hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
        ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1)
      (hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z))
      (F R:ℂ→ℂ)(Rchild:ℕ→ℂ→ℂ)(hFd:Differentiable ℂ F)
      (hRchild:∀i≤q,DifferentiableOn ℂ (Rchild i) (ball 0 1)∧
        ∀u∈ball (0:ℂ) 1,deriv (Rchild i) u≠0)
      (hParent:∀i<q,∀u∈ball (0:ℂ) 1,F (R (G i u))=R u)
      (hCross:∀i<q,∀u∈ball (0:ℂ) 1,F (Rchild (i+1) (G' i u))=Rchild i u)
      (hRel:∀i≤q,∀z∈S (h i),R (A i z)=Rchild i (B i z))
      (γ:ℕ→ℝ→ℂ)
      (hγ:∀i≤q,∀ᶠ t in 𝓝[>] (0:ℝ),γ i t∈S (h i))
      (hγStep:∀i<q,∀ᶠ t in 𝓝[>] (0:ℝ),γ (i+1) t=Φ i (γ i t))
      (hEnd:∀i≤q,Tendsto (fun t=>B i (γ i t)) (𝓝[>] (0:ℝ)) (𝓝 0))
      (n:ℤ)(hAclose:∀z∈S (h 0),A q z=A 0 (z+n))
      (N:ℂ→ℂ)(hN:DifferentiableOn ℂ N (ball 0 1))
      (hM:∀u,‖u‖<1→dd 0 u≤C+π/m→‖N u-N 0‖≤M)
      (hEq:∀z∈S (h 0),exp (N (B q z))=exp (N (B 0 (z+n))))
      {c:ℂ}(hc:‖c‖=2*π)
      (hStep:∀z∈S (h 0),N (B 0 (z+1))=N (B 0 z)+c)
      (hSeed:∃z∈S (h 0),‖N (B q z)-N (B 0 (z+n))‖≤2*π*b),
      ∀i≤q,∃z∈S (h i),z.im=h i/2∧dd 0 (A i z)≤E∧dd 0 (B i z)≤E:=by
  obtain ⟨E,hE,hRounds⟩:=actual_physical_round_cycle_from_turn_bounded_move (d:=d) (bound:=bound) hm hH hC hM0 hb hMove
  refine ⟨E,hE,?_⟩
  intro q hq hqb h hLo hHi hCyc A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G' hG hG' hΦ hEqA
    F R Rchild hFd hRchild hParent hCross hRel γ hγ hγStep hEnd n hAclose N hN hM hEq c hc hStep hSeed
  have hPin:∀i<q,∃w∈S (h i),B (i+1) (Φ i w)=G' i (B i w):=by
    intro i hi
    obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA i hi.le)
    obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB i hi.le)
    have hLim:Tendsto (fun t:ℝ=>B (i+1) (Φ i (γ i t))) (𝓝[>]0) (𝓝 0):=
      (hEnd (i+1) hi).congr' ((hγStep i hi).mono fun t ht=>congrArg (B (i+1)) ht)
    have H:=actual_two_side_round_pin_from_limits hAm hBm (hΦ i hi).2.1
      (hG' i hi).1 (hG' i hi).2.1 (hG' i hi).2.2 hFd
      (hRchild (i+1) hi).1 (hRchild i hi.le).1 ((hRchild i hi.le).2 0 (by simp))
      (hParent i hi) (hCross i hi) (hRel i hi.le) (hRel (i+1) hi) (hEqA i hi)
      (hγ i hi.le) (hEnd i hi.le) hLim
    exact H.2
  exact hRounds hq hqb h hLo hHi hCyc A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G'
    hG (fun i hi=>⟨(hG' i hi).1,(hG' i hi).2.1,by rw[(hG' i hi).2.2,dd_self];exact hMove⟩)
    hΦ hEqA F R Rchild hFd hRchild hParent hCross hRel hPin n hAclose N hN hM hEq hc hStep hSeed

end GeneralMultibrot.ActualNormalizedFilledEnd
