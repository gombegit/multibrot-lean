/- Uniform common middle marks along the actual physical round
cycle, with literal first-side marked transition, whole original
F-projection on both sides, one true pin per transition, and
the genuine logarithmic closing turn. No independently assumed
second-side semiconjugacy or closing arc displacement. -/
module
public import GeneralMultibrot.ActualTwoSideRoundsStep
public import GeneralMultibrot.ActualEmbeddedRoundsClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_physical_round_cycle_from_turn {d bound:ℕ}{m H C M b:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hM0:0≤M)(hb:0≤b):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)
      (h:ℕ→ℝ)(hLo:∀i≤q,m≤h i)(hHi:∀i≤q,h i≤H)(hCyc:h q=h 0)
      (A B:ℕ→ℂ→ℂ)
      (EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i))
      (EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i))
      (x y:ℕ→ℂ)(hx:∀i≤q,(x i).im=h i/2)(hy:∀i≤q,(y i).im=h i/2)
      (hAx:∀i≤q,dd 0 (A i (x i))≤C)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
      (e:ℕ→ℕ)(he:∀i<q,0<e i)(hed:∀i<q,e i≤d)(hCrit:∃i<q,2≤e i)
      (Φ G G':ℕ→ℂ→ℂ)
      (hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧G i 0=0)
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
      (hPin:∀i<q,∃w∈S (h i),B (i+1) (Φ i w)=G' i (B i w))
      (n:ℤ)(hAclose:∀z∈S (h 0),A q z=A 0 (z+n))
      (N:ℂ→ℂ)(hN:DifferentiableOn ℂ N (ball 0 1))
      (hM:∀u,‖u‖<1→dd 0 u≤C+π/m→‖N u-N 0‖≤M)
      (hEq:∀z∈S (h 0),exp (N (B q z))=exp (N (B 0 (z+n))))
      {c:ℂ}(hc:‖c‖=2*π)
      (hStep:∀z∈S (h 0),N (B 0 (z+1))=N (B 0 z)+c)
      (hSeed:∃z∈S (h 0),‖N (B q z)-N (B 0 (z+n))‖≤2*π*b),
      ∀i≤q,∃z∈S (h i),z.im=h i/2∧dd 0 (A i z)≤E∧dd 0 (B i z)≤E:=by
  obtain ⟨Bclose,hBc,hBound⟩:=actual_embedded_rounds_closing_bound hm hH hC hM0 hb
  obtain ⟨E,hE,hRounds⟩:=actual_embedded_rounds_cycle_geometry (D:=d) (bound:=bound) hm hH hC hBc
  refine ⟨E,hE,?_⟩
  intro q hq hqb h hLo hHi hCyc A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G' hG hG' hΦ hEqA
    F R Rchild hFd hRchild hParent hCross hRel hPin n hAclose N hN hM hEq c hc hStep hSeed
  have hEqB:∀i<q,∀z∈S (h i),B (i+1) (Φ i z)=G' i (B i z):=by
    intro i hi
    have hi₀:=hi.le
    have hi₁:i+1≤q:=hi
    obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA i hi₀)
    obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB i hi₀)
    obtain ⟨hB'd,hB'm⟩:=actual_embedded_marked_strip_holo (EB (i+1) hi₁)
    obtain ⟨wd,wm,_⟩:=hΦ i hi
    obtain ⟨hG'd,hG'm,_⟩:=hG' i hi
    obtain ⟨w,hw,hW⟩:=hPin i hi
    exact actual_two_side_rounds_step hAm hBd hBm hB'd hB'm wd wm hG'd hG'm hFd
      (hRchild (i+1) hi₁).1 (hRchild i hi₀).1 (hRchild i hi₀).2
      (hParent i hi) (hCross i hi) (hRel i hi₀) (hRel (i+1) hi₁) (hEqA i hi) hw hW
  obtain ⟨hB₀d,hB₀m⟩:=actual_embedded_marked_strip_holo (EB 0 (Nat.zero_le q))
  obtain ⟨hBqd,hBqm⟩:=actual_embedded_marked_strip_holo (EB q le_rfl)
  rw[hCyc] at hBqd hBqm
  have hxq:(x q).im=h 0/2:=by rw[←hCyc]; exact hx q le_rfl
  have hyq:(y q).im=h 0/2:=by rw[←hCyc]; exact hy q le_rfl
  have hClose:=hBound (hLo 0 (Nat.zero_le q)) (EA 0 (Nat.zero_le q)) hB₀d hB₀m hBqd hBqm n
    hAclose hN hM hEq hc hStep hSeed (hx 0 (Nat.zero_le q)) (hy 0 (Nat.zero_le q)) hxq hyq
    (hAx 0 (Nat.zero_le q)) (hBy 0 (Nat.zero_le q)) (hAx q le_rfl) (hBy q le_rfl)
  exact hRounds hq hqb h hLo hHi A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G' hG hG' hΦ hEqA hEqB hClose

end GeneralMultibrot.ActualNormalizedFilledEnd
