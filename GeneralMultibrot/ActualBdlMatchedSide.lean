/- The true terminal segment of a competing first-hit path inside
a little rectangle has exact matching roof orientation. Its actual
prefix rank is forced by the associated big rectangle and the
physical start is on the common open base. -/
module
public import GeneralMultibrot.ActualBigFullRouteMatching
public import GeneralMultibrot.RouteOrderVerified

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualBigMatchedHitCount GeneralMultibrot.ActualBigFullRouteMatching
namespace GeneralMultibrot.ActualBdlMatchedSide
set_option maxHeartbeats 7000000

variable {X Isl:Type} [TopologicalSpace X] [T2Space X] {A:Arch X Isl}
variable {k:ℕ} {R:Isl} {I:ℕ→Isl} {bas:Set X} {rof:ℕ→Set X}
variable {a b:ℕ→unitInterval→X} {Φ:ℕ→unitInterval×unitInterval→X}
variable {R':Isl} {bas':Set X} {a' b':unitInterval→X} {Ψ:unitInterval×unitInterval→X}
variable {v:ℕ→Option Isl} {γ:ℝ→X} {c d:ℕ→ℝ}

/-- Physical terminal in a true Bdl's open-sided little rectangle,
with matching actual roof, forces equality of the two actual ranks.
Its beginning is on the common outer base. -/
theorem actual_bdl_matched_side_rank (B:Bdl A k R I bas rof a b Φ R' bas' a' b' Ψ) (hk:1≤k)
    {l:ℕ} (hl:1≤l) (hExists:∃n,l+1≤#(met v n))
    (w:Wk A v (hit v l) γ c d) (hStart:v 0=some R)
    (hEnd:v (hit v l)=some (I k))
    (hSide : ∀ (i : ℕ), 1 ≤ i → i ≤ k → ∀ t ∈ Icc (c 0) (d (hit v l-1)), γ t ∉ sid (a i) (b i))
    (hTerm:range (cut γ (c (hit v l-1)) (d (hit v l-1)))⊆Hf Ψ):
    k=l ∧ γ (c 0)∈bas:=by
  obtain ⟨J,hJ,hMem⟩:=w.at_d w.pos le_rfl
  have hEq:J=I k:=Option.some.inj (hJ.symm.trans hEnd)
  subst J
  have hHf:γ (d (hit v l-1))∈Hf Ψ:=hTerm ⟨1,cut_one⟩
  have hRoof:γ (d (hit v l-1))∈rof k:=by
    rcases B.lit.hf_cases hHf with hs|hs|hs
    · exact False.elim (B.ne (A.disj _ _ _ (B.bas'_sub hs) hMem))
    · exact hs
    · obtain ⟨i,hi,hlt,_⟩:=A.op_isle B.lit hs hMem
  have hNew:∀n<hit v l,v n≠some (I k):=fun n hn h=>hit_ne hl hExists hn (h.trans hEnd.symm)
  obtain ⟨hBase,hCard,_,_⟩:=actual_big_matched_hit_count B.big hk w hStart hRoof hNew hSide
  have hCard':#(met v (hit v l))=l+1:=card_hit hExists
  exact ⟨by omega,hBase⟩

end GeneralMultibrot.ActualBdlMatchedSide
