/- For overlapping first terminal strips, the common physical
outer island fixes the orientation of both strips with no prescribed
terminal label. This is the actual first-column KL incidence. -/
module
public import GeneralMultibrot.ActualBdlMatchedSide
public import GeneralMultibrot.ActualRouteFlanks

@[expose] public section
noncomputable section
open Set Function
open scoped Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualRouteFlanks
namespace GeneralMultibrot.ActualBdlFirstOrientation
set_option maxHeartbeats 6000000

variable {Isl:Type} {A:Arch ℂ Isl}
variable {R:Isl} {I:ℕ→Isl} {bas:Set ℂ} {rof:ℕ→Set ℂ}
variable {a b:ℕ→unitInterval→ℂ} {Φ:ℕ→unitInterval×unitInterval→ℂ}
variable {R':Isl} {bas':Set ℂ} {a' b':unitInterval→ℂ} {Ψ:unitInterval×unitInterval→ℂ}

/-- The first-column little rectangle's base island is literally the
common outer island, since either of its actual vertical sides is a
first terminal segment. -/
theorem actual_first_bdl_base {Λ:Type} (Z:Sys A Λ) {g₁ g₂:Λ}
    (B:Bdl A 1 R I bas rof a b Φ R' bas' a' b' Ψ)
    (h₁:Z.Hits g₁ 1) (h₂:Z.Hits g₂ 1)
    (hR₁:Z.v g₁ 0=some R) (hR₂:Z.v g₂ 0=some R)
    (ha:a'=Z.term g₁ 1∨a'=Z.term g₂ 1):R'=R:=by
  have hAt(g:Λ)(hH:Z.Hits g 1)(hR:Z.v g 0=some R):Z.term g 1 0∈A.isle R:=by
    obtain ⟨J,hJ,hMem⟩:=(hH.wk (by decide:1≤1)).mem_c 0 (hit_pos (by decide:1≤1) hH.ex)
    have he:J=R:=Option.some.inj (hJ.symm.trans hR)
    subst J
    simpa [Sys.term,actual_first_hit_index_one g hH] using hMem
  have hMem:a' 0∈A.isle R:=by
    rcases ha with h|h
    · rw [h];exact hAt g₁ h₁ hR₁
    · rw [h];exact hAt g₂ h₂ hR₂
  exact A.disj _ _ _ B.a0 hMem

/-- A competing actual first terminal contained in the first column,
with common outer base, has the same actual terminal island. -/
theorem actual_first_bdl_matched_roof {Λ:Type} (Z:Sys A Λ) (x:Λ)
    (B:Bdl A 1 R I bas rof a b Φ R' bas' a' b' Ψ) (hBase:R'=R)
    (hH:Z.Hits x 1) (hR:Z.v x 0=some R) (hRange:range (Z.term x 1)⊆Hf Ψ):
    Z.v x (Z.M x 1)=some (I 1):=by
  have w:=hH.wk (by decide:1≤1)
  obtain ⟨J,hJ,hMem⟩:=w.at_d w.pos le_rfl
  have hNew:J≠R:=fun e=>hit_ne (by decide:1≤1) hH.ex (hit_pos (by decide:1≤1) hH.ex) (hR.trans (e ▸ hJ.symm))
  have hEnd:Z.term x 1 1∈Hf Ψ:=hRange ⟨1,rfl⟩
  have hMem':Z.term x 1 1∈A.isle J:=by simpa [Sys.term] using hMem
  have he:J=I 1:=by
    rcases B.lit.hf_cases hEnd with h|h|h
    · exact False.elim (hNew ((A.disj _ _ _ hMem' (B.bas'_sub h)).trans hBase))
    · exact A.disj _ _ _ hMem' (B.big.rof_sub 1 (by decide) le_rfl h)
    · exact False.elim (by obtain ⟨i,hi,hlt,_⟩:=A.op_isle B.lit h hMem')
  exact hJ.trans (congrArg some he)

end GeneralMultibrot.ActualBdlFirstOrientation
