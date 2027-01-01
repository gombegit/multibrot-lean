/- Actual uniform topological count for physical first-hit prefix
and terminal classes of a genuine planar harmonic Sys. Fixed prior
island set T and fixed marked end circles: at most 3r+3 nonparallel
classes, for every finite sample. No revisit-count restriction. -/
module
public import GeneralMultibrot.ActualPlanarMarkedRouteCount
public import GeneralMultibrot.ActualPlanarHarmonicSys

@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualPlanarMarkedRouteCount
namespace GeneralMultibrot.ActualPlanarFirstHitClassCount
set_option maxHeartbeats 6000000

variable {Isl Λ:Type} {A:Arch ℂ Isl} {Z:Sys A Λ}

theorem actual_prefix_marked_count (B:Rim A) {T:Set Isl} {r:ℕ}
    (hGen:Gen r ↥(A.S T)) {j:ℕ} (hj:1≤j) {R I:Isl} (hRI:R≠I)
    (hRT:R∉T) (hIT:I∉T) {κ:B.Cir R} {κ':B.Cir I}
    {N:ℕ} (g:Fin N→Λ) (hgi:Injective g)
    (hHit:∀i,Z.Hits (g i) j) (hBef:∀i,Z.bef (g i) j=T)
    (hStart:∀i,Z.st (g i)∈(B.ring R κ).o)
    (hEnd:∀i,Z.en (g i) j∈(B.ring I κ').o)
    (hNon:∀i k,i≠k→¬Z.PRel B j (g i) (g k)):
    N≤3*r+3:=by
  let C:=B.ring R κ
  let C':=B.ring I κ'
  have hDis:Disjoint (range C.c) (range C'.c):=by
    apply disjoint_left.2
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    exact hRI (A.disj _ _ _ (B.sub R κ s) (he ▸ B.sub I κ' t))
  let a:Fin N→unitInterval→ℂ:=fun i=>Z.pre (g i) j
  have ha:∀i,Arc (A.S T) C C' (a i)∧a i 0∈C.o∧a i 1∈C'.o:=by
    intro i
    have hArc:=((hHit i).arc_pre (B:=B) hj (hStart i) (hEnd i)).1
    rw [hBef i] at hArc
    exact ⟨hArc,by simpa [a,Sys.pre,Sys.st] using hStart i,by simpa [a,Sys.pre,Sys.en] using hEnd i⟩
  have hne:∀i k,i≠k→Disjoint (range (a i)) (range (a k))∧¬Hom (A.S T) C.o C'.o (a i) (a k):=by
    intro i k hik
    refine ⟨?_,?_⟩
    · exact Sys.range_disj (fun h=>hik (hgi h)) hj hj (hHit i) (hHit k)
        ((hHit i).wk hj).c0_lt.le ((hHit k).wk hj).c0_lt.le subset_rfl subset_rfl
    · intro h
      have h':Hom (A.S (Z.bef (g i) j)) C.o C'.o (a i) (a k):=by rwa [hBef i]
      exact hNon i k hik ⟨hHit i,hHit k,(hBef i).trans (hBef k).symm,R,I,κ,κ',h'⟩
  exact actual_planar_marked_arc_count hGen (B.surf T) C C' (B.side R κ T hRT) (B.side I κ' T hIT) hDis a ha hne

theorem actual_terminal_marked_count (B:Rim A) {r:ℕ}
    (hGen:Gen r ↥(A.S ∅)) {j:ℕ} (hj:1≤j) {R I:Isl} (hRI:R≠I)
    {κ:B.Cir R} {κ':B.Cir I} {N:ℕ} (g:Fin N→Λ) (hgi:Injective g)
    (hHit:∀i,Z.Hits (g i) j)
    (hStart:∀i,Z.term (g i) j 0∈(B.ring R κ).o)
    (hEnd:∀i,Z.en (g i) j∈(B.ring I κ').o)
    (hNon:∀i k,i≠k→¬Z.LRel B j (g i) (g k)):
    N≤3*r+3:=by
  let C:=B.ring R κ
  let C':=B.ring I κ'
  have hDis:Disjoint (range C.c) (range C'.c):=by
    apply disjoint_left.2
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    exact hRI (A.disj _ _ _ (B.sub R κ s) (he ▸ B.sub I κ' t))
  let a:Fin N→unitInterval→ℂ:=fun i=>Z.term (g i) j
  have ha:∀i,Arc (A.S ∅) C C' (a i)∧a i 0∈C.o∧a i 1∈C'.o:=by
    intro i
    have hArc:=((hHit i).arc_term (B:=B) hj (hStart i) (hEnd i)).1
    exact ⟨hArc,hStart i,by simpa [a,Sys.term,Sys.en] using hEnd i⟩
  have hne:∀i k,i≠k→Disjoint (range (a i)) (range (a k))∧¬Hom (A.S ∅) C.o C'.o (a i) (a k):=by
    intro i k hik
    refine ⟨?_,?_⟩
    · exact Sys.range_disj (fun h=>hik (hgi h)) hj hj (hHit i) (hHit k)
        ((hHit i).last hj).1.le ((hHit k).last hj).1.le ((hHit i).last hj).2 ((hHit k).last hj).2
    · intro h
      exact hNon i k hik ⟨hHit i,hHit k,R,I,κ,κ',h⟩
  exact actual_planar_marked_arc_count hGen (B.surf ∅) C C' (B.side R κ ∅ (by simp)) (B.side I κ' ∅ (by simp)) hDis a ha hne

end GeneralMultibrot.ActualPlanarFirstHitClassCount
