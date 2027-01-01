/- Uniform finite-sample cardinal count of actual first-hit prefix
and terminal homotopy classes, allowing all possible end circles
and also exceptional leaves through forbidden marking points.
The exact bound depends only on number of physical islands and
proved planar rank; it does not depend on visits or analytic shape. -/
module
public import GeneralMultibrot.ActualPlanarFirstHitClassCount
public import GeneralMultibrot.RouteOrderG

@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarFirstHitClassCount
namespace GeneralMultibrot.ActualPlanarFiniteClassBound
set_option maxHeartbeats 7000000

variable {Isl Λ:Type} {A:Arch ℂ Isl} {Z:Sys A Λ}

/-- Previous first-hit islands exclude both the initial island and
newly hit terminal island, as actual labels of the Wk. -/
theorem first_hit_prior_excludes_endpoints {x:Λ} {j:ℕ} (h:Z.Hits x j) (hj:1≤j)
    {R I:Isl} (hR:Z.v x 0=some R) (hI:Z.v x (Z.M x j)=some I):
    R∉Z.bef x j∧I∉Z.bef x j:=by
  constructor
  · rintro ⟨k,hk,hkj,he⟩
    exact hit_ne hk (h.mono hkj.le).ex (hit_pos hk (h.mono hkj.le).ex) (hR.trans he.symm)
  · rintro ⟨k,hk,hkj,he⟩
    exact hit_ne hj h.ex (hit_lt_hit hkj h.ex) (he.trans hI.symm)

/-- Fixed prior filled set, all possible true start/end circles,
including finitely many marked-point exceptional arcs. -/
theorem actual_finite_prefix_classes [Fintype Isl] (B:Rim A) (κ:∀I,B.Cir I)
    (P:Finset Λ) {j:ℕ} (hj:1≤j) {T:Set Isl} {r:ℕ} (hGen:Gen r ↥(A.S T))
    (hHit:∀x∈P,Z.Hits x j) (hBef:∀x∈P,Z.bef x j=T)
    (hStart:∀x∈P,∃I,Z.st x∈range (B.ring I (κ I)).c)
    (hEnd:∀x∈P,∃I,Z.en x j∈range (B.ring I (κ I)).c):
    (P.image (Z.pcls B j)).card≤
      Fintype.card Isl+Fintype.card Isl+Fintype.card Isl*Fintype.card Isl*(3*r+3):=by
  classical
  let a:=fun x=>Z.pre x j
  apply count_circles P a (Z.pcls B j) (fun I=>B.ring I (κ I)) (fun I=>B.ring I (κ I))
  · intro x hx;simpa [a,Sys.pre_zero] using hStart x hx
  · intro x hx;simpa [a,Sys.pre_one] using hEnd x hx
  · intro x hx y hy hne
    exact Sys.range_disj hne hj hj (hHit x hx) (hHit y hy)
      ((hHit x hx).wk hj).c0_lt.le ((hHit y hy).wk hj).c0_lt.le subset_rfl subset_rfl
  · intro R I N g hG hNE
    by_cases hN:N=0
    · subst N;exact Nat.zero_le _
    · let i:Fin N:=⟨0,Nat.pos_of_ne_zero hN⟩
      have h0:Z.st (g i)∈(B.ring R (κ R)).o:=by simpa [a,Sys.pre_zero] using (hG i).2.1
      have h1:Z.en (g i) j∈(B.ring I (κ I)).o:=by simpa [a,Sys.pre_one] using (hG i).2.2
      obtain ⟨_,hR,hI,hRI⟩:=((hHit (g i) (hG i).1).arc_pre (B:=B) hj h0 h1)
      obtain ⟨hRT,hIT⟩:=first_hit_prior_excludes_endpoints (hHit (g i) (hG i).1) hj hR hI
      rw [hBef (g i) (hG i).1] at hRT hIT
      have hgi:Injective g:=by
        intro k l he;by_contra hn;exact hNE k l hn (congrArg (Z.pcls B j) he)
      have hNon:∀k l,k≠l→¬Z.PRel B j (g k) (g l):=fun k l hn hRel=>hNE k l hn ((Z.pcls_eq B).2 (Or.inr hRel))
      exact actual_prefix_marked_count B hGen hj hRI hRT hIT g hgi (fun k=>hHit _ (hG k).1) (fun k=>hBef _ (hG k).1)
        (fun k=>by simpa [a,Sys.pre_zero] using (hG k).2.1)
        (fun k=>by simpa [a,Sys.pre_one] using (hG k).2.2) hNon

/-- All possible true marked endpoints of terminal segments. -/
theorem actual_finite_terminal_classes [Fintype Isl] (B:Rim A) (κ:∀I,B.Cir I)
    (P:Finset Λ) {j:ℕ} (hj:1≤j) {r:ℕ} (hGen:Gen r ↥(A.S ∅))
    (hHit:∀x∈P,Z.Hits x j)
    (hStart:∀x∈P,∃I,Z.term x j 0∈range (B.ring I (κ I)).c)
    (hEnd:∀x∈P,∃I,Z.en x j∈range (B.ring I (κ I)).c):
    (P.image (Z.lcls B j)).card≤
      Fintype.card Isl+Fintype.card Isl+Fintype.card Isl*Fintype.card Isl*(3*r+3):=by
  classical
  let a:=fun x=>Z.term x j
  apply count_circles P a (Z.lcls B j) (fun I=>B.ring I (κ I)) (fun I=>B.ring I (κ I))
  · intro x hx;exact hStart x hx
  · intro x hx;simpa [a,Sys.term_one] using hEnd x hx
  · intro x hx y hy hne
    exact Sys.range_disj hne hj hj (hHit x hx) (hHit y hy)
      ((hHit x hx).last hj).1.le ((hHit y hy).last hj).1.le ((hHit x hx).last hj).2 ((hHit y hy).last hj).2
  · intro R I N g hG hNE
    by_cases hN:N=0
    · subst N;exact Nat.zero_le _
    · let i:Fin N:=⟨0,Nat.pos_of_ne_zero hN⟩
      have h0:Z.term (g i) j 0∈(B.ring R (κ R)).o:=(hG i).2.1
      have h1:Z.en (g i) j∈(B.ring I (κ I)).o:=by simpa [a,Sys.term_one] using (hG i).2.2
      have hRI:=((hHit (g i) (hG i).1).arc_term (B:=B) hj h0 h1).2
      have hgi:Injective g:=by
        intro k l he;by_contra hn;exact hNE k l hn (congrArg (Z.lcls B j) he)
      have hNon:∀k l,k≠l→¬Z.LRel B j (g k) (g l):=fun k l hn hRel=>hNE k l hn ((Z.lcls_eq B).2 (Or.inr hRel))
      exact actual_terminal_marked_count B hGen hj hRI g hgi (fun k=>hHit _ (hG k).1)
        (fun k=>(hG k).2.1) (fun k=>by simpa [a,Sys.term_one] using (hG k).2.2) hNon

end GeneralMultibrot.ActualPlanarFiniteClassBound
