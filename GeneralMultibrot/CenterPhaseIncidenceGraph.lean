/-
SPDX-License-Identifier: Apache-2.0
Exact actual phase-contact incidence as a SimpleGraph, and conversion
of any Mathlib simple cycle to the forbidden physical cyclic contact
sequence. The contact vertex type may be any actual subset of ℂ.
-/
module
public import GeneralMultibrot.CenterPhaseNoCycle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

open Set Filter Topology Metric Complex Function SimpleGraph
open GeneralMultibrot.CenterPhaseNoCycle GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPhaseIncidenceGraph
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual finite phase-contact incidence graph: no phase-phase or
contact-contact edge is allowed, and mixed adjacency is exactly physical
membership of a contact mark in the actual Fatou closure. -/
def phaseContactGraph (d p : ℕ) (c : ℂ) (A : Set ℂ) : SimpleGraph (Fin p⊕A) where
  Adj := fun x y=>match x,y with
    | .inl i,.inr z => (z:ℂ)∈closure (fatouComponent d c ((criticalIter d c)^[i.val] 0))
    | .inr z,.inl i => (z:ℂ)∈closure (fatouComponent d c ((criticalIter d c)^[i.val] 0))
    | _,_=>False
  symm := ⟨by intro x y h; cases x <;> cases y <;> simpa using h⟩
  loopless := ⟨by intro x;cases x <;> simp⟩

@[simp] theorem phaseContact_adj {d p : ℕ} {c : ℂ} {A : Set ℂ} (i : Fin p) (z : A) :
    (phaseContactGraph d p c A).Adj (.inl i) (.inr z) ↔
      (z:ℂ)∈closure (fatouComponent d c ((criticalIter d c)^[i.val] 0)) := Iff.rfl

/-- Physical phase/contact incidence is an actual acyclic graph.
Extract even contact and odd phase positions of a rotated simple walk;
Mathlib's cycle support injectivity gives the required physical distinctness. -/
theorem actual_phase_contact_graph_acyclic {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    (A : Set ℂ) : (phaseContactGraph d p c A).IsAcyclic := by
  classical
  let G := phaseContactGraph d p c A
  intro v W hW
  have hLen := hW.three_le_length
  have hRight : ∃ z : A,Sum.inr z∈W.support := by
    cases v with
    | inr z => exact ⟨z,W.start_mem_support⟩
    | inl i =>
      have he := W.adj_getVert_succ (show 0<W.length by omega)
      rw [Walk.getVert_zero,zero_add] at he
      cases ht : W.getVert 1 with
      | inl j => rw [ht] at he;exact (show False from he).elim
      | inr z => exact ⟨z,ht ▸ W.getVert_mem_support 1⟩
  obtain ⟨z₀,hz₀⟩ := hRight
  let P := W.rotate (Sum.inr z₀) hz₀
  have hP : P.IsCycle := hW.rotate hz₀
  have hL := hP.three_le_length
  have hEven : ∀ j,2*j≤P.length→∃ z : A,P.getVert (2*j)=Sum.inr z := by
    intro j
    induction j with
    | zero => intro hj;exact ⟨z₀,by simp [P]⟩
    | succ j ih =>
      intro hj
      obtain ⟨z,hz⟩ := ih (by omega)
      have h1 := P.adj_getVert_succ (show 2*j<P.length by omega)
      rw [hz] at h1
      cases he : P.getVert (2*j+1) with
      | inr z' => rw [he] at h1;exact (show False from h1).elim
      | inl i =>
        have h2 := P.adj_getVert_succ (show 2*j+1<P.length by omega)
        rw [he,show 2*j+1+1=2*(j+1) by omega] at h2
        cases he' : P.getVert (2*(j+1)) with
        | inl i' => rw [he'] at h2;exact (show False from h2).elim
        | inr z' => exact ⟨z',rfl⟩
  have hOdd : ∀ j,2*j+1≤P.length→∃ i : Fin p,P.getVert (2*j+1)=Sum.inl i := by
    intro j hj
    obtain ⟨z,hz⟩ := hEven j (by omega)
    have h := P.adj_getVert_succ (show 2*j<P.length by omega)
    rw [hz] at h
    cases he : P.getVert (2*j+1) with
    | inl i => exact ⟨i,rfl⟩
    | inr z' => rw [he] at h;exact (show False from h).elim
  let n := P.length/2
  have hLenEq : P.length=2*n := by
    by_contra hn
    have ho : P.length=2*n+1 := by dsimp [n] at *;omega
    obtain ⟨i,hi⟩ := hOdd n ho.ge
    rw [←ho,Walk.getVert_length] at hi
    exact Sum.inr_ne_inl hi
  have hn : 2≤n := by omega
  let i : ℕ→Fin p := fun j=>(P.getVert (2*j+1)).elim id (fun _=>⟨0,hc.periodic.1⟩)
  let a : ℕ→ℂ := fun j=>(P.getVert (2*j)).elim (fun _=>0) Subtype.val
  have hi : ∀ j<n,P.getVert (2*j+1)=Sum.inl (i j) := by
    intro j hj
    obtain ⟨i',hi'⟩ := hOdd j (by omega)
    simp [i,hi']
  have ha : ∀ j≤n,∃ z : A,P.getVert (2*j)=Sum.inr z ∧ a j=z := by
    intro j hj
    obtain ⟨z,hz⟩ := hEven j (by omega)
    exact ⟨z,hz,by simp [a,hz]⟩
  have hDist : ∀ j,0<j→j<n→i j≠i 0 := by
    intro j hj hjn h
    have he : P.getVert (2*j+1)=P.getVert 1 := by rw [hi j hjn,show (1:ℕ)=2*0+1 by omega,hi 0 (by omega),h]
    have hInj := hP.getVert_injOn' (show 2*j+1 < P.length by omega) (show 1 < P.length by omega) he
    omega
  have hContact : ∀ j<n,a j∈closure (fatouComponent d c ((criticalIter d c)^[↑(i j)] 0)) ∧
      a (j+1)∈closure (fatouComponent d c ((criticalIter d c)^[↑(i j)] 0)) := by
    intro j hj
    obtain ⟨w,hw,haw⟩ := ha j hj.le
    obtain ⟨w',hw',haw'⟩ := ha (j+1) (by omega)
    have h1 := P.adj_getVert_succ (show 2*j<P.length by omega)
    have h2 := P.adj_getVert_succ (show 2*j+1<P.length by omega)
    rw [hw,hi j hj] at h1
    rw [hi j hj,show 2*j+1+1=2*(j+1) by omega,hw'] at h2
    exact ⟨haw.symm ▸ h1,haw'.symm ▸ h2⟩
  have hClose : a n=a 0 := by simp [a,←hLenEq,Walk.getVert_length,Walk.getVert_zero]
  have hne : a 0≠a 1 := by
    intro he
    obtain ⟨w,hw,haw⟩ := ha 0 (by omega)
    obtain ⟨w',hw',haw'⟩ := ha 1 (by omega)
    have hWW : w=w' := Subtype.ext (haw.symm.trans (he.trans haw'))
    rw [←hWW] at hw'
    have hEq : P.getVert 0=P.getVert 2 := by simpa using hw.trans hw'.symm
    have he := hP.getVert_injOn' (show 0 < P.length by omega) (show 2 < P.length by omega) hEq
    omega
  exact center_phase_contact_no_cycle hd hn hc i a hDist hContact hClose hne

end
end GeneralMultibrot.CenterPhaseIncidenceGraph


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
