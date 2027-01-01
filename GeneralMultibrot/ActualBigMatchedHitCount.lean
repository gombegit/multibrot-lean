/- Exact first-hit count of a true physical path trapped in a big
marked rectangle. This removes the same-height premise from the
matched-roof overlap argument of KL Prop. 2.12. -/
module
public import GeneralMultibrot.ActualBigTrappedPaths

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualBigTrappedPaths GeneralMultibrot.ActualFiniteIslandWalk
namespace GeneralMultibrot.ActualBigMatchedHitCount
set_option maxHeartbeats 7000000

variable {X Isl:Type} [TopologicalSpace X] [T2Space X] {A:Arch X Isl}
variable {k:ℕ} {R:Isl} {I:ℕ→Isl} {bas:Set X} {rof:ℕ→Set X}
variable {a b:ℕ→unitInterval→X} {Φ:ℕ→unitInterval×unitInterval→X}
variable {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→X} {c d:ℕ→ℝ}

/-- Strict interior time at a noninitial nonfinal first contact. -/
theorem actual_walk_interior_arrival (w:Wk A v m γ c d) {n:ℕ} (hn:0<n) (hnm:n<m):
    d (n-1)∈Ioo (c 0) (d (m-1)):=by
  have hL:=w.c_last (n:=n-1) (by omega:n-1<m)
  have h1:d (n-1)≤c n:=by simpa only [Nat.sub_add_cancel hn] using w.le (n-1) (by omega:n-1+1<m)
  exact ⟨hL.1.trans_lt (w.lt _ (by omega)),(h1.trans_lt (w.lt n hnm)).trans_le (w.d_mono (by omega) (by omega))⟩

/-- If a genuine full path is captured between the base and roof of
one big marked rectangle, and cannot cross any of its earlier side
arcs, the physical visited islands are exactly the prescribed labels.
The proof counts actual visits, not symbolic route length. -/
theorem actual_big_trapped_visited_islands (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R)
    (hStart:γ (c 0)∈bas) (hEnd:γ (d (m-1))∈rof k)
    (hInside:MapsTo γ (Ioo (c 0) (d (m-1))) (Op (Φ k)))
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j)):
    met v m=insert R ((Finset.Icc 1 k).image I):=by
  classical
  let P:=B.rct k hk le_rfl
  have hEndI:γ (d (m-1))∈A.isle (I k):=B.rof_sub k hk le_rfl hEnd
  have hLast:v m=some (I k):=by
    obtain ⟨J,hJ,hMem⟩:=w.at_d w.pos le_rfl
    rw [hJ,A.disj _ _ _ hMem hEndI]
  ext J;constructor
  · intro hJ
    obtain ⟨n,hn,he⟩:=mem_met.1 hJ
    rcases Nat.eq_zero_or_pos n with h0|h0
    · exact Finset.mem_insert.2 (Or.inl (Option.some.inj (he.symm.trans (h0 ▸ hR))))
    · rcases hn.lt_or_eq with hnm|hnm
      · obtain ⟨J',hJ',hMem⟩:=w.at_d h0 hn
        have hEq:J'=J:=Option.some.inj (hJ'.symm.trans he)
        subst J'
        obtain ⟨i,hi,hik,heI⟩:=A.op_isle P (hInside (actual_walk_interior_arrival w h0 hnm)) hMem
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨i,Finset.mem_Icc.2 ⟨hi,hik.le⟩,heI.symm⟩))
      · have hEq:J=I k:=Option.some.inj (he.symm.trans (hnm ▸ hLast))
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨k,Finset.mem_Icc.2 ⟨hk,le_rfl⟩,hEq.symm⟩))
  · intro hJ
    rcases Finset.mem_insert.1 hJ with rfl|hJ
    · exact mem_met.2 ⟨0,Nat.zero_le _,hR⟩
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 hJ
      rw [Finset.mem_Icc] at hi
      rcases hi.2.lt_or_eq with hik|hik
      · obtain ⟨t,ht,hMem⟩:=actual_big_earlier_island_must_be_visited B hk w hR hStart hSide hEndI hi.1 hik
        obtain ⟨n,hn,he,_⟩:=w.visit (Ioo_subset_Icc_self ht) hMem
        exact mem_met.2 ⟨n,hn,he⟩
      · subst i;exact mem_met.2 ⟨m,le_rfl,hLast⟩

/-- Matched physical roof capture forces exact first-hit rank k,
without any hypothesis that the second path has height k. -/
theorem actual_big_matched_hit_count (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R)
    (hEnd:γ (d (m-1))∈rof k) (hNoEnd:∀n<m,v n≠some (I k))
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j)):
    γ (c 0)∈bas∧#(met v m)=k+1∧hit v k=m∧
      MapsTo γ (Icc (c 0) (d (m-1))) (Hf (Φ k)):=by
  classical
  obtain ⟨hStart,hInside,hFull⟩:=actual_big_backward_capture B hk w hR hEnd hNoEnd (hSide k hk le_rfl)
  have he:=actual_big_trapped_visited_islands B hk w hR hStart hEnd hInside hSide
  have hNot:R∉(Finset.Icc 1 k).image I:=by
    intro hr
    obtain ⟨i,hi,he'⟩:=Finset.mem_image.1 hr
    exact B.ne i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 he'
  have hInj:Set.InjOn I ↑(Finset.Icc 1 k):=by
    intro i hi j hj h
    have hi':i∈Finset.Icc 1 k:=hi
    have hj':j∈Finset.Icc 1 k:=hj
    rw [Finset.mem_Icc] at hi' hj'
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (B.inj i j hi'.1 hl hj'.2 h)
    · exact hl
    · exact False.elim (B.inj j i hj'.1 hl hi'.2 h.symm)
  have hCard:#(met v m)=k+1:=by
    rw [he,Finset.card_insert_of_notMem hNot,Finset.card_image_of_injOn hInj,Nat.card_Icc]
    omega
  have hLast:v m=some (I k):=by
    obtain ⟨J,hJ,hMem⟩:=w.at_d w.pos le_rfl
    rw [hJ,A.disj _ _ _ hMem (B.rof_sub k hk le_rfl hEnd)]
  have hPrev:I k∉met v (m-1):=by
    rintro hM;obtain ⟨n,hn,he⟩:=mem_met.1 hM
    exact hNoEnd n (by have :=w.pos;omega) he
  have hStep:met v m=insert (I k) (met v (m-1)):=by
    rcases met_succ v (m-1) with h0|⟨J,hJ,he'⟩
    · rw [Nat.sub_add_cancel w.pos,hLast] at h0;cases h0.1
    · rw [Nat.sub_add_cancel w.pos] at hJ he'
      simpa [Option.some.inj (hJ.symm.trans hLast)] using he'
  have hPrevCard:#(met v (m-1))=k:=by
    rw [hStep,Finset.card_insert_of_notMem hPrev] at hCard
    omega
  have hH:hit v k=m:=by
    refine le_antisymm (hit_le (by omega:k+1≤#(met v m))) ?_
    by_contra! hlt
    have hC:=le_card_hit (v:=v) (k:=k) ⟨m,hCard.ge⟩
    have hMono:=Finset.card_le_card (met_mono v (show hit v k≤m-1 by omega))
    omega
  exact ⟨hStart,hCard,hH,hFull⟩

end GeneralMultibrot.ActualBigMatchedHitCount
