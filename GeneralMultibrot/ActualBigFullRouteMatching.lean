/- Actual full route matching for KL oriented-overlap geometry.
If a true first-hit path of the same full rank begins on the common
base and misses all actual side arcs, every ordered first hit occurs
on the corresponding actual roof. In particular equal rank forces
identical terminal target. -/
module
public import GeneralMultibrot.ActualBigMatchedHitCount

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualBigTrappedPaths GeneralMultibrot.ActualBigMatchedHitCount
open GeneralMultibrot.ActualFiniteIslandWalk
namespace GeneralMultibrot.ActualBigFullRouteMatching
set_option maxHeartbeats 8000000

variable {X Isl:Type} [TopologicalSpace X] [T2Space X] {A:Arch X Isl}
variable {k:ℕ} {R:Isl} {I:ℕ→Isl} {bas:Set X} {rof:ℕ→Set X}
variable {a b:ℕ→unitInterval→X} {Φ:ℕ→unitInterval×unitInterval→X}
variable {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→X} {c d:ℕ→ℝ}

/-- The first contact of a true marked island in the literal walk is
its open roof, and its actual rank is forced by the big rectangle.
The other path's rank was not preassigned. -/
theorem actual_first_marked_island_match (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j))
    {j:ℕ} (hj:1≤j) (hjk:j≤k) (hVisit:I j∈met v m):
    0<hit v j ∧ hit v j≤m ∧ v (hit v j)=some (I j) ∧
      γ (d (hit v j-1))∈rof j ∧
      #(met v (hit v j))=j+1∧
      MapsTo γ (Icc (c 0) (d (hit v j-1))) (Hf (Φ j)):=by
  obtain ⟨n,hnm,he⟩:=mem_met.1 hVisit
  have hex:∃n,v n=some (I j):=⟨n,he⟩
  let p:=Nat.find hex
  have hP:v p=some (I j):=Nat.find_spec hex
  have hPm:p≤m:=(Nat.find_min' hex he).trans hnm
  have hNew:∀n<p,v n≠some (I j):=fun n hn=>Nat.find_min hex hn
  have hp:0<p:=by
    by_contra! hp0
    have he:p=0:=by omega
    have hEq:R=I j:=Option.some.inj (hR.symm.trans (he ▸ hP))
    exact B.ne j hj hjk hEq.symm
  let wp:=walk_prefix w hp hPm
  have hτ:d (p-1)∈Ioc (c 0) (d (m-1)):=⟨wp.c0_lt,w.d_mono (by omega) (by have :=w.pos;omega)⟩
  have hBefore:∀t∈Ioo (c 0) (d (p-1)),γ t∉A.isle (I j):=fun t ht=>wp.not_last hNew (Ioo_subset_Ico_self ht)
  have hAt:γ (d (p-1))∈A.isle (I j):=by
    obtain ⟨J,hJ,hMem⟩:=wp.at_d hp le_rfl
    exact (Option.some.inj (hJ.symm.trans hP)) ▸ hMem
  let B':=big_restrict B hjk
  have hRoof:=actual_big_first_contact_on_roof B' hj w hR hStart (hSide j hj hjk) hτ hBefore hAt
  have hSide' : ∀ (i : ℕ), 1 ≤ i → i ≤ j → ∀ t ∈ Icc (c 0) (d (p-1)), γ t ∉ sid (a i) (b i) :=
    fun i hi hij t ht=>hSide i hi (hij.trans hjk) t ⟨ht.1,ht.2.trans hτ.2⟩
  obtain ⟨_,hCard,hHit,hTrapped⟩:=actual_big_matched_hit_count B' hj wp hR hRoof hNew hSide'
  rw [hHit]
  exact ⟨hp,hPm,hP,hRoof,hCard,hTrapped⟩

/-- If a path with exact first-hit rank k begins on a big rectangle's
open base and avoids all its actual side arcs, then it must reach the
last roof island. Otherwise its entire path stays in the big rectangle
and it meets at most k distinct islands, contradicting its true rank. -/
theorem actual_equal_rank_path_must_reach_last_island (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j))
    (hCard:#(met v m)=k+1):I k∈met v m:=by
  classical
  by_contra hNo
  have hNoAt:∀t∈Icc (c 0) (d (m-1)),γ t∉A.isle (I k):=by
    intro t ht hm
    obtain ⟨n,hn,he,_⟩:=w.visit ht hm
    exact hNo (mem_met.2 ⟨n,hn,he⟩)
  let P:=B.rct k hk le_rfl
  obtain ⟨hInside,hEnd⟩:=actual_big_forward_capture B hk w hR hStart (hSide k hk le_rfl)
    (show d (m-1)∈Ioc (c 0) (d (m-1)) from ⟨w.c0_lt,le_rfl⟩) (fun t ht=>hNoAt t (Ioo_subset_Icc_self ht))
  let F:=insert R ((Finset.Icc 1 (k-1)).image I)
  have hSub:met v m⊆F:=by
    intro J hJ
    obtain ⟨n,hn,he⟩:=mem_met.1 hJ
    rcases Nat.eq_zero_or_pos n with h0|h0
    · exact Finset.mem_insert.2 (Or.inl (Option.some.inj (he.symm.trans (h0 ▸ hR))))
    · obtain ⟨J',hJ',hMem⟩:=w.at_d h0 hn
      have heJ:J'=J:=Option.some.inj (hJ'.symm.trans he)
      subst J'
      rcases hn.lt_or_eq with hl|hl
      · obtain ⟨i,hi,hik,hEq⟩:=A.op_isle P (hInside (actual_walk_interior_arrival w h0 hl)) hMem
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨i,Finset.mem_Icc.2 ⟨hi,by omega⟩,hEq.symm⟩))
      · subst n
        rcases P.hf_cases hEnd with hb|hr|ho
        · exact Finset.mem_insert.2 (Or.inl (A.disj _ _ _ hMem (B.bas_sub hb)))
        · exact False.elim (hNoAt _ ⟨w.c0_lt.le,le_rfl⟩ (B.rof_sub k hk le_rfl hr))
        · obtain ⟨i,hi,hik,hEq⟩:=A.op_isle P ho hMem
          exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨i,Finset.mem_Icc.2 ⟨hi,by omega⟩,hEq.symm⟩))
  have hCF:F.card≤k:=by
    calc
      _≤((Finset.Icc 1 (k-1)).image I).card+1:=Finset.card_insert_le _ _
      _≤(Finset.Icc 1 (k-1)).card+1:=Nat.add_le_add_right (Finset.card_image_le) 1
      _≤k:=by rw [Nat.card_Icc];omega
  have hC:=Finset.card_le_card hSub
  omega

/-- Full equal-rank route match: every genuine first hit occurs on its
corresponding prescribed marked roof, with exact physical prefix
containment. Applied to the two competing Sys after side separation,
this is the strong orientation-matched route extension conclusion. -/
theorem actual_equal_rank_full_route_match (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j))
    (hCard:#(met v m)=k+1) (hEnd:hit v k=m):
    v m=some (I k) ∧
      ∀j,1≤j→j≤k→0<hit v j∧hit v j≤m∧v (hit v j)=some (I j)∧
        γ (d (hit v j-1))∈rof j∧#(met v (hit v j))=j+1∧
        MapsTo γ (Icc (c 0) (d (hit v j-1))) (Hf (Φ j)):=by
  have hVisit:=actual_equal_rank_path_must_reach_last_island B hk w hR hStart hSide hCard
  obtain ⟨_,_,hEndLabel,hRoof,_,hTrapped⟩:=actual_first_marked_island_match B hk w hR hStart hSide hk le_rfl hVisit
  rw [hEnd] at hEndLabel hRoof hTrapped
  have hEndI:γ (d (m-1))∈A.isle (I k):=B.rof_sub k hk le_rfl hRoof
  refine ⟨hEndLabel,fun j hj hjk=>?_⟩
  rcases hjk.lt_or_eq with hjk'|rfl
  · obtain ⟨t,ht,hMem⟩:=actual_big_earlier_island_must_be_visited B hk w hR hStart hSide hEndI hj hjk'
    obtain ⟨n,hn,he,_⟩:=w.visit (Ioo_subset_Icc_self ht) hMem
    exact actual_first_marked_island_match B hk w hR hStart hSide hj hjk'.le (mem_met.2 ⟨n,hn,he⟩)
  · exact actual_first_marked_island_match B hk w hR hStart hSide hk le_rfl hVisit

end GeneralMultibrot.ActualBigFullRouteMatching
