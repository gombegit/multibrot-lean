/- Ordered first-hit labels determined measurably by the true first
physical contact times in any finite-island walk. Repeated visits
and tangencies are not excluded. -/
module
public import GeneralMultibrot.ActualMeasurableHittingTime
public import GeneralMultibrot.RouteOrderD

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualMeasurableHittingTime
namespace GeneralMultibrot.ActualFirstHitRanks
set_option maxHeartbeats 7000000

section Walk
variable {X Isl:Type} [TopologicalSpace X] [Finite Isl] {A:Arch X Isl}
variable {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→X} {c d:ℕ→ℝ} (w:Wk A v m γ c d)
variable {h:ℝ} (hc:c 0=0) (hd:d (m-1)=h)
variable {T:Isl→ℝ} (hB:∀J,0≤T J ∧ T J≤h+1)
variable (hMin:∀J t,t∈Icc (0:ℝ) h→γ t∈A.isle J→T J≤t)
variable (hAct:∀J,T J<h+1→T J∈Icc (0:ℝ) h∧γ (T J)∈A.isle J)
include w hc hd hB hMin hAct

/-- The literal finite walk visits an island exactly when its true
minimum physical hitting time is finite (not the sentinel). -/
theorem actual_visited_iff_minimum (J:Isl):
    J∈met v m ↔ T J<h+1:=by
  constructor
  · rintro hJ
    obtain ⟨n,hn,he⟩:=mem_met.1 hJ
    rcases Nat.eq_zero_or_pos n with h0|h0
    · obtain ⟨J',he',hJ'⟩:=w.mem_c 0 w.pos
      have hE:J'=J:=Option.some.inj (he'.symm.trans (by rwa [h0] at he))
      have hh:0<h:=by simpa [hc,hd] using w.c0_lt
      have hT:=hMin J 0 ⟨le_rfl,hh.le⟩ (by rwa [hc,hE] at hJ')
      linarith
    · obtain ⟨J',he',hJ'⟩:=w.at_d h0 hn
      have hE:J'=J:=Option.some.inj (he'.symm.trans he)
      have hD:=w.c_last (n:=n-1) (by omega:n-1<m)
      have hT:=hMin J (d (n-1)) ⟨by rw [←hc];exact hD.1.trans (w.lt _ (by omega)).le,by rw [←hd]; exact hD.2⟩ (hE ▸ hJ')
      linarith
  · intro hT
    obtain ⟨hT',hMem⟩:=hAct J hT
    obtain ⟨n,hn,hv,_⟩:=w.visit (by simpa [hc,hd] using hT') hMem
    exact mem_met.2 ⟨n,hn,hv⟩

/-- The least hit time of a first-new vertex is its exact arrival
contact; every earlier island, and only such an island, has strictly
smaller first contact time. -/
theorem actual_minimum_earlier_labels {J:Isl} {n:ℕ} (hn:0<n) (hnm:n≤m) (hv:v n=some J)
    (hNew:∀k<n,v k≠some J):
    T J=d (n-1) ∧ ∀L:Isl,T L<T J ↔ L∈met v (n-1):=by
  have hVisited:J∈met v m:=mem_met.2 ⟨n,hnm,hv⟩
  have hTJ: T J<h+1:=(actual_visited_iff_minimum w hc hd hB hMin hAct J).1 hVisited
  obtain ⟨ht,hMem⟩:=hAct J hTJ
  have he:=minimum_time_first_vertex w hn hnm hv hNew (by simpa [hc,hd] using ht) hMem
    (fun y hy hyJ=>hMin J y (by simpa [hc,hd] using hy) hyJ)
  refine ⟨he,fun L=>?_⟩
  constructor
  · intro hL
    obtain ⟨hT,hLmem⟩:=hAct L (hL.trans hTJ)
    obtain ⟨k,hkm,hvk,_,hdk,_⟩:=w.visit (by simpa [hc,hd] using hT) hLmem
    have hk:k<n:=by
      by_contra! hkn
      have H:0<k:=hn.trans_le hkn
      have hD: d (n-1)≤d (k-1):=w.d_mono (by omega) (by omega)
      linarith [hdk H]
    exact mem_met.2 ⟨k,by omega,hvk⟩
  · intro hL
    obtain ⟨k,hk,hvk⟩:=mem_met.1 hL
    rcases Nat.eq_zero_or_pos k with h0|h0
    · obtain ⟨L',hv',hLmem⟩:=w.mem_c 0 w.pos
      have hEq:L'=L:=Option.some.inj (hv'.symm.trans (by rwa [h0] at hvk))
      have hh:0<h:=by simpa [hc,hd] using w.c0_lt
      have hT:=hMin L 0 ⟨le_rfl,hh.le⟩ (by rwa [hc,hEq] at hLmem)
      have hD:0<d (n-1):=by rw [←hc];exact ((w.c_last (n:=n-1) (by omega)).1.trans_lt (w.lt _ (by omega)))
      linarith
    · obtain ⟨L',hv',hLmem⟩:=w.at_d h0 (by omega:k≤m)
      have hEq:L'=L:=Option.some.inj (hv'.symm.trans hvk)
      have hD:=w.c_last (n:=k-1) (by omega:k-1<m)
      have hT:=hMin L (d (k-1)) ⟨by rw [←hc];exact hD.1.trans (w.lt _ (by omega)).le,by rw [←hd]; exact hD.2⟩ (hEq ▸ hLmem)
      have hLt:d (k-1)<d (n-1):=by
        have hk':k<m:=by omega
        have h1: d (k-1)≤c k:=by simpa only [Nat.sub_add_cancel h0] using w.le (k-1) (by omega:k-1+1<m)
        exact (h1.trans_lt (w.lt k hk')).trans_le (w.d_mono (by omega) (by omega))
      linarith

/-- First-hit rank characterization. The cardinal of true earlier
minimum times computes the actual first-hit rank; the final
walk length is explicitly enforced, so no tail labels enter. -/
theorem actual_nth_first_hit_iff_rank [Fintype Isl] {R:Isl} (hR:v 0=some R) (J:Isl) (j:ℕ) (hj:1≤j):
    ((∃n≤m,j+1≤#(met v n))∧v (hit v j)=some J) ↔
      T J<h+1 ∧ #(Finset.univ.filter fun L=>T L<T J)=j:=by
  constructor
  · rintro ⟨⟨k,hkm,hcount⟩,hv⟩
    have hExists:∃n,j+1≤#(met v n):=⟨k,hcount⟩
    have hn:0<hit v j:=hit_pos hj hExists
    have hnm:hit v j≤m:=(hit_le hcount).trans hkm
    have hNew:∀k<hit v j,v k≠some J:=fun k hk he=>hit_ne hj hExists hk (he.trans hv.symm)
    obtain ⟨he,hEarlier⟩:=actual_minimum_earlier_labels w hc hd hB hMin hAct hn hnm hv hNew
    have hVisited:J∈met v m:=mem_met.2 ⟨hit v j,hnm,hv⟩
    have hSet:(Finset.univ.filter fun L=>T L<T J)=met v (hit v j-1):=by ext L;simp [hEarlier L]
    have hStep:met v (hit v j)=insert J (met v (hit v j-1)):=by
      obtain hNone|⟨J',hJ',he⟩:=met_succ v (hit v j-1)
      · rw [Nat.sub_add_cancel hn,hv] at hNone;cases hNone.1
      · rw [Nat.sub_add_cancel hn] at hJ' he
        have hE:=Option.some.inj (hJ'.symm.trans hv)
        simpa [hE] using he
    have hNot:J∉met v (hit v j-1):=by rintro hJ;obtain ⟨r,hr,hrJ⟩:=mem_met.1 hJ;exact hNew r (by omega) hrJ
    have hCard:=card_hit hExists
    rw [hStep,Finset.card_insert_of_notMem hNot] at hCard
    exact ⟨(actual_visited_iff_minimum w hc hd hB hMin hAct J).1 hVisited,by rw [hSet];omega⟩
  · rintro ⟨hTJ,hRank⟩
    have hvJ: J∈met v m:=(actual_visited_iff_minimum w hc hd hB hMin hAct J).2 hTJ
    obtain ⟨k,hkm,hvk⟩:=mem_met.1 hvJ
    have hx:∃r,v r=some J:=⟨k,hvk⟩
    let n:=Nat.find hx
    have hnJ:v n=some J:=Nat.find_spec hx
    have hnLe:n≤m:=(Nat.find_min' hx hvk).trans hkm
    have hNew:∀r<n,v r≠some J:=fun r hr=>Nat.find_min hx hr
    have hn:0<n:=by
      by_contra! hn0
      have hE: n=0:=by omega
      have hRJ:R=J:=Option.some.inj (hR.symm.trans (by rwa [hE] at hnJ))
      obtain ⟨R',hR',hMem⟩:=w.mem_c 0 w.pos
      have hE':R'=J:=Option.some.inj (hR'.symm.trans (hRJ ▸ hR))
      have hh:0<h:=by simpa [hc,hd] using w.c0_lt
      have hT0:T J≤0:=hMin J 0 ⟨le_rfl,hh.le⟩ (by rwa [hc,hE'] at hMem)
      have hEmpty:(Finset.univ.filter fun L=>T L<T J)=∅:=by
        ext L;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact not_lt_of_ge (hT0.trans (hB L).1)
      rw [hEmpty,Finset.card_empty] at hRank;omega
    obtain ⟨he,hEarlier⟩:=actual_minimum_earlier_labels w hc hd hB hMin hAct hn hnLe hnJ hNew
    have hSet:(Finset.univ.filter fun L=>T L<T J)=met v (n-1):=by ext L;simp [hEarlier L]
    rw [hSet] at hRank
    have hStep:met v n=insert J (met v (n-1)):=by
      obtain hNone|⟨J',hJ',he⟩:=met_succ v (n-1)
      · rw [Nat.sub_add_cancel hn,hnJ] at hNone;cases hNone.1
      · rw [Nat.sub_add_cancel hn] at hJ' he
        have hE:=Option.some.inj (hJ'.symm.trans hnJ)
        simpa [hE] using he
    have hNot:J∉met v (n-1):=by rintro hJ;obtain ⟨r,hr,hrJ⟩:=mem_met.1 hJ;exact hNew r (by omega) hrJ
    have hCount:#(met v n)=j+1:=by rw [hStep,Finset.card_insert_of_notMem hNot,hRank]
    have hExists:∃r,j+1≤#(met v r):=⟨n,hCount.ge⟩
    have hEq:hit v j=n:=by
      refine le_antisymm (hit_le hCount.ge) ?_
      by_contra! hklt
      have hNum:=le_card_hit hExists
      have hMono:=Finset.card_le_card (met_mono v (show hit v j≤n-1 by omega))
      omega
    exact ⟨⟨n,hnLe,hCount.ge⟩,hEq ▸ hnJ⟩

end Walk

/-- The rank event for arbitrary finitely many measurable true
contact functions is itself measurable, with no interval assumption. -/
theorem measurable_contact_rank {Λ Isl:Type} [MeasurableSpace Λ] [Fintype Isl]
    (T:Isl→Λ→ℝ)(hT:∀J,Measurable (T J))(J:Isl)(j:ℕ)(h:ℝ):
    MeasurableSet {x:Λ|T J x<h+1∧#(Finset.univ.filter fun L=>T L x<T J x)=j}:=by
  classical
  let Q(E:Finset Isl):Set Λ:=⋂L:Isl,if L∈E then {x|T L x<T J x} else {x|¬ T L x<T J x}
  have hQ(E:Finset Isl):MeasurableSet (Q E):=by
    unfold Q
    apply MeasurableSet.iInter
    intro L;split_ifs with he
    · exact measurableSet_lt (hT L) (hT J)
    · exact (measurableSet_lt (hT L) (hT J)).compl
  have hEq:{x:Λ|T J x<h+1∧#(Finset.univ.filter fun L=>T L x<T J x)=j}=
      {x|T J x<h+1}∩⋃ E:{E:Finset Isl//E.card=j},Q E:=by
    ext x;constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1,mem_iUnion.2 ⟨⟨Finset.univ.filter (fun L=>T L x<T J x),h2⟩,?_⟩⟩
      apply mem_iInter.2
      intro L;dsimp;by_cases he:T L x<T J x <;> simp [he,le_of_not_gt]
    · rintro ⟨h1,h2⟩
      obtain ⟨E,hE⟩:=mem_iUnion.1 h2
      have hh:(Finset.univ.filter (fun L=>T L x<T J x))=E.val:=by
        ext L
        have he:=mem_iInter.1 hE L
        by_cases hL:L∈E.val <;> simp [Q,hL] at he ⊢ <;> exact he
      exact ⟨h1,by rw [hh,E.2]⟩
  rw [hEq]
  exact (measurableSet_lt (hT J) measurable_const).inter (MeasurableSet.iUnion fun E=>hQ E)

end GeneralMultibrot.ActualFirstHitRanks
