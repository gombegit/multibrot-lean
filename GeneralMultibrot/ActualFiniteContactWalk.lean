/-
Finite true boundary contact sets of a continuous physical arc
construct the exact first-hit walk used by KL, without a supplied
sequence of visits. All contact times are sorted; no intervening
closed island is overlooked, including tangential visits.
-/
module
public import GeneralMultibrot.ActualFiniteIslandWalk

@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk
namespace GeneralMultibrot.ActualFiniteContactWalk
set_option maxHeartbeats 6000000

variable {X Isl:Type} [TopologicalSpace X]

def boundaryContacts (A:Arch X Isl) (γ:ℝ→X) (a b:ℝ):Set ℝ:=
  {y∈Icc a b|∃J,γ y∈A.isle J∧γ y∉A.intr J}

/-- Exact dichotomy of a contact-free subarc: either the entire
open subinterval is exterior, or the full closed subinterval lies
in the island of its initial contact. -/
theorem contact_free_gap {A:Arch X Isl} {γ:ℝ→X} {a b p q:ℝ}
    (hpq:p<q) (hpa:a≤p) (hqb:q≤b) (hγ:ContinuousOn γ (Icc a b))
    (hc:∀y∈Ioo p q,y∉boundaryContacts A γ a b)
    {I:Isl} (hp:γ p∈A.isle I):
    (∀y∈Ioo p q,∀J,γ y∉A.isle J)∨MapsTo γ (Icc p q) (A.isle I):=by
  by_cases hFree:∀y∈Ioo p q,∀J,γ y∉A.isle J
  · exact Or.inl hFree
  · push_neg at hFree
    obtain ⟨y,hy,J,hJ⟩:=hFree
    have hSub:Ioo p q⊆Icc a b:=fun y hy=>⟨hpa.trans hy.1.le,hy.2.le.trans hqb⟩
    have hyInt:γ y∈A.intr J:=by
      by_contra hn
      exact hc y hy ⟨hSub hy,J,hJ,hn⟩
    have hConn:IsPreconnected (γ '' Ioo p q):=isPreconnected_Ioo.image _ (hγ.mono hSub)
    have hIn:γ '' Ioo p q⊆A.intr J:=by
      apply hConn.subset_left_of_subset_union (A.io J) (A.closed J).isOpen_compl
      · exact disjoint_left.2 fun z hz hn=>hn (A.sub J hz)
      · rintro _ ⟨t,ht,rfl⟩
        by_cases h:γ t∈A.isle J
        · left;by_contra hn;exact hc t ht ⟨hSub ht,J,h,hn⟩
        · exact Or.inr h
      · exact ⟨γ y,⟨y,hy,rfl⟩,hyInt⟩
    have hCl:MapsTo γ (Icc p q) (A.isle J):=by
      intro t ht
      have hMay:t∈closure (Ioo p q):=by rwa [closure_Ioo hpq.ne]
      haveI:(𝓝[Ioo p q] t).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hMay
      have hL:ContinuousWithinAt γ (Ioo p q) t:=(hγ t ⟨hpa.trans ht.1,ht.2.trans hqb⟩).mono hSub
      have hev:∀ᶠ u in 𝓝[Ioo p q] t,u∈Ioo p q:=self_mem_nhdsWithin
      exact (A.closed J).mem_of_tendsto hL (hev.mono fun u hu=>A.sub J (hIn ⟨u,hu,rfl⟩))
    have hEq:I=J:=A.disj _ _ _ hp (hCl ⟨le_rfl,hpq.le⟩)
    exact Or.inr (hEq.symm ▸ hCl)

/-- Any actual finite boundary contact set, with genuine initial
and terminal islands and no interior return to either, yields a
literal `Wk` with exact first/last time and endpoint labels. -/
theorem actual_finite_contact_walk {A:Arch X Isl} {γ:ℝ→X} {a b:ℝ}
    (hab:a<b) (hγ:ContinuousOn γ (Icc a b)) (hW:MapsTo γ (Icc a b) A.W)
    (hF:(boundaryContacts A γ a b).Finite) {I J:Isl}
    (ha:γ a∈A.isle I) (ha':γ a∉A.intr I)
    (hb:γ b∈A.isle J) (hb':γ b∉A.intr J)
    (hNoStart:∀y∈Ioo a b,γ y∉A.isle I)
    (hNoEnd:∀y∈Ioo a b,γ y∉A.isle J):
    ∃m:ℕ,∃v:ℕ→Option Isl,∃c d:ℕ→ℝ,Wk A v m γ c d∧c 0=a∧d (m-1)=b∧v 0=some I∧v m=some J:=by
  classical
  let F:=hF.toFinset
  have haF:a∈F:=hF.mem_toFinset.2 ⟨⟨le_rfl,hab.le⟩,I,ha,ha'⟩
  have hbF:b∈F:=hF.mem_toFinset.2 ⟨⟨hab.le,le_rfl⟩,J,hb,hb'⟩
  have hFsize:2≤F.card:=by
    have hsub:({a,b}:Finset ℝ)⊆F:=by intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption
    have hh:=Finset.card_le_card hsub
    rwa [Finset.card_pair hab.ne] at hh
  let N:=F.card-1
  have hN:0<N:=by omega
  have hN1:N+1=F.card:=by omega
  let E:=F.orderEmbOfFin hN1.symm
  let t:ℕ→ℝ:=fun i=>if hi:i≤N then E ⟨i,by omega⟩ else b
  have htF(i:ℕ)(hi:i≤N):t i∈F:=by
    simp only [t,hi,dite_true];exact F.orderEmbOfFin_mem _ _
  have htMem(i:ℕ)(hi:i≤N):t i∈boundaryContacts A γ a b:=hF.mem_toFinset.1 (htF i hi)
  have hT:StrictMonoOn t (Iic N):=by
    intro i hi j hj hij
    change i≤N at hi;change j≤N at hj
    simp only [t,hi,hj,dite_true]
    exact E.strictMono (show (⟨i,by omega⟩:Fin (N+1))<⟨j,by omega⟩ from hij)
  have htSurj(y:ℝ)(hy:y∈F):∃i≤N,t i=y:=by
    have hR:range E=(F:Set ℝ):=F.range_orderEmbOfFin _
    obtain ⟨i,hi⟩:=hR.symm ▸ (show y∈(F:Set ℝ) from hy)
    refine ⟨i,by have:=i.isLt;omega,?_⟩
    change (if h:i.val≤N then E ⟨i.val,by omega⟩ else b)=y
    rw [dif_pos (by have:=i.isLt;omega)];exact hi
  have ht0:t 0=a:=by
    obtain ⟨i,hi,he⟩:=htSurj a haF
    have h1:a≤t 0:=(htMem 0 (Nat.zero_le _)).1.1
    have h2:t 0≤a:=he ▸ hT.monotoneOn (show 0≤N from Nat.zero_le _) (show i≤N from hi) (Nat.zero_le i)
    exact le_antisymm h2 h1
  have htN:t N=b:=by
    obtain ⟨i,hi,he⟩:=htSurj b hbF
    have h1:t N≤b:=(htMem N le_rfl).1.2
    have h2:b≤t N:=he ▸ hT.monotoneOn (show i≤N from hi) (show N≤N from le_rfl) hi
    exact le_antisymm h1 h2
  have hLabel(i:ℕ)(hi:i≤N):∃R:Isl,γ (t i)∈A.isle R:=(htMem i hi).2.imp fun R h=>h.1
  choose lab hLab using hLabel
  let l:ℕ→Isl:=fun i=>if hi:i≤N then lab i hi else I
  have hAt(i:ℕ)(hi:i≤N):γ (t i)∈A.isle (l i):=by simp [l,hi,hLab]
  have hl0:l 0=I:=A.disj _ _ _ (hAt 0 (Nat.zero_le _)) (ht0.symm ▸ ha)
  have hlN:l N=J:=A.disj _ _ _ (hAt N le_rfl) (htN.symm ▸ hb)
  have hAlt(i:ℕ)(hi:i<N):FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (l i)):=by
    have hpq:t i<t (i+1):=hT (show i≤N from hi.le) (show i+1≤N from by omega) (by omega)
    have hpa:a≤t i:=(htMem i hi.le).1.1
    have hqb:t (i+1)≤b:=(htMem (i+1) (by omega)).1.2
    apply contact_free_gap hpq hpa hqb hγ ?_ (hAt i hi.le)
    intro y hy hbdy
    obtain ⟨k,hk,he⟩:=htSurj y (hF.mem_toFinset.2 hbdy)
    have hik:i < k:=by
      by_contra! hh
      have hm:=hT.monotoneOn (show k≤N from hk) (show i≤N from hi.le) hh
      rw [he] at hm;exact not_lt_of_ge hm hy.1
    have hki:k < i+1:=by
      by_contra! hh
      have hm:=hT.monotoneOn (show i+1≤N from by omega) (show k≤N from hk) hh
      rw [he] at hm;exact not_lt_of_ge hm hy.2
    omega
  obtain ⟨m,v,c,d,hWalk,hc0,hdN,hv0,hvM,_⟩:=finite_partition_walk hN hT hAt hAlt
    (by rwa [ht0,htN]) (by rwa [ht0,htN]) (by rwa [ht0,htN,hl0]) (by rwa [ht0,htN,hlN])
  exact ⟨m,v,c,d,hWalk,hc0.trans ht0,hdN.trans htN,hv0.trans (congrArg some hl0),hvM.trans (congrArg some hlN)⟩

end GeneralMultibrot.ActualFiniteContactWalk
