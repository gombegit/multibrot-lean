/- Exact finite actual contact partition, retained order/trim and physical smooth normalized gap. Original unbuilt drafts SHA archived. -/
module
public import GeneralMultibrot.ActualFiniteContactWalk
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Find
public import GeneralMultibrot.ActualPrimitiveMeasuredInclusion
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.ActualPrimitiveDiagramSetupChain
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
@[expose] public section
/- Preserved original source: ActualPrimitiveRawContactPartition.lean -/
section
noncomputable section
open Set Filter Topology Metric Function Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk
open GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualPrimitiveRawContactPartition
set_option maxHeartbeats 3500000

variable {X Isl:Type}[TopologicalSpace X]

theorem actual_raw_contact_partition (A:Arch X Isl){γ:ℝ→X}{a b:ℝ}
    (hab:a<b)(hγ:ContinuousOn γ (Icc a b))
    (hF:(boundaryContacts A γ a b).Finite){I J:Isl}
    (ha:γ a∈A.isle I)(hb:γ b∈A.isle J):
    ∃N:ℕ,0<N∧∃t:ℕ→ℝ,∃v:ℕ→Isl,
      StrictMonoOn t (Set.Iic N)∧t 0=a∧t N=b∧v 0=I∧v N=J∧
      (∀i≤N,t i∈Icc a b∧γ (t i)∈A.isle (v i))∧
      (∀i<N,FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (v i)))∧
      (∀i<N,∀y∈Ioo (t i) (t (i+1)),y∉boundaryContacts A γ a b):=by
  classical
  let F:=hF.toFinset∪{a,b}
  have haF:a∈F:=mem_union.2 (Or.inr (by simp))
  have hbF:b∈F:=mem_union.2 (Or.inr (by simp))
  have hFsize:2≤F.card:=by
    have hsub:({a,b}:Finset ℝ)⊆F:=by intro x hx;exact mem_union.2 (Or.inr hx)
    have hh:=Finset.card_le_card hsub
    rwa [Finset.card_pair hab.ne] at hh
  let N:=F.card-1
  have hN:0<N:=by omega
  have hN1:N+1=F.card:=by omega
  let E:=F.orderEmbOfFin hN1.symm
  let t:ℕ→ℝ:=fun i=>if hi:i≤N then E ⟨i,by omega⟩ else b
  have htF(i:ℕ)(hi:i≤N):t i∈F:=by
    simp only [t,hi,dite_true];exact F.orderEmbOfFin_mem _ _
  have htMem(i:ℕ)(hi:i≤N):t i∈Icc a b:=by
    rcases mem_union.1 (htF i hi) with h|h
    · exact (hF.mem_toFinset.1 h).1
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h
      · rw [h];exact ⟨le_rfl,hab.le⟩
      · rw [h];exact ⟨hab.le,le_rfl⟩
  have hT:StrictMonoOn t (Set.Iic N):=by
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
    exact le_antisymm (he ▸ hT.monotoneOn (show 0≤N from Nat.zero_le _) (show i≤N from hi) (Nat.zero_le i)) (htMem 0 (Nat.zero_le _)).1
  have htN:t N=b:=by
    obtain ⟨i,hi,he⟩:=htSurj b hbF
    exact le_antisymm (htMem N le_rfl).2 (he ▸ hT.monotoneOn (show i≤N from hi) (show N≤N from le_rfl) hi)
  have hLabel(i:ℕ)(hi:i≤N):∃R:Isl,γ (t i)∈A.isle R:=by
    rcases mem_union.1 (htF i hi) with h|h
    · exact (hF.mem_toFinset.1 h).2.imp (fun R hh=>hh.1)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h
      · exact ⟨I,h.symm ▸ ha⟩
      · exact ⟨J,h.symm ▸ hb⟩
  choose lab hLab using hLabel
  let l:ℕ→Isl:=fun i=>if hi:i≤N then lab i hi else I
  have hAt(i:ℕ)(hi:i≤N):γ (t i)∈A.isle (l i):=by simp [l,hi,hLab]
  have hl0:l 0=I:=A.disj _ _ _ (hAt 0 (Nat.zero_le _)) (ht0.symm ▸ ha)
  have hlN:l N=J:=A.disj _ _ _ (hAt N le_rfl) (htN.symm ▸ hb)
  have hNo(i:ℕ)(hi:i<N):∀y∈Ioo (t i) (t (i+1)),y∉boundaryContacts A γ a b:=by
    intro y hy hbdy
    obtain ⟨k,hk,he⟩:=htSurj y (mem_union.2 (Or.inl (hF.mem_toFinset.2 hbdy)))
    have hik:i < k:=by
      by_contra! hh
      have hm:=hT.monotoneOn (show k≤N from hk) (show i≤N from hi.le) hh
      rw [he] at hm;exact not_lt_of_ge hm hy.1
    have hki:k < i+1:=by
      by_contra! hh
      have hm:=hT.monotoneOn (show i+1≤N from by omega) (show k≤N from hk) hh
      rw [he] at hm;exact not_lt_of_ge hm hy.2
    omega
  have hAlt(i:ℕ)(hi:i<N):FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (l i)):=by
    have hpq:t i<t (i+1):=hT (show i≤N from hi.le) (show i+1≤N from by omega) (by omega)
    exact contact_free_gap hpq (htMem i hi.le).1 (htMem (i+1) (by omega)).2 hγ (hNo i hi) (hAt i hi.le)
  exact ⟨N,hN,t,l,hT,ht0,htN,hl0,hlN,fun i hi=>⟨htMem i hi,hAt i hi⟩,hAlt,hNo⟩

/-- Every true free open gap has its endpoints on the actual marked
island boundaries. Interior endpoints would force an interior
subinterval by continuity and violate the free condition. -/
theorem actual_free_gap_boundary {A:Arch X Isl}{γ:ℝ→X}{a b:ℝ}
    (hab:a<b)(hγ:ContinuousOn γ (Icc a b))
    {I J:Isl}(ha:γ a∈A.isle I)(hb:γ b∈A.isle J)
    (hFree:∀y∈Ioo a b,∀K,γ y∉A.isle K):
    γ a∉A.intr I∧γ b∉A.intr J:=by
  constructor
  · intro ha'
    have hN:γ ⁻¹' A.intr I∈𝓝[Icc a b] a:=(hγ a ⟨le_rfl,hab.le⟩).preimage_mem_nhdsWithin ((A.io I).mem_nhds ha')
    obtain ⟨ε,hε,hU⟩:=Metric.mem_nhdsWithin_iff.1 hN
    let q:=a+min ε (b-a)/2
    have hM:0<min ε (b-a):=lt_min hε (sub_pos.2 hab)
    have hq:q∈Ioo a b:=by dsimp [q];constructor <;> linarith [min_le_right ε (b-a)]
    have hBall:q∈ball a ε:=by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hq.1)];dsimp [q];linarith [min_le_left ε (b-a)]
    exact hFree q hq I (A.sub I (hU ⟨hBall,⟨hq.1.le,hq.2.le⟩⟩))
  · intro hb'
    have hN:γ ⁻¹' A.intr J∈𝓝[Icc a b] b:=(hγ b ⟨hab.le,le_rfl⟩).preimage_mem_nhdsWithin ((A.io J).mem_nhds hb')
    obtain ⟨ε,hε,hU⟩:=Metric.mem_nhdsWithin_iff.1 hN
    let q:=b-min ε (b-a)/2
    have hM:0<min ε (b-a):=lt_min hε (sub_pos.2 hab)
    have hq:q∈Ioo a b:=by dsimp [q];constructor <;> linarith [min_le_right ε (b-a)]
    have hBall:q∈ball b ε:=by rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.2 hq.2)];dsimp [q];linarith [min_le_left ε (b-a)]
    exact hFree q hq J (A.sub J (hU ⟨hBall,⟨hq.1.le,hq.2.le⟩⟩))

end GeneralMultibrot.ActualPrimitiveRawContactPartition

end

/- Preserved original source: ActualPrimitiveRetainedGapOrder.lean -/
section
noncomputable section
open Set Function Finset
namespace GeneralMultibrot.ActualPrimitiveRetainedGapOrder
set_option maxHeartbeats 2500000

/-- The exact order-preserving enumeration of genuine nontrivial
gap indices, with all omitted intervals provably same-end. -/
theorem retained_gap_chain {D:Type}{m:ℕ}(v:ℕ→Option D)(good:ℕ→Prop)
    (hTriv:∀j<m,¬good j→v j=v (j+1)):
    ∃k:ℕ,∃s:Fin k→Fin m,
      StrictMono s∧(∀j:Fin k,good (s j))∧(∀j<m,good j→∃i:Fin k,(s i:ℕ)=j)∧
      (k=0→v 0=v m)∧
      (∀i:Fin k,(i:ℕ)=0→v (s i)=v 0)∧
      (∀i:Fin k,(i:ℕ)+1=k→v ((s i:ℕ)+1)=v m)∧
      (∀i j:Fin k,(i:ℕ)+1=j→v ((s i:ℕ)+1)=v (s j)):=by
  classical
  let I:Finset ℕ:=(range m).filter good
  let k:=I.card
  let E:=I.orderEmbOfFin (rfl:I.card=k)
  have hm(i:Fin k):E i<m:=(mem_range.1 ((mem_filter.1 (I.orderEmbOfFin_mem rfl i)).1))
  let s:Fin k→Fin m:=fun i=>⟨E i,hm i⟩
  have hs:StrictMono s:=fun i j hij=>E.strictMono hij
  have hg(i:Fin k):good (s i):=(mem_filter.1 (I.orderEmbOfFin_mem rfl i)).2
  have hSurj(j:ℕ)(hj:j<m)(hgj:good j):∃i:Fin k,(s i:ℕ)=j:=by
    have hR:range E=(I:Set ℕ):=I.range_orderEmbOfFin rfl
    have hMem:j∈range E:=by rw [hR];exact mem_filter.2 ⟨mem_range.2 hj,hgj⟩
    obtain ⟨i,hi⟩:=hMem
    exact ⟨i,hi⟩
  have hRun{a b:ℕ}(hab:a≤b)(hb:b≤m)(hBad:∀j,a≤j→j<b→¬good j):v a=v b:=by
    induction b,hab using Nat.le_induction with
    |base=>rfl
    |succ b hab ih=>exact (ih (by omega) (fun j hj hj' =>hBad j hj (by omega))).trans (hTriv b (by omega) (hBad b hab (by omega)))
  refine ⟨k,s,hs,hg,hSurj,?_,?_,?_,?_⟩
  · intro hk
    exact hRun (Nat.zero_le m) le_rfl (fun j hj hj' hgj=>by obtain ⟨i,hi⟩:=hSurj j hj' hgj;have hI:=i.isLt;omega)
  · intro i hi
    symm
    apply hRun (Nat.zero_le _) (hm i).le
    intro j hj hjs hgj
    obtain ⟨u,hu⟩:=hSurj j (hjs.trans (hm i)) hgj
    have hui : s u < s i := by
      change (s u:ℕ)<(s i:ℕ)
      rw [hu]
      exact hjs
    have hui' : u < i := hs.lt_iff_lt.1 hui
    omega
  · intro i hi
    have hStart:(s i:ℕ)+1≤m:=hm i
    apply hRun hStart (le_rfl:m≤m)
    intro j hj hjM hgj
    obtain ⟨u,hu⟩:=hSurj j hjM hgj
    have hiu : s i < s u := by
      change (s i:ℕ)<(s u:ℕ)
      rw [hu]
      omega
    have hiu' : i < u := hs.lt_iff_lt.1 hiu
    have hU:=u.isLt;omega
  · intro i j hij
    have hi:s i<s j:=hs (by omega)
    have hL:(s i:ℕ)+1≤(s j:ℕ):=hi
    apply hRun hL (hm j).le
    intro u h₁ h₂ hgu
    obtain ⟨a,ha⟩:=hSurj u (h₂.trans (hm j)) hgu
    have hia : s i < s a := by
      change (s i:ℕ)<(s a:ℕ)
      rw [ha]
      omega
    have haj : s a < s j := by
      change (s a:ℕ)<(s j:ℕ)
      rwa [ha]
    have hia' : i < a := hs.lt_iff_lt.1 hia
    have haj' : a < j := hs.lt_iff_lt.1 haj
    omega

end GeneralMultibrot.ActualPrimitiveRetainedGapOrder

end

/- Preserved original source: ActualPrimitiveTrimPrefix.lean -/
section
noncomputable section
open Set Finset Function
namespace GeneralMultibrot.ActualPrimitiveTrimPrefix
set_option maxHeartbeats 1800000

/-- Find the first positive retained time reaching the physically
distinguished stop set. No no-revisit premise is needed. -/
theorem actual_retained_first_stop {D:Type}{m:ℕ}(hm:0<m)
    (v:ℕ→Option D)(Prim:Set D){s:D}
    (hStart:v 0=some s)(hs:s∈Prim)
    (hFinish:v m=none∨∃x∈Prim,v m=some x):
    ∃k:ℕ,0<k∧k≤m∧(v k=none∨∃x∈Prim,v k=some x)∧
      (∀j,1≤j→j<k→∃x∉Prim,v j=some x)∧v 0=some s:=by
  classical
  let Good(j:ℕ):Prop:=0<j∧j≤m∧(v j=none∨∃x∈Prim,v j=some x)
  have hEx:∃j,Good j:=⟨m,hm,le_rfl,hFinish⟩
  let k:=Nat.find hEx
  have hk:Good k:=Nat.find_spec hEx
  refine ⟨k,hk.1,hk.2.1,hk.2.2,?_,hStart⟩
  intro j hj hjk
  have hBad:¬Good j:=fun hj'=>not_lt_of_ge (Nat.find_min' hEx hj') hjk
  cases h:v j with
  |none=>exact False.elim (hBad ⟨by omega,hjk.le.trans hk.2.1,Or.inl h⟩)
  |some x=>
    have hx:x∉Prim:=fun he=>hBad ⟨by omega,hjk.le.trans hk.2.1,Or.inr ⟨x,he,h⟩⟩
    exact ⟨x,hx,rfl⟩

end GeneralMultibrot.ActualPrimitiveTrimPrefix

end

/- Preserved original source: ActualPrimitiveNormalizedLeaf.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualPrimitiveNormalizedLeaf
set_option maxHeartbeats 2500000

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)

def leaf (j:Fin m)(x:ℝ)(t:ℝ):ℂ:=D.q j ((x:ℂ)+(t:ℂ)*I)

lemma actual_leaf_smooth (j:Fin m){x:ℝ}(hx:x∈Ioo 0 (D.X j)):
    (∀t∈Ioo (0:ℝ) 1,HasDerivAt (leaf D j x) (I*deriv (D.q j) ((x:ℂ)+(t:ℂ)*I)) t)∧
    ContinuousOn (fun t:ℝ=>I*deriv (D.q j) ((x:ℂ)+(t:ℂ)*I)) (Ioo (0:ℝ) 1):=by
  have hZ:∀t∈Ioo (0:ℝ) 1,((x:ℂ)+(t:ℂ)*I)∈Bx (D.X j):=fun t ht=>GeneralMultibrot.CanonicalQuadCore.bx_pt hx ht
  constructor
  · intro t ht
    have hD:HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) I t:=by
      convert (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const I |>.const_add (x:ℂ) using 1 <;> simp
    have hQ:=((D.rect.hol j).differentiableAt ((isOpen_Bx _).mem_nhds (hZ t ht))).hasDerivAt
    change HasDerivAt (fun u:ℝ=>D.q j ((x:ℂ)+(u:ℂ)*I)) _ t
    simpa [Function.comp_def,mul_comm,smul_eq_mul] using hQ.scomp t hD
  · exact continuous_const.continuousOn.mul (((D.rect.hol j).analyticOnNhd (isOpen_Bx _)).deriv.continuousOn.comp (by fun_prop) hZ)

/-- Actual smooth leaf normalized between two physical interior
height values, in either orientation. -/
theorem actual_leaf_normalized (j:Fin m){x:ℝ}(hx:x∈Ioo 0 (D.X j))
    {s t:ℝ}(hs:s∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    ∃γ:C(unitInterval,ℂ),∃v:ℝ→ℂ,
      (∀u:unitInterval,γ u=leaf D j x (s+(u:ℝ)*(t-s)))∧
      (∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun u:ℝ=>leaf D j x (s+u*(t-s))) (v u) u)∧
      ContinuousOn v (Ioo (0:ℝ) 1):=by
  obtain ⟨hD,hC⟩:=actual_leaf_smooth D j hx
  let q:ℝ→ℝ:=fun u=>s+u*(t-s)
  have hQ(u:ℝ)(hu:u∈Icc (0:ℝ) 1):q u∈Ioo (0:ℝ) 1:=by
    have hEq:q u=(1-u)*s+u*t:=by dsimp [q];ring
    rw [hEq]
    rcases eq_or_lt_of_le hu.1 with hu0|hu0
    · rw [←hu0];simpa using hs
    rcases eq_or_lt_of_le hu.2 with hu1|hu1
    · rw [hu1];simpa using ht
    exact ⟨add_pos (mul_pos (sub_pos.2 hu1) hs.1) (mul_pos hu0 ht.1),by
      nlinarith [mul_pos (sub_pos.2 ht.2) hu0,mul_pos (sub_pos.2 hs.2) (sub_pos.2 hu1)]⟩
  have hLeafC:ContinuousOn (leaf D j x) (Ioo (0:ℝ) 1):=fun u hu=>(hD u hu).continuousAt.continuousWithinAt
  let γ:C(unitInterval,ℂ):=⟨fun u=>leaf D j x (q u),hLeafC.comp_continuous (by unfold q;fun_prop) (fun u=>hQ _ u.2)⟩
  let v:ℝ→ℂ:=fun u=>(t-s:ℝ) • (I*deriv (D.q j) ((x:ℂ)+(q u:ℂ)*I))
  refine ⟨γ,v,fun _=>rfl,?_,?_⟩
  · intro u hu
    have hq:HasDerivAt q (t-s) u:=by
      convert (hasDerivAt_const u s).add ((hasDerivAt_id' u).mul_const (t-s)) using 1 <;> first | rfl | simp [Pi.add_apply]
    exact (hD _ (hQ _ ⟨hu.1.le,hu.2.le⟩)).scomp u hq
  · have hqc:ContinuousOn q (Ioo (0:ℝ) 1):=by unfold q;fun_prop
    have hConst:ContinuousOn (fun _:ℝ=>(t-s:ℝ)) (Ioo (0:ℝ) 1):=continuousOn_const
    change ContinuousOn (fun u:ℝ=>(t-s:ℝ) • (I*deriv (D.q j) ((x:ℂ)+(q u:ℂ)*I))) (Ioo (0:ℝ) 1)
    exact hConst.smul (hC.comp hqc (fun u hu=>hQ u ⟨hu.1.le,hu.2.le⟩))

end GeneralMultibrot.ActualPrimitiveNormalizedLeaf

end

/- Preserved original source: ActualPrimitiveTrimmedLowNear.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
namespace GeneralMultibrot.ActualPrimitiveTrimmedLowNear
set_option maxHeartbeats 2800000

/-- The true enlarged raw low collar contains the entire
compact closed physical thin marked disk in its relative
neighborhood (the disk interior itself is excluded from the
thin regular target, as required). -/
theorem actual_thin_phase_low_neighborhood {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(e:ι){B V:Set ℂ}
    (hBo:IsOpen B)(hDis:Disjoint B V)
    {a:ℝ}(ha:0<a)(haL:a<L.k e)
    (hFr:frontier B=(fun t:ℝ=>P e ((t:ℂ)+(a:ℂ)*I)) '' Icc 0 1):
    ∃O:Set ℂ,IsOpen O∧closure B⊆O∧O∩V⊆P e '' S (L.k e):=by
  let O:=B∪P e '' S (L.k e)
  have hOo:IsOpen O:=hBo.union (image_open (H.af e) (isOpen_S _) (S_mono ((L.half e).trans (half_le_self (H.pos e).le))))
  have hB:closure B⊆O:=by
    rw [closure_eq_self_union_frontier,hFr]
    apply union_subset subset_union_left
    rintro _ ⟨t,ht,rfl⟩
    exact Or.inr ⟨(t:ℂ)+(a:ℂ)*I,by simp [S,ha,haL],rfl⟩
  exact ⟨O,hOo,hB,fun z hz=>hz.1.resolve_left (fun h=>disjoint_left.1 hDis h hz.2)⟩

/-- The actual original source segment's low source end and a
true relative target collar neighborhood force low target
projected tail. No end-wide angular boundary extension needed. -/
theorem actual_low_projection_of_source_end {D:Type}{X K:Set ℂ}
    {N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys X N P h)(L:LowSystem H)
    {F:ℂ→ℂ}(hF:Continuous F){B O V A:Set ℂ}
    (hOo:IsOpen O)(hBO:closure B⊆O)(hRaw:O∩V⊆A)
    (hMap:MapsTo F K (closure B))(hX:MapsTo F X V)
    (s:GenuineSegment H L)(hSrc:N (some s.src)=𝓝ˢ K):
    ∃r>0,∀t:J,(t:ℝ)<r→F (s.path t)∈A:=by
  have hKO:K⊆F ⁻¹' O:=fun z hz=>hBO (hMap hz)
  have hN:F ⁻¹' O∈N (some s.src):=by rw [hSrc];exact (hOo.preimage hF).mem_nhdsSet.2 hKO
  obtain ⟨ε,hε,hLow⟩:=(H.af (some s.src)).low (F ⁻¹' O) hN
  obtain ⟨r,hr,hR⟩:=s.start (min ε (h (some s.src))) (lt_min hε (H.pos _))
  refine ⟨r,hr,fun t ht=>hRaw ⟨?_,hX (s.path t).2⟩⟩
  obtain ⟨z,hz,hP⟩:=hR t ht
  exact hP ▸ hLow z (S_mono (min_le_right _ _) hz) (hz.2.trans_le (min_le_left _ _))

end GeneralMultibrot.ActualPrimitiveTrimmedLowNear

end
