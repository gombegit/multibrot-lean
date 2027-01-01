/- True exact raw source contacts and retained physical bridge certificate. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalLeafWalkChain
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
@[expose] public section
section
/- Exact source draft ActualPrimitiveExactRawContacts.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Function Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk
open GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualPrimitiveExactRawContacts
set_option maxHeartbeats 3500000

variable {X Isl:Type}[TopologicalSpace X]

theorem actual_exact_raw_contact_partition (A:Arch X Isl){γ:ℝ→X}{a b:ℝ}
    (hab:a<b)(hγ:ContinuousOn γ (Icc a b))
    (hF:(boundaryContacts A γ a b).Finite){I J:Isl}
    (ha:γ a∈A.isle I)(hb:γ b∈A.isle J):
    ∃N:ℕ,0<N∧∃t:ℕ→ℝ,∃v:ℕ→Isl,
      StrictMonoOn t (Set.Iic N)∧t 0=a∧t N=b∧v 0=I∧v N=J∧
      (∀i≤N,t i∈Icc a b∧γ (t i)∈A.isle (v i))∧
      (∀i<N,FreeGap A γ t i∨MapsTo γ (Icc (t i) (t (i+1))) (A.isle (v i)))∧
      (∀i<N,∀y∈Ioo (t i) (t (i+1)),y∉boundaryContacts A γ a b)∧
      (∀i≤N,t i∈boundaryContacts A γ a b∪{a,b})∧
      (∀x∈boundaryContacts A γ a b,∃i≤N,t i=x):=by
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
  refine ⟨N,hN,t,l,hT,ht0,htN,hl0,hlN,fun i hi=>⟨htMem i hi,hAt i hi⟩,hAlt,hNo,?_,?_⟩
  · intro i hi
    rcases mem_union.1 (htF i hi) with h|h
    · exact Or.inl (hF.mem_toFinset.1 h)
    · exact Or.inr (by simpa using h)
  · intro x hx
    exact htSurj x (mem_union.2 (Or.inl (hF.mem_toFinset.2 hx)))


end GeneralMultibrot.ActualPrimitiveExactRawContacts
end

section
/- Exact source draft ActualPrimitiveCertifiedPhysicalWalk.lean SHA archived. -/
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveRetainedGapOrder
open GeneralMultibrot.ActualPrimitiveTrimPrefix GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
namespace GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
set_option maxHeartbeats 5000000
local notation "I"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→ Set ℂ}
variable (A:Arch ℂ (Option (Fin q)))(hA:∀e,A.isle e=endBoundary U K e)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
local notation "X"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)(E:EndExhaustion (U:=U) (K:=K) P h)

/-- Retained source walk with its actual full raw bridge certificate.
A skipped gap before the final retained edge lies inside a true closed
source island, or is a physically completed proper-trivial exterior
excursion to that same end. This certificate survives source truncation,
so Galois-lift island continuity cannot be silently inferred from merely
identical downstairs disk labels. -/
structure CertifiedWalk (Prim:Set (Fin q))(g:ℝ→ℂ)(e:Fin q) where
  W:PhysicalWalk (U:=U) (K:=K) Prim g e
  N:ℕ
  t:ℕ→ℝ
  label:ℕ→Option (Fin q)
  positive:0<N
  ordered:StrictMonoOn t (Iic N)
  height:∀i≤N,t i∈J
  contact:∀i≤N,g (t i)∈A.isle (label i)
  exactRaw:∀i≤N,t i∈boundaryContacts A g (t 0) (t N)∪{t 0,t N}
  exhaustRaw:∀x∈boundaryContacts A g (t 0) (t N),∃i≤N,t i=x
  startLabel:label 0=some e
  finishLabel:∃f∈Prim,label N=some f
  startTail:∀u:J,(u:ℝ)≤t 0→ g u∈A.isle (label 0)
  finishTail:∀u:J,t N≤(u:ℝ)→ g u∈A.isle (label N)
  ix:Fin W.n→Fin N
  ixMono:StrictMono ix
  left:∀j,W.left j=t (ix j)
  right:∀j,W.right j=t ((ix j:ℕ)+1)
  src:∀j,label (ix j)=some (W.src j)
  tgt:∀j,label ((ix j:ℕ)+1)=W.tgt j
  skipped:∀i:Fin N,(i:ℕ)<(ix ⟨W.n-1,by have:=W.pos;omega⟩:ℕ)→i∉range ix→
    label i=label ((i:ℕ)+1)∧
    (MapsTo g (Icc (t i) (t ((i:ℕ)+1))) (A.isle (label i))∨
      ∃γ:C(I,ℂ),(∀u:I,γ u=g (t i+(u:ℝ)*(t ((i:ℕ)+1)-t i)))∧
        ∃hγ:∀u:I,u≠0→u≠1→γ u∈X,
          γ 0∈endBoundary U K (label i)∧γ 1∈endBoundary U K (label ((i:ℕ)+1))∧
          IsProperMap (gapPath γ hγ)∧PTriv (gapPath γ hγ))

include hA H L E in
/-- The actual finite raw contact partition and its physical
nontrivial gap give a genuine ordered trimmed leaf walk. No class
bound or cardinality premise is used. -/
theorem actual_retained_certified_walk (Prim:Set (Fin q)) (g:ℝ→ℂ)
    {N₀:ℕ}{t:ℕ→ℝ}{l:ℕ→ Option (Fin q)}{e f:Fin q}
    (hN:0<N₀)(ht:StrictMonoOn t (Iic N₀))(htI:∀i≤N₀,t i∈J)
    (hgc:ContinuousOn g (Icc (t 0) (t N₀)))
    (hAt:∀i≤N₀,g (t i)∈A.isle (l i))
    (hAlt:∀i<N₀,FreeGap A g t i∨MapsTo g (Icc (t i) (t (i+1))) (A.isle (l i)))
    (hl:l 0=some e)(hr:l N₀=some f)(he:e∈Prim)(hf:f∈Prim)
    (hRaw:∀i≤N₀,t i∈boundaryContacts A g (t 0) (t N₀)∪{t 0,t N₀})
    (hAll:∀x∈boundaryContacts A g (t 0) (t N₀),∃i≤N₀,t i=x)
    (hLo:∀u:J,(u:ℝ)≤t 0→ g u∈A.isle (l 0))
    (hHi:∀u:J,t N₀≤(u:ℝ)→ g u∈A.isle (l N₀))
    (hNon:e≠f∨∃i<N₀,FreeGap A g t i∧∃γ:C(I,ℂ),
      (∀u:I,γ u=g (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→ u≠1→γ u∈X,¬PTriv (gapPath γ hγ)):
    Nonempty (CertifiedWalk A (U:=U) (K:=K) Prim g e):=by
  classical
  have hlt(i:Nat)(hi:i<N₀):t i<t (i+1):=ht hi.le (show i+1≤N₀ from hi) (by omega)
  have hSub(i:ℕ)(hi:i<N₀):Icc (t i) (t (i+1))⊆Icc (t 0) (t N₀):=
    Icc_subset_Icc (ht.monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le _)) (ht.monotoneOn (show i+1≤N₀ from hi) (show N₀≤N₀ from le_rfl) hi)
  let Good:ℕ→ Prop:=fun i=>i<N₀∧FreeGap A g t i∧Nonempty (RawGap (U:=U) (K:=K) g (t i) (t (i+1)) (l i) (l (i+1)))
  have hBuild(i:ℕ)(hi:i<N₀)(hF:FreeGap A g t i):
      ∃γ:C(I,ℂ),(∀u:I,γ u=g (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→ u≠1→γ u∈X,
      γ 0∈endBoundary U K (l i)∧γ 1∈endBoundary U K (l (i+1))∧
      IsProperMap (gapPath γ hγ)∧
      (∀ε>0,∃r>0,∀u:J,(u:ℝ)<r→(gapPath γ hγ u:ℂ)∈P (l i) '' S ε)∧
      (∀ε>0,∃r>0,∀u:J,1-r<(u:ℝ)→(gapPath γ hγ u:ℂ)∈P (l (i+1)) '' S ε):=by
    obtain ⟨γ,hEq,hγ,hL,hR,_,_,hPr,hStart,hFinish⟩:=actual_free_completed_gap A hA E (hlt i hi) (hgc.mono (hSub i hi)) _ _ (hAt i hi.le) (hAt (i+1) hi) hF
    exact ⟨γ,hEq,hγ,hL,hR,hPr,hStart,hFinish⟩
  have hBad(i:ℕ)(hi:i<N₀)(hn:¬Good i):l i=l (i+1):=by
    rcases hAlt i hi with hF|hS
    · obtain ⟨γ,hEq,hγ,hL,hR,hPr,hS,hT⟩:=hBuild i hi hF
      have hTriv:PTriv (gapPath γ hγ):=by
        by_contra hNT
        exact hn ⟨hi,hF,⟨⟨γ,hEq,hγ,hL,hR,hPr,hNT⟩⟩⟩
      exact (actual_trivial_contraction H L (gapPath γ hγ) _ _ (hS (L.k _) (L.pos _)) (hT (L.k _) (L.pos _)) hTriv).1
    · exact (A.disj _ _ _ (hAt _ hi) (hS ⟨(hlt i hi).le,le_rfl⟩)).symm
  have hExists:∃i<N₀,Good i:=by
    rcases hNon with hEF|hNon
    · by_contra hn
      have hEq(i:ℕ)(hi:i≤N₀):l 0=l i:=by
        induction i with
        |zero=>rfl
        |succ i ih=>exact (ih (by omega)).trans (hBad i (by omega) (fun hg=>hn ⟨i,by omega,hg⟩))
      exact hEF (Option.some.inj (hl.symm.trans ((hEq N₀ le_rfl).trans hr)))
    · obtain ⟨i,hi,hF,γ,hEq,hγ,hNT⟩:=hNon
      obtain ⟨γ',hEq',hγ',hL,hR,hPr,_,_⟩:=hBuild i hi hF
      have he:γ=γ':=ContinuousMap.ext (fun u=>(hEq u).trans (hEq' u).symm)
      subst γ'
      exact ⟨i,hi,hi,hF,⟨⟨γ,hEq,hγ,hL,hR,hPr,hNT⟩⟩⟩
  obtain ⟨m,s,hs,hGood,hSurj,hZero,hFirst,hLast,hChain⟩:=retained_gap_chain l Good hBad
  have hm:0<m:=by
    obtain ⟨i,hi,hGi⟩:=hExists
    obtain ⟨j,hj⟩:=hSurj i hi hGi
    exact Nat.zero_lt_of_lt j.isLt
  let v:ℕ→ Option (Fin q):=fun j=>if h:j<m then l (s ⟨j,h⟩) else l N₀
  have hv0:v 0=some e:=by rw [show v 0=l (s ⟨0,hm⟩) from dif_pos hm,hFirst ⟨0,hm⟩ rfl,hl]
  have hvm:v m=some f:=by simp [v,hr]
  have hv(i:Fin m):v (i:ℕ)=l (s i):=dif_pos i.isLt
  have hvNext(i:Fin m):v ((i:ℕ)+1)=l ((s i:ℕ)+1):=by
    by_cases hi:(i:ℕ)+1<m
    · rw [show v ((i:ℕ)+1)=l (s ⟨(i:ℕ)+1,hi⟩) from dif_pos hi]
      exact (hChain i ⟨(i:ℕ)+1,hi⟩ rfl).symm
    · rw [show v ((i:ℕ)+1)=l N₀ from dif_neg hi]
      exact (hLast i (by omega)).symm
  obtain ⟨k,hk,hkm,hFinish,hInternal,_⟩:=actual_retained_first_stop hm v Prim hv0 he (Or.inr ⟨f,hf,hvm⟩)
  let ix:Fin k→ Fin m:=fun i=>⟨i,i.isLt.trans_le hkm⟩
  have hSrc(i:Fin k):∃j:Fin q,v i=some j:=by
    rcases eq_or_ne (i:ℕ) 0 with heq|hne
    · exact ⟨e,heq.symm ▸ hv0⟩
    · obtain ⟨j,_,hj⟩:=hInternal i (by omega) i.isLt
      exact ⟨j,hj⟩
  let src:Fin k→ Fin q:=fun i=>(hSrc i).choose
  let tgt:Fin k→ Option (Fin q):=fun i=>v ((i:ℕ)+1)
  have hSrcEq(i:Fin k):v (i:ℕ)=some (src i):=(hSrc i).choose_spec
  have hL(i:Fin k):l (s (ix i))=some (src i):=(hv (ix i)).symm.trans (hSrcEq i)
  have hR(i:Fin k):l ((s (ix i):ℕ)+1)=tgt i:=(hvNext (ix i)).symm
  let a:Fin k→ℝ:=fun i=>t (s (ix i))
  let b:Fin k→ℝ:=fun i=>t ((s (ix i):ℕ)+1)
  have hSeg(i:Fin k):RawGap (U:=U) (K:=K) g (a i) (b i) (some (src i)) (tgt i):=by
    have hN:Nonempty (RawGap (U:=U) (K:=K) g (a i) (b i) (l (s (ix i))) (l ((s (ix i):ℕ)+1))):=(hGood (ix i)).2.2
    rw [hL,hR] at hN
    exact hN.some
  let W:PhysicalWalk (U:=U) (K:=K) Prim g e:=by
    refine ⟨k,hk,a,b,src,tgt,hSeg,?_,?_,?_,?_,?_,?_⟩
    · intro i;exact ⟨(htI _ (s (ix i)).isLt.le).1,hlt _ (s (ix i)).isLt,(htI _ (s (ix i)).isLt).2⟩
    · intro i j hij
      have hlt':s (ix i)<s (ix j):=hs hij
      exact ht.monotoneOn (s (ix i)).isLt (s (ix j)).isLt.le hlt'
    · apply Option.some.inj
      exact (hSrcEq ⟨0,hk⟩).symm.trans hv0
    · intro i j hij
      change v ((i:ℕ)+1)=some (src j)
      rw [hij,hSrcEq]
    · intro i hi
      obtain ⟨j,hj,hj'⟩:=hInternal i (by omega) i.isLt
      have he':src i=j:=Option.some.inj ((hSrcEq i).symm.trans hj')
      exact he'.symm ▸ hj
    · have hEq:k-1+1=k:=by omega
      simpa only [tgt,Fin.val_mk,hEq] using hFinish
  
  let jLast:Fin k:=⟨k-1,by omega⟩
  let idx:Fin W.n→Fin N₀:=fun j=>s (ix j)
  have hidx:StrictMono idx:=fun i j hij=>hs (show ix i< ix j from hij)
  have hSkip(i:Fin N₀)(hi:(i:ℕ)<(idx ⟨W.n-1,by have:=W.pos;omega⟩:ℕ))(hNot:i∉range idx):¬Good i:=by
    intro hGoodi
    obtain ⟨j,hj⟩:=hSurj i i.isLt hGoodi
    have hjlt:j< ix jLast:=hs.lt_iff_lt.1 (by
      change (s j:ℕ)<(s (ix jLast):ℕ)
      rw [hj]
      exact hi)
    have hjk:(j:ℕ)<k:=by change (j:ℕ)<(ix jLast:ℕ) at hjlt;dsimp [ix,jLast] at hjlt;omega
    apply hNot
    refine ⟨⟨j,hjk⟩,Fin.ext ?_⟩
    change (s (ix ⟨j,hjk⟩):ℕ)=(i:ℕ)
    exact hj
  refine ⟨⟨W,N₀,t,l,hN,ht,htI,hAt,hRaw,hAll,hl,⟨f,hf,hr⟩,hLo,hHi,idx,hidx,fun _=>rfl,fun _=>rfl,hL,hR,?_⟩⟩
  intro i hi hNot
  have hnG:=hSkip i hi hNot
  refine ⟨hBad i i.isLt hnG,?_⟩
  rcases hAlt i i.isLt with hF|hS
  · right
    obtain ⟨γ,hEq,hγ,hS,hT,hPr,_,_⟩:=hBuild i i.isLt hF
    have hTriv:PTriv (gapPath γ hγ):=by
      by_contra hNT
      exact hnG ⟨i.isLt,hF,⟨⟨γ,hEq,hγ,hS,hT,hPr,hNT⟩⟩⟩
    exact ⟨γ,hEq,hγ,hS,hT,hPr,hTriv⟩
  · exact Or.inl hS

end GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
end

section
/- Exact source draft ActualPrimitiveCanonicalCertifiedLeaf.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.PrimitiveCanonicalLeafRealization GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveRawContactPartition
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveNontrivialPhysicalLeaf
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk GeneralMultibrot.ActualPrimitiveExactRawContacts
namespace GeneralMultibrot.ActualPrimitiveCanonicalCertifiedLeaf
set_option maxHeartbeats 4000000
variable {p m q:ℕ}{U₀ U:Set ℂ}{K₀:Fin p→Set ℂ}{K:Fin q→Set ℂ}
local notation "Y₀"=>physicalDomain U₀ K₀
local notation "X"=>physicalDomain U K
variable {P₀:Option (Fin p)→ℂ→ℂ}{h₀:Option (Fin p)→ℝ}
    (H₀:Sys (physicalDomain U₀ K₀) (physicalF U₀ K₀) P₀ h₀)(L₀:LowSystem H₀)
    (C₀:PhysicalHoles U₀ K₀)(hY:IsOpen (physicalDomain U₀ K₀))
variable {a:Fin m→Arc P₀ h₀}(D:MeasuredCanonicalFamily H₀ a)
variable (A:Arch ℂ (Option (Fin q)))(hA:∀e,A.isle e=endBoundary U K e)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)

include L₀ C₀ hY hA Ex in
/-- A genuine inner leaf in the original physical exterior starts
and terminates in actual primary disks. Choose compact real heights
from the true end filters, enumerate the actual contacts, and trim
the nontrivial segment list at its first actual primary/outer return. -/
theorem actual_canonical_certified_leaf (Prim:Set (Fin q))(j:Fin m){x:ℝ}(hx:x∈Ioo 0 (D.X j))
    {i k:Fin p}(hStart:(a j).e=some i)(hFinish:(a j).f=some k)
    {e f:Fin q}(he:e∈Prim)(hf:f∈Prim)(hPhase:e=f→i=k)
    (V W:Set ℂ)(hVo:IsOpen V)(hWo:IsOpen W)
    (hV:K₀ i⊆V)(hW:K₀ k⊆W)
    (hVE:V⊆A.isle (some e))(hWF:W⊆A.isle (some f))
    (hFinite:∀s t:ℝ,0<s→t<1→(boundaryContacts A (leaf D j x) s t).Finite)
    (hXY:X⊆Y₀)
    (B:Set ℂ)(hBo:IsOpen B)(hBs:IsSimplyConnected B)(hBb:Bornology.IsBounded B)
    (hCoreC:IsCompact (K₀ i))(hCoreConn:IsPreconnected (K₀ i))(hCoreFull:IsPreconnected (K₀ i)ᶜ)
    (hCoreNon:(K₀ i).Nontrivial)(hCoreB:K₀ i⊆B)(hBY:B\K₀ i⊆Y₀)(hKY:Disjoint (K₀ i) Y₀)
    (hIsle:A.isle (some e)∩Y₀⊆B\K₀ i)
    (hColl:∀z:X,z∈O H L (some e)→(z:ℂ)∈B\K₀ i):
    Nonempty (CertifiedWalk A (U:=U) (K:=K) Prim (leaf D j x) e):=by
  let g:=realLeaf H₀ D j hx
  have hg:IsProperMap g:=leaf_proper H₀ D j hx (physical_end_avoids_compact C₀)
  have hNon:¬PTriv g:=actual_nontrivial H₀ L₀ hY (markedLeaf H₀ D j hx)
  have hG(u:J):leaf D j x u=(g u:ℂ):=rfl
  have hLo(Z:Set ℂ)(hZo:IsOpen Z)(hZ:K₀ i⊆Z):∃s>0,∀u:J,(u:ℝ)<s→(g u:ℂ)∈Z:=by
    have hMem:Z∈physicalF U₀ K₀ (a j).e:=by rw [hStart];exact hZo.mem_nhdsSet.2 hZ
    exact ev_low (D.start j x hx Z hMem)
  have hHi(Z:Set ℂ)(hZo:IsOpen Z)(hZ:K₀ k⊆Z):∃s>0,∀u:J,1-s<(u:ℝ)→(g u:ℂ)∈Z:=by
    have hMem:Z∈physicalF U₀ K₀ (a j).f:=by rw [hFinish];exact hZo.mem_nhdsSet.2 hZ
    exact ev_high (D.finish j x hx Z hMem)
  obtain ⟨s,hs,hS⟩:=hLo V hVo hV
  obtain ⟨t,ht,hT⟩:=hHi W hWo hW
  let l:=min s (1/4:ℝ)/2
  let r:=1-min t (1/4:ℝ)/2
  have hl:0<l:=by dsimp [l];positivity
  have hr:r<1:=by dsimp [r];linarith [lt_min ht (show (0:ℝ)<1/4 by norm_num)]
  have hlr:l<r:=by dsimp [l,r];linarith [min_le_right s (1/4:ℝ),min_le_right t (1/4:ℝ)]
  have hls:l<s:=by dsimp [l];linarith [min_le_left s (1/4:ℝ)]
  have hrt:1-t<r:=by dsimp [r];linarith [min_le_left t (1/4:ℝ)]
  have hSub:Icc l r⊆J:=fun u hu=>⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩
  have hlM:leaf D j x l∈A.isle (some e):=hVE (hS ⟨l,hSub ⟨le_rfl,hlr.le⟩⟩ hls)
  have hrM:leaf D j x r∈A.isle (some f):=hWF (hT ⟨r,hSub ⟨hlr.le,le_rfl⟩⟩ hrt)
  have hgcJ:ContinuousOn (leaf D j x) J:=fun u hu=>((actual_leaf_smooth D j hx).1 u hu).continuousAt.continuousWithinAt
  have hgc:ContinuousOn (leaf D j x) (Icc l r):=hgcJ.mono hSub
  obtain ⟨n,hn,T,Lb,hMono,hT0,hTn,hL0,hLn,hAt,hAlt,_,hRaw,hAll⟩:=actual_exact_raw_contact_partition A hlr hgc (hFinite l r hl hr) hlM hrM
  have hTF:∀u≤n,T u∈J:=fun u hu=>hSub (hAt u hu).1
  have hC:ContinuousOn (leaf D j x) (Icc (T 0) (T n)):=by rw [hT0,hTn];exact hgc
  have hNonGap:e≠f∨∃u<n,FreeGap A (leaf D j x) T u∧∃γ:C(unitInterval,ℂ),
      (∀v:unitInterval,γ v=leaf D j x (T u+(v:ℝ)*(T (u+1)-T u)))∧
      ∃hh:∀u:unitInterval,u≠0→u≠1→γ u∈X,¬PTriv (gapPath γ hh):=by
    by_cases hh:e=f
    · right
      have hSame:=hPhase hh
      subst k
      have hTail(u:J)(hu:(u:ℝ)∉Ioo (T 0) (T n)):(g u:ℂ)∈A.isle (some e):=by
        rw [hT0,hTn] at hu
        have he':(u:ℝ)≤l∨r≤(u:ℝ):=by simpa only [mem_Ioo,not_and_or,not_lt] using hu
        rcases he' with hle|hge
        · exact hVE (hS u (hle.trans_lt hls))
        · rw [hh];exact hWF (hT u (hrt.trans_le hge))
      exact actual_nontrivial_leaf_has_gap A hA H L Ex hXY hBo hBs hBb hCoreC hCoreConn hCoreFull hCoreNon
        hCoreB hBY hKY g hg hNon hLo hHi (leaf D j x) hG hn hMono hTF (fun u hu=>(hAt u hu).2)
        hAlt hL0 hTail hIsle hColl
    · exact Or.inl hh
  have hRaw':∀i≤n,T i∈boundaryContacts A (leaf D j x) (T 0) (T n)∪{T 0,T n}:=by rw [hT0,hTn];exact hRaw
  have hAll':∀u∈boundaryContacts A (leaf D j x) (T 0) (T n),∃i≤n,T i=u:=by rw [hT0,hTn];exact hAll
  have hLo':∀u:J,(u:ℝ)≤T 0→ leaf D j x u∈A.isle (Lb 0):=by
    rw [hT0,hL0];intro u hu;exact hVE (hS u (hu.trans_lt hls))
  have hHi':∀u:J,T n≤(u:ℝ)→ leaf D j x u∈A.isle (Lb n):=by
    rw [hTn,hLn];intro u hu;exact hWF (hT u (hrt.trans_le hu))
  exact actual_retained_certified_walk A hA H L Ex Prim (leaf D j x) hn hMono hTF hC
    (fun u hu=>(hAt u hu).2) hAlt hL0 hLn he hf hRaw' hAll' hLo' hHi' hNonGap

end GeneralMultibrot.ActualPrimitiveCanonicalCertifiedLeaf
end
