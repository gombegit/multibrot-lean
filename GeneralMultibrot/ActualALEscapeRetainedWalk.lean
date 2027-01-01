/- Recovery reconstruction: actual escaping contact walk has a
nonempty retained proper-class list from the last primary contact
to the first literal outer contact. Every omitted piece has the same
true end; genuine raw ordinals and both physical endpoints are retained. -/
module
public import GeneralMultibrot.ActualALCompactContactRegistry
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.ActualPrimitivePhysicalLeafWalkChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualPrimitiveRetainedGapOrder
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualALEscapeRetainedWalk
set_option maxHeartbeats 3600000
variable {m:ℕ}{U:Set ℂ}{K:Fin m→Set ℂ}
variable (A:Arch ℂ (Option (Fin m)))(hA:∀i,A.isle i=endBoundary U K i)
variable {P:Option (Fin m)→ℂ→ℂ}{h:Option (Fin m)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
local notation "X"=>physicalDomain U K
variable (Prim:Set (Fin m))(g:ℝ→ℂ)
variable {N:ℕ}(t:ℕ→ℝ)(v:ℕ→Option (Fin m))
def retainedGap(i:ℕ):Prop:=i<N∧FreeGap A g t i∧
  Nonempty (RawGap (U:=U) (K:=K) g (t i) (t (i+1)) (v i) (v (i+1)))

/-- Assemble an already selected finite exact physical chain. Separating
this from the proper-path contraction proof keeps dependent structure
elaboration independent of the analytic lift witnesses. -/
private theorem actual_escape_assemble_selected_chain
    {e:Fin m}{k:ℕ}(hk:0<k)(s:Fin k→Fin N)(hs:StrictMono s)
    (hGood:∀i:Fin k,retainedGap (U:=U) (K:=K) A g (N:=N) t v (s i))
    (hAll:∀i<N,retainedGap (U:=U) (K:=K) A g (N:=N) t v i→∃j:Fin k,(s j:ℕ)=i)
    (ht:StrictMonoOn t (Iic N))(hI:∀i≤N,t i∈Ioo (0:ℝ) 1)
    (src:Fin k→Fin m)(hv:∀i:Fin k,v (s i)=some (src i))
    (hFirst:src ⟨0,hk⟩=e)
    (hChain:∀i j:Fin k,(i:ℕ)+1=j→v ((s i:ℕ)+1)=v (s j))
    (hTrim:∀i:Fin k,0<(i:ℕ)→src i∉Prim)
    (hTgt:v ((s ⟨k-1,Nat.sub_lt hk Nat.zero_lt_one⟩:ℕ)+1)=none):
    ∃W:PhysicalWalk (U:=U) (K:=K) Prim g e,
      W.tgt ⟨W.n-1,by have:=W.pos;omega⟩=none∧
      ∃ord:Fin W.n→Fin N,StrictMono ord∧
        (∀i:Fin W.n,retainedGap (U:=U) (K:=K) A g (N:=N) t v (ord i))∧
        (∀i<N,retainedGap (U:=U) (K:=K) A g (N:=N) t v i→∃j:Fin W.n,(ord j:ℕ)=i)∧
        ∀i:Fin W.n,W.left i=t (ord i)∧W.right i=t ((ord i:ℕ)+1):=by
  let left:Fin k→ℝ:=fun i=>t (s i)
  let right:Fin k→ℝ:=fun i=>t ((s i:ℕ)+1)
  let tgt:Fin k→Option (Fin m):=fun i=>v ((s i:ℕ)+1)
  have hGap(i:Fin k):RawGap (U:=U) (K:=K) g (left i) (right i) (some (src i)) (tgt i):=by
    have hn:Nonempty (RawGap (U:=U) (K:=K) g (left i) (right i) (v (s i)) (tgt i)):=(hGood i).2.2
    rw [hv i] at hn
    exact hn.some
  have hBounds(i:Fin k):0<left i∧left i<right i∧right i<1:=by
    have hi:(s i:ℕ)<N:=(s i).isLt
    have hi':(s i:ℕ)+1≤N:=Nat.succ_le_of_lt hi
    exact ⟨(hI (s i:ℕ) hi.le).1,
      ht (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi') (Nat.lt_succ_self _),
      (hI ((s i:ℕ)+1) hi').2⟩
  have hOrder(i j:Fin k)(hij:i<j):right i≤left j:=by
    have hsj:(s i:ℕ)<(s j:ℕ):=hs hij
    exact ht.monotoneOn (Set.mem_Iic.2 (Nat.succ_le_of_lt (s i).isLt))
      (Set.mem_Iic.2 (s j).isLt.le) (Nat.succ_le_of_lt hsj)
  have hEnd:tgt ⟨k-1,Nat.sub_lt hk Nat.zero_lt_one⟩=none:=hTgt
  let W:PhysicalWalk (U:=U) (K:=K) Prim g e:={
    n:=k
    pos:=hk
    left:=left
    right:=right
    src:=src
    tgt:=tgt
    seg:=hGap
    bounds:=hBounds
    order:=hOrder
    first:=hFirst
    chain:=fun i j hij=>(hChain i j hij).trans (hv j)
    trim:=hTrim
    terminal:=Or.inl hEnd }
  refine ⟨W, ?_, s, ?_, ?_, ?_, ?_⟩
  · exact hEnd
  · exact hs
  · exact hGood
  · exact hAll
  · intro i
    exact ⟨rfl,rfl⟩

include hA H L Ex in
/-- The exact physical complete escape walk and the true order
embedding of its original raw nontrivial gaps (every nontrivial
raw gap occurs once, not just a selected sublist). -/
theorem actual_escape_retained_walk (hN:0<N)
    (ht:StrictMonoOn t (Iic N))(hI:∀i≤N,t i∈Ioo (0:ℝ) 1)
    (hg:ContinuousOn g (Icc (t 0) (t N)))
    (hAt:∀i≤N,g (t i)∈A.isle (v i))
    (hAlt:∀i<N,FreeGap A g t i∨MapsTo g (Icc (t i) (t (i+1))) (A.isle (v i)))
    {e:Fin m}(he:e∈Prim)(hFirst:v 0=some e)(hLast:v N=none)
    (hNoPrim:∀y∈Ioo (t 0) (t N),∀i∈Prim,g y∉A.isle (some i))
    (hNoOut:∀y∈Icc (t 0) (t N),g y∈A.isle none→y=t N):
    ∃W:PhysicalWalk (U:=U) (K:=K) Prim g e,
      W.tgt ⟨W.n-1,by have:=W.pos;omega⟩=none∧
      ∃ord:Fin W.n→Fin N,StrictMono ord∧
        (∀i:Fin W.n,retainedGap (U:=U) (K:=K) A g (N:=N) t v (ord i))∧
        (∀i<N,retainedGap (U:=U) (K:=K) A g (N:=N) t v i→∃j:Fin W.n,(ord j:ℕ)=i)∧
        ∀i:Fin W.n,W.left i=t (ord i)∧W.right i=t ((ord i:ℕ)+1):=by
  let Good:=retainedGap (U:=U) (K:=K) A g (N:=N) t v
  have hlt(i:ℕ)(hi:i<N):t i<t (i+1):=ht hi.le hi (by omega)
  have hSub(i:ℕ)(hi:i<N):Icc (t i) (t (i+1))⊆Icc (t 0) (t N):=
    Icc_subset_Icc (ht.monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le _))
      (ht.monotoneOn (show i+1≤N from hi) (Set.mem_Iic.2 (le_refl N)) hi)
  have hBad(i:ℕ)(hi:i<N)(hB:¬Good i):v i=v (i+1):=by
    rcases hAlt i hi with hFree|hStay
    · obtain ⟨γ,hEq,hγ,hL,hR,_,_,hPr,hS,hT⟩:=actual_free_completed_gap A hA Ex
        (hlt i hi) (hg.mono (hSub i hi)) _ _ (hAt i hi.le) (hAt (i+1) hi) hFree
      have hTriv:PTriv (gapPath γ hγ):=by
        by_contra hNT
        exact hB ⟨hi,hFree,⟨⟨γ,hEq,hγ,hL,hR,hPr,hNT⟩⟩⟩
      exact (actual_trivial_contraction H L (gapPath γ hγ) _ _
        (hS (L.k _) (L.pos _)) (hT (L.k _) (L.pos _)) hTriv).1
    · exact (A.disj _ _ _ (hAt _ hi) (hStay ⟨(hlt i hi).le,le_rfl⟩)).symm
  obtain ⟨k,s,hs,hGood,hAll,hZero,hInit,hEnd,hChain⟩:=retained_gap_chain v Good hBad
  have hk:0<k:=by
    by_contra! h
    have heq:=hZero (by omega:k=0)
    rw[hFirst,hLast] at heq
    cases heq
  have hSource(i:Fin k):∃j:Fin m,v (s i)=some j:=by
    cases hv:v (s i) with
    | some j=>exact ⟨j,rfl⟩
    | none=>
      have hAt0:g (t (s i))∈A.isle none:=hv ▸ hAt _ (s i).isLt.le
      have hPair:t (s i)∈Icc (t 0) (t N):=⟨ht.monotoneOn (Nat.zero_le _) (s i).isLt.le (Nat.zero_le _),
        (ht (s i).isLt.le (Set.mem_Iic.2 (le_refl N)) (s i).isLt).le⟩
      exact False.elim ((ht (s i).isLt.le (Set.mem_Iic.2 (le_refl N)) (s i).isLt).ne (hNoOut _ hPair hAt0))
  let src:Fin k→Fin m:=fun i=>(hSource i).choose
  have hv(i:Fin k):v (s i)=some (src i):=(hSource i).choose_spec
  have hFirst':src ⟨0,hk⟩=e:=Option.some.inj ((hv _).symm.trans ((hInit _ rfl).trans hFirst))
  have hTrim(i:Fin k)(hi:0<(i:ℕ)):src i∉Prim:=by
    intro hP
    have hpos:0<(s i:ℕ):=lt_of_le_of_lt (Nat.zero_le (s ⟨0,hk⟩)) (hs hi)
    have hTime:t (s i)∈Ioo (t 0) (t N):=
      ⟨ht (Nat.zero_le _) (s i).isLt.le hpos,ht (s i).isLt.le (Set.mem_Iic.2 (le_refl N)) (s i).isLt⟩
    exact hNoPrim _ hTime _ hP ((hv i) ▸ hAt _ (s i).isLt.le)
  let last : Fin k := ⟨k-1,Nat.sub_lt hk Nat.zero_lt_one⟩
  have hLastIndex : (last:ℕ)+1=k := by
    change k-1+1=k
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
  have hTgt:v ((s last:ℕ)+1)=none:=(hEnd last hLastIndex).trans hLast
  exact actual_escape_assemble_selected_chain A Prim g t v hk s hs hGood hAll
    ht hI src hv hFirst' hChain hTrim hTgt
end GeneralMultibrot.ActualALEscapeRetainedWalk
