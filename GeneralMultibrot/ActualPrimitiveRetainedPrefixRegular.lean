/- Certified retained source words remain in the actual outer source
region throughout the entire open prefix before their final physical
contact. In particular the whole prefix can be lifted through one
true regular Galois cover; no synthetic unrelated segment choices. -/
module
public import GeneralMultibrot.ActualPrimitiveRawBridgeChain
public import GeneralMultibrot.ActualSelectedDiskCapture
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualSelectedDiskCapture
namespace GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
set_option maxHeartbeats 2500000
local notation "I"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}{A:Arch ℂ (Option (Fin q))}
variable (hA:∀e,A.isle e=endBoundary U K e)(hSub:∀i,K i⊆U)
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}(C:CertifiedWalk A (U:=U) (K:=K) Prim g e)

def lastIdx : Fin C.W.n:=⟨C.W.n-1,by have:=C.W.pos;omega⟩
def rawStop : Fin C.N:=C.ix (lastIdx C)

/-- Every raw contact at or before the final retained starting contact
is an inner physical island, because a retained nonterminal edge
always targets the next physical hole and a skipped edge preserves
its source label. -/
theorem actual_raw_prefix_inner (i:ℕ)(hi:i≤(rawStop C:ℕ)):∃j:Fin q,C.label i=some j:=by
  induction i with
  | zero=>exact ⟨e,C.startLabel⟩
  | succ i ih=>
    have hi':i<(rawStop C:ℕ):=by omega
    let j:Fin C.N:=⟨i,hi'.trans (rawStop C).isLt⟩
    by_cases hj:j∈range C.ix
    · obtain ⟨k,hk⟩:=hj
      have hkl:k<lastIdx C:=C.ixMono.lt_iff_lt.1 (by rw [hk];exact hi')
      have hkn:k.val+1<C.W.n:=by change k.val<(C.W.n-1) at hkl;omega
      let l:Fin C.W.n:=⟨k.val+1,hkn⟩
      refine ⟨C.W.src l,?_⟩
      have ht:=C.tgt k
      rw [hk] at ht
      exact ht.trans (C.W.chain k l rfl)
    · obtain ⟨k,hk⟩:=ih hi'.le
      exact ⟨k,(C.skipped j hi' hj).1.symm.trans hk⟩

include hA hSub in
theorem actual_raw_prefix_contact_inside (i:ℕ)(hi:i≤(rawStop C:ℕ)):g (C.t i)∈U:=by
  obtain ⟨j,hj⟩:=actual_raw_prefix_inner C i hi
  have hMem:=C.contact i (hi.trans (rawStop C).isLt.le)
  rw [hj,hA] at hMem
  exact hSub j hMem

/-- Actual completed affine gap interior is in the literal physical
exterior, not just a sample of its normalized time interval. -/
theorem actual_completed_gap_open_interval {s t:ℝ}(hst:s<t)(γ:C(I,ℂ))
    (hEq:∀u:I,γ u=g (s+(u:ℝ)*(t-s)))
    (hInner:∀u:I,u≠0→u≠1→γ u∈physicalDomain U K)
    {x:ℝ}(hx:x∈Ioo s t):g x∈physicalDomain U K:=by
  let a:ℝ:=(x-s)/(t-s)
  have ha:0<a:=div_pos (sub_pos.2 hx.1) (sub_pos.2 hst)
  have ha1:a<1:=(div_lt_one (sub_pos.2 hst)).2 (by linarith [hx.2])
  let u:I:=⟨a,ha.le,ha1.le⟩
  have hU:=hInner u (fun he=>ha.ne' (congrArg Subtype.val he)) (fun he=>ha1.ne (congrArg Subtype.val he))
  have hX:s+(u:ℝ)*(t-s)=x:=by
    change s+(x-s)/(t-s)*(t-s)=x
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hst.ne')];ring
  rwa [hEq,hX] at hU

include hA hSub in
theorem actual_raw_prefix_open_gap_inside (i:Fin C.N)(hi:(i:ℕ)≤(rawStop C:ℕ))
    {x:ℝ}(hx:x∈Ioo (C.t i) (C.t ((i:ℕ)+1))):g x∈U:=by
  have hlt:C.t i<C.t ((i:ℕ)+1):=C.ordered i.isLt.le i.isLt (by omega)
  by_cases hSelected:i∈range C.ix
  · obtain ⟨j,hj⟩:=hSelected
    have hEqL:=C.left j
    have hEqR:=C.right j
    rw [hj] at hEqL hEqR
    have hMem: x∈Ioo (C.W.left j) (C.W.right j):=by rwa [hEqL,hEqR]
    have hr: C.W.left j<C.W.right j:=by rw [hEqL,hEqR];exact hlt
    exact (actual_completed_gap_open_interval (U:=U) (K:=K) (g:=g) hr (C.W.seg j).γ (C.W.seg j).eq (C.W.seg j).inner hMem).1
  · have hi':(i:ℕ)<(rawStop C:ℕ):=lt_of_le_of_ne hi (fun h=>hSelected ⟨lastIdx C,Fin.ext h.symm⟩)
    obtain ⟨_,hSkip⟩:=C.skipped i hi' hSelected
    rcases hSkip with hIn|⟨γ,hEq,hInner,_,_,_,_⟩
    · obtain ⟨j,hj⟩:=actual_raw_prefix_inner C i hi
      have hM:=hIn ⟨hx.1.le,hx.2.le⟩
      rw [hj,hA] at hM
      exact hSub j hM
    · exact (actual_completed_gap_open_interval (U:=U) (K:=K) (g:=g) hlt γ hEq hInner hx).1

/-- Elementary contiguous coverage of an ordered finite contact
partition by consecutive closed height intervals. -/
lemma consecutive_height_cover (t:ℕ→ℝ){N k:ℕ}(hOrd:StrictMonoOn t (Iic N))(hk:k<N)
    {x:ℝ}(hx:x∈Icc (t 0) (t (k+1))):∃i≤k,x∈Icc (t i) (t (i+1)):=by
  induction k with
  | zero=>exact ⟨0,le_rfl,hx⟩
  | succ k ih=>
    by_cases hxk:x≤t (k+1)
    · obtain ⟨i,hi,hI⟩:=ih (by omega) ⟨hx.1,hxk⟩
      exact ⟨i,hi.trans (Nat.le_succ _),hI⟩
    · exact ⟨k+1,le_rfl,le_of_not_ge hxk,hx.2⟩

include hA hSub in
/-- The entire open retained prefix inside the actual source outer
region. The final outer contact itself is deliberately excluded. -/
theorem actual_entire_retained_prefix_inside (u:J)(hu:(u:ℝ)<C.W.right (lastIdx C)):g u∈U:=by
  have hR:=C.right (lastIdx C)
  change C.W.right (lastIdx C)=C.t ((rawStop C:ℕ)+1) at hR
  rw [hR] at hu
  by_cases hLow:(u:ℝ)≤C.t 0
  · have hM:=C.startTail u hLow
    rw [C.startLabel,hA] at hM
    exact hSub e hM
  · obtain ⟨i,hi,hInt⟩:=consecutive_height_cover C.t C.ordered (rawStop C).isLt ⟨le_of_not_ge hLow,hu.le⟩
    rcases eq_or_lt_of_le hInt.1 with hL|hL
    · rw [←hL]
      exact actual_raw_prefix_contact_inside hA hSub C i hi
    · rcases eq_or_lt_of_le hInt.2 with hR'|hR'
      · have hi':i+1≤(rawStop C:ℕ):=by
          by_contra! h
          have he:i=(rawStop C:ℕ):=by omega
          rw [he] at hR';rw [hR'] at hu
          exact lt_irrefl _ hu
        rw [hR']
        exact actual_raw_prefix_contact_inside hA hSub C (i+1) hi'
      · exact actual_raw_prefix_open_gap_inside hA hSub C ⟨i,hi.trans_lt (rawStop C).isLt⟩ hi ⟨hL,hR'⟩

/-- The entire finite polynomial inverse image of its actual finitely
many critical values is finite. This is the only forbidden set needed
for the standard-Borel source atlas's regular-factor lift. -/
theorem actual_all_branch_preimages_finite {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ):
    (((criticalIter d c)^[n]) ⁻¹' criticalValueSet d c n).Finite:=by
  have hC:(criticalValueSet d c n).Finite:=(Set.finite_Icc 1 n).image _
  have he:((criticalIter d c)^[n]) ⁻¹' criticalValueSet d c n=
      ⋃z∈criticalValueSet d c n,{w:ℂ|(criticalIter d c)^[n] w=z}:=by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_setOf_eq]
    exact ⟨fun h=>⟨_,h,rfl⟩,by rintro ⟨z,hz,rfl⟩;exact hz⟩
  rw [he]
  exact hC.biUnion (fun z _=>actual_iterate_fiber_finite hd c z n)
end GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
