/- RECONSTRUCTED unverified. Actual skipped raw pieces between
consecutive retained edges condense in the single literal young
physical disk, not merely in the same abstract end class. -/
module
public import GeneralMultibrot.ActualPrimitiveCoarseTrivialGap
public import GeneralMultibrot.ActualPrimitiveFiniteRelativeCut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveCoarseTrivialGap GeneralMultibrot.ActualPrimitiveFiniteRelativeCut
open GeneralMultibrot.ActualPrimitivePhysicalBlockConc GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveConsecutiveCoarseBridge
set_option Elab.async false
set_option maxHeartbeats 3800000
local notation "I₀"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable {Ar:GeneralMultibrot.RouteOrder.Arch ℂ (Option (Fin q))}
variable (hA:∀e,Ar.isle e=endBoundary U K e)
variable (D:PhysicalHoles U K)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
variable (C:CertifiedWalk Ar (U:=U) (K:=K) Prim g e)
variable (hg:ContinuousOn g (Ioo (0:ℝ) 1))
variable (Old:Set (Fin q))

include hA D H Ex hg in
theorem actual_consecutive_coarse_bridge (j k:Fin C.W.n)(hAdj:j.val+1=k.val)
    (hYoung:C.W.src k∉Old)(E:ℂ≃ₜℂ)(hE:E ''closedBall 0 1=K (C.W.src k)):
    ∃v:C(I₀,ℂ),(∀u,v u∈K (C.W.src k))∧
      GeneralMultibrot.RouteOrder.Hom (coarseDomain U K Old)
        {g (C.W.right j)} {g (C.W.left k)} v
        (GeneralMultibrot.RouteOrder.cut g (C.W.right j) (C.W.left k)):=by
  let i:=C.W.src k
  let a:ℕ:=(C.ix j:ℕ)+1
  let b:ℕ:=(C.ix k:ℕ)
  have hJK:j<k:=by change j.val<k.val;omega
  have hab:a≤b:=by have hh:C.ix j<C.ix k:=C.ixMono hJK;change (C.ix j:ℕ)<(C.ix k:ℕ) at hh;omega
  have hB:b<C.N:=(C.ix k).isLt
  have hbStop:b≤(rawStop C:ℕ):=C.ixMono.monotone (show k≤lastIdx C from by change k.val≤C.W.n-1;have:=k.isLt;omega)
  have hNot(u:ℕ)(hu:a≤u)(hu':u<b):⟨u,hu'.trans hB⟩∉range C.ix:=by
    rintro ⟨v,hv⟩
    have hv':(C.ix v:ℕ)=u:=congrArg Fin.val hv
    have hJV:j<v:=C.ixMono.lt_iff_lt.1 (by change (C.ix j:ℕ)<(C.ix v:ℕ);rw [hv'];omega)
    have hVK:v<k:=C.ixMono.lt_iff_lt.1 (by change (C.ix v:ℕ)<b;rw [hv'];exact hu')
    change j.val<v.val at hJV
    change v.val<k.val at hVK
    omega
  have hStart:C.label a=some i:=(C.tgt j).trans (C.W.chain j k hAdj)
  have hLabel:∀u, a≤u→u≤b→C.label u=some i:=by
    intro u hU hUb
    obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hU
    induction m with
    | zero=>simpa using hStart
    | succ m ih=>
      have hu:a+m<b:=by omega
      have he:=C.skipped ⟨a+m,hu.trans hB⟩ (hu.trans_le hbStop) (hNot _ (by omega) hu)
      have hh:C.label (a+m)=some i:=ih (by omega) hu.le
      rw [←show a+m+1=a+(m+1) by omega,←he.1]
      exact hh
  let N:=b-a
  let t:ℕ→ℝ:=fun u=>C.t (a+u)
  have htN: a+N=b:=Nat.add_sub_of_le hab
  have hBound (u:ℕ)(hu:u≤N):a+u≤b:=by
    calc
      a+u≤a+N:=Nat.add_le_add_left hu a
      _=b:=htN
  have ht:StrictMonoOn t (Iic N):=by
    intro u hu v hv huv
    exact C.ordered
      (mem_Iic.2 ((hBound u (mem_Iic.1 hu)).trans hB.le))
      (mem_Iic.2 ((hBound v (mem_Iic.1 hv)).trans hB.le))
      (Nat.add_lt_add_left huv a)
  have hta:t 0=C.W.right j:=by simpa [t,a] using (C.right j).symm
  have htb:t N=C.W.left k:=by
    change C.t (a+N)=C.W.left k
    rw [htN]
    exact (C.left k).symm
  have hMarks(u:ℕ)(hu:u≤N):g (t u)∈K i:=by
    have hAt:=C.contact (a+u) (by omega)
    rw [hLabel _ (by omega) (by omega),hA] at hAt
    exact hAt
  let X:=coarseDomain U K Old
  have hKX:K i⊆X:=young_inside_coarse Old D.sub D.disj hYoung
  have hCont:ContinuousOn g (Icc (t 0) (t N)):=hg.mono (by
    intro z hz
    rw [hta,htb] at hz
    exact ⟨(C.W.bounds j).1.trans_le ((C.W.bounds j).2.1.le.trans hz.1),
      hz.2.trans_lt ((C.W.bounds k).2.1.trans (C.W.bounds k).2.2)⟩)
  have hLocal(u:ℕ)(hu:u<N):∃v:C(I₀,ℂ),(∀s,v s∈K i)∧
      GeneralMultibrot.RouteOrder.Hom X {g (t u)} {g (t (u+1))}
        (GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1))) v:=by
    have hu':a+u<b:=by omega
    have hU1:u+1≤N:=hu
    have hOrd:t u<t (u+1):=ht (mem_Iic.2 hu.le) (mem_Iic.2 hU1) (Nat.lt_succ_self _)
    have hLU:C.label (a+u)=some i:=hLabel _ (Nat.le_add_right _ _) (hBound u hu.le)
    have hLU1:C.label (a+u+1)=some i:=by
      rw [show a+u+1=a+(u+1) by omega]
      exact hLabel _ (Nat.le_add_right _ _) (hBound (u+1) hU1)
    obtain ⟨hSame,hSkip⟩:=C.skipped ⟨a+u,hu'.trans hB⟩ (hu'.trans_le hbStop) (hNot _ (by omega) hu')
    rcases hSkip with hIn|⟨γ,hEq,hγ,h0,h1,hPr,hTriv⟩
    · have hSub:Icc (t u) (t (u+1))⊆Icc (t 0) (t N):=
        Icc_subset_Icc (ht.monotoneOn (mem_Iic.2 (Nat.zero_le N)) (mem_Iic.2 hu.le) (Nat.zero_le u))
          (ht.monotoneOn (mem_Iic.2 hU1) (mem_Iic.2 le_rfl) hU1)
      let v:=affinePath g (t u) (t (u+1)) (hCont.mono hSub) hOrd.le
      have hV(s:I₀):v s∈K i:=by
        have hIn':MapsTo g (Icc (t u) (t (u+1))) (K i):=by
          change MapsTo g (Icc (C.t (a+u)) (C.t (a+u+1))) (Ar.isle (C.label (a+u))) at hIn
          rw [hLU,hA] at hIn
          simpa [t,endBoundary,show a+(u+1)=a+u+1 by omega] using hIn
        exact affine_maps g (t u) (t (u+1)) (hCont.mono hSub) hOrd.le hIn' s
      refine ⟨v,hV,?_⟩
      exact GeneralMultibrot.RouteOrder.Hom.refl v.continuous (fun s=>hKX (hV s))
        (by simp [v]) (by simp [v])
    · have h0':γ 0∈K i:=by
        change γ 0∈endBoundary U K (C.label (a+u)) at h0
        rw [hLU] at h0
        exact h0
      have h1':γ 1∈K i:=by
        change γ 1∈endBoundary U K (C.label (a+u+1)) at h1
        rw [hLU1] at h1
        exact h1
      obtain ⟨v,hV,hH⟩:=actual_trivial_gap_into_young_disk D H Ex Old hYoung E hE γ hγ h0' h1' hTriv
      have he:(γ:I₀→ℂ)=GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1)):=by
        funext s
        simpa [t,GeneralMultibrot.RouteOrder.cut,show a+(u+1)=a+u+1 by omega] using hEq s
      have he₀:γ 0=g (t u):=by rw [show γ 0=_ from congrFun he 0];simp [GeneralMultibrot.RouteOrder.cut]
      have he₁:γ 1=g (t (u+1)):=by rw [show γ 1=_ from congrFun he 1];simp [GeneralMultibrot.RouteOrder.cut]
      rw [he₀,he₁,he] at hH
      exact ⟨v,hV,hH⟩
  have hWhole:MapsTo g (Icc (t 0) (t N)) X:=by
    intro z hz
    by_cases hN:N=0
    · have he:z=t 0:=le_antisymm (hN ▸ hz.2) hz.1
      rw [he];exact hKX (hMarks 0 (Nat.zero_le _))
    have hLast:N-1<N:=by omega
    have hLastEq:N-1+1=N:=by omega
    have hzLast:z∈Icc (t 0) (t (N-1+1)):=by rw [hLastEq];exact hz
    obtain ⟨u,hu,hC⟩:=consecutive_height_cover t (N:=N) (k:=N-1) ht hLast hzLast
    have hu':u<N:=hu.trans_lt hLast
    obtain ⟨v,_,hH⟩:=hLocal u hu'
    obtain ⟨B,_,hBm,_,_,hB0,_⟩:=hH.exists_map
    have hU1:u+1≤N:=hu'
    have hOrd:t u<t (u+1):=ht (mem_Iic.2 hu'.le) (mem_Iic.2 hU1) (Nat.lt_succ_self _)
    let s:=par (t u) (t (u+1)) z
    have he:GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1)) s=g z:=by
      unfold GeneralMultibrot.RouteOrder.cut
      congr 1
      rw [par_val hOrd hC]
      field_simp [sub_ne_zero.2 hOrd.ne']
      <;> ring
    rw [←he,←hB0]
    exact hBm (0,s)
  obtain ⟨v,hV,hC⟩:=actual_finite_relative_cuts g t N ht hCont hWhole (hMarks 0 (Nat.zero_le _)) hLocal
  rw [hta,htb] at hC
  exact ⟨v,hV,hC.symm⟩
end GeneralMultibrot.ActualPrimitiveConsecutiveCoarseBridge
