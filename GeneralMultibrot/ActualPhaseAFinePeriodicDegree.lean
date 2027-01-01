/-
Private general-degree Multibrot. S4 on the genuine next-generation
Phase-A flowers, rather than a supplied abstract periodic list.
The actual critical value occurs in phase zero and actual old-cell
containment implies pairwise disjointness; the return count is d^s,
independent of the true absolute old period p.
-/
module
public import GeneralMultibrot.ActualFineIslandReturnPeriod
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
open Set Filter Topology Complex Function Fin.NatCast
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.ActualFineIslandReturnDegree
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualPhaseAFinePeriodicDegree
set_option maxHeartbeats 2100000

/-- Exact one-step action on the actual flowers, including the wrap at
p-1; the latter uses invariance of the actual next little filled Julia. -/
theorem actual_flower_forward_rotate {d p q:ℕ}{c:ℂ}(L:LittleReturn d c (p*q))
    (i:Fin p):MapsTo (criticalIter d c) (actualFlower L i) (actualFlower L (finRotate p i)):=by
  classical
  let f:=criticalIter d c
  have hp:0<p:=i.pos
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.mp hz
  obtain ⟨w,hw,rfl⟩:=hj
  change f (f^[j.val*p+i.val+1] w)∈actualFlower L (finRotate p i)
  rw [←iterate_succ_apply' f]
  by_cases hlt:i.val+1<p
  · have he:(finRotate p i).val=i.val+1:=by
      haveI:NeZero p:=⟨Nat.ne_of_gt hp⟩
      rw [finRotate_apply,Fin.val_add_one_of_lt' (by omega)]
    exact mem_iUnion.mpr ⟨j,by
      change (f^[j.val*p+i.val+1+1]) w∈(f^[j.val*p+(finRotate p i).val+1]) '' littleFill L
      rw [he];exact mem_image_of_mem _ hw⟩
  · have he:p=i.val+1:=by have h:=i.isLt;omega
    have hfin:(finRotate p i).val=0:=by
      cases p with
      | zero=>omega
      | succ p=>
        have hi:i=Fin.last p:=Fin.ext (by simp;omega)
        rw [hi,finRotate_last]
        rfl
    by_cases hjlt:j.val+1<q
    · let k:Fin q:=⟨j.val+1,hjlt⟩
      refine mem_iUnion.mpr ⟨k,?_⟩
      change (f^[j.val*p+i.val+1+1]) w∈(f^[k.val*p+(finRotate _ i).val+1]) '' littleFill L
      have hsum:j.val*p+i.val+1+1=k.val*p+(finRotate p i).val+1:=by
        dsimp [k];rw [hfin,Nat.add_mul,one_mul];omega
      rw [hsum];exact mem_image_of_mem _ hw
    · let k:Fin q:=⟨0,j.pos⟩
      have hq:j.val+1=q:=by have h:=j.isLt;omega
      have hsum:j.val*p+i.val+1+1=1+p*q:=by
        have h:=congrArg (fun s:ℕ=>s*p) hq
        rw [Nat.add_mul,one_mul,Nat.mul_comm q p] at h
        omega
      refine mem_iUnion.mpr ⟨k,?_⟩
      change (f^[j.val*p+i.val+1+1]) w∈(f^[k.val*p+(finRotate p i).val+1]) '' littleFill L
      rw [hsum,iterate_add_apply,hfin]
      simpa only [k,Nat.zero_mul,Nat.zero_add,iterate_one,f] using mem_image_of_mem f (littleFill_return_invariant L hw)

/-- The true cyclic shift traverses every label once in p steps. -/
theorem actual_finRotate_full_cycle {p:ℕ}(hp:0<p):
    ∀i j:Fin p,∃!r:Fin p,(((finRotate p:Fin p→Fin p)^[r.val]) i)=j:=by
  haveI:NeZero p:=⟨Nat.ne_of_gt hp⟩
  have he:∀t:ℕ,∀i:Fin p,((finRotate p:Fin p→Fin p)^[t]) i=i+(t:Fin p):=by
    intro t;induction t with
    | zero=>simp
    | succ t ih=>
      intro i;rw [iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  intro i j
  refine ⟨j-i,?_,?_⟩
  · change ((finRotate p:Fin p→Fin p)^[ (j-i).val ]) i=j
    rw [he,Fin.cast_val_eq_self];simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  · intro r hr
    change ((finRotate p:Fin p→Fin p)^[r.val]) i=j at hr
    rw [he,Fin.cast_val_eq_self] at hr
    exact eq_sub_of_add_eq (by simpa [add_comm] using hr)

/-- Exact physical d^s compact-island fiber degree for an arbitrary
true full p-return repeated s times, in the actual matched next flower.
The dividing mark is regular without any orbit avoidance premise. -/
theorem actual_state_periodic_fine_island_degree {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)(N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(s:ℕ)(i:Fin p){x:ℂ}(hx:x∈actualFlower Lnew i):
    let K:=actualFlower Lnew i
    let a:=(criticalIter d c)^[i.val] N.y
    let C:=connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'K) x
    {z:ℂ|z∈C∧((criticalIter d c)^[s*p]) z=a}.ncard=d^s:=by
  classical
  let f:=criticalIter d c
  let B:=actualFlower Lnew
  have hp:=hy.1
  let i₀:Fin p:=⟨0,hp⟩
  have hData(j:Fin p):=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub j
  have hFull(j:Fin p):=actual_state_next_flower_full hd hq hc hy Lold Lnew O G S N hSub j
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  have hBc(j:Fin p):IsCompact (B j):=(hData j).1
  have hBconn(j:Fin p):IsConnected (B j):=⟨⟨_,(hData j).2.2.1⟩,(hData j).2.1⟩
  have hBfull(j:Fin p):IsPreconnected (B j)ᶜ:=(hFull j).1
  have hBnt(j:Fin p):(B j).Nontrivial:=(hFull j).2
  have hBd:∀j k:Fin p,j≠k→Disjoint (B j) (B k):=by
    intro j k hne
    exact (S.disjoint hne).mono (hData j).2.2.2.2.2.2 (hData k).2.2.2.2.2.2
  have hcB:c∈B i₀:=by
    let j:Fin q:=⟨0,by omega⟩
    refine mem_iUnion.mpr ⟨j,?_⟩
    change c∈(f^[j.val*p+i₀.val+1]) '' littleFill Lnew
    simp only [j,i₀,Nat.zero_mul,Nat.zero_add,iterate_one]
    exact ⟨0,G.zero,criticalIter_zero (by omega) c⟩
  have hF:∀j:Fin p,MapsTo f (B j) (B (finRotate p j)):=actual_flower_forward_rotate Lnew
  have hCycle:=actual_finRotate_full_cycle hp
  have hiEq:((finRotate p:Fin p→Fin p)^[s*p]) i=i:=by
    haveI:NeZero p:=⟨Nat.ne_of_gt hp⟩
    have hh:∀t:ℕ,∀j:Fin p,((finRotate p:Fin p→Fin p)^[t]) j=j+(t:Fin p):=by
      intro t;induction t with
      | zero=>simp
      | succ t ih=>intro j;rw [iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
    rw [hh]
    have hzero:((s*p:ℕ):Fin p)=0:=by
      apply Fin.ext
      simp [Fin.val_natCast]
    rw [hzero,add_zero]
  let a:=f^[i.val] N.y
  have ha:a∈B i:=(hData i).2.2.1
  have hPa:ExactPeriodicPoint d c a p:=exact_periodic_shift hPer i.val
  have hNo:∀k:ℕ,criticalOrbit d c k≠a:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPa.1
    (by simpa [orbitPoint] using hPa.periodic.2)
  have hReg:a∉criticalValueSet d c (s*p):=not_mem_criticalValueSet_iff.2 fun k _ _=>(hNo k).symm
  have h:=actual_periodic_fine_full_cycle_degree hd c (finRotate p) B hBc hBconn hBfull hBnt hBd hF hcB hCycle s i hx
    (hiEq.symm ▸ ha) hReg
  rwa [hiEq] at h

end GeneralMultibrot.ActualPhaseAFinePeriodicDegree
