/-
Private general-degree Multibrot. Exact residue reindexing of verified
new cell families as the next genuine old CellSystem. No geometric
premise is introduced; marked strips are transported only across
equal finite iterate indices and equal actual filled phases.
-/
module
public import GeneralMultibrot.ActualPhaseANestedRefinement

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAReindex
set_option maxHeartbeats 2200000

def residuePair {p q:ℕ} (hp:0<p) (t:Fin (p*q)):Fin p×Fin q :=
  (⟨t.val%p,Nat.mod_lt _ hp⟩,⟨t.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using t.isLt)⟩)

theorem residuePair_index {p q:ℕ} (hp:0<p) (t:Fin (p*q)) :
    (residuePair hp t).2.val*p+(residuePair hp t).1.val=t.val := by
  dsimp [residuePair]
  rw [Nat.mul_comm (t.val/p) p,Nat.add_comm,Nat.mod_add_div]

theorem residuePair_injective {p q:ℕ} (hp:0<p) :Injective (@residuePair p q hp) := by
  intro t s h
  apply Fin.ext
  rw [←residuePair_index hp t,←residuePair_index hp s,h]

theorem residuePair_surjective {p q:ℕ} (hp:0<p) :Surjective (@residuePair p q hp) := by
  by_contra h
  have e:=Fintype.card_lt_of_injective_not_surjective _ (residuePair_injective (q:=q) hp) h
  simp at e

def castStrip {d m m':ℕ} {hd:2≤d} {c y:ℂ} {A B H:ℝ} {K K' W:Set ℂ}
    (hm:m=m') (hK:K=K') (M:MarkedStrip hd c m y A B H K W) :
    MarkedStrip hd c m' y A B H K' W := by
  subst m';subst K';exact M

theorem castStrip_x {d m m':ℕ} {hd:2≤d} {c y:ℂ} {A B H:ℝ} {K K' W:Set ℂ}
    (hm:m=m') (hK:K=K') (M:MarkedStrip hd c m y A B H K W) :
    (castStrip hm hK M).x=M.x := by subst m';subst K';rfl

theorem castStrip_cellMark {d m m':ℕ} {hd:2≤d} {c y:ℂ} {A B H:ℝ} {K K' W X Ω:Set ℂ}
    (hm:m=m') (hK:K=K') (M:MarkedStrip hd c m y A B H K W)
    (h:Nonempty (CellMark M X Ω)) :Nonempty (CellMark (castStrip hm hK M) X Ω) := by
  subst m';subst K';exact h

/-- Repackage the genuine new cells as the next marked-cell system.
The full new return fiber is derived directly from true raw-fiber
equality and the exact noncritical phase homeomorphism. -/
theorem actual_next_cell_system_of_refinement {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c y:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c y p)
    {H:ℝ} {Y:Set ℂ} (Lnew:LittleReturn d c (p*q)) (N:ReturnGeom Lnew)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {A B:ℝ} (hGap:NextGap (landingAngles d hd c y) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A) (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hcS:c∈inside hd c y A B)
    (M:∀(i:Fin p)(j:Fin q),MarkedStrip hd c (q*p-(j.val*p+i.val)) y A B H
      ((criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew) (rawSource hd c y A B H (q*p) (j.val*p+i.val)))
    (r:Fin p→Fin q→Fin d)
    (hReserved:∀i j,(M i j).x (r i j)=(criticalIter d c)^[j.val*p+i.val] y)
    (hExclude:Disjoint (oldCuts d hd c Y) (inside hd c y A B))
    (hFin:Y.Finite) (hOld:∀x∈Y,∃n<p*q,ExactPeriodicPoint d c x n)
    (hMap:MapsTo (criticalIter d c) Y Y)
    (hDiv:∀x∈Y,∃A B:ℝ,A∈landingAngles d hd c x∧B∈landingAngles d hd c x∧phaseAngle A≠phaseAngle B)
    (hFull:∀x∈Y,(criticalIter d c)^[p*q] x=x∧
      ∀A∈landingAngles d hd c x,(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (z:Fin p→Fin q→ℂ)
    (hDis:Pairwise (fun (ij kl:Fin p×Fin q)=>Disjoint (cell d hd c Y H (z ij.1 ij.2)) (cell d hd c Y H (z kl.1 kl.2))))
    (hCover:(⋃i,⋃j,cell d hd c Y H (z i j))=(truncatedCuts d hd c Y H)ᶜ)
    (hOuter:∀(i:Fin p)(j:Fin q) x,x∈Y∩frontier (cell d hd c Y H (z i j))→
      x≠(criticalIter d c)^[i.val] y→
      ∃n>0,n<p*q∧n∣p*q∧(criticalIter d c)^[n] x=x∧∀A∈landingAngles d hd c x,(phaseAngle A)^(d^n)=phaseAngle A)
    (hAll:∀i j,TauCeti.IsJordanDomain (cell d hd c Y H (z i j))∧
      ((criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew)⊆closure (cell d hd c Y H (z i j))∧
      Y∩((criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew)={(criticalIter d c)^[i.val] y}∧
      Nonempty (CellMark (M i j) Y (cell d hd c Y H (z i j)))∧Nat.card ↥(Y∩frontier (cell d hd c Y H (z i j)))≤d) :
    Nonempty (CellSystem hd c H Lnew Y) := by
  classical
  let f:=criticalIter d c
  have hp:=hPer.1
  have hn:0<p*q:=Nat.mul_pos hp (by omega)
  have hpq:p<p*q:=by
    calc p= p*1:=by simp
      _<p*q:=Nat.mul_lt_mul_of_pos_left (by omega) hp
  let a:=residuePair (q:=q) hp
  let i:=fun t:Fin (p*q)=>(a t).1
  let j:=fun t:Fin (p*q)=>(a t).2
  have hIdx(t:Fin (p*q)):(j t).val*p+(i t).val=t.val:=residuePair_index hp t
  have hPhase(t:Fin (p*q)):f^[t.val] y=f^[(i t).val] y:=by
    rw [←hIdx t,Nat.add_comm,iterate_add_apply,Nat.mul_comm,iterate_mul,Function.iterate_fixed hPer.periodic.2]
  let W:=fun t:Fin (p*q)=>rawSource hd c y A B H (q*p) ((j t).val*p+(i t).val)
  let m:=fun t:Fin (p*q)=>p*q-t.val
  have hm(t:Fin (p*q)):q*p-((j t).val*p+(i t).val)=m t:=by dsimp [m];rw [hIdx t,Nat.mul_comm q p]
  have hK(t:Fin (p*q)):f^[(j t).val*p+(i t).val+1] '' littleFill Lnew=f^[t.val+1] '' littleFill Lnew:=by rw [hIdx t]
  let M' (t:Fin (p*q)):MarkedStrip hd c (m t) y A B H (f^[t.val+1] '' littleFill Lnew) (W t):=
    castStrip (hm t) (hK t) (M (i t) (j t))
  let r':=fun t:Fin (p*q)=>r (i t) (j t)
  let z':=fun t:Fin (p*q)=>z (i t) (j t)
  have hR(t:Fin (p*q)):(M' t).x (r' t)=f^[t.val] y:=by
    change (castStrip (hm t) (hK t) (M (i t) (j t))).x (r (i t) (j t))=_
    rw [castStrip_x,hReserved,hIdx]
  have hJ(t:Fin (p*q)):TauCeti.IsJordanDomain (cell d hd c Y H (z' t)):=(hAll (i t) (j t)).1
  have hzFree(t:Fin (p*q)):z' t∉truncatedCuts d hd c Y H:=connectedComponentIn_nonempty_iff.mp (hJ t).nonempty
  have hM(t:Fin (p*q)):Nonempty (CellMark (M' t) Y (cell d hd c Y H (z' t))):=
    castStrip_cellMark (hm t) (hK t) (M (i t) (j t)) (hAll (i t) (j t)).2.2.2.1
  have hC(t:Fin (p*q)):f^[t.val+1] '' littleFill Lnew⊆closure (cell d hd c Y H (z' t)):=hK t ▸ (hAll (i t) (j t)).2.1
  have hCont(t:Fin (p*q)):Y∩(f^[t.val+1] '' littleFill Lnew)={f^[t.val] y}:=by
    rw [←hK t,hPhase t]
    exact (hAll (i t) (j t)).2.2.1
  have hD:Pairwise (fun t s=>Disjoint (cell d hd c Y H (z' t)) (cell d hd c Y H (z' s))):=by
    intro t s hts
    exact hDis (fun he=>hts (residuePair_injective hp he))
  have hCov:(⋃t,cell d hd c Y H (z' t))=(truncatedCuts d hd c Y H)ᶜ:=by
    rw [←hCover]
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht⟩:=mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i t,mem_iUnion.2 ⟨j t,ht⟩⟩
    · intro hx
      obtain ⟨u,hu⟩:=mem_iUnion.1 hx
      obtain ⟨v,hv⟩:=mem_iUnion.1 hu
      obtain ⟨t,ht⟩:=residuePair_surjective (q:=q) hp (u,v)
      refine mem_iUnion.2 ⟨t,?_⟩
      change x∈cell d hd c Y H (z (a t).1 (a t).2)
      change a t=(u,v) at ht
      rw [ht];exact hv
  have hpFix:f^[p*q] y=y:=by rw [iterate_mul];exact Function.iterate_fixed hPer.periodic.2 q
  refine ⟨{
    y:=y,A:=A,B:=B,oldPeriod:=p,per:=hPer,smaller:=hpq,returnFix:=hpFix,gap:=hGap,gapWidth:=hB1,phaseFixed:=hAP,phaseMinimal:=hAM,valueIn:=hcS
    oldFinite:=hFin,oldPeriods:=hOld,oldMap:=hMap,oldDividing:=hDiv,oldFullReturn:=hFull,exclude:=hExclude,W:=W,m:=m,mExact:=fun _=>rfl,WExact:=?_,marks:=M',reserved:=r',reserve:=hR
    fullFiber:=?_,sample:=z',sampleFree:=hzFree,outerFullReturn:=?_,cellMark:=fun t=>Classical.choice (hM t),capture:=hC,contact:=hCont
    disjoint:=hD,cover:=hCov,jordan:=hJ }⟩
  · intro t
    change rawSource hd c y A B H (q*p) ((j t).val*p+(i t).val)=rawSource hd c y A B H (p*q) t.val
    rw [hIdx t,Nat.mul_comm q p]
  · intro t
    exact marked_strip_full_relative_fiber hd hn t.isLt Lnew N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hy (M' t)
  · intro t x hx hNe
    apply hOuter (i t) (j t) x hx
    rwa [←hPhase t]

end GeneralMultibrot.ActualPhaseAReindex
