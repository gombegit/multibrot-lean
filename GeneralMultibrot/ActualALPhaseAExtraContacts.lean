/- Actual pure-satellite Phase A stage: the closed extra set is
all nonidentity rotated positive little phases. Its intersection
with the true periodic material lies only at fine preimages of
the genuine divider orbit. Derive pairwise positive-phase contact
census from actual adjacent sectors and disjoint physical flowers,
not from a symbolic count. -/
module
public import GeneralMultibrot.ActualALContactDecomposition
public import GeneralMultibrot.ActualALRelativeFanCensus
public import GeneralMultibrot.ActualPhaseAFlowerGrowth

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualALContactDecomposition GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualALInverseBushExhaustion
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
noncomputable section
namespace GeneralMultibrot.ActualALPhaseAExtraContacts
set_option maxHeartbeats 3600000

theorem actual_phaseA_whole_extra_contacts {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)(hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hBd:∀i j:Fin p,i≠j→Disjoint (actualFlower L i) (actualFlower L j)):
    let f:=criticalIter d c
    let Q:=fun i:Fin (p*q)=>f^[i.val] '' littleFill L
    let C:=⋃i:Fin p,actualFlower L i
    let G:=⋃ζ∈extraRotations d,extraFan Q (⟨0,Nat.mul_pos hy.1 (by omega)⟩:Fin (p*q)) ζ
    let M:=range (fun i:Fin p=>f^[i.val] y)
    IsCompact G∧f⁻¹'C=C∪G∧C∩G⊆f⁻¹'M:=by
  intro f Q C G M
  have hp:=hy.1
  have hn:0<p*q:=Nat.mul_pos hp (by omega)
  let i₀:Fin (p*q):=⟨0,hn⟩
  let P:=fun i:Fin (p*q)=>f^[i.val+1] '' littleFill L
  have hReturn:f^[p*q] '' littleFill L=littleFill L:=actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero
  have hBP:bush Q=bush P:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      by_cases he:i.val=0
      · let j:Fin (p*q):=⟨p*q-1,by omega⟩
        refine mem_iUnion.2 ⟨j,?_⟩
        change z∈f^[p*q-1+1] '' littleFill L
        rw [Nat.sub_add_cancel (show 1≤p*q by omega),hReturn]
        simpa [Q,he] using hi
      · let j:Fin (p*q):=⟨i.val-1,by have h:=i.isLt;omega⟩
        exact mem_iUnion.2 ⟨j,by change z∈f^[i.val-1+1] '' littleFill L;rw[Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)];exact hi⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      by_cases he:i.val+1<p*q
      · exact mem_iUnion.2 ⟨⟨i.val+1,he⟩,hi⟩
      · have he':i.val+1=p*q:=by have h:=i.isLt;omega
        refine mem_iUnion.2 ⟨i₀,?_⟩
        change z∈f^[i.val+1] '' littleFill L at hi
        rw[he',hReturn] at hi
        simpa [Q,i₀] using hi
  let res:Fin (p*q)→Fin p:=fun i=>⟨i.val%p,Nat.mod_lt _ hp⟩
  let quot:Fin (p*q)→Fin q:=fun i=>⟨i.val/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa only [Nat.mul_comm q p] using i.isLt)⟩
  have hIdx(i:Fin (p*q)):i.val+1=(quot i).val*p+(res i).val+1:=by
    change i.val+1=(i.val/p)*p+i.val%p+1
    have h:=Nat.mod_add_div i.val p
    rw [Nat.mul_comm p (i.val/p)] at h
    omega
  have hPc(i:Fin (p*q)):P i=f^[(quot i).val*p+(res i).val+1] '' littleFill L:=congrArg (fun n:ℕ=>f^[n] '' littleFill L) (hIdx i)
  have hPsub(i:Fin (p*q)):P i⊆actualFlower L (res i):=by
    rw[hPc]
    exact subset_iUnion (fun j:Fin q=>f^[j.val*p+(res i).val+1] '' littleFill L) (quot i)
  have hC:bush P=C:=by
    ext z;constructor
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨res i,hPsub i hi⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hi
      let k:Fin (p*q):=⟨j.val*p+i.val,by
        calc j.val*p+i.val<(j.val+1)*p:=by rw[Nat.add_mul,one_mul];have hi:=i.isLt;omega
          _≤q*p:=Nat.mul_le_mul_right p (by have hi:=j.isLt;omega)
          _=p*q:=Nat.mul_comm q p⟩
      exact mem_iUnion.2 ⟨k,hj⟩
  have hTouch(i j:Fin (p*q))(hne:i≠j):P i∩P j⊆M:=by
    by_cases he:res i=res j
    · have hQuat:quot i≠quot j:=by
        intro hq'
        exact hne (Fin.ext (by
          have h1:=hIdx i;have h2:=hIdx j
          rw[he,hq'] at h1
          omega))
      let z₀:=f^[(res i).val] y
      have hGeo:=actual_relative_marked_children_geometry hd hq (res i).isLt hc hy Lold L O.Ueq O.Vconn O.Vbounded O.zero
        R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hPer hMin
      obtain ⟨u,v,hGap,hInj,hCov,hSide⟩:=hGeo.2.1
      intro z hz
      by_contra hzM
      have hzN:z≠z₀:=fun h=>hzM (h.symm ▸ mem_range_self (res i))
      have hi:P i=f^[(quot i).val*p+(res i).val+1] '' littleFill L:=hPc i
      have hj:P j=f^[(quot j).val*p+(res i).val+1] '' littleFill L:=by rw[he];exact hPc j
      have hsi:=hSide (quot i) (show z∈(f^[(quot i).val*p+(res i).val+1] '' littleFill L)\{z₀} from ⟨hi ▸ hz.1,hzN⟩)
      have hsj:=hSide (quot j) (show z∈(f^[(quot j).val*p+(res i).val+1] '' littleFill L)\{z₀} from ⟨hj ▸ hz.2,hzN⟩)
      exact hQuat (hInj ((actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap (quot i)).1 (hGap (quot i)).2
        (hGap (quot j)).1 (hGap (quot j)).2 ⟨z,hsi,hsj⟩).1))
    · intro z hz
      exact False.elim (disjoint_left.mp (hBd (res i) (res j) he) (hPsub i hz.1) (hPsub j hz.2))
  have hQcompact(i:Fin (p*q)):IsCompact (Q i):=(littleFill_isCompact L).image (return_continuous d c _)
  have hNC(i:Fin (p*q))(hi:i≠i₀):(0:ℂ)∉Q i:=actual_positive_petal_avoids_zero L R
    (by dsimp[i₀] at hi;exact Nat.pos_of_ne_zero (fun he=>hi (Fin.ext he))) i.isLt
  have hInj(i:Fin (p*q))(hi:i≠i₀):InjOn f (Q i):=actual_positive_petal_step_inj hd hn
    (by dsimp[i₀] at hi;exact Nat.pos_of_ne_zero (fun he=>hi (Fin.ext he))) i.isLt L R
  have hStep(i:Fin (p*q)):f '' Q i=P i:=actual_petal_step_image L
  have hCrit:Q i₀=f⁻¹' P i₀:=by
    simp only [Q,P,i₀,iterate_zero,image_id,zero_add,iterate_one]
    exact actual_critical_petal_full_inverse hd hn L R
  have h:=actual_full_cycle_extra_material hd Q P hBP hQcompact
    (fun i z hz=>hStep i ▸ mem_image_of_mem _ hz) (fun i=>(hStep i).symm.subset)
    hCrit hNC hInj hTouch
  have he:bush Q=C:=hBP.trans hC
  simpa only [he,G,M,f] using h

end GeneralMultibrot.ActualALPhaseAExtraContacts
