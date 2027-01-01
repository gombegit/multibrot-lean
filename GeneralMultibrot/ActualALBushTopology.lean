/-
Private general-degree Multibrot AL6.3. The entire periodic
critical bush and its entire inverse including extra attached
fans are genuine full compact connected nontrivial continua.
Use exact physical one-point petal contacts, then connectedness
of the whole inverse and the existing full-preimage-component
theorem. This removes exterior-pair existence assumptions.
-/
module
public import GeneralMultibrot.ActualALRelativeFanCensus
public import GeneralMultibrot.CanonicalFullContinuumExterior

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualALRelativeFanCensus
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALBushTopology
set_option maxHeartbeats 2200000

theorem actual_finite_common_cusp_bush {q:ℕ}(hq:0<q)(Q:Fin q→Set ℂ){a:ℂ}
    (hA:∀i,a∈Q i)(hQ:∀i,IsCompact (Q i)∧IsPreconnected (Q i)∧
      IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)
    (hTouch:∀i j:Fin q,i≠j→Q i∩Q j⊆{a}):
    IsCompact (bush Q)∧IsPreconnected (bush Q)∧
      IsPreconnected (bush Q)ᶜ∧(bush Q).Nontrivial:=by
  let S (j:ℕ):Set ℂ:=if hj:j<q then Q ⟨j,hj⟩ else ∅
  have hFull:=finite_marked_union_full S (fun _=>a) q
    (fun j hj=>by simpa[S,hj] using (hQ ⟨j,hj⟩).1)
    (fun j hj=>by simpa[S,hj] using (hQ ⟨j,hj⟩).2.2.1)
    (fun i j hij hj z hz=>by
      have hne:(⟨i,hij.trans hj⟩:Fin q)≠⟨j,hj⟩:=fun he=>hij.ne (congrArg Fin.val he)
      exact mem_singleton_iff.1 (hTouch _ _ hne (by simpa[S,hj,hij.trans hj] using hz)))
  have hEq:(⋃j∈Finset.range q,S j)=bush Q:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hj,hz'⟩:=mem_iUnion₂.1 hz
      have hj':j<q:=Finset.mem_range.1 hj
      exact mem_iUnion.2 ⟨⟨j,hj'⟩,by simpa[S,hj'] using hz'⟩
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨j.val,Finset.mem_range.2 j.isLt,by simpa[S,j.isLt] using hj⟩
  rw [hEq] at hFull
  have hConn:IsPreconnected (bush Q):=isPreconnected_iUnion ⟨a,mem_iInter.2 hA⟩ (fun i=>(hQ i).2.1)
  have hNon:(bush Q).Nontrivial:=(hQ ⟨0,hq⟩).2.2.2.mono (subset_iUnion Q _)
  exact ⟨hFull.1,hConn,hFull.2,hNon⟩

theorem actual_relative_bush_and_inverse_full {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
    let K:=bush Q
    let E:=f⁻¹' bush P
    IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧
      IsCompact E∧IsPreconnected E∧IsPreconnected Eᶜ∧E.Nontrivial∧
      (∃φ θ,ExteriorPair K φ θ)∧(∃φ θ,ExteriorPair E φ θ):=by
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let K:=bush Q
  let E:=f⁻¹' bush P
  let a:=f^[p-1] y
  let i₀:Fin q:=⟨0,by omega⟩
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨ha0,hFa,hA,hY,hQ,hM,hReg,hCrit,hTouch,hFan,hDis,hFull⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK ha hPer hMin
  have hQTouch:∀i j:Fin q,i≠j→Q i∩Q j⊆{a}:=by
    intro i j hne z hz
    have hzF:f z∈P i∩P j:=⟨(hM i).1 hz.1,(hM j).1 hz.2⟩
    rw [hTouch i j hne,mem_singleton_iff] at hzF
    by_cases hi:i=i₀
    · have hj:j≠i₀:=fun h=>hne (hi.trans h.symm)
      exact mem_singleton_iff.2 ((hReg j hj).1 hz.2 (hA j) (hzF.trans hFa.symm))
    · exact mem_singleton_iff.2 ((hReg i hi).1 hz.1 (hA i) (hzF.trans hFa.symm))
  obtain ⟨hKc,hKconn,hKf,hKnt⟩:=actual_finite_common_cusp_bush (by omega:0<q) Q hA hQ hQTouch
  have hP(i:Fin q):IsCompact (P i)∧IsPreconnected (P i)∧
      IsPreconnected (P i)ᶜ∧(P i).Nontrivial:=by
    have hi:i.val*p+1≤p*q:=by
      have hlt:=Nat.mul_lt_mul_of_pos_right i.isLt hp
      rw [Nat.mul_comm q p] at hlt
      omega
    rcases lt_or_eq_of_le hi with hlt|he
    · exact actual_little_petal_all_geometry hd hpq hlt L R
    · change IsCompact (f^[i.val*p+1] '' littleFill L)∧IsPreconnected (f^[i.val*p+1] '' littleFill L)∧
        IsPreconnected (f^[i.val*p+1] '' littleFill L)ᶜ∧(f^[i.val*p+1] '' littleFill L).Nontrivial
      rw [he,actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero]
      exact actual_little_fill_geometry hd hpq L R.Ueq R.Vbounded R.Vfull R.skip R.zero
  obtain ⟨hPc,hPconn,hPf,hPnt⟩:=actual_finite_common_cusp_bush (by omega:0<q) P hY hP
    (fun i j hne=>(hTouch i j hne).subset)
  have hFc:Continuous f:=return_continuous d c 1
  have hEb:IsBounded E:=by
    change IsBounded (f⁻¹'bush P)
    simpa only [iterate_one] using iterate_preimage_bounded hd c 1 hPc.isBounded
  have hEc:IsCompact E:=Metric.isCompact_iff_isClosed_bounded.mpr ⟨hPc.isClosed.preimage hFc,hEb⟩
  have hFull':E=K∪⋃ζ∈extraRotations d,extraFan Q i₀ ζ:=hFull
  have hAK:a∈K:=mem_iUnion.2 ⟨i₀,hA i₀⟩
  have hKE:K⊆E:=by rw [hFull'];exact subset_union_left
  let W:Option ↥(extraRotations d)→Set ℂ:=fun i=>match i with
    | none=>K
    | some ζ=>K∪extraFan Q i₀ ζ.val
  have hW(i:Option ↥(extraRotations d)):IsPreconnected (W i):=by
    cases i with
    | none=>exact hKconn
    | some ζ=>
      have hG:=hFan ζ.val ζ.property.1 ζ.property.2
      have hpt:ζ.val*a∈extraFan Q i₀ ζ.val∩K:=hG.1.symm ▸ (mem_singleton _)
      exact hKconn.union _ hpt.2 hpt.1 hG.2.2.2.1
  have hEq:(⋃i,W i)=E:=by
    rw [hFull']
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      cases i with
      | none=>exact Or.inl hi
      | some ζ=>
        rcases hi with hi|hi
        · exact Or.inl hi
        · exact Or.inr (mem_iUnion₂.2 ⟨ζ.val,ζ.property,hi⟩)
    · rintro (hz|hz)
      · exact mem_iUnion.2 ⟨none,hz⟩
      · obtain ⟨ζ,hζ,hz'⟩:=mem_iUnion₂.1 hz
        exact mem_iUnion.2 ⟨some ⟨ζ,hζ⟩,Or.inr hz'⟩
  have hEconn:IsPreconnected E:=by
    rw [←hEq]
    exact isPreconnected_iUnion ⟨a,mem_iInter.2 fun i=>by cases i <;> simp [W,hAK]⟩ hW
  have hEComp:connectedComponentIn E a=E:=subset_antisymm (connectedComponentIn_subset _ _)
    (hEconn.subset_connectedComponentIn (hKE hAK) subset_rfl)
  have hEf:IsPreconnected Eᶜ:=by
    rw [←hEComp]
    exact compact_preimage_component_full hFc (iterate_isOpenMap hd c 1)
      hPc hPf (by rw [hEComp];exact hEb)
  have hEnt:E.Nontrivial:=hKnt.mono hKE
  exact ⟨hKc,hKconn,hKf,hKnt,hEc,hEconn,hEf,hEnt,
    exterior_pair_exists hKc hKconn hKf hKnt,
    exterior_pair_exists hEc hEconn hEf hEnt⟩

end GeneralMultibrot.ActualALBushTopology
