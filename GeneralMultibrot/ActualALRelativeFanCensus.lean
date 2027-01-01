/-
Private general-degree Multibrot AL6.3. The critical periodic
flower's entire one-step inverse is its q actual old periodic
petals plus all nonidentity d-root rotated attached fans.
All petal common cusp, compactness/fullness, injective
noncritical sheet, total critical preimage and mutual contact
hypotheses follow here from two genuine nested little returns
and actual exact portrait. No hypothetical fan census remains.
-/
module
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.ActualALFanPhysicalData
public import GeneralMultibrot.ActualALInverseBushExhaustion

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualALFanPhysicalData
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualALRelativeFanCensus
set_option maxHeartbeats 2400000

theorem actual_relative_critical_flower_inverse_fans {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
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
    let a:=f^[p-1] y
    let i₀:Fin q:=⟨0,by omega⟩
    a≠0∧f a=y∧(∀i,a∈Q i)∧(∀i,y∈P i)∧
      (∀i,IsCompact (Q i)∧IsPreconnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)∧
      (∀i,MapsTo f (Q i) (P i)∧SurjOn f (Q i) (P i))∧
      (∀i≠i₀,InjOn f (Q i)∧(0:ℂ)∉Q i)∧Q i₀=f⁻¹'P i₀∧
      (∀i j:Fin q,i≠j→P i∩P j={y})∧
      (∀ζ:ℂ,ζ^d=1→ζ≠1→
        extraFan Q i₀ ζ∩bush Q={ζ*a}∧ζ*a∈Q i₀∧
        IsCompact (extraFan Q i₀ ζ)∧IsPreconnected (extraFan Q i₀ ζ)∧
        IsPreconnected (extraFan Q i₀ ζ)ᶜ∧(extraFan Q i₀ ζ).Nontrivial)∧
      (∀ζ η:ℂ,ζ^d=1→η^d=1→ζ≠η→Disjoint (extraFan Q i₀ ζ) (extraFan Q i₀ η))∧
      f⁻¹'bush P=bush Q∪⋃ζ∈extraRotations d,extraFan Q i₀ ζ:=by
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let a:=f^[p-1] y
  let i₀:Fin q:=⟨0,by omega⟩
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hFa:f a=y:=by
    change f (f^[p-1] y)=y
    rw [←iterate_succ_apply' f,show (p-1).succ=p by omega]
    exact hy.periodic.2
  have haPer:ExactPeriodicPoint d c a p:=exact_periodic_shift hy (p-1)
  have ha0:a≠0:=by
    intro he
    exact critical_orbit_cannot_meet_preperiodic hc (m:=0) hp
      (by simpa [orbitPoint] using haPer.periodic.2) 0 (by change (0:ℂ)=a;exact he.symm)
  let b₀:Fin p:=⟨0,hp⟩
  let b₁:Fin p:=⟨p-1,by omega⟩
  have hTarget:=actual_relative_marked_children_geometry hd hq b₀.isLt hc hy Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hPer hMin
  have hSource:=actual_relative_marked_children_geometry hd hq b₁.isLt hc hy Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hPer hMin
  have hY(i:Fin q):y∈P i:=by simpa [P,b₀] using (hTarget.1 i).2.1
  have hA(i:Fin q):a∈Q i:=by
    by_cases hi:i.val=0
    · let j:Fin q:=⟨q-1,by omega⟩
      have hM: a∈f^[j.val*p+b₁.val+1] '' littleFill L:=(hSource.1 j).2.1
      have hIndex:j.val*p+b₁.val+1=p*q:=by
        dsimp [j,b₁]
        have he:(q-1)*p+p=q*p:=by
          calc
            _=(q-1+1)*p:=by rw [Nat.add_mul,one_mul]
            _=q*p:=by rw [show q-1+1=q by omega]
        rw [Nat.mul_comm q p] at he
        omega
      rw [hIndex,actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero] at hM
      simpa [Q,hi] using hM
    · let j:Fin q:=⟨i.val-1,by have:=i.isLt;omega⟩
      have hM:a∈f^[j.val*p+b₁.val+1] '' littleFill L:=(hSource.1 j).2.1
      have hIndex:j.val*p+b₁.val+1=i.val*p:=by
        dsimp[j,b₁]
        have h:(i.val-1)*p+p=i.val*p:=by
          calc
            _=(i.val-1+1)*p:=by rw [Nat.add_mul,one_mul]
            _=i.val*p:=by rw [show i.val-1+1=i.val by omega]
        omega
      rwa [hIndex] at hM
  obtain ⟨A',B',hGap,hInj,hCov,hSide⟩:=hTarget.2.1
  have hTouch(i j:Fin q)(hNe:i≠j):P i∩P j={y}:=by
    ext z
    constructor
    · intro hz
      by_contra hn
      have hz1:=hSide i (by simpa [P,b₀] using (show z∈P i\{y} from ⟨hz.1,hn⟩))
      have hz2:=hSide j (by simpa [P,b₀] using (show z∈P j\{y} from ⟨hz.2,hn⟩))
      have hh:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap i).1 (hGap i).2 (hGap j).1 (hGap j).2 ⟨z,hz1,hz2⟩
      exact hNe (hInj hh.1)
    · rintro rfl;exact ⟨hY i,hY j⟩
  have hiLT(i:Fin q):i.val*p<p*q:=by
    rw [Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right i.isLt hp
  have hQgeo(i:Fin q):IsCompact (Q i)∧IsPreconnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial:=
    actual_little_petal_all_geometry hd hpq (hiLT i) L R
  have hImg(i:Fin q):f '' Q i=P i:=actual_petal_step_image L
  have hMap(i:Fin q):MapsTo f (Q i) (P i):=fun _ hz=>hImg i ▸ mem_image_of_mem f hz
  have hSurj(i:Fin q):SurjOn f (Q i) (P i):=(hImg i).symm.subset
  have hiPos(i:Fin q)(hi:i≠i₀):0 < i.val*p:=Nat.mul_pos (Nat.pos_of_ne_zero (fun he=>hi (Fin.ext he))) hp
  have hReg(i:Fin q)(hi:i≠i₀):InjOn f (Q i)∧(0:ℂ)∉Q i:=
    ⟨actual_positive_petal_step_inj hd hpq (hiPos i hi) (hiLT i) L R,
      actual_positive_petal_avoids_zero L R (hiPos i hi) (hiLT i)⟩
  have hCrit:Q i₀=f⁻¹'P i₀:=by
    simpa [Q,P,i₀] using actual_critical_petal_full_inverse hd hpq L R
  have hqNe:∃i:Fin q,i≠i₀:=⟨⟨1,by omega⟩,by intro he;have :=congrArg Fin.val he;norm_num [i₀] at this⟩
  obtain ⟨hAttach,hDis⟩:=actual_inverse_fan_contacts hd hqNe hA ha0 hFa hTouch hMap hCrit
    (fun i hi=>(hReg i hi).1) (fun i hi=>(hReg i hi).2)
  have hQTouch(i j:Fin q)(hi:i≠i₀)(hj:j≠i₀)(hNe:i≠j):Q i∩Q j⊆{a}:=by
    intro z hz
    have hFz:f z∈P i∩P j:=⟨hMap i hz.1,hMap j hz.2⟩
    rw [hTouch i j hNe,mem_singleton_iff] at hFz
    exact mem_singleton_iff.2 ((hReg i hi).1 hz.1 (hA i) (hFz.trans hFa.symm))
  have hFan(ζ:ℂ)(hζ:ζ^d=1)(h1:ζ≠1):
      extraFan Q i₀ ζ∩bush Q={ζ*a}∧ζ*a∈Q i₀∧IsCompact (extraFan Q i₀ ζ)∧
        IsPreconnected (extraFan Q i₀ ζ)∧IsPreconnected (extraFan Q i₀ ζ)ᶜ∧(extraFan Q i₀ ζ).Nontrivial:=by
    have hζ0:ζ≠0:=by intro he;rw [he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
    exact ⟨(hAttach ζ hζ h1).1,(hAttach ζ hζ h1).2,actual_extra_fan_continuum hζ0 hqNe
      (fun i _=>hQgeo i) (fun i _=>hA i) hQTouch⟩
  exact ⟨ha0,hFa,hA,hY,hQgeo,fun i=>⟨hMap i,hSurj i⟩,hReg,hCrit,hTouch,hFan,hDis,
    actual_critical_bush_full_inverse hMap hSurj hCrit (fun i hi=>(hReg i hi).2)⟩

end GeneralMultibrot.ActualALRelativeFanCensus
