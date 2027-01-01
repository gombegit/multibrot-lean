/- Private general-degree Multibrot AL6.3. The noncritical inverse
flower case. Every actual positive relative phase is an entire
regular periodic bush, and its d−1 rotated companions are actual
separate full compact inverse islands. This is a literal physical
preimage theorem, not a schematic number of flowers. -/
module
public import GeneralMultibrot.ActualALBushTopology
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualALFiniteExtraRotations
public import GeneralMultibrot.ActualALRelativeFanSector

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualALPeriodicPetalMaps
open GeneralMultibrot.ActualALBushTopology GeneralMultibrot.ActualALInverseBushExhaustion
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALFiniteExtraRotations
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALRegularBushGeometry
set_option maxHeartbeats 2600000

/-- The literal f^r relative bush, 1≤r<p, maps bijectively to
the successor bush, including all touching cusp points. Both
are full compact connected nontrivial physical continua. -/
theorem actual_positive_relative_bush_bij {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:0<r)(hrp:r<p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p+r] '' littleFill L
    let P:=fun i:Fin q=>f^[i.val*p+r+1] '' littleFill L
    let C:=bush Q
    let B:=bush P
    IsCompact C∧IsPreconnected C∧IsPreconnected Cᶜ∧C.Nontrivial∧
      IsCompact B∧IsPreconnected B∧IsPreconnected Bᶜ∧B.Nontrivial∧
      (0:ℂ)∉C∧c∉B∧BijOn f C B:=by
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p+r] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+r+1] '' littleFill L
  let a:=f^[r-1] y
  let b:=f^[r] y
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hFa:f a=b:=by dsimp[a,b];rw [←iterate_succ_apply' f,show (r-1).succ=r by omega]
  have hS:=actual_relative_marked_children_geometry hd hq (by omega:r-1<p) hc hy Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hPer hMin
  have hT:=actual_relative_marked_children_geometry hd hq hrp hc hy Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero hSub hyK ha hPer hMin
  have hA(i:Fin q):a∈Q i:=by
    have h: i.val*p+(r-1)+1=i.val*p+r:=by omega
    simpa only [h] using (hS.1 i).2.1
  have hB(i:Fin q):b∈P i:=(hT.1 i).2.1
  have hIndex(i:Fin q):i.val*p+r<p*q:=by
    have hh: (i.val+1)*p≤q*p:=Nat.mul_le_mul_right p (by have:=i.isLt;omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm q p] at hh
    omega
  have hPos(i:Fin q):0 < i.val*p+r:=by omega
  have hQ(i:Fin q):IsCompact (Q i)∧IsPreconnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial:=
    actual_little_petal_all_geometry hd hpq (hIndex i) L R
  have hP(i:Fin q):IsCompact (P i)∧IsPreconnected (P i)∧IsPreconnected (P i)ᶜ∧(P i).Nontrivial:=by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hIndex i)) with hlt|he
    · exact actual_little_petal_all_geometry hd hpq hlt L R
    · change IsCompact (f^[i.val*p+r+1] '' littleFill L)∧IsPreconnected (f^[i.val*p+r+1] '' littleFill L)∧
        IsPreconnected (f^[i.val*p+r+1] '' littleFill L)ᶜ∧(f^[i.val*p+r+1] '' littleFill L).Nontrivial
      change i.val*p+r+1=p*q at he
      rw [he,actual_return_image_little_fill hd L R.Ueq R.Vconn R.Vbounded R.zero]
      exact actual_little_fill_geometry hd hpq L R.Ueq R.Vbounded R.Vfull R.skip R.zero
  have hI(i:Fin q):InjOn f (Q i):=actual_positive_petal_step_inj hd hpq (hPos i) (hIndex i) L R
  have h0(i:Fin q):(0:ℂ)∉Q i:=actual_positive_petal_avoids_zero L R (hPos i) (hIndex i)
  have hImg(i:Fin q):f '' Q i=P i:=actual_petal_step_image L
  have hMap(i:Fin q):MapsTo f (Q i) (P i):=fun z hz=>by rw [←hImg];exact mem_image_of_mem f hz
  have hSurj(i:Fin q):SurjOn f (Q i) (P i):=(hImg i).symm.subset
  obtain ⟨u,v,hGap,hInj,hCov,hSide⟩:=hT.2.1
  have hPT(i j:Fin q)(hne:i≠j):P i∩P j⊆{b}:=by
    intro z hz
    by_contra hn
    have hi:=hSide i (show z∈P i\{b} from ⟨hz.1,hn⟩)
    have hj:=hSide j (show z∈P j\{b} from ⟨hz.2,hn⟩)
    exact hne (hInj ((actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap i).1 (hGap i).2 (hGap j).1 (hGap j).2 ⟨z,hi,hj⟩).1))
  have hQT(i j:Fin q)(hne:i≠j):Q i∩Q j⊆{a}:=by
    intro z hz
    have hzF:f z=b:=mem_singleton_iff.1 (hPT i j hne ⟨hMap i hz.1,hMap j hz.2⟩)
    exact mem_singleton_iff.2 (hI i hz.1 (hA i) (hzF.trans hFa.symm))
  obtain ⟨hCc,hCconn,hCf,hCn⟩:=actual_finite_common_cusp_bush (by omega:0<q) Q hA hQ hQT
  obtain ⟨hBc,hBconn,hBf,hBn⟩:=actual_finite_common_cusp_bush (by omega:0<q) P hB hP hPT
  have hC0:(0:ℂ)∉bush Q:=fun h=>by obtain ⟨i,hi⟩:=mem_iUnion.1 h;exact h0 i hi
  have hB0:c∉bush P:=by
    intro h
    obtain ⟨i,hci⟩:=mem_iUnion.1 h
    obtain ⟨z,hz,hzc⟩:=hSurj i hci
    have hzP:z^d=0:=by change z^d+c=c at hzc;linear_combination hzc
    have hz0:z=0:=eq_zero_of_pow_eq_zero hzP
    exact h0 i (hz0 ▸ hz)
  refine ⟨hCc,hCconn,hCf,hCn,hBc,hBconn,hBf,hBn,hC0,hB0,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i,hMap i hi⟩
  · intro z hz w hw hEq
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hw
    by_cases he:i=j
    · subst j;exact hI i hi hj hEq
    have hZi:f z=b:=mem_singleton_iff.1 (hPT i j he ⟨hMap i hi,by change criticalIter d c z∈P j;rw [hEq];exact hMap j hj⟩)
    have hWj:f w=b:=hEq.symm.trans hZi
    exact (hI i hi (hA i) (hZi.trans hFa.symm)).trans (hI j hj (hA j) (hWj.trans hFa.symm)).symm
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨w,hw,he⟩:=hSurj i hi
    exact ⟨w,mem_iUnion.2 ⟨i,hw⟩,he⟩

/-- The full inverse of any true regular periodic bush is exhausted
by d actual disjoint rotations; each is an entire genuine connected
inverse component, not a clipped subcontinuum. -/
theorem actual_regular_bush_inverse_islands {d:ℕ}(hd:2≤d){c:ℂ}{B C:Set ℂ}
    (hB:IsCompact B)(hBc:IsPreconnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)(hB0:c∉B)
    (hC:IsCompact C)(hCc:IsPreconnected C)(hCf:IsPreconnected Cᶜ)(hCn:C.Nontrivial)(hC0:(0:ℂ)∉C)
    (hF:BijOn (criticalIter d c) C B):
    let f:=criticalIter d c
    f⁻¹'B=⋃ζ∈{ζ:ℂ|ζ^d=1},rotate ζ C∧
      (∀ζ:ℂ,ζ^d=1 → IsCompact (rotate ζ C)∧IsPreconnected (rotate ζ C)∧
        IsPreconnected (rotate ζ C)ᶜ∧(rotate ζ C).Nontrivial∧
        BijOn f (rotate ζ C) B∧∀z∈rotate ζ C,connectedComponentIn (f⁻¹'B) z=rotate ζ C)∧
      (∀ζ η:ℂ,ζ^d=1 → η^d=1 → ζ≠η → Disjoint (rotate ζ C) (rotate η C)):=by
  let f:=criticalIter d c
  have hEq:f⁻¹'B=⋃ζ∈{ζ:ℂ|ζ^d=1},rotate ζ C:=actual_noncritical_bush_full_inverse hF.mapsTo hF.surjOn hC0
  refine ⟨hEq,?_,?_⟩
  · intro ζ hζ
    have hζ0:ζ≠0:=by intro he;rw [he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
    let e:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ ζ hζ0
    have hRot:rotate ζ C=e '' C:=rfl
    have hRc:IsCompact (rotate ζ C):=hRot.symm ▸ hC.image e.continuous
    have hRconn:IsPreconnected (rotate ζ C):=hRot.symm ▸ hCc.image e e.continuous.continuousOn
    have hRf:IsPreconnected (rotate ζ C)ᶜ:=by rw [hRot,←e.image_compl];exact hCf.image e e.continuous.continuousOn
    have hRn:(rotate ζ C).Nontrivial:=hRot.symm ▸ hCn.image e.injective
    have hBij:BijOn f (rotate ζ C) B:=by
      refine ⟨?_,?_,?_⟩
      · rintro _ ⟨u,hu,rfl⟩
        change criticalIter d c (ζ*u)∈B
        rw [rotation_maps hζ]
        exact hF.mapsTo hu
      · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
        change criticalIter d c (ζ*u)=criticalIter d c (ζ*v) at he
        rw [rotation_maps hζ,rotation_maps hζ] at he
        exact congrArg (fun z:ℂ=>ζ*z) (hF.injOn hu hv he)
      · intro w hw;obtain ⟨u,hu,he⟩:=hF.surjOn hw
        exact ⟨ζ*u,⟨u,hu,rfl⟩,(rotation_maps hζ).trans he⟩
    refine ⟨hRc,hRconn,hRf,hRn,hBij,?_⟩
    intro z hz
    let K:=connectedComponentIn (f⁻¹'B) z
    have hRK:rotate ζ C⊆K:=hRconn.subset_connectedComponentIn hz hBij.mapsTo
    have hK:BijOn f K B:=(actual_one_step_fine_island_shape hd c hB ⟨hBn.nonempty,hBc⟩ hBf hBn (hBij.mapsTo hz)).2 hB0
    refine subset_antisymm ?_ hRK
    intro w hw
    obtain ⟨u,hu,he⟩:=hBij.surjOn (hK.mapsTo hw)
    exact hK.injOn (hRK hu) hw he ▸ hu
  · intro ζ η hζ hη hne
    rw [disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    change η*v=ζ*u at he
    have hFuv:f u=f v:=by
      change criticalIter d c u=criticalIter d c v
      rw [←rotation_maps (c:=c) (z:=u) hζ,←rotation_maps (c:=c) (z:=v) hη,he]
    have huv:u=v:=hF.injOn hu hv hFuv
    subst v
    exact hne (mul_right_cancel₀ (fun h=>hC0 (h ▸ hu)) he.symm)

end GeneralMultibrot.ActualALRegularBushGeometry
