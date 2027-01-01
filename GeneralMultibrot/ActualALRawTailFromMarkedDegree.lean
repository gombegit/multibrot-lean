/- AL6.5 physical marked raw boundary degree implies the exact
earlier-critical exclusion. The chosen actual target V is a
bounded full open connected cell containing c. The genuine
boundary trace has d regular marked preimages. A nearby true
regular value has the same d preimages. Factoring the actual raw
return into its injective candidate tail followed by the final
critical map, any earlier critical point would multiply this
degree by at least d. Thus no earlier zero is possible.
No prior global combinatorial zero-avoidance is needed. -/
module
public import GeneralMultibrot.ActualBoundaryFiberCount
public import GeneralMultibrot.ActualProperIterateCriticalCountCore
public import GeneralMultibrot.PrimitiveFreeSideAccess

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualBoundaryFiberCount GeneralMultibrot.ActualProperIterateCriticalCountCore
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedLittleReturn
open scoped BigOperators
noncomputable section
namespace GeneralMultibrot.ActualALRawTailFromMarkedDegree
set_option maxHeartbeats 4200000

theorem actual_raw_tail_no_earlier_zero_from_marked_degree
    {d m:ℕ}(hd:2≤d)(hm:0<m){c a q:ℂ}{V:Set ℂ}
    (hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ)(hc:c∈V)
    (ha:(criticalIter d c)^[m] a∈V)
    (hq:q∈closure V)(hReg:q∉criticalValueSet d c m)(hTrace:TauCeti.IsPreconnectedApproachAt V q)
    (hCard:Nat.card {z:ℂ // z∈closure (connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a)∧
      (criticalIter d c)^[m] z=q}=d):
    ∀z∈connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a,
      ∀j<m-1,(criticalIter d c)^[j] z≠0:=by
  classical
  let f:=criticalIter d c
  let F:=f^[m]
  let G:=f^[m-1]
  let W:=connectedComponentIn (F⁻¹' V) a
  let U:=f⁻¹' V
  have hFG(z:ℂ):f (G z)=F z:=by rw [←iterate_succ_apply' f,show (m-1).succ=m by omega]
  have haU:G a∈U:=by change f (G a)∈V;rw [hFG];exact ha
  obtain ⟨N,hN,hLoc⟩:=boundary_fiber_local_equiv hd c m hVo hq hReg hTrace
  obtain ⟨O,hON,hOo,hqO⟩:=_root_.mem_nhds_iff.mp hN
  obtain ⟨z₀,hz₀O,hz₀V⟩:=mem_closure_iff_nhds.mp hq O (hOo.mem_nhds hqO)
  have hCV:(criticalValueSet d c m).Finite:=(Set.finite_Icc 1 m).image _
  have hYreg:∃y∈V∩O,y∉criticalValueSet d c m:=by
    by_contra! h
    obtain ⟨r,hr,hrsub⟩:=Metric.isOpen_iff.mp (hVo.inter hOo) z₀ ⟨hz₀V,hz₀O⟩
    have hBad:ball z₀ r⊆criticalValueSet d c m:=fun z hz=>h z (hrsub hz)
    have he:=measure_mono (μ:=(volume:Measure ℂ)) hBad
    rw [hCV.measure_zero _] at he
    exact (not_le_of_gt (measure_ball_pos volume _ hr)) he
  obtain ⟨y,hy,hY⟩:=hYreg
  have hYV:y∈V:=hy.1
  obtain ⟨e⟩:=hLoc y ⟨hy.1,hON hy.2⟩
  have hYCard:Nat.card {z:ℂ // z∈W∧F z=y}=d:=(Nat.card_congr e).symm.trans hCard
  have hUo:IsOpen U:=hVo.preimage (return_continuous d c 1)
  have hUc:IsPreconnected U:=critical_preimage_connected hd c hVo hVc hc
  have hUb:Bornology.IsBounded U:=by simpa only [iterate_one] using iterate_preimage_bounded hd c 1 hVb
  have hUf:IsPreconnected Uᶜ:=by
    have he:U=connectedComponentIn (f⁻¹' V) (G a):=
      (connectedComponentIn_subset _ _).antisymm (hUc.subset_connectedComponentIn haU subset_rfl) |>.symm
    rw [he]
    simpa only [iterate_one] using (actual_return_source_full hd (n:=1) (a:=G a) hVo hVb hVf)
  have hW':W=connectedComponentIn (G⁻¹' U) a:=by
    have he:G⁻¹' U=F⁻¹' V:=by ext z;change f (G z)∈V↔F z∈V;rw[hFG]
    rw [he]
  obtain ⟨k,C,hCcard,hCV',hCrit,hFib⟩:=component_critical_count hd c hUo hUc hUb hUf (m-1) haU
  have hYReg:∀i:ℕ,0 < i → i ≤ m → f^[i] 0≠y:=fun i hi hi' he=>hY ⟨i,⟨hi,hi'⟩,he⟩
  let E:={w:ℂ // f w=y}
  have hEcard:Nat.card E=d:=criticalIter_fiber_natCard d (by omega) c y (fun he=>hYReg 1 (by omega) hm (by
    rw [iterate_one]
    exact (criticalIter_zero (by omega:0<d) c).trans he.symm))
  let B:=fun w:E=>{z:ℂ // z∈W∧G z=w.val}
  have hBcard(w:E):Nat.card (B w)=d^k:=by
    have hwU:w.val∈U:=by change f w.val∈V;rw [w.2];exact hYV
    have hWreg:∀j:ℕ,0 < j → j ≤ m-1 → f^[j] 0≠w.val:=by
      intro j hj hj' he
      apply hYReg (j+1) (by omega) (by omega)
      rw [iterate_succ_apply',he,w.2]
    change Nat.card {z:ℂ // z∈W∧G z=w.val}=d^k
    rw [hW']
    exact hFib w.val hwU hWreg
  let E':={z:ℂ // z∈W∧F z=y}
  let e':E'≃Σw:E,B w:=
    {toFun:=fun z=>⟨⟨G z,(hFG z).trans z.2.2⟩,⟨z,z.2.1,rfl⟩⟩
     invFun:=fun w=>⟨w.2.1,w.2.2.1,by rw [←hFG,w.2.2.2];exact w.1.2⟩
     left_inv:=fun z=>Subtype.ext rfl
     right_inv:=by rintro ⟨⟨w,hw⟩,⟨z,hz,he⟩⟩;change G z=w at he;subst w;rfl}
  letI:Finite E:=Nat.finite_of_card_ne_zero (by rw [hEcard];omega)
  letI:Fintype E:=Fintype.ofFinite _
  letI (w:E):Finite (B w):=Nat.finite_of_card_ne_zero (by rw [hBcard];exact pow_ne_zero _ (by omega))
  have hDeg:d=d*d^k:=by
    calc
      d=Nat.card E':=hYCard.symm
      _=Nat.card (Σw:E,B w):=Nat.card_congr e'
      _=∑w:E,Nat.card (B w):=Nat.card_sigma
      _=∑_w:E,d^k:=Finset.sum_congr rfl fun w _=>hBcard w
      _=d*d^k:=by
        rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hEcard,nsmul_eq_mul]
        simp
  have hk:k=0:=by
    by_contra h
    have hK:1≤k:=by omega
    have hPow:d≤d^k:=by simpa using pow_le_pow_right₀ (show 1≤d by omega) hK
    have hGt:d<d*d^k:=by
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    exact hGt.ne hDeg
  intro z hz j hj hZ
  have hz' : z∈connectedComponentIn (G⁻¹' U) a:=hW' ▸ hz
  have hDz:deriv G z=0:=(iterate_deriv_zero_iff hd c z (m-1)).2 ⟨j,hj,hZ⟩
  have hMem:G z∈C:=hCrit z hz' hDz
  have hCard0:C.card≤0:=hk ▸ hCcard
  have he:C=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard0)
  rw [he] at hMem
  simpa using hMem

end GeneralMultibrot.ActualALRawTailFromMarkedDegree
