/- Actual physical finite contact fan, built from the real periodic
dynamical access family. The fundamental outer curve is fixed;
every other curve has its unique true transverse translate, and
the literal ordered finite family ends at one translated copy of
the base. All original actual analytic and QC collar data persist. -/
module
public import GeneralMultibrot.ActualAKLSRayContourBuild

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSContactCoordinateBuild GeneralMultibrot.ActualAKLSContactGapAssignment
open GeneralMultibrot.ActualAKLSContactContourNesting GeneralMultibrot.ActualAKLSContactQCContourChain
open GeneralMultibrot.ActualAKLSContactFiniteContourChain GeneralMultibrot.ActualAKLSRayContourBuild
namespace GeneralMultibrot.ActualAKLSContactFanBuild
set_option maxHeartbeats 5000000

theorem actual_contact_fan_for_finite_periodic_accesses
    {d n:ℕ}(hd:2≤d)(hn:0<n){a x lam:ℂ}(ha:a∈multibrotSet d)
    (hFx:(criticalIter d a)^[n] x=x)
    (hDer:HasDerivAt ((criticalIter d a)^[n]) lam x)(hRep:1<‖lam‖)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hx:x∈K)
    (hKn:∃y∈K,y≠x)(hKfilled:K⊆filledJuliaSet d a)
    {m:ℕ}(θ:Fin (m+1)→ℝ)
    (hPer:∀i,(phaseAngle (θ i))^(d^n)=phaseAngle (θ i))
    (hLand:∀i,θ i∈landingAngles d hd a x)
    (hInj:Injective (fun i=>phaseAngle (θ i))):
    ∃C:ContactCoordinate d hd a x n,∃bC:NoWanderingDomains.BeltramiCoeff,
      ∃D:ContactFan C (m+1),∃e:Fin m≃Fin m,
      ∃b:ℕ→NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic (C.ψ:ℂ→ℂ) bC∧exp C.v=lam∧
        (∀z∈ball x C.R,C.ψ ((criticalIter d a)^[n] z)=lam*C.ψ z)∧
        (∀j≤m+1,NoWanderingDomains.IsQCAnalytic ((D.R j).F:ℂ→ℂ) (b j))∧
        (D.R 0).angle=θ 0∧(D.R (m+1)).angle=θ 0+1∧
        (∀i:Fin m,(D.R (i.val+1)).angle=θ (e i).succ)∧
        (D.R 0).shift=0∧(D.R (m+1)).shift=1∧
        (D.R (m+1)).L=(D.R 0).L∧
        ∀j≤m+1,∀t≤(D.R j).T,realRayTime d hd a (phaseAngle (D.R j).angle) n t∈ball x C.R:=by
  classical
  obtain ⟨C,bC,T,L,hC,hV,hLin,hLc,hLS,hLow⟩:=actual_contact_coordinate_for_periodic_ray_family
    hd hn ha hFx hDer hRep hK hKc hx hKn hKfilled θ hPer hLand
  have hRaw(i:Fin (m+1)):∃A:RayContour C,∃bA:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (A.F:ℂ→ℂ) bA∧0∈disk A.F∧
      A.angle=θ i∧A.L=L i∧A.T=T∧A.shift=0:=
    actual_unshifted_periodic_ray_contour hd hn ha (hKfilled hx) C hV hLin
      (hPer i) (hLand i) (hLc i) (hLS i) (fun t ht=>(hLow i t ht).2)
  choose A β hA hA0 hAngle hLog hAT hShift using hRaw
  have hALow(i:Fin (m+1))(t:ℝ)(ht:t≤(A i).T):
      realRayTime d hd a (phaseAngle (A i).angle) n t∈ball x C.R:=by
    rw [hAT i] at ht
    rw [hAngle i]
    exact (hLow i t ht).1
  let a':=transverse C.v
  have ha'0:a'≠0:=norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1
  have ha':‖a'‖<1:=(transverse_norm_lt_one C.vpos).2
  have hSelf:Disjoint (contour (A 0).F) (scale a' 1 (contour (A 0).F)):=by
    have h:=actual_self_periodic_ray_contour_translates_disjoint hd hn ha (A 0) (hShift 0) (hALow 0)
      (by norm_num: (0:ℤ)≠1)
    simpa only [scale_zero] using h
  have hNest:scale a' 1 (closedDisk (A 0).F)⊆disk (A 0).F:=
    actual_contracting_contour_nests ha'0 ha' (hA0 0) hSelf
  have hFDis(i:Fin m)(j:ℤ):Disjoint (contour (A 0).F) (scale a' j (contour (A i.succ).F)):=by
    rw [←scale_zero a' (contour (A 0).F)]
    apply actual_distinct_periodic_ray_contour_translates_disjoint hd hn ha (A 0) (A i.succ)
      (hShift 0) (hShift i.succ) (hALow 0) (hALow i.succ)
    rw [hAngle,hAngle]
    exact fun he=>Fin.succ_ne_zero i ((hInj he).symm)
  have hPair(i j:Fin m)(hne:i≠j)(k l:ℤ):
      Disjoint (scale a' k (contour (A i.succ).F)) (scale a' l (contour (A j.succ).F)):=by
    apply actual_distinct_periodic_ray_contour_translates_disjoint hd hn ha (A i.succ) (A j.succ)
      (hShift i.succ) (hShift j.succ) (hALow i.succ) (hALow j.succ)
    rw [hAngle,hAngle]
    exact fun he=>hne (Fin.succ_injective _ (hInj he))
  obtain ⟨k,e,Q,hk,_,hQ0,hQL,hQi,hQZero,hQnest⟩:=actual_finite_fundamental_contour_chain
    ha'0 ha' (hA0 0) hNest (fun i:Fin m=>(A i.succ).F) (fun i=>hA0 i.succ) hFDis hPair
  let R:ℕ→RayContour C:=fun j=>if j=0 then A 0 else if h:j-1<m then
      translatedRayContour (A (e ⟨j-1,h⟩).succ) 0 (k (e ⟨j-1,h⟩))
      else translatedRayContour (A 0) 1 1
  have hR0:R 0=A 0:=by simp [R]
  have hRL:R (m+1)=translatedRayContour (A 0) 1 1:=by simp [R]
  have hRi(i:Fin m):R (i.val+1)=translatedRayContour (A (e i).succ) 0 (k (e i)):=by
    simp only [R,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,i.isLt,dite_true]
  have hRQ(j:ℕ)(hj:j≤m+1):(R j).F=Q j:=by
    by_cases h:j=0
    · rw [h,hR0,hQ0]
    by_cases hl:j=m+1
    · rw [hl,hRL,hQL] <;> rfl
    have hjm:j-1<m:=by omega
    have he:(j-1)+1=j:=by omega
    rw [←he,hRi ⟨j-1,hjm⟩,hQi ⟨j-1,hjm⟩] <;> rfl
  have hRF0:0∈disk (R 0).F:=hR0.symm ▸ hA0 0
  have hRFLast:(R (m+1)).F=scaledHomeo (transverse C.v)
      (norm_pos_iff.1 (transverse_norm_lt_one C.vpos).1) 1 (R 0).F:=by rw [hRL,hR0] <;> rfl
  have hRNest(i j:ℕ)(hij:i<j)(hj:j≤m+1):closedDisk (R j).F⊆disk (R i).F:=by
    rw [hRQ j hj,hRQ i (hij.le.trans hj)]
    exact hQnest i j hij hj
  let D:ContactFan C (m+1):=⟨R,by omega,hRF0,hRFLast,hRNest⟩
  have hQC(j:ℕ)(hj:j≤m+1):∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic ((R j).F:ℂ→ℂ) b:=by
    by_cases h:j=0
    · rw [h,hR0];exact ⟨β 0,hA 0⟩
    by_cases hl:j=m+1
    · rw [hl,hRL]
      exact actual_scaled_contour_QC ha'0 1 (hA 0)
    have hjm:j-1<m:=by omega
    have he:(j-1)+1=j:=by omega
    rw [←he,hRi ⟨j-1,hjm⟩]
    exact actual_scaled_contour_QC ha'0 _ (hA _)
  let b:ℕ→NoWanderingDomains.BeltramiCoeff:=fun j=>if hj:j≤m+1 then Classical.choose (hQC j hj) else β 0
  have hb(j:ℕ)(hj:j≤m+1):NoWanderingDomains.IsQCAnalytic ((R j).F:ℂ→ℂ) (b j):=by
    rw [show b j=Classical.choose (hQC j hj) from dif_pos hj]
    exact Classical.choose_spec (hQC j hj)
  refine ⟨C,bC,D,e,b,hC,hV,hLin,hb,?_,?_,?_,?_,?_,?_,?_⟩
  · change (R 0).angle=θ 0
    rw [hR0,hAngle]
  · change (R (m+1)).angle=θ 0+1
    rw [hRL]
    change (A 0).angle+(1:ℤ)=θ 0+1
    simp [hAngle]
  · intro i
    change (R (i.val+1)).angle=θ (e i).succ
    rw [hRi]
    change (A (e i).succ).angle+(0:ℤ)=θ (e i).succ
    simp [hAngle]
  · change (R 0).shift=0
    rw [hR0,hShift]
  · change (R (m+1)).shift=1
    rw [hRL]
    change (A 0).shift+1=1
    rw [hShift,zero_add]
  · change (R (m+1)).L=(R 0).L
    rw [hRL,hR0] <;> rfl
  · intro j hj t ht
    change t≤(R j).T at ht
    change realRayTime d hd a (phaseAngle (R j).angle) n t∈ball x C.R
    by_cases h:j=0
    · rw [h,hR0] at ht ⊢
      exact hALow 0 t ht
    by_cases hl:j=m+1
    · rw [hl,hRL] at ht ⊢
      change t≤(A 0).T at ht
      change realRayTime d hd a (phaseAngle ((A 0).angle+(1:ℤ))) n t∈ball x C.R
      rw [phaseAngle_add_int]
      exact hALow 0 t ht
    have hjm:j-1<m:=by omega
    have he:(j-1)+1=j:=by omega
    rw [←he,hRi ⟨j-1,hjm⟩] at ht ⊢
    change t≤(A (e ⟨j-1,hjm⟩).succ).T at ht
    change realRayTime d hd a (phaseAngle ((A (e ⟨j-1,hjm⟩).succ).angle+(0:ℤ))) n t∈ball x C.R
    rw [phaseAngle_add_int]
    exact hALow _ _ ht

end GeneralMultibrot.ActualAKLSContactFanBuild
