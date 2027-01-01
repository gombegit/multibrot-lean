/- True last-satellite contact group: all q actual child phases at
one periodic translate of the older contact are assigned to genuine
distinct angular gaps. A common exact new-period marked point gives
one noncontact ray in each phase; the fully calibrated common fan
sews the physical QC contact germ. -/
module
public import GeneralMultibrot.ActualAKLSCyclePhaseGerms
public import GeneralMultibrot.ActualAKLSActualBandFamily
public import GeneralMultibrot.ActualSatelliteChildGapAssignment
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualAKLSPairedContactFansRepelling
public import GeneralMultibrot.ActualParentCharacteristicGapTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualParentCharacteristicGapTransfer
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualSatelliteChildGapAssignment GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSActualBandFamily
open GeneralMultibrot.ActualAKLSPairedContactFans GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSContactCoordinateBuild
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualFiniteCutRationalLamination
namespace GeneralMultibrot.ActualAKLSSatelliteContactGroup
set_option maxHeartbeats 6500000

def groupIndex {p q:ℕ}(r:Fin p)(j:Fin q):Fin (p*q):=
  ⟨r.val+p*j.val,by have := r.isLt;have := j.isLt;nlinarith⟩

theorem actual_satellite_contact_group {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y z w:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Az:TrackedReturn d hd a (p*q))(Bz:TrackedReturn d hd b (p*q))
    {H:ℂ→ℂ}(G:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Az Bz H)
    (hxK:x∈littleFill Az.L)(hyK:y∈littleFill Bz.L)(hXY:H x=y)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hz:ExactPeriodicPoint d a z (p*q))(hw:ExactPeriodicPoint d b w (p*q))
    (hzK:z∈littleFill Az.L)(hwK:w∈littleFill Bz.L)(hZW:H z=w)
    {T:ℝ}(hZ:T∈landingAngles d hd a z)(hW:T∈landingAngles d hd b w)
    (r:Fin p):
    let X:=(criticalIter d a)^[r.val] x
    let Y:=(criticalIter d b)^[r.val] y
    ∃C:ℂ→ℂ,∃βC:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic C βC∧C X=Y∧
      (∀θ∈landingAngles d hd a X,∃s>0,∀t∈Ioo 0 s,
        C (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ) t∧
        C=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t)]
          (fun v=>globalChi d hd b (globalPhi d hd a v)))∧
      ∀j:Fin q,∃δ>0,∀v∈(((criticalIter d a)^[(groupIndex r j).val] '' littleFill Az.L)\{X})∩ball X δ,
        C=ᶠ[𝓝 v]G.J (groupIndex r j):=by
  let n:=p*q
  have hn:0<n:=Nat.mul_pos hx.1 (by omega)
  let f:=criticalIter d a
  let g:=criticalIter d b
  let X:=f^[r.val] x
  let Y:=g^[r.val] y
  let R:ℝ:=((d^r.val:ℕ):ℝ)*A
  have hR:(phaseAngle R)=(phaseAngle A)^(d^r.val):=phaseAngle_pow A _
  have hRA:R∈landingAngles d hd a X:=by
    change Tendsto (rayPt _ a (phaseAngle R)) _ _
    rw [hR];exact image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) r.val hA
  have hRB:R∈landingAngles d hd b Y:=by
    change Tendsto (rayPt _ b (phaseAngle R)) _ _
    rw [hR];exact image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) r.val hB
  have hrN:r.val<n:=by have hr:=r.isLt;dsimp [n];nlinarith
  obtain ⟨hRP,hRM⟩:=actual_exact_shifted_phase_period (d:=d) hrN.le hAP hAM
  rw [←hR] at hRP hRM
  have hXP:ExactPeriodicPoint d a X p:=exact_periodic_shift hx r.val
  have hYP:ExactPeriodicPoint d b Y p:=exact_periodic_shift hy r.val
  let U:ℝ:=((d^p:ℕ):ℝ)*R
  have hUR:phaseAngle U=(phaseAngle R)^(d^p):=phaseAngle_pow R _
  have hUL:U∈landingAngles d hd a X:=by
    change Tendsto (rayPt _ a (phaseAngle U)) _ _
    rw [hUR]
    have he:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle R) p hRA
    rw [hXP.periodic.2] at he
    exact he
  have hTwo:phaseAngle U≠phaseAngle R:=fun he=>by have hh:=hRM p hx.1 (hUR.symm.trans he);dsimp [n] at hh;have hp:=hx.1;nlinarith
  obtain ⟨D⟩:=actual_paired_full_contact_fans_of_indistinguishable hd hn ha hb hCut hRA hRB hRP ⟨U,hUL,hTwo⟩
  let K(i:Fin q):Set ℂ:=f^[(groupIndex r i).val] '' littleFill Az.L
  let K'(i:Fin q):Set ℂ:=g^[(groupIndex r i).val] '' littleFill Bz.L
  have hxPhase(i:Fin q):f^[(groupIndex r i).val] x=X:=by
    change f^[r.val+p*i.val] x=f^[r.val] x
    rw [iterate_add_apply,iterate_mul,Function.iterate_fixed hx.periodic.2]
  have hyPhase(i:Fin q):g^[(groupIndex r i).val] y=Y:=by
    change g^[r.val+p*i.val] y=g^[r.val] y
    rw [iterate_add_apply,iterate_mul,Function.iterate_fixed hy.periodic.2]
  have hXK(i:Fin q):X∈K i:=⟨x,hxK,hxPhase i⟩
  have hYK(i:Fin q):Y∈K' i:=⟨y,hyK,hyPhase i⟩
  have hNC(i:Fin q):IsCompact (K i)∧IsPreconnected (K i)∧(K i\{X}).Nonempty∧IsPreconnected (K i\{X}):=
    actual_arbitrary_little_phase_noncut hd hn (groupIndex r i).isLt ha.1 Az.L Az.hU Az.hVc Az.hVb Az.hVf Az.hSkip Az.h0 (hXK i) hRA hRP
  have hNC'(i:Fin q):IsCompact (K' i)∧IsPreconnected (K' i)∧(K' i\{Y}).Nonempty∧IsPreconnected (K' i\{Y}):=
    actual_arbitrary_little_phase_noncut hd hn (groupIndex r i).isLt hb.1 Bz.L Bz.hU Bz.hVc Bz.hVb Bz.hVf Bz.hSkip Bz.h0 (hYK i) hRB hRP
  have hGlobA:MapsTo f (filledJuliaSet d a) (filledJuliaSet d a):=fun z hz=>by rwa [←preimage_filledJuliaSet hd a] at hz
  have hGlobB:MapsTo g (filledJuliaSet d b) (filledJuliaSet d b):=fun z hz=>by rwa [←preimage_filledJuliaSet hd b] at hz
  have hKA(i:Fin q):K i⊆filledJuliaSet d a:=image_subset_iff.2 ((hGlobA.iterate _).comp (tracked_fill_subset_global hn Az))
  have hKB(i:Fin q):K' i⊆filledJuliaSet d b:=image_subset_iff.2 ((hGlobB.iterate _).comp (tracked_fill_subset_global hn Bz))
  let C₀:=f^[r.val] '' littleFill Az.L
  have hC₀:K ⟨0,by omega⟩=C₀:=by simp [K,groupIndex,C₀]
  have hShift(i:Fin q):f^[p*i.val] '' C₀=K i:=by
    dsimp [C₀,K,groupIndex]
    rw [image_image]
    congr 1
    funext z
    rw [←iterate_add_apply,add_comm]
  have hNcShift:∀i<q,IsPreconnected ((f^[p*i] '' C₀)\{X}):=by
    intro i hi
    rw [hShift ⟨i,hi⟩]
    exact (hNC _).2.2.2
  obtain ⟨LA,LB,hGap,hInj,hMat,hCover⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq ha.1 hXP
    (ha.2.1 _ _ hXP.periodic) hRA hRP hRM (K:=filledJuliaSet d a) subset_rfl (hGlobA.iterate p)
    (hC₀ ▸ (hNC ⟨0,by omega⟩).2.1)
    (hC₀ ▸ hXK ⟨0,by omega⟩)
    (hC₀ ▸ (hNC ⟨0,by omega⟩).2.2.1)
    (hC₀ ▸ hKA ⟨0,by omega⟩) hNcShift
  have hSector(i:Fin q):K i\{X}⊆gapSector hd a X (LA i) (LB i):=by
    have h:=(hMat i).2
    rw [hShift i] at h
    exact h
  have hContact(i:Fin q):G.J (groupIndex r i) X=Y:=by
    rw [←hxPhase i,G.hTransfer _ _ hxK,hXY,hyPhase i]
  have hInv(i:Fin q):MapsTo (f^[n]) (K i) (K i):=by
    rintro _ ⟨v,hv,rfl⟩
    rw [←iterate_add_apply,add_comm n,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Az.L hv)
  have hZp(i:Fin q):f^[(groupIndex r i).val] z∈K i\{X}:=by
    refine ⟨mem_image_of_mem _ hzK,?_⟩
    intro he
    have hPer:=exact_periodic_shift hz (groupIndex r i).val
    change f^[(groupIndex r i).val] z=X at he
    change ExactPeriodicPoint d a (f^[(groupIndex r i).val] z) (p*q) at hPer
    rw [he] at hPer
    have hEq:=hPer.2.symm.trans hXP.2
    have hp:=hx.1;nlinarith
  have hWp(i:Fin q):g^[(groupIndex r i).val] w∈K' i\{Y}:=by
    refine ⟨mem_image_of_mem _ hwK,?_⟩
    intro he
    have hPer:=exact_periodic_shift hw (groupIndex r i).val
    change g^[(groupIndex r i).val] w=Y at he
    change ExactPeriodicPoint d b (g^[(groupIndex r i).val] w) (p*q) at hPer
    rw [he] at hPer
    have hEq:=hPer.2.symm.trans hYP.2
    have hp:=hy.1;nlinarith
  let P(i:Fin q):MarkedPhaseInput d hd a b X Y n:=
    { K:=K i,K':=K' i,H:=G.J (groupIndex r i),βH:=G.β (groupIndex r i),
      hK:=(hNC i).1,hKa:=hKA i,hKb:=hKB i,hx:=hXK i,hy:=hYK i,
      hConn:=(hNC i).2.2.2,hConn':=(hNC' i).2.2.2,hFull':=(hNC' i).2.1,
      hInv:=hInv i,hQC:=G.hJ _,hHy:=hContact i,hHK:=G.hImg _,hConj:=
        Filter.eventually_of_mem ((G.hU _).1.mem_nhds ((G.hU _).2 (hXK i))) (G.hRet _),
      A:=LA i,B:=LB i,hGap:=(hGap i).1,hB1:=(hGap i).2,hSector:=hSector i,
      z:=f^[(groupIndex r i).val] z,w:=g^[(groupIndex r i).val] w,hZ:=hZp i,hW:=hWp i,
      u:=(phaseAngle T)^(d^(groupIndex r i).val),hu:=by simp [norm_phaseAngle],
      hMarkA:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle T) (groupIndex r i).val hZ,
      hMarkB:=image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle T) (groupIndex r i).val hW }
  obtain ⟨C,bC,hC,hCY,hRay,hCanon,hRec⟩:=actual_marked_phase_band_family hn ha.1 hb.1 D P hInj
  refine ⟨C,bC,hC,hCY,?_,hRec⟩
  intro θ hθ
  obtain ⟨k,hk₀,hk₁⟩:=normalize_angle_interval R θ
  obtain ⟨j,hj,hjEq⟩:=D.hACover _ ⟨landingAngles_add_int hθ k,hk₀,hk₁⟩
  have hPhase:phaseAngle (D.Da.R j).angle=phaseAngle θ:=by rw [hjEq,phaseAngle_add_int]
  have hPhase':phaseAngle (D.Db.R j).angle=phaseAngle θ:=by rw [←D.hLabels j hj.le,hPhase]
  obtain ⟨Ta,hTa⟩:=hRay j hj.le
  obtain ⟨Tb,hTb⟩:=hCanon j hj.le
  let M:=min Ta Tb
  let h:=Real.exp (M*Real.log ((d:ℝ)^n))
  have hLog:0<Real.log ((d:ℝ)^n):=Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne')
  refine ⟨h,Real.exp_pos _,?_⟩
  intro t ht
  let s:=Real.log t/Real.log ((d:ℝ)^n)
  have hs:s<M:=(div_lt_iff₀ hLog).2 ((Real.log_lt_iff_lt_exp ht.1).2 ht.2)
  have he:Real.exp (s*Real.log ((d:ℝ)^n))=t:=by dsimp [s];rw [div_mul_cancel₀ _ hLog.ne',Real.exp_log ht.1]
  have hAeq:realRayTime d hd a (phaseAngle (D.Da.R j).angle) n s=rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t:=by rw [hPhase];unfold realRayTime ActualAKLSPeriodicRaySeedPullback.actualRay;rw [he]
  have hBeq:realRayTime d hd b (phaseAngle (D.Db.R j).angle) n s=rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ) t:=by rw [hPhase'];unfold realRayTime ActualAKLSPeriodicRaySeedPullback.actualRay;rw [he]
  have h₁:=hTa s (hs.le.trans (min_le_left _ _))
  have h₂:=hTb s (hs.le.trans (min_le_right _ _))
  rw [hAeq,hBeq] at h₁
  rw [hAeq] at h₂
  exact ⟨h₁,h₂⟩

end GeneralMultibrot.ActualAKLSSatelliteContactGroup
