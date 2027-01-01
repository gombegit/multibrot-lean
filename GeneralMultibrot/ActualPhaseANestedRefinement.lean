/-
Private general-degree Multibrot. Actual global simultaneous Phase A
refinement of every old marked cell by a genuine nested satellite
return. Local inverse and old-mark hypotheses are discharged by the
actual normalized charts, and global old/new star exclusion is
propagated by the genuine nested characteristic sectors.
-/
module
public import GeneralMultibrot.ActualPhaseARelativeAttachment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualPhaseARefinementFromCritical GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSatelliteOlderMarkExclusion GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseANestedRefinement
set_option maxHeartbeats 3600000

/-- The residual raw full source, with genuinely specified sample. -/
def rawSource {d:ℕ} (hd:2≤d) (c y:ℂ) (A B H:ℝ) (N t:ℕ) : Set ℂ :=
  connectedComponentIn (((criticalIter d c)^[N-t]) ⁻¹' sectorBelow hd c A B H y) ((criticalIter d c)^[t+1] 0)

/-- Actual old marked-cell system. Its finite-dimensional geometric
fields are the conclusions of the verified base and refinement
theorems; the raw marked strips are actual physical records. -/
structure CellSystem {d p:ℕ} (hd:2≤d) (c:ℂ) (H:ℝ)
    (L:LittleReturn d c p) (X:Set ℂ) where
  y:ℂ
  A:ℝ
  B:ℝ
  oldPeriod:ℕ
  per:ExactPeriodicPoint d c y oldPeriod
  smaller:oldPeriod<p
  returnFix:(criticalIter d c)^[p] y=y
  gap:NextGap (landingAngles d hd c y) A B
  gapWidth:B<A+1
  phaseFixed:(phaseAngle A)^(d^p)=phaseAngle A
  phaseMinimal:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k
  valueIn:c∈inside hd c y A B
  oldFinite:X.Finite
  oldPeriods:∀x∈X,∃n<p,ExactPeriodicPoint d c x n
  oldMap:MapsTo (criticalIter d c) X X
  oldDividing:∀x∈X,∃A B:ℝ,A∈landingAngles d hd c x∧B∈landingAngles d hd c x∧phaseAngle A≠phaseAngle B
  oldFullReturn:∀x∈X,(criticalIter d c)^[p] x=x∧
    ∀A∈landingAngles d hd c x,(phaseAngle A)^(d^p)=phaseAngle A
  exclude:Disjoint (oldCuts d hd c X) (inside hd c y A B)
  W:Fin p→Set ℂ
  m:Fin p→ℕ
  mExact:∀i:Fin p,m i=p-i.val
  WExact:∀i:Fin p,W i=rawSource hd c y A B H p i.val
  marks:∀i:Fin p,MarkedStrip hd c (m i) y A B H ((criticalIter d c)^[i.val+1] '' littleFill L) (W i)
  reserved:Fin p→Fin d
  reserve:∀i,(marks i).x (reserved i)=(criticalIter d c)^[i.val] y
  fullFiber:∀i,range (marks i).x={z|z∈((criticalIter d c)^[i.val+1] '' littleFill L)∧
      (criticalIter d c)^[p] z=(criticalIter d c)^[i.val] y}
  sample:Fin p→ℂ
  sampleFree:∀i,sample i∉truncatedCuts d hd c X H
  outerFullReturn:∀i:Fin p,∀x∈X∩frontier (cell d hd c X H (sample i)),
    x≠(criticalIter d c)^[i.val] y→∃n>0,n<p∧n∣p∧(criticalIter d c)^[n] x=x∧
      ∀A∈landingAngles d hd c x,(phaseAngle A)^(d^n)=phaseAngle A
  cellMark:∀i,CellMark (marks i) X (cell d hd c X H (sample i))
  capture:∀i:Fin p,((criticalIter d c)^[i.val+1] '' littleFill L)⊆closure (cell d hd c X H (sample i))
  contact:∀i:Fin p,X∩((criticalIter d c)^[i.val+1] '' littleFill L)={(criticalIter d c)^[i.val] y}
  disjoint:Pairwise (fun i j=>Disjoint (cell d hd c X H (sample i)) (cell d hd c X H (sample j)))
  cover:(⋃i,cell d hd c X H (sample i))=(truncatedCuts d hd c X H)ᶜ
  jordan:∀i,TauCeti.IsJordanDomain (cell d hd c X H (sample i))

/-- Physical global value-pair sector identity, even when the point's
exact period is strictly less than its full marked raw return. -/
theorem global_value_raw_sector_general {d n p:ℕ} (hd:2≤d) {c y:ℂ} (hc:c∈RepellingInfinite d)
    (hp:ExactPeriodicPoint d c y p) {A B H:ℝ}
    (hGap:NextGap (landingAngles d hd c y) A B) (hB1:B<A+1) (hcS:c∈inside hd c y A B)
    {K W:Set ℂ} (M:MarkedStrip hd c n y A B H K W)
    {r:Fin d} (hr:M.x r=y) (hcK:c∈K) :
    inside hd c y (M.L r) (M.R r)=inside hd c y A B ∧ K\{y}⊆inside hd c y A B := by
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp.1
    (by simpa only [orbitPoint,iterate_zero,id_eq] using hp.periodic.2)
  have hcN:c≠y:=by
    have e:criticalOrbit d c 1=c:=by
      change (0:ℂ)^d+c=c
      rw [zero_pow (by omega),zero_add]
    rw [←e];exact hNo 1
  have hG:NextGap (landingAngles d hd c y) (M.L r) (M.R r):=
    Eq.mp (congrArg (fun z:ℂ=>NextGap (landingAngles d hd c z) (M.L r) (M.R r)) hr) (M.pair_gap r).1
  have hIn:K\{y}⊆inside hd c y (M.L r) (M.R r):=
    Eq.mp (congrArg (fun z:ℂ=>K\{z}⊆inside hd c z (M.L r) (M.R r)) hr) (M.puncture_inward r)
  have hEq:=actual_shared_adjacent_gap_sectors_equal hd hc.1 hG (M.pair_gap r).2 hGap hB1
    ⟨c,hIn ⟨hcK,hcN⟩,hcS⟩
  exact ⟨hEq,hEq ▸ hIn⟩

/-- Actual global one-refinement theorem. The true nested pair of
returns and actual shortest global mark are provided; no local
inverse-sector, old-center, or new-host incidence assumptions are
required. All raw records are the already verified actual full
source construction. -/
theorem actual_nested_phaseA_refines {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a y:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c y p)
    {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    (O:ReturnGeom Lold) (N:ReturnGeom Lnew) (S:CellSystem hd c H Lold X)
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) Lold J V0) (hChildImg:J '' littleFill Lnew=littleFill Lc)
    {A B:ℝ} (hGap:NextGap (landingAngles d hd c y) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hcS:c∈inside hd c y A B)
    (hAvoid:∀k:ℕ,∀s∈landingAngles d hd c (orbitPoint d c y k),
      Disjoint (actualClosedRay hd c s (orbitPoint d c y k)) (inside hd c y A B))
    (M:∀(i:Fin p)(j:Fin q),MarkedStrip hd c (q*p-(j.val*p+i.val)) y A B H
      ((criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew) (rawSource hd c y A B H (q*p) (j.val*p+i.val)))
    (r:Fin p→Fin q→Fin d)
    (hReserved:∀i j,(M i j).x (r i j)=(criticalIter d c)^[j.val*p+i.val] y)
    (M0:∀i:Fin p,MarkedStrip hd c (q*p-i.val) y A B H
      ((criticalIter d c)^[i.val+1] '' littleFill Lnew) (rawSource hd c y A B H (q*p) i.val))
    (r0:Fin p→Fin d) (hReserved0:∀i,(M0 i).x (r0 i)=(criticalIter d c)^[i.val] y)
    (Mlast:MarkedStrip hd c (q*p-(p-1)) y A B H
      ((criticalIter d c)^[p] '' littleFill Lnew) (rawSource hd c y A B H (q*p) (p-1)))
    (rlast:Fin d) (hReservedLast:Mlast.x rlast=(criticalIter d c)^[p-1] y) :
    let Y:=X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)
    let C:=fun (i:Fin p)(j:Fin q)=>(criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew
    Disjoint (oldCuts d hd c Y) (inside hd c y A B)∧Y.Finite∧
    (∀x∈Y,∃n<p*q,ExactPeriodicPoint d c x n)∧MapsTo (criticalIter d c) Y Y∧
    ∃ z:Fin p→Fin q→ℂ,
      let E:=fun i j=>cell d hd c Y H (z i j)
      Pairwise (fun (ij kl:Fin p×Fin q)=>Disjoint (E ij.1 ij.2) (E kl.1 kl.2))∧
      (⋃i,⋃j,E i j)=(truncatedCuts d hd c Y H)ᶜ∧
      (∀i j x,x∈range (fun k:Fin p=>(criticalIter d c)^[k.val] y)→x∈closure (E i j)→
        x=(criticalIter d c)^[i.val] y)∧
      ∀i j,TauCeti.IsJordanDomain (E i j)∧C i j⊆closure (E i j)∧
        Y∩C i j={(criticalIter d c)^[i.val] y}∧Nonempty (CellMark (M i j) Y (E i j))∧
        Nat.card ↥(Y∩frontier (E i j))≤d := by
  classical
  dsimp only
  let f:=criticalIter d c
  let b:=fun i:Fin p=>f^[i.val] y
  let β:=fun i:Fin p=>f^[i.val] S.y
  let K:=fun i:Fin p=>f^[i.val+1] '' littleFill Lold
  let C:=fun (i:Fin p)(j:Fin q)=>f^[j.val*p+i.val+1] '' littleFill Lnew
  let Y0:=range b
  let Y:=X∪Y0
  let i0:Fin p:=⟨0,hPer.1⟩
  let jcrit:Fin q:=⟨q-1,by omega⟩
  have hp:=hPer.1
  have hBper(i:Fin p):ExactPeriodicPoint d c (b i) p:=exact_periodic_shift hPer _
  have hBrep(i:Fin p):1<‖cycleMultiplier d c (b i) p‖:=hc.2.1 _ _ (hBper i).periodic
  have hOldPer(x:ℂ)(hx:x∈X):∃ n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    obtain ⟨n,hn,he⟩:=S.oldPeriods x hx
    exact ⟨n,he,hc.2.1 _ _ he.periodic⟩
  have hβK(i:Fin p):β i∈K i:=by
    have e:(S.marks i).x (S.reserved i)∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i,S.reserve i] at e
    exact e.1
  have hβFix(i:Fin p):f^[p] (β i)=β i:=by
    dsimp [β];rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,S.returnFix]
  have hβNe(i:Fin p):β i≠b i:=by
    intro he
    have hOld:ExactPeriodicPoint d c (β i) S.oldPeriod:=exact_periodic_shift S.per _
    exact (Nat.ne_of_lt S.smaller) (hOld.2.symm.trans (he.symm ▸ (hBper i).2))
  have hbX(i:Fin p):b i∉X:=by
    intro hx
    obtain ⟨n,hn,hp'⟩:=S.oldPeriods _ hx
    exact (Nat.ne_of_lt hn) (hp'.2.symm.trans (hBper i).2)
  have hKglob(i:Fin p):K i⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    have e:=littleCycle_subset_filled hp Lold (mem_littleCycle.2 ⟨0,hp,w,hw,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) e
  have hGeo(i:Fin p):=
    actual_relative_marked_children_geometry hd hq i.isLt hc hPer Lold Lnew O.Ueq O.Vconn O.Vbounded O.zero
      N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hSub hy hGap.1 hAP hAM
  have hMat(i:Fin p)(j:Fin q):C i j⊆K i∧b i∈C i j∧IsCompact (C i j)∧IsPreconnected (C i j)∧(C i j\{b i}).Nonempty:=
    (hGeo i).1 j
  have hLab:∀i:Fin p,∃ L R:Fin q→ℝ,(∀j,NextGap (landingAngles d hd c (b i)) (L j) (R j)∧R j<L j+1)∧
      Injective (fun j=>phaseAngle (L j))∧(∀θ∈landingAngles d hd c (b i),∃j,phaseAngle θ=phaseAngle (L j))∧
      (∀j,C i j\{b i}⊆inside hd c (b i) (L j) (R j)):=fun i=>(hGeo i).2.1
  choose L R hGR hInj hCov hSide using hLab
  have hAttach(i:Fin p):β i∉inside hd c (b i) ((M0 i).L (r0 i)) ((M0 i).R (r0 i))∧
    (∀j,β i∉C i j)∧(∀x:ℂ,f^[p] x=β i→∀j,x∉C i j)∧
      (∀s,InjOn (f^[p]) (K i∩outside hd c ((M i jcrit).x s) ((M i jcrit).L s) ((M i jcrit).R s))):=
    actual_phaseA_relative_attachment hd hq i.isLt hc hPer Lold Lnew Lc O N hSub hy T hChildImg
      (hβK i) (hβFix i) (hβNe i) hGap.1 hGap.2.1 hAP hBP hAM (M0 i) (M i jcrit) Mlast (hReserved0 i) hReservedLast
  have hbK(i:Fin p):b i∈K i:=(hMat i jcrit).1 (hMat i jcrit).2.1
  have hOldOut(i:Fin p)(j:Fin q):β i∉C i j:=(hAttach i).2.1 j
  have hOldAllOut(i:Fin p)(j:Fin q)(s:Fin d):(S.marks i).x s∉C i j:=by
    have e:(S.marks i).x s∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i] at e
    exact (hAttach i).2.2.1 _ e.2 j
  have hYgeo:=actual_new_mark_orbit_permutation hd hPer
  have hXglob:X⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨n,hn,hp'⟩:=S.oldPeriods z hz
    exact (actual_new_mark_orbit_permutation hd hp').2.1 ⟨⟨0,hp'.1⟩,rfl⟩
  have hYglob:Y0⊆filledJuliaSet d c:=hYgeo.2.1
  have hXYmap:∀k:ℕ,MapsTo (f^[k]) X X:=fun k=>S.oldMap.iterate k
  have hYmap:∀k:ℕ,MapsTo (f^[k]) Y0 Y0:=hYgeo.2.2.1
  have hYinj:∀k:ℕ,InjOn (f^[k]) Y0:=hYgeo.2.2.2
  have hXperiod:∀x∈Y,∃n<p*q,ExactPeriodicPoint d c x n:=by
    have hpq:p<p*q:=by
      have h:=Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp
      simpa using h
    intro z hz
    rcases hz with hz|hz
    · obtain ⟨n,hn,hp'⟩:=S.oldPeriods z hz
      exact ⟨n,hn.trans hpq,hp'⟩
    · obtain ⟨i,rfl⟩:=hz
      exact ⟨p,hpq,hBper i⟩
  have hXmapY:MapsTo f Y Y:=fun z hz=>hz.elim (fun h=>Or.inl (S.oldMap h)) (fun h=>Or.inr (by simpa only [iterate_one] using hYmap 1 h))
  have hOwn:=actual_new_mark_only_in_own_host hd hc.1 hH S.oldFinite hOldPer
    S.sampleFree hKglob S.capture S.disjoint S.cover hbK hbX
  have hReservedB:∀i j,(M i j).x (r i j)=b i:=by
    intro i j
    rw [hReserved i j]
    change f^[j.val*p+i.val] y=f^[i.val] y
    rw [Nat.add_comm,iterate_add_apply,Nat.mul_comm,iterate_mul,Function.iterate_fixed hPer.periodic.2]
  have hC0old:c∈K i0:=by
    exact ⟨0,O.zero,by
      change f 0=c
      change (0:ℂ)^d+c=c
      rw [zero_pow (by omega),zero_add]⟩
  have hC0new:c∈f^[i0.val+1] '' littleFill Lnew:=by
    exact ⟨0,N.zero,by
      change (0:ℂ)^d+c=c
      rw [zero_pow (by omega),zero_add]⟩
  have hOldGlobal:=global_value_raw_sector_general hd hc S.per S.gap S.gapWidth S.valueIn
    (S.marks i0) (by simpa [i0] using S.reserve i0) hC0old
  have hNewGlobal:=global_value_raw_sector_general hd hc hPer hGap hB1 hcS
    (M0 i0) (by simpa [i0] using hReserved0 i0) hC0new
  have hOldOutside:S.y∉inside hd c y A B:=by
    have e:β i0∉inside hd c (b i0) ((M0 i0).L (r0 i0)) ((M0 i0).R (r0 i0)):=(hAttach i0).1
    change S.y∉inside hd c y ((M0 i0).L (r0 i0)) ((M0 i0).R (r0 i0)) at e
    rwa [hNewGlobal.1] at e
  have hNewIn:y∈inside hd c S.y S.A S.B:=by
    apply hOldGlobal.2
    exact ⟨hbK i0,by exact Ne.symm (hβNe i0)⟩
  have hNest:=actual_nested_characteristic_sectors hd hc.1 S.gap.2.2.1 S.gapWidth hGap.2.2.1 hB1
    S.gap.1 S.gap.2.1 hGap.1 hGap.2.1 hNewIn hOldOutside
  have hOldAvoid:Disjoint (oldCuts d hd c X) (inside hd c y A B):=S.exclude.mono subset_rfl hNest
  have hYcut:Disjoint (oldCuts d hd c Y0) (inside hd c y A B):=by
    refine disjoint_left.2 ?_
    intro z hz hzs
    obtain ⟨x,⟨i,rfl⟩,hx⟩:=mem_iUnion₂.1 hz
    obtain ⟨u,hu,hzu⟩:=mem_iUnion₂.1 hx
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hLanding:θ∈landingAngles d hd c (orbitPoint d c y i.val):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) _ _
      rw [hθ];exact hu.2
    have hZ:z∈actualClosedRay hd c θ (orbitPoint d c y i.val):=by
      rw [ActualOldCriticalGate.closedRay_phase_eq,hθ];exact hzu
    exact disjoint_left.1 (hAvoid _ _ hLanding) hZ hzs
  have hExclude:Disjoint (oldCuts d hd c Y) (inside hd c y A B):=by
    refine disjoint_left.2 ?_
    intro z hz hzs
    obtain ⟨x,hx,hxS⟩:=mem_iUnion₂.1 hz
    exact hx.elim (fun h=>disjoint_left.1 hOldAvoid (mem_iUnion₂.2 ⟨x,h,hxS⟩) hzs)
      (fun h=>disjoint_left.1 hYcut (mem_iUnion₂.2 ⟨x,h,hxS⟩) hzs)
  have hCenterAvoid {Z:Set ℂ} (hP:∀x∈Z,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
      (hD:Disjoint (oldCuts d hd c Z) (inside hd c y A B)):Disjoint Z (inside hd c y A B):=by
    refine disjoint_left.2 ?_
    intro z hz hw
    obtain ⟨n,hn,hrep⟩:=hP z hz
    exact disjoint_left.1 hD (mem_iUnion₂.2 ⟨z,hz,star_center_mem (full_phases_finite_nonempty hd hc.1 hn hrep).2⟩) hw
  have hXavoid:=hCenterAvoid hOldPer hOldAvoid
  have hYavoid:=hCenterAvoid (Z:=Y0) (fun z hz=>by obtain ⟨i,rfl⟩:=hz;exact ⟨p,hBper i,hBrep i⟩) hYcut
  have hYnot:y∉X:=by simpa [b,i0] using hbX i0
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  have hNewContact(i:Fin p)(j:Fin q):Y∩closure (rawSource hd c y A B H (q*p) (j.val*p+i.val))={b i}:=by
    let m:=q*p-(j.val*p+i.val)
    have e:(M i j).x (r i j)∈range (M i j).x:=mem_range_self _
    rw [(M i j).boundary_fiber,hReservedB i j] at e
    exact actual_raw_source_closure_center_contact hd hc.1 hAL hBL hXglob hYglob (hXYmap m) (hYmap m)
      (hYinj m) hXavoid hYavoid hYnot (mem_range_self i) e.2 e.1
  have hyRep:=hc.2.1 _ _ hPer.periodic
  have hPhasePer(i:Fin p):(phaseAngle (L i ⟨0,by omega⟩))^(d^(p*q))=phaseAngle (L i ⟨0,by omega⟩):=
    (ActualCharacteristicSectorCore.actual_orbit_angle_exact_period hd hc.1 hPer
      (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')) (Nat.mul_pos hp (by omega))
      hGap.1 hAP hAM i.val (hGR i ⟨0,by omega⟩).1.1).1
  obtain ⟨z,hRef,hDis,hFullCov,hAll⟩:=actual_complete_finite_cell_refinement_from_critical_inverse hd hp hq hc.1 hH
    S.oldFinite hOldPer S.marks S.cellMark S.fullFiber hKglob S.capture S.contact S.disjoint S.cover S.jordan S.sampleFree
    hBper hBrep hGR hInj hCov hPhasePer M (fun _ _=>hH) (fun i j=>(hMat i j).1)
    (fun i j=>(hMat i j).2.1) hOldOut hOldAllOut (fun i j=>(hMat i j).2.2.2.1)
    (fun i j=>(hMat i j).2.2.2.2) hSide hOwn.2 r hReservedB hNewContact (fun _=>jcrit) (fun i=>(hAttach i).2.2.2)
  have hLatest(i:Fin p)(j:Fin q)(x:ℂ)(hx:x∈Y0)(hxCl:x∈closure (cell d hd c Y H (z i j))):x=b i:=by
    obtain ⟨k,rfl⟩:=hx
    by_contra he
    have hki:k≠i:=fun h=>he (congrArg b h)
    have hSub':cell d hd c Y H (z i j)⊆cell d hd c X H (S.sample i):=by
      have e:cell d hd c Y H (z i j)=cell d hd c X H (S.sample i)∩sectorBelow hd c (L i j) (R i j) H (b i):=hRef i j
      rw [e];exact inter_subset_left
    have hCl: b k∈closure (cell d hd c X H (S.sample i)):=closure_mono hSub' hxCl
    obtain ⟨w,hw⟩:=mem_closure_iff_nhds.1 hCl _ ((S.jordan k).isOpen.mem_nhds (hOwn.1 k))
    exact disjoint_left.1 (S.disjoint hki) hw.1 hw.2
  exact ⟨hExclude,S.oldFinite.union hYgeo.1,hXperiod,hXmapY,z,hDis,hFullCov,hLatest,hAll⟩

end GeneralMultibrot.ActualPhaseANestedRefinement
