/-
Private general-degree Multibrot. Complete actual Phase A induction
step. All physical raw marks are constructed from the genuine next
satellite little return and its actual divider, then the verified
global finite refinement is reindexed as the next CellSystem.
-/
module
public import GeneralMultibrot.ActualPhaseAStateStep
public import GeneralMultibrot.ActualPhaseAReindexExactAnchor
public import GeneralMultibrot.ActualPhaseAReindex
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAReindex GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStateStep
set_option maxHeartbeats 3000000

/-- The next true satellite little return and its actual dividing
orbit yield the complete next marked-cell system. The exact degree-d
raw records, global characteristic mark and all incidence data are
constructed, rather than independently assumed. -/
theorem actual_phaseA_state_step_exact {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a b:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c b p)
    {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    (O:ReturnGeom Lold) (N:ReturnGeom Lnew) (S:CellSystem hd c H Lold X)
    (hSub:littleFill Lnew⊆littleFill Lold) (hb:b∈littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) Lold J V0) (hChildImg:J '' littleFill Lnew=littleFill Lc)
    {θ θ':ℝ} (hθ:θ∈landingAngles d hd c b) (hθ':θ'∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle θ')
    (hθP:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hθM:∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→p*q≤k) :
    ∃ y:ℂ,ExactPeriodicPoint d c y p∧
      ∃C:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)),C.y=y := by
  classical
  let f:=criticalIter d c
  have hp:=hPer.1
  have hRep:=hc.2.1 _ _ hPer.periodic
  obtain ⟨k,hk,A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hy,hcS,hAvoid,hRaw⟩:=
    actual_repelling_infinite_satellite_raw_strips hd hq hc hPer hRep Lnew
      N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hb hθ hθ' hNe hθP hθM
  let y:=orbitPoint d c b k
  have hyPer:ExactPeriodicPoint d c y p:=exact_periodic_shift hPer k
  have hGap:NextGap (landingAngles d hd c y) A B:=by
    refine ⟨hA,hB,hAB,hB1.le,?_⟩
    intro s hs
    exact (hAvoid 0 s hs).1
  have hAvoid':∀k:ℕ,∀s∈landingAngles d hd c (orbitPoint d c y k),
      Disjoint (actualClosedRay hd c s (orbitPoint d c y k)) (inside hd c y A B):=
    fun k s hs=>(hAvoid k s hs).2
  have hRaw'(t:ℕ)(ht:t<q*p):
      ∃ M:MarkedStrip hd c (q*p-t) y A B H (f^[t+1] '' littleFill Lnew) (rawSource hd c y A B H (q*p) t),
        ∃ r:Fin d,M.x r=f^[t] y:=by
    have ht':t<p*q:=by simpa only [Nat.mul_comm q p] using ht
    have h:=hRaw H hH t ht'
    rw [Nat.mul_comm q p]
    exact h
  have hMul:p≤q*p:=by simpa using Nat.mul_le_mul_right p (show 1≤q by omega)
  have hIdx(i:Fin p)(j:Fin q):j.val*p+i.val<q*p:=by
    calc
      j.val*p+i.val<(j.val+1)*p:=by rw [Nat.add_mul,one_mul];have he:=i.isLt;omega
      _≤q*p:=Nat.mul_le_mul_right _ j.isLt
  have hF:∀i:Fin p,∀j:Fin q,
      ∃ M:MarkedStrip hd c (q*p-(j.val*p+i.val)) y A B H (f^[j.val*p+i.val+1] '' littleFill Lnew)
        (rawSource hd c y A B H (q*p) (j.val*p+i.val)),∃r:Fin d,M.x r=f^[j.val*p+i.val] y:=
    fun i j=>hRaw' _ (hIdx i j)
  choose M r hR using hF
  have hF0:∀i:Fin p,∃ M:MarkedStrip hd c (q*p-i.val) y A B H (f^[i.val+1] '' littleFill Lnew)
      (rawSource hd c y A B H (q*p) i.val),∃r:Fin d,M.x r=f^[i.val] y:=fun i=>hRaw' _ (i.isLt.trans_le hMul)
  choose M0 r0 hR0 using hF0
  have hFL:=hRaw' (p-1) ((show p-1<p by omega).trans_le hMul)
  rw [show p-1+1=p by omega] at hFL
  obtain ⟨Mlast,rlast,hRlast⟩:=hFL
  obtain ⟨hExclude,hFin,hPeriod,hMap,z,hDis,hCov,hLatest,hAll⟩:=
    actual_nested_phaseA_refines hd hq hc hyPer hH Lold Lnew Lc O N S hSub hy T hChildImg
      hGap hB1 hAP hBP hAM hcS hAvoid' M r hR M0 r0 hR0 Mlast rlast hRlast
  let Y:=X∪range (fun i:Fin p=>f^[i.val] y)
  have hμy:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hyPer.periodic)).ne')
  have hDiv:∀x∈Y,∃C D:ℝ,C∈landingAngles d hd c x∧D∈landingAngles d hd c x∧phaseAngle C≠phaseAngle D:=by
    intro x hx
    rcases hx with hx|hx
    · exact S.oldDividing x hx
    · obtain ⟨i,rfl⟩:=hx
      have hL:=phase_lands_iterate hd hc.1 hA i.val
      have hR':=phase_lands_iterate hd hc.1 hB i.val
      refine ⟨(d:ℝ)^i.val*A,(d:ℝ)^i.val*B,hL,hR',?_⟩
      intro he
      have e:phaseAngle A^(d^i.val)=phaseAngle B^(d^i.val):=by
        simpa only [show (d:ℝ)^i.val=(↑(d^i.val:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow] using he
      exact phaseAngle_ne_of_strict_turn hAB hB1 (landing_power_injective hd (globalChart d hd) hc.1
        (periodic_orbit_nonzero_multiplier hd hyPer.periodic hμy i.val) (norm_phaseAngle A) (norm_phaseAngle B) hA hB e)
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hFull:∀x∈Y,f^[p*q] x=x∧∀C∈landingAngles d hd c x,(phaseAngle C)^(d^(p*q))=phaseAngle C:=by
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨hxFix,hxP⟩:=S.oldFullReturn x hx
      refine ⟨by rw [iterate_mul];exact Function.iterate_fixed hxFix q,?_⟩
      intro C hC
      let g:ℂ→ℂ:=fun u=>u^d
      have hCp:g^[p] (phaseAngle C)=phaseAngle C:=by rw [show g^[p] (phaseAngle C)=(phaseAngle C)^(d^p) from iterate_phase_power d p _];exact hxP C hC
      calc
        (phaseAngle C)^(d^(p*q))=g^[p*q] (phaseAngle C):=(iterate_phase_power d (p*q) _).symm
        _=phaseAngle C:=by rw [iterate_mul];exact Function.iterate_fixed hCp q
    · obtain ⟨i,rfl⟩:=hx
      refine ⟨by rw [iterate_mul];exact Function.iterate_fixed (hyPer.periodic.iterate i.val).2 q,?_⟩
      intro C hC
      exact (actual_orbit_angle_exact_period hd hc.1 hyPer hμy hpq hA hAP hAM i.val hC).1
  have hOuter:∀(i:Fin p)(j:Fin q) x,x∈Y∩frontier (cell d hd c Y H (z i j))→x≠f^[i.val] y→
      ∃n>0,n<p*q∧n∣p*q∧f^[n] x=x∧∀C∈landingAngles d hd c x,(phaseAngle C)^(d^n)=phaseAngle C:=by
    intro i j x hx hNe
    rcases hx.1 with hxOld|hxNew
    · exact ⟨p,hp,by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp,
        dvd_mul_right p q,(S.oldFullReturn x hxOld).1,(S.oldFullReturn x hxOld).2⟩
    · exact (hNe (hLatest i j x hxNew (frontier_subset_closure hx.2))).elim
  exact ⟨y,hyPer,actual_next_cell_system_of_refinement_exact hd hq hc hyPer Lnew N hy hGap hB1 hAP hAM hcS M r hR
    hExclude hFin hPeriod hMap hDiv hFull z hDis hCov hOuter hAll⟩

end GeneralMultibrot.ActualPhaseAStateStep
