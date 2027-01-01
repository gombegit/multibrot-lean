/- Exhaust the actual landed-ray angles at a repelling contact in
one exact turn, using the real periodic anchor theorem.  The finite
fan is not indexed by an arbitrary finite subset of accesses:
its real physical labels occur exactly once in the full turn. -/
module
public import GeneralMultibrot.ActualAKLSContactFanBuild
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.ActualOldStarMarks

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactFanBuild
open GeneralMultibrot.ActualAKLSPhysicalAccessContour
namespace GeneralMultibrot.ActualAKLSFullContactFan
set_option maxHeartbeats 5000000

lemma phase_turn_injective (t:ℝ):InjOn phaseAngle (Ico t (t+1)):=by
  intro a ha b hb he
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
  have h1:(-1:ℝ)<(k:ℝ):=by linarith [ha.1,ha.2,hb.1,hb.2]
  have h2:(k:ℝ)<1:=by linarith [ha.1,ha.2,hb.1,hb.2]
  have h1':(-1:ℤ)<k:=by exact_mod_cast h1
  have h2':k<1:=by exact_mod_cast h2
  have h0:k=0:=by omega
  simpa [h0] using hk

theorem actual_full_periodic_turn_labels
    {d p n:ℕ}(hd:2≤d)(hn:0<n){a x:ℂ}(ha:a∈multibrotSet d)
    (hp:ExactPeriodicPoint d a x p)(hRep:1<‖cycleMultiplier d a x p‖)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀):
    ∃m:ℕ,∃θ:Fin (m+1)→ℝ,
      θ 0=θ₀∧(∀i,θ i∈landingAngles d hd a x∩Ico θ₀ (θ₀+1))∧
      (∀i,(phaseAngle (θ i))^(d^n)=phaseAngle (θ i))∧
      Injective (fun i=>phaseAngle (θ i))∧
      ∀t∈landingAngles d hd a x∩Ico θ₀ (θ₀+1),∃i,θ i=t:=by
  classical
  let S:=landingAngles d hd a x∩Ico θ₀ (θ₀+1)
  have hS0:θ₀∈S:=⟨hθ,le_rfl,by linarith⟩
  have hPhaseMap:MapsTo phaseAngle S (phases d hd a x):=fun t ht=>⟨norm_phaseAngle _,ht.1⟩
  have hPhaseInj:InjOn phaseAngle S:=(phase_turn_injective θ₀).mono inter_subset_right
  have hSfin:S.Finite:=Set.Finite.of_injOn hPhaseMap hPhaseInj (full_phases_finite_nonempty hd ha hp hRep).1
  let T:=S\{θ₀}
  have hTfin:T.Finite:=hSfin.subset diff_subset
  letI:Fintype T:=hTfin.fintype
  let m:=Fintype.card T
  let e:Fin m≃T:=(Fintype.equivFin T).symm
  let θ:Fin (m+1)→ℝ:=Fin.cases θ₀ (fun i=>(e i).1)
  have hθ0:θ 0=θ₀:=rfl
  have hθS(i:Fin (m+1)):θ i∈S:=by
    cases i using Fin.cases with
    | zero=>exact hS0
    | succ i=>exact (e i).2.1
  have hθI:Injective θ:=by
    intro i j he
    cases i using Fin.cases with
    | zero=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        change θ₀=(e j).1 at he
        exact False.elim ((e j).2.2 (mem_singleton_iff.2 he.symm))
    | succ i=>
      cases j using Fin.cases with
      | zero=>
        change (e i).1=θ₀ at he
        exact False.elim ((e i).2.2 (mem_singleton_iff.2 he))
      | succ j=>
        change (e i).1=(e j).1 at he
        exact congrArg Fin.succ (e.injective (Subtype.ext he))
  have hAll(i:Fin (m+1)):(phaseAngle (θ i))^(d^n)=phaseAngle (θ i):=
    periodic_anchor_forces_every_landing_phase hd ha hp
      (norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')) hn
      (norm_phaseAngle θ₀) (norm_phaseAngle (θ i)) hθ (hθS i).1 hPer
  refine ⟨m,θ,hθ0,hθS,hAll,fun i j h=>hθI (hPhaseInj (hθS i) (hθS j) h),?_⟩
  intro t ht
  by_cases h:t=θ₀
  · exact ⟨0,hθ0.trans h.symm⟩
  · let w:T:=⟨t,ht,fun he=>h (mem_singleton_iff.1 he)⟩
    refine ⟨(e.symm w).succ,?_⟩
    change (e (e.symm w)).1=t
    rw [e.apply_symm_apply]

/-- Complete actual fan for the full physical turn, starting at the
prescribed periodic reference ray. No unidentified additional ray
is omitted and no finite artificial choice of rays is required. -/
theorem actual_full_contact_fan
    {d p n:ℕ}(hd:2≤d)(hn:0<n){a x lam:ℂ}(ha:a∈multibrotSet d)
    (hp:ExactPeriodicPoint d a x p)(hRepP:1<‖cycleMultiplier d a x p‖)
    (hFx:(criticalIter d a)^[n] x=x)
    (hDer:HasDerivAt ((criticalIter d a)^[n]) lam x)(hRep:1<‖lam‖)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hx:x∈K)
    (hKn:∃y∈K,y≠x)(hKfilled:K⊆filledJuliaSet d a)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀):
    ∃m:ℕ,∃C:ContactCoordinate d hd a x n,∃bC:NoWanderingDomains.BeltramiCoeff,
      ∃D:ContactFan C (m+1),∃b:ℕ→NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic (C.ψ:ℂ→ℂ) bC∧exp C.v=lam∧
        (∀z∈ball x C.R,C.ψ ((criticalIter d a)^[n] z)=lam*C.ψ z)∧
        (∀j≤m+1,NoWanderingDomains.IsQCAnalytic ((D.R j).F:ℂ→ℂ) (b j))∧
        (D.R 0).angle=θ₀∧(D.R (m+1)).angle=θ₀+1∧
        (D.R 0).shift=0∧(D.R (m+1)).shift=1∧(D.R (m+1)).L=(D.R 0).L∧
        (∀j<m+1,(D.R j).angle∈landingAngles d hd a x∩Ico θ₀ (θ₀+1))∧
        (∀t∈landingAngles d hd a x∩Ico θ₀ (θ₀+1),∃j<m+1,(D.R j).angle=t)∧
        (∀i j,i<m+1→j<m+1→phaseAngle (D.R i).angle=phaseAngle (D.R j).angle→i=j)∧
        ∀j≤m+1,∀t≤(D.R j).T,realRayTime d hd a (phaseAngle (D.R j).angle) n t∈ball x C.R:=by
  classical
  obtain ⟨m,θ,hθ0,hθS,hAll,hInj,hCover⟩:=actual_full_periodic_turn_labels hd hn ha hp hRepP hθ hPer
  obtain ⟨C,bC,D,e,b,hC,hV,hLin,hQC,hA0,hAL,hAi,hShift0,hShiftL,hLog,hLow⟩:=
    actual_contact_fan_for_finite_periodic_accesses hd hn ha hFx hDer hRep hK hKc hx hKn hKfilled
      θ hAll (fun i=>(hθS i).1) hInj
  let f:Fin (m+1)→Fin (m+1):=Fin.cases 0 (fun i=>(e i).succ)
  have hf(i:Fin (m+1)):(D.R i.val).angle=θ (f i):=by
    cases i using Fin.cases with
    | zero=>exact hA0
    | succ i=>exact hAi i
  have hfi:Injective f:=by
    intro i j he
    cases i using Fin.cases with
    | zero=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        change (0:Fin (m+1))=(e j).succ at he
        exact False.elim (Fin.succ_ne_zero _ he.symm)
    | succ i=>
      cases j using Fin.cases with
      | zero=>
        change (e i).succ=(0:Fin (m+1)) at he
        exact False.elim (Fin.succ_ne_zero _ he)
      | succ j=>
        change (e i).succ=(e j).succ at he
        exact congrArg Fin.succ (e.injective (Fin.succ_injective _ he))
  have hfs:Surjective f:=by
    intro j
    cases j using Fin.cases with
    | zero=>exact ⟨0,rfl⟩
    | succ j=>
      refine ⟨(e.symm j).succ,?_⟩
      change (e (e.symm j)).succ=j.succ
      rw [e.apply_symm_apply]
  refine ⟨m,C,bC,D,b,hC,hV,hLin,hQC,hA0.trans hθ0,?_,hShift0,hShiftL,hLog,?_,?_,?_,hLow⟩
  · rw [hAL,hθ0]
  · intro j hj
    rw [hf ⟨j,hj⟩]
    exact hθS _
  · intro t ht
    obtain ⟨i,hi⟩:=hCover t ht
    obtain ⟨j,hj⟩:=hfs i
    exact ⟨j.val,j.isLt,(hf j).trans (hj.symm ▸ hi)⟩
  · intro i j hi hj he
    have he':phaseAngle (θ (f ⟨i,hi⟩))=phaseAngle (θ (f ⟨j,hj⟩)):=by
      rw [←hf ⟨i,hi⟩,←hf ⟨j,hj⟩]
      exact he
    exact congrArg Fin.val (hfi (hInj he'))

end GeneralMultibrot.ActualAKLSFullContactFan
