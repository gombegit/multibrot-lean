/- Actual center scale for a marked moving branch, with true contact
cycle reindexing rather than an assumed equality of labels. -/
module
public import GeneralMultibrot.UnboundedActualCenterScale
public import GeneralMultibrot.UnboundedActualDiskParentContact
public import GeneralMultibrot.UnboundedMovingScaleChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCenterScale GeneralMultibrot.UnboundedActualDiskParentContact
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMovingActualConf GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualCenterArmOrderFrame GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualFrameContactPeriod GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.UnboundedMovingCenterStart
set_option maxHeartbeats 1700000

lemma scale_shift {d k p:ℕ}{c:ℂ}{W:Set ℂ}{a:ℤ→ℂ}{A:ℝ}(h:ScaleAt d k p c W a A)(j:ℤ):
    ScaleAt d k p c W (fun i=>a (i+j)) A:=by
  intro Q hQ hBQ
  let P:ℤ→ℂ→ℂ:=fun i=>Q (i-j)
  have hP:∀i,P (i+p)=P i:=by intro i;unfold P;rw [show i+(p:ℤ)-j=i-j+p by ring,hQ]
  have hBP:∀i,Based Wᶜ (a i) (P i):=by intro i;unfold P;simpa [sub_add_cancel] using hBQ (i-j)
  have hpq:∀i,P (i+j)=Q i:=fun i=>by unfold P;rw [add_sub_cancel_right]
  obtain ⟨hI,hD,hAv,hNear⟩:=h P hP hBP
  refine ⟨fun i=>hpq i ▸ hI (i+j),?_,?_,?_⟩
  · intro i l hne
    have hne':¬(p:ℤ)∣(l+j)-(i+j):=by rwa [add_sub_add_right_eq_sub]
    simpa [hpq] using hD (i+j) (l+j) hne'
  · intro i u hu l hl hln
    simpa [hpq] using hAv (i+j) u hu l hl hln
  · intro i
    obtain ⟨I,hI,hE⟩:=hNear (i+j)
    exact ⟨I,by simpa [hpq] using hI,hE⟩

lemma cycleSet_centerMarks {d n:ℕ}{c:ℂ}(hc:IsCenter d c n):cycleSet d n c 0=centerMarks d c:=by
  ext z;constructor
  · rintro ⟨i,rfl⟩;exact ⟨idx n i,rfl⟩
  · rintro ⟨i,rfl⟩
    let j:=i%n
    have hj:j<n:=Nat.mod_lt _ hc.1
    refine ⟨(j:ℤ),?_⟩
    change orbitPoint d c 0 (idx n (j:ℤ))=orbitPoint d c 0 i
    have hidx:idx n (j:ℤ)=j:=by unfold idx;rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),Int.toNat_natCast]
    rw [hidx,orbitPoint_mod_period hc.periodic i]

variable [Deg:CuspDegree]
theorem actual_moving_center_start {C:ℝ}(hC:1≤C):
    ∃ A:ℝ,∃ k₀:ℕ,1≤A∧∀F:Frame C,k₀≤F.k→∀E:ExteriorData Deg.d,(∀c,E.chart c=parameterPhi Deg.d Deg.hd c)→
    ∀c r z₀:ℂ,IsCenter Deg.d c (F.nm*F.k)→(r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))→
    ExactPeriodicPoint Deg.d r z₀ F.nm→IsPrimitiveRoot (cycleMultiplier Deg.d r z₀ F.nm) F.k→
    (F.S:Set ℂ)=centerMarks Deg.d c→(∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
    ∀(G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ→CuspTuple),
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
    ∀(AC:HyperbolicMultiplierChart Deg.d (F.nm*F.k) c)(FC Ψ B:ℂ→ℂ),
      AC.ψ 0=c→ContinuousOn FC (closedBall (0:ℂ) 1)→EqOn FC AC.ψ (ball 0 1)→InjOn FC (closedBall 0 1)→FC 1=r→
      EqOn Ψ AC.ψ (ball 0 1)→ContinuousOn B (ball 0 1)→B 1=z₀→ContinuousAt B 1→
      (∀w∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (Ψ w) (B w) F.nm)→
      ∀a:ℝ,A≤a→ScaleAt Deg.d F.k F.nm (Ψ 0) (cycleSet Deg.d (F.nm*F.k) (Ψ 0) 0) (contactLabels Deg.d F.nm (Ψ 0) (B 0)) a:=by
  obtain ⟨A,k₀,hA,hScale⟩:=actual_uniform_center_scale (Deg:=Deg) hC
  refine ⟨A,k₀,hA,?_⟩
  intro F hk E hE c r z₀ hc hr hz hPrim hS hContact G T hT hTau AC FC Ψ B hCenter hFC hEq hInj hFC1 hΨEq hB hB1 hBc hBP a ha
  have hN:F.n=F.nm*F.k:=Nat.mul_comm _ _
  have hcF:IsCenter Deg.d c F.n:=hN.symm ▸ hc
  have h0:Ψ 0=c:=(hΨEq (mem_ball_self one_pos)).trans hCenter
  have hCon0:(phaseContacts Deg.d c F.n 0).Nonempty:=⟨F.P 0 0,by simpa [idx] using hContact 0⟩
  have hCon0':(phaseContacts Deg.d c (F.nm*F.k) 0).Nonempty:=hN ▸ hCon0
  have hLimit:Tendsto B (𝓝[ball (0:ℂ) 1] 1) (𝓝 (orbitPoint Deg.d r z₀ 0)):=by rw [orbitPoint_zero,←hB1];exact hBc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨j,hj,hBcon⟩:=actual_parent_disk_starts_contact Deg.hd F.two_le E hE hc hCon0' hr hz hPrim AC hFC hEq hInj hFC1 hB
    (fun w hw=>hΨEq hw ▸ hBP w hw) hLimit
  obtain ⟨q,g,hq,_,hgD,_,hQ,_⟩:=actual_center_contact_classification Deg.hd hcF hCon0
  have hq0:F.P 0 0=q:=by
    have h:=hContact 0;rw [show idx F.n 0=0 by simp[idx],hQ,orbitPoint_zero] at h;exact mem_singleton_iff.1 h
  have hPeriod:=actual_named_frame_contact_period F E hE hcF hr hz hPrim hContact
  have hg:g=F.nm:=hq.2.symm.trans (hq0 ▸ hPeriod 0).2
  subst g
  have hF:∀i:ℤ,F.P i 0=orbitPoint Deg.d c q (idx F.nm i):=by
    intro i
    have h:=hContact i;rw [hQ] at h
    rw [mem_singleton_iff.1 h,orbitPoint_mod_period hq.periodic,idx_mod_of_dvd F.nm_pos F.n_pos hgD]
  have hB0:B 0=orbitPoint Deg.d c q j:=by
    rw [←hN,hQ] at hBcon;exact mem_singleton_iff.1 hBcon
  have hShift:contactLabels Deg.d F.nm c (B 0)=fun i=>F.P (i+(j:ℤ)) 0:=by
    funext i
    unfold contactLabels
    rw [hB0,hF,idx_add_nat F.nm_pos,←orbitPoint_add]
    rw [orbitPoint_mod_period hq.periodic (idx F.nm i+j)]
  have hs:=hScale F hk E hE c r z₀ hcF hr hz hPrim hS hContact G T hT hTau a ha
  rw [h0,cycleSet_centerMarks hc,←hS,hShift]
  exact scale_shift hs j

end GeneralMultibrot.UnboundedMovingCenterStart
