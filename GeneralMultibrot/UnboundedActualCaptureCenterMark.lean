/- Actual old periodic mark is shifted to the prescribed physical
Frame contact P₁(0). The analytic multiplier log is preserved exactly.
This removes any arbitrary equality of independently chosen marks. -/
module
public import GeneralMultibrot.UnboundedMovingCenterStart
public import GeneralMultibrot.UnboundedMovingMarkedLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingCenterStart GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedActualDiskParentContact GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualFrameContactPeriod GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.UnboundedActualCenterScale
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterArmOrderFrame
namespace GeneralMultibrot.UnboundedActualCaptureCenterMark
set_option maxHeartbeats 1500000

lemma MarkLog.shift {d p k:ℕ}{e C:ℝ}{ζ:ℂ}{Ψ Z B:ℂ  →  ℂ}
    (h:MarkLog d p k e C ζ Ψ Z B)(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(j:ℕ):
    MarkLog d p k e C ζ Ψ Z (fun μ=>orbitPoint d (Ψ μ) (B μ) j):=by
  refine ⟨h.hol,?_,h.bound,h.root,h.der,h.inactive,?_,?_,h.pos⟩
  · exact (moving_marked_orbit_holo hΨ.differentiableOn h.mark_hol.differentiableOn j).analyticOnNhd isOpen_ball
  · exact fun μ hμ=>exact_periodic_shift (h.period μ hμ) j
  · intro μ hμ
    exact (cycleMultiplier_periodic_shift (h.period μ hμ).periodic j).trans (h.multiplier μ hμ)

variable [Deg:CuspDegree]
theorem actual_align_frame_old_mark {C:ℝ}(F:Frame C)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {c r z₀:ℂ}(hc:IsCenter Deg.d c (F.nm*F.k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hz:ExactPeriodicPoint Deg.d r z₀ F.nm)(hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d r z₀ F.nm) F.k)
    (hContact:∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))
    (AC:HyperbolicMultiplierChart Deg.d (F.nm*F.k) c){FC Ψ Z B:ℂ  →  ℂ}
    (hCenter:AC.ψ 0=c)(hFC:ContinuousOn FC (closedBall (0:ℂ) 1))(hEq:EqOn FC AC.ψ (ball 0 1))
    (hInj:InjOn FC (closedBall 0 1))(hFC1:FC 1=r)
    (hΨEq:EqOn Ψ AC.ψ (ball 0 1)){e C':ℝ}{ζ:ℂ}(he:0<e)(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))
    (hLog:MarkLog Deg.d F.nm F.k e C' ζ Ψ Z B)(hB1:B 1=z₀):
    ∃ B':ℂ  →  ℂ,MarkLog Deg.d F.nm F.k e C' ζ Ψ Z B'∧
      (∀i,contactLabels Deg.d F.nm c (B' 0) i=F.P (i+1) 0)∧B' 0=F.P 1 0:=by
  have hN:F.n=F.nm*F.k:=Nat.mul_comm _ _
  have hcF:IsCenter Deg.d c F.n:=hN.symm ▸ hc
  have h0:Ψ 0=c:=(hΨEq (mem_ball_self one_pos)).trans hCenter
  have hCon0:(phaseContacts Deg.d c F.n 0).Nonempty:=⟨F.P 0 0,by simpa [idx] using hContact 0⟩
  have hCon0':(phaseContacts Deg.d c (F.nm*F.k) 0).Nonempty:=hN ▸ hCon0
  have hsub:ball (0:ℂ) 1⊆ball 0 (1+e):=ball_subset_ball (by linarith)
  have hBc:ContinuousAt B 1:=(hLog.mark_hol 1 (mem_ball_zero_iff.2 (by rw [norm_one];linarith))).continuousAt
  have hLimit:Tendsto B (𝓝[ball (0:ℂ) 1] 1) (𝓝 (orbitPoint Deg.d r z₀ 0)):=by
    rw [orbitPoint_zero,←hB1];exact hBc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨j,hj,hBcon⟩:=actual_parent_disk_starts_contact Deg.hd F.two_le E hE hc hCon0' hr hz hPrim AC hFC hEq hInj hFC1
    (hLog.mark_hol.continuousOn.mono hsub) (fun w hw=>hΨEq hw ▸ hLog.period w (hsub hw)) hLimit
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
  have hB0:B 0=orbitPoint Deg.d c q j:=by rw [←hN,hQ] at hBcon;exact mem_singleton_iff.1 hBcon
  let ℓ:ℕ:=((1%F.nm+F.nm)-(j%F.nm))%F.nm
  have hℓ:(ℓ+j)%F.nm=1%F.nm:=by
    dsimp [ℓ]
    have h1:=Nat.mod_lt 1 F.nm_pos
    have h2:=Nat.mod_lt j F.nm_pos
    have he:1%F.nm+F.nm-j%F.nm+j%F.nm=1%F.nm+F.nm:=by omega
    calc
      ((1%F.nm+F.nm-j%F.nm)%F.nm+j)%F.nm=(1%F.nm+F.nm-j%F.nm+j)%F.nm:=Nat.mod_add_mod _ _ _
      _=(1%F.nm+F.nm-j%F.nm+j%F.nm)%F.nm:=(Nat.add_mod_mod _ _ _).symm
      _=(1%F.nm+F.nm)%F.nm:=by rw [he]
      _=1%F.nm:=by simp [Nat.add_mod]
  let B':ℂ  →  ℂ:=fun μ=>orbitPoint Deg.d (Ψ μ) (B μ) ℓ
  have hB'0:B' 0=F.P 1 0:=by
    change orbitPoint Deg.d (Ψ 0) (B 0) ℓ=F.P 1 0
    rw [h0,hB0,←orbitPoint_add,hF,orbitPoint_mod_period hq.periodic (ℓ+j),hℓ]
    rfl
  have hB'q:B' 0=orbitPoint Deg.d c q (idx F.nm 1):=hB'0.trans (hF 1)
  refine ⟨B',MarkLog.shift hLog hΨ ℓ,fun i=>?_,hB'0⟩
  unfold contactLabels
  rw [hB'q,hF,←orbitPoint_add,orbitPoint_mod_period hq.periodic]
  have hidx:idx F.nm (i+1)=(idx F.nm i+1)%F.nm:=idx_add_nat F.nm_pos i 1
  rw [hidx,show idx F.nm 1=1%F.nm by exact_mod_cast idx_cast F.nm_pos (1:ℤ),Nat.add_mod_mod]

/-- At the aligned center choose exactly the Frame covers used in the
same-pair physical seed, not an arbitrary rotation of their coordinates. -/
theorem actual_aligned_frame_based_family {C:ℝ}(F:Frame C){c:ℂ}
    (hc:IsCenter Deg.d c (F.nm*F.k))(hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    {b:ℂ}(hAlign:∀i,contactLabels Deg.d F.nm c b i=F.P (i+1) 0):
    (∀i:ℤ,F.P ((i+F.nm)+1)=F.P (i+1))∧
      ∀i:ℤ,Based (cycleSet Deg.d (F.nm*F.k) c 0)ᶜ (contactLabels Deg.d F.nm c b i) (F.P (i+1)):=by
  refine ⟨fun i=>?_ ,?_⟩
  · rw [show i+(F.nm:ℤ)+1=i+1+F.nm by ring,F.P_per]
  · intro i
    rw [cycleSet_centerMarks hc,←hS,hAlign]
    exact ⟨F.P_univ (i+1),rfl⟩

/-- The established center scale is invariant under the genuine
physical Frame shift to the prescribed first contact. -/
theorem actual_uniform_aligned_center_scale {C:ℝ}(hC:1≤C):
    ∃A:ℝ,∃k₀:ℕ,1≤A∧∀F:Frame C,k₀≤F.k → ∀E:ExteriorData Deg.d,(∀c,E.chart c=parameterPhi Deg.d Deg.hd c) → 
      ∀c r z₀:ℂ,IsCenter Deg.d c (F.nm*F.k) → (r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → 
      ExactPeriodicPoint Deg.d r z₀ F.nm → IsPrimitiveRoot (cycleMultiplier Deg.d r z₀ F.nm) F.k → 
      (F.S:Set ℂ)=centerMarks Deg.d c → (∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)) → 
      ∀(G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ → CuspTuple),
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)) → 
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) → 
      ∀b:ℂ,(∀i,contactLabels Deg.d F.nm c b i=F.P (i+1) 0) → 
      ScaleAt Deg.d F.k F.nm c (cycleSet Deg.d (F.nm*F.k) c 0) (contactLabels Deg.d F.nm c b) A:=by
  obtain ⟨A,k₀,hA,hScale⟩:=actual_uniform_center_scale (Deg:=Deg) hC
  refine ⟨A,k₀,hA,?_⟩
  intro F hk E hE c r z₀ hc hr hz hPrim hS hContact G T hT hTau b hAlign
  have hcF:IsCenter Deg.d c F.n:=by change IsCenter Deg.d c (F.k*F.nm);rwa [Nat.mul_comm]
  have hSc:=hScale F hk E hE c r z₀ hcF hr hz hPrim hS hContact G T hT hTau A le_rfl
  have he:contactLabels Deg.d F.nm c b=fun i=>F.P (i+1) 0:=funext hAlign
  rw [he,cycleSet_centerMarks hc,←hS]
  exact scale_shift hSc 1

end GeneralMultibrot.UnboundedActualCaptureCenterMark
