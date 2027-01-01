/- Actual initial scale for every normalized based disk of a named
physical satellite Frame. Includes the full-return inverse and all
critical prefix marks, with fixed-degree uniform constants. -/
module
public import GeneralMultibrot.UnboundedBufferedScaleRotation
public import GeneralMultibrot.UnboundedMovingActualMoved
public import GeneralMultibrot.UnboundedActualNamedFrameInjectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree Univ)
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualFrameContactPeriod GeneralMultibrot.UnboundedActualFrameReturnPhysical
open GeneralMultibrot.UnboundedActualCenterReturnDerivative GeneralMultibrot.UnboundedActualNamedFrameInjectivity
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedActualCenterArmOrderFrame
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedBufferedScaleRotation
namespace GeneralMultibrot.UnboundedActualCenterScale
variable [Deg:CuspDegree]
set_option maxHeartbeats 1500000

lemma frame_contact_base_sep {C:ℝ}(F:Frame C)(E:ExteriorData Deg.d)
    (hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c){c r b:ℂ}
    (hc:IsCenter Deg.d c F.n)(hr:r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hb:ExactPeriodicPoint Deg.d r b F.nm)(hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d r b F.nm) F.k)
    (hContacts:∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)):
    ∀i j:ℤ,¬(F.nm:ℤ)∣j-i → F.P i 0≠F.P j 0:=by
  have hContact:(phaseContacts Deg.d c F.n 0).Nonempty:=⟨F.P 0 0,by simpa [idx] using hContacts 0⟩
  obtain ⟨q,g,hq,_,hgD,_,hQ,_⟩:=actual_center_contact_classification Deg.hd hc hContact
  have hq0:F.P 0 0=q:=by
    have hh:=hContacts 0
    rw [show idx F.n 0=0 by simp[idx],hQ,orbitPoint_zero] at hh
    exact mem_singleton_iff.1 hh
  have hPeriod:=actual_named_frame_contact_period F E hE hc hr hb hPrim hContacts
  have hg:g=F.nm:=hq.2.symm.trans (hq0 ▸ hPeriod 0).2
  subst g
  have hRepr:∀i,F.P i 0=orbitPoint Deg.d c q (idx F.nm i):=by
    intro i
    have hh:=hContacts i
    rw [hQ] at hh
    rw [mem_singleton_iff.1 hh,orbitPoint_mod_period hq.periodic,idx_mod_of_dvd F.nm_pos F.n_pos hgD]
  intro i j hij he
  rw [hRepr,hRepr] at he
  have hi:=idx_lt F.nm_pos i
  have hj:=idx_lt F.nm_pos j
  have hInj:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter Deg.d c) (x:=q)
  rw [hq.2] at hInj
  exact (idx_ne F.nm_pos hij) (hInj hj hi he.symm)

theorem actual_uniform_center_scale {C:ℝ}(hC:1≤C):
    ∃ A:ℝ,∃ k₀:ℕ,1≤A∧
    ∀(F:Frame C),k₀≤F.k→∀(E:ExteriorData Deg.d),
      (∀c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀c r b:ℂ,IsCenter Deg.d c F.n→
      r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      ExactPeriodicPoint Deg.d r b F.nm→IsPrimitiveRoot (cycleMultiplier Deg.d r b F.nm) F.k→
      (F.S:Set ℂ)=centerMarks Deg.d c→
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      ∀(G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ→CuspTuple),
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀a:ℝ,A≤a→ScaleAt Deg.d F.k F.nm c (F.S:Set ℂ) (fun i=>F.P i 0) a:=by
  obtain ⟨A,k₀,hA,hInj⟩:=actual_uniform_named_frame_injectivity hC
  obtain ⟨M,hM,hNear⟩:=actual_full_return_inverse_defect hC
  refine ⟨max A M,k₀,hM.trans (le_max_right _ _),?_⟩
  intro F hk E hE c r b hc hr hb hPrim hS hContacts G T hT hTau a ha
  have haA:A≤a:=(le_max_left _ _).trans ha
  have haM:M≤a:=(le_max_right _ _).trans ha
  have ha1:1≤a:=hM.trans haM
  have hkr:=F.k_pos
  have hR:1-a/F.k≤1:=by
    have:0≤a/F.k:=by positivity
    linarith
  have hr1:1-a/F.k≤1-1/F.k:=by
    linarith [div_le_div_of_nonneg_right ha1 hkr.le]
  have hLift:=actual_frame_full_return F G T hT hTau
  obtain ⟨_,hNM⟩:=hNear F c hLift
  obtain ⟨hI,hD⟩:=hInj F hk E hE c r b hc hr hb hPrim hS hContacts G T hT hTau a haA
  have hSep:=frame_contact_base_sep F E hE hc hr hb hPrim hContacts
  intro P _ hP
  have hRot:∀i:ℤ,InjOn (P i) (ball 0 (1-a/F.k))∧
      P i '' ball 0 (1-a/F.k)=F.P i '' ball 0 (1-a/F.k)∧
      ∃ J,InvLift Deg.d c (P i) (P i) F.n (1-a/F.k) J∧
      ∀u∈ball (0:ℂ) (1-a/F.k),‖J u-u‖≤a/F.k:=by
    intro i
    obtain ⟨hi,hEq,J,hJd,hJm,hJ0,hJe,hJn⟩:=actual_buffered_scale_rotation
      (F.P_univ i) (hP i).univ (hP i).zero.symm hR
      ((hI i).mono fun u hu=>(mem_ball_zero_iff.1 hu).le)
      ((F.I_diff i F.n).mono (ball_subset_ball hR))
      ((F.I_maps i F.n).mono_left (ball_subset_ball hR))
      (F.I_zero i F.n) (fun u hu=>hLift i u (ball_subset_ball hR hu))
      (fun u hu=>(hNM i u ((mem_ball_zero_iff.1 hu).le.trans hr1)).trans
        (div_le_div_of_nonneg_right haM hkr.le))
    exact ⟨hi,hEq,J,⟨hJd,hJm,hJ0,hJe⟩,hJn⟩
  refine ⟨fun i=>(hRot i).1,?_ ,?_ ,fun i=>(hRot i).2.2⟩
  · intro i j hij
    rw [(hRot i).2.1,(hRot j).2.1]
    exact (hD i j (hSep i j hij)).mono
      (image_mono fun u hu=>(mem_ball_zero_iff.1 hu).le)
      (image_mono fun u hu=>(mem_ball_zero_iff.1 hu).le)
  · intro i u hu l hl hln hEq
    have hp: P i u∈(F.S:Set ℂ)ᶜ:=(hP i).maps u (ball_subset_ball hR hu)
    apply hp
    rw [hEq,hS]
    exact ⟨l,rfl⟩

end GeneralMultibrot.UnboundedActualCenterScale
