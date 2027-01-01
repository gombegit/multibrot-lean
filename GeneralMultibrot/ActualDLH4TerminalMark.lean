/-
Literal H4 terminal lower mark in the earlier physical local ring.
The full earlier lifted prefix ends at its actual physical point
y. Continue the same earlier local inverse along the beginning of
the true essential middle. Its ordinary source direction and the
canonical periodic lower mark agree under the actual cap lift, up
to one integer removed using the genuine degree-one deck. No
global boundary extension or arbitrary alternative lift.
-/
module
public import GeneralMultibrot.ActualDLH4LocalGlobalMarks
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift
public import GeneralMultibrot.CanonicalActualGapPhase
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact actual lower mark of a literal completed local access,
calibrated to the selected global proper-ideal H4 middle. -/
theorem actual_H4_terminal_mark_of_local_access
    {U X Y:Set ℂ}{N:Filter ℂ}{P f:ℂ→ℂ}{h e:ℝ}{I₀ J₀:Set ℝ}
    (hU:IsOpen U)(hX:IsCompact X)(A:RingCoordinates U X)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (H:AF Y N P h)(Es:EndTransport A.P P f A.h h)
    (β:ProperIdealPath h 0 e I₀ J₀)
    {y z:ℂ}(Γ:Path y z)(hy:y∈X)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\X)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀t∈Ipar,f (Γ.extend t)=P ((actualProperPath β).extend (r t))):
    ∃x:ℝ,Es.k x=(β.path 0).re∧
      Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)):=by
  obtain ⟨q,hq,hPhase⟩:=actual_completed_gap_start_phase A.exteriorPair hX Γ hy (fun t ht=>(hΓ t ht).2)
  obtain ⟨u,hu⟩:=RA.axisPhase_onto_sphere hq
  have hPhase':Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase u)):=hu.symm ▸ hPhase
  have hΓm:MapsTo Γ.extend Ipar (U\X):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hΓ _ ht
  obtain ⟨ζ,ζc,ζm,ζP,ζL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hU.sdiff hX.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA u Γ.continuous_extend.continuousOn hΓm hPhase'
  let α:ℝ→ℝ→ℂ:=fun _ t=>Es.T (ζ t)
  let γ:ℝ→ℝ→ℂ:=fun _ t=>(actualProperPath β).extend (r t)
  have hα:∀x:ℝ,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (Es.k u:ℂ)):=fun _=>(Es.low _).comp ζL
  have hβ:∀x:ℝ,Tendsto (γ x) (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=fun _=>
    ((actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds).comp r0
  have hP:∀x,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S h∧γ x t∈S h∧P (α x t)=P (γ x t):=by
    intro x
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hrt:=rm ht
    refine ⟨Es.m (ζm ht),by
      change (actualProperPath β).extend (r t)∈S h
      rw [Path.extend_apply _ ⟨hrt.1.le,hrt.2.le⟩];exact β.interior _ hrt,?_⟩
    change P (Es.T (ζ t))=P ((actualProperPath β).extend (r t))
    rw [Es.c _ (ζm ht),ζP _ ht,hPhys _ ht]
  obtain ⟨j,hj⟩:=actual_low_AF_real_deck H (p:=fun _=>Es.k u) (q:=fun _=>(β.path 0).re)
    continuous_const continuous_const hα hβ hP
  let x:ℝ:=u-(j:ℝ)
  have hDeck:Es.k x=Es.k u-(j:ℝ):=by
    dsimp [x]
    simpa [sub_eq_add_neg] using actual_real_return_integer_period (D:=1) (ν:=Es.k)
      (by simpa using Es.kp) u (-j)
  have he:RA.axisPhase u=RA.axisPhase x:=RA.axisPhase_fibers.mpr ⟨-j,by dsimp [x];push_cast;ring⟩
  exact ⟨x,by rw [hDeck,hj 0];ring,he ▸ hPhase'⟩

/-- Continue the literal earlier physical inverse slightly beyond
its completed prefix endpoint y, along the beginning of the actual
essential middle of the original good leaf. The resulting path
lands at y inside the actual local hole X and avoids X thereafter.
The same analytic local branch is pinned by f(y)=g(s). -/
theorem actual_H4_local_access_after_full_prefix {D U X Y:Set ℂ}
    (hD:IsOpen D)(hU:IsOpen U)(hUD:U⊆D)(hXU:X⊆U)
    {f:ℂ→ℂ}(fd:DifferentiableOn ℂ f D)(fn:∀z∈D,deriv f z≠0)
    (hXY:∀z∈X,f z∉Y)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    (hMid:∀r∈Ipar,g (s+r*(t-s))∈Y)
    {y:ℂ}(hy:y∈X)(hyEq:f y=g s):
    ∃ε:ℝ,0<ε∧ε<1∧∃z∈U\X,∃Γ:Path y z,
      (∀r∈Ioo (0:I) 1,Γ r∈U\X)∧
      (∀r∈Ipar,f (Γ.extend r)=g (s+ε*r*(t-s))):=by
  have hyD:=hUD (hXU hy)
  have hyA:=fd.analyticAt (hD.mem_nhds hyD)
  obtain ⟨χ,χA,χ0,_,_,χR⟩:=exists_local_inverse hyA hyEq hyA.differentiableAt.hasDerivAt (fn _ hyD)
  have χU:∀ᶠ w in 𝓝 (g s),χ w∈U:=χA.continuousAt (hU.mem_nhds (χ0.symm ▸ hXU hy))
  have gc:ContinuousAt g s:=(gd.differentiableAt (isOpen_Ioo.mem_nhds hs)).continuousAt
  obtain ⟨r,hr,hBall⟩:=Metric.eventually_nhds_iff_ball.mp
    (gc.eventually (χA.eventually_analyticAt.and (χU.and χR)))
  let ε:ℝ:=min (1/2) (r/(2*(t-s)))
  have hts:0<t-s:=sub_pos.mpr hst
  have hε:0<ε:=lt_min (by norm_num) (div_pos hr (by positivity))
  have hε1:ε<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hεr:ε*(t-s)<r:=by
    have h:=mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (r/(2*(t-s)))) hts.le
    rw [div_mul_eq_mul_div] at h
    have he:r*(t-s)/(2*(t-s))=r/2:=by field_simp [hts.ne']
    rw [he] at h
    dsimp [ε]
    linarith
  let a:ℝ→ℝ:=fun u=>s+ε*u*(t-s)
  have ac:Continuous a:=by dsimp [a];fun_prop
  have hBall':∀u∈Icc (0:ℝ) 1,a u∈Metric.ball s r:=by
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [a]
    have hp:0≤ε*u*(t-s):=mul_nonneg (mul_nonneg hε.le hu.1) hts.le
    have hM:ε*u*(t-s)≤ε*(t-s):=by
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le hu.2) hts.le)
    exact ⟨by linarith,by linarith⟩
  have haI:∀u∈Icc (0:ℝ) 1,a u∈Ipar:=by
    intro u hu
    have hu0:0≤ε*u:=mul_nonneg hε.le hu.1
    have hu1:ε*u<1:=(mul_le_of_le_one_right hε.le hu.2).trans_lt hε1
    dsimp [a]
    exact ⟨by nlinarith [hs.1,mul_nonneg hu0 hts.le],by nlinarith [ht,mul_lt_mul_of_pos_right hu1 hts]⟩
  let γ:ℝ→ℂ:=fun u=>χ (g (a u))
  have γc:ContinuousOn γ (Icc 0 1):=by
    intro u hu
    exact (((hBall _ (hBall' u hu)).1.continuousAt.comp
      (gd.differentiableAt (isOpen_Ioo.mem_nhds (haI _ hu))).continuousAt).comp ac.continuousAt).continuousWithinAt
  have γ0:γ 0=y:=by simpa [γ,a] using χ0
  have γU:∀u∈Icc (0:ℝ) 1,γ u∈U:=fun u hu=>(hBall _ (hBall' u hu)).2.1
  have γF:∀u∈Icc (0:ℝ) 1,f (γ u)=g (a u):=fun u hu=>(hBall _ (hBall' u hu)).2.2
  have γOut:∀u∈Ioc (0:ℝ) 1,γ u∈U\X:=by
    intro u hu
    have hI:ε*u∈Ipar:=⟨mul_pos hε hu.1,(mul_le_of_le_one_right hε.le hu.2).trans_lt hε1⟩
    refine ⟨γU _ ⟨hu.1.le,hu.2⟩,fun hx=>?_⟩
    exact hXY _ hx (γF _ ⟨hu.1.le,hu.2⟩ ▸ hMid _ hI)
  let Γ:Path y (γ 1):=
    {toFun:=fun u=>γ u
     continuous_toFun:=γc.comp_continuous continuous_subtype_val (fun u=>u.2)
     source':=γ0
     target':=rfl}
  refine ⟨ε,hε,hε1,γ 1,γOut _ ⟨one_pos,le_rfl⟩,Γ,fun u hu=>γOut _ ⟨hu.1,hu.2.le⟩,?_⟩
  intro u hu
  rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
  exact γF _ ⟨hu.1.le,hu.2.le⟩

/-- True earlier full prefix endpoint gets the local ordinary
direction whose exact common-cap real mark is the H4 proper
middle's lower real coordinate. -/
theorem actual_H4_terminal_mark_from_full_prefix {U X D Y:Set ℂ}
    {N:Filter ℂ}{P f:ℂ→ℂ}{h e:ℝ}{I₀ J₀:Set ℝ}
    (hD:IsOpen D)(hU:IsOpen U)(hUD:U⊆D)(hXU:X⊆U)(hX:IsCompact X)
    (A:RingCoordinates U X)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (H:AF Y N P h)(Es:EndTransport A.P P f A.h h)
    (fd:DifferentiableOn ℂ f D)(fn:∀z∈D,deriv f z≠0)
    (hXY:∀z∈X,f z∉Y)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    {y:ℂ}(hy:y∈X)(hyEq:f y=g s)
    (β:ProperIdealPath h 0 e I₀ J₀)
    (hP:∀r∈Ioo (0:I) 1,P (β.path r)=g (s+(r:ℝ)*(t-s))):
    ∃x:ℝ,Es.k x=(β.path 0).re∧∃z:ℂ,∃Γ:Path y z,
      (∀t∈Ioo (0:I) 1,Γ t∈U\X)∧
      Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)):=by
  have hMid:∀r∈Ipar,g (s+r*(t-s))∈Y:=by
    intro r hr
    rw [←hP ⟨r,hr.1.le,hr.2.le⟩ hr]
    exact H.maps (β.interior _ hr)
  obtain ⟨ε,hε,hε1,z,hz,Γ,hΓ,hF⟩:=actual_H4_local_access_after_full_prefix
    hD hU hUD hXU fd fn hXY gd hs hst ht hMid hy hyEq
  let r:ℝ→ℝ:=fun t=>ε*t
  have rc:Continuous r:=continuous_const.mul continuous_id
  have rm:MapsTo r Ipar Ipar:=fun u hu=>⟨mul_pos hε hu.1,(mul_lt_mul_of_pos_left hu.2 hε).trans_le (by simpa using hε1.le)⟩
  have hPhys:∀u∈Ipar,f (Γ.extend u)=P ((actualProperPath β).extend (r u)):=by
    intro u hu
    have hru:=rm hu
    rw [Path.extend_apply _ ⟨hru.1.le,hru.2.le⟩]
    change f (Γ.extend u)=P (β.path ⟨r u,hru.1.le,hru.2.le⟩)
    rw [hP _ (show (⟨r u,hru.1.le,hru.2.le⟩:I)∈Ioo (0:I) 1 from ⟨hru.1,hru.2⟩)]
    exact hF _ hu
  obtain ⟨x,hx,hPhase⟩:=actual_H4_terminal_mark_of_local_access hU hX A RA H Es β Γ hy hΓ
    rc.continuousOn rm (actual_positive_scale_lower_nhds hε) hPhys
  exact ⟨x,hx,z,Γ,hΓ,hPhase⟩

end GeneralMultibrot.ActualDLRealAttachment
