/- Genuine finite low-period chamber: one exact-period center only.
Its own characteristic physical root pair lies in the same
period-p forbidden ray set already used for the analytic census.
Two roots in each other's wakes would contradict the connected
opposite closed limb, so no tuning or minimal-wake theorem is assumed. -/
module
public import GeneralMultibrot.ActualNoDecorationCenterCut
public import GeneralMultibrot.ActualNoDecorationRayCensus
public import GeneralMultibrot.HyperbolicBoundaryAttachment
public import GeneralMultibrot.ActualSatelliteClosedLimb
public import GeneralMultibrot.ActualSatelliteExistence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationCenterCut
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualWakeExcludesOrigin GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualNoDecorationLowChamber
set_option maxHeartbeats 3400000

/-- A true closed parameter ray of phase fixed by d^p is literally
one of the forbidden rays in the analytic root continuation. -/
theorem actual_closed_ray_subset_forbidden_low {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:ℝ}{r:ℂ}(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r)):
    actualClosedParameterRay E A r⊆forbiddenPeriodicPhaseSet d hd p (phaseAngle A):=by
  rw[completed_parameterRay_eq hd E,strip_zero_phaseAngle,
    closedRay_eq_closure hd E (norm_phaseAngle A) hA,←phaseParameters_eq_ray hd E hE (norm_phaseAngle A)]
  intro x hx
  right
  apply mem_iUnion.2
  refine ⟨⟨0,hp⟩,?_⟩
  simpa using hx

/-- Two actual exact period-p centers connected by a path avoiding
all physical period-p forbidden rays and multiplier-one points
are the same. The proof uses only the true center cuts and
connected closed limbs. -/
theorem actual_same_low_chamber_center_unique {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:IsCenter d a p)(hb:IsCenter d b p)
    (P:Path a b)
    (hAvoid:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀t:unitInterval,
       P t∉forbiddenPeriodicPhaseSet d hd p u):
    a=b:=by
  have hpa:0<p:=by omega
  obtain ⟨r,A,B,hr,hPar,hAB,hB1,hAP,hBP,hA,hB,haW,h0W⟩:=actual_center_low_cut hd hp E hE ha
  obtain ⟨s,C,D,hs,hPar',hCD,hD1,hCP,hDP,hC,hD,hbW,h0W'⟩:=actual_center_low_cut hd hp E hE hb
  let G:=Cut E A B r
  let G':=Cut E C D s
  let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let W':=Wake E C D s (parameterStrip E (1,(C+D)/2))
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let J:=connectedComponentIn (hyperbolicLocus d) b
  have haP:a∈attractingPeriodLocus d p:=⟨0,ha,by rw[ha.multiplier_zero hd,norm_zero];norm_num⟩
  have hbP:b∈attractingPeriodLocus d p:=⟨0,hb,by rw[hb.multiplier_zero hd,norm_zero];norm_num⟩
  have haH:a∈hyperbolicLocus d:=ha.hasAttractingCycle hd
  have hbH:b∈hyperbolicLocus d:=hb.hasAttractingCycle hd
  have hSame(hHJ:H=J):a=b:=by
    obtain ⟨z,hz,hUnique⟩:=hyperbolicComponent_unique_center hd haP
    have haEq:=hUnique a ⟨mem_connectedComponentIn haH,ha⟩
    have hbH':b∈H:=by
      rw[hHJ]
      exact mem_connectedComponentIn hbH
    have hbEq:=hUnique b ⟨hbH',hb⟩
    exact haEq.trans hbEq.symm
  by_contra hne
  have hrs:r≠s:=fun he=>hne (hSame (same_period_hyperbolic_closure_intersect_eq hd haP hbP hr (he.symm ▸ hs)))
  have hWcross:range P⊆Gᶜ:=by
    rintro _ ⟨t,rfl⟩ hh
    rcases hh with h|h
    · exact hAvoid _ (norm_phaseAngle A) hAP t (actual_closed_ray_subset_forbidden_low hd hpa E hE hAP hA h)
    · exact hAvoid _ (norm_phaseAngle B) hBP t (actual_closed_ray_subset_forbidden_low hd hpa E hE hBP hB h)
  have hWcross':range P⊆G'ᶜ:=by
    rintro _ ⟨t,rfl⟩ hh
    rcases hh with h|h
    · exact hAvoid _ (norm_phaseAngle C) hCP t (actual_closed_ray_subset_forbidden_low hd hpa E hE hCP hC h)
    · exact hAvoid _ (norm_phaseAngle D) hDP t (actual_closed_ray_subset_forbidden_low hd hpa E hE hDP hD h)
  have hRange:(range P).Nonempty:=⟨a,⟨0,P.source⟩⟩
  have haR:a∈range P:=⟨0,P.source⟩
  have hbR:b∈range P:=⟨1,P.target⟩
  have hConn:IsPreconnected (range P):=isPreconnected_range P.continuous
  have hbW₀:b∈W:=by
    have h:=hConn.subset_connectedComponentIn haR hWcross hbR
    rw[←connectedComponentIn_eq haW] at h
    exact h
  have haW₀:a∈W':=by
    have h:=hConn.subset_connectedComponentIn hbR hWcross' haR
    rw[←connectedComponentIn_eq hbW] at h
    exact h
  have hLine:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  have hLine':CutTopology.Line (multibrotSet d) G' s:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hC) (parameterStrip_lands_phase hd E hD)
  have hsM:s∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd b hs
  have hrM:r∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd a hr
  have hJW:J⊆W:=fun x hx=>(actual_hyperbolic_component_inside_wake hd E hbH hPar hA hB hbW₀ hx).1
  have hHW':H⊆W':=fun x hx=>(actual_hyperbolic_component_inside_wake hd E haH hPar' hC hD haW₀ hx).1
  have hsW:s∈W:=by
    have hh: s∈W∪G:=CutTopology.closure_comp hLine.1 _ (closure_mono hJW hs)
    rcases hh with h|h
    · exact h
    · exact (hrs.symm (mem_singleton_iff.1 (hLine.2 ▸ ⟨hsM,h⟩))).elim
  have hrW':r∈W':=by
    have hh:r∈W'∪G':=CutTopology.closure_comp hLine'.1 _ (closure_mono hHW' hr)
    rcases hh with h|h
    · exact h
    · exact (hrs (mem_singleton_iff.1 (hLine'.2 ▸ ⟨hrM,h⟩))).elim
  -- The opposite CLOSED limb to W is compact connected and contains
  -- zero and r, but not s: it therefore misses the entire second cut.
  let V:=Wake E A B r (parameterStrip E (1,(B+A+1)/2))
  let L:=Limb E A B r (parameterStrip E (1,(B+A+1)/2))
  obtain ⟨_,_,hDis,hCov,_,_⟩:=parameter_ray_pair_two_components hd E hAB hB1
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  obtain ⟨_,hL,hLM,hrL⟩:=actual_closed_limb hd E hA hB (a:=parameterStrip E (1,(B+A+1)/2))
  have h0G:(0:ℂ)∉G:=by
    intro h
    have he:(0:ℂ)=r:=mem_singleton_iff.1 (hLine.2 ▸ ⟨zero_mem_multibrotSet d,h⟩)
    obtain ⟨z,hz,hzμ⟩:=hPar
    rw[←he] at hz hzμ
    exact zero_parameter_return_multiplier_ne_one hd hpa hz hzμ
  have hWV:W∪V=Gᶜ:=hCov
  have h0V:(0:ℂ)∈V:=((show (0:ℂ)∈W∪V by rw[hWV];exact h0G)).resolve_left h0W
  have h0L:(0:ℂ)∈L:=⟨zero_mem_multibrotSet d,Or.inl h0V⟩
  have hsL:s∉L:=by
    intro hh
    rcases hh.2 with h|h
    · exact disjoint_left.1 hDis hsW h
    · exact connectedComponentIn_subset _ _ hsW h
  have hLG':L⊆G'ᶜ:=by
    intro x hx hG
    have hInt:x∈multibrotSet d∩G':=⟨hLM hx,hG⟩
    rw[hLine'.2] at hInt
    have he:x=s:=mem_singleton_iff.1 hInt
    exact hsL (he ▸ hx)
  have hzeroW':(0:ℂ)∈W':=by
    have h:=hL.isPreconnected.subset_connectedComponentIn hrL hLG' h0L
    rw[←connectedComponentIn_eq hrW'] at h
    exact h
  exact h0W' hzeroW'

/-- Actual hyperbolic parameter avoids every forbidden periodic
phase at every positive period (including all escaping slits). -/
theorem actual_hyperbolic_avoids_low_phase {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c u:ℂ}(hc:c∈hyperbolicLocus d)(hu:‖u‖=1)(hP:u^(d^p)=u):
    c∉forbiddenPeriodicPhaseSet d hd p u:=by
  intro h
  exact hyperbolic_not_parabolicReturn hd hc (forbiddenPeriodicPhaseSet_on_M hd hp E hE hu hP
    ⟨attracting_mem_multibrotSet hd hc,h⟩)

/-- The radial path in the actual closed multiplier disk connects
its genuine center to any boundary point, while all earlier
parameters remain genuinely hyperbolic. -/
theorem actual_hyperbolic_center_to_closure_path {d p:ℕ}(hd:2≤d)
    {c b:ℂ}(hc:c∈attractingPeriodLocus d p)
    (A:HyperbolicMultiplierChart d p c)
    (hb:b∈closure (connectedComponentIn (hyperbolicLocus d) c)):
    ∃Q:Path A.center b,∀t:unitInterval,t≠1→Q t∈connectedComponentIn (hyperbolicLocus d) c:=by
  obtain ⟨F,hF,hEq,_,hImg,_,_⟩:=A.continuous_injective_closedDisk_extension hd hc
  obtain ⟨ζ,hζ,hFb⟩:=hImg.symm ▸ hb
  let f:unitInterval→ℂ:=fun t=>(t:ℝ) • ζ
  have hMap:MapsTo f univ (closedBall (0:ℂ) 1):=by
    intro t _
    rw[mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg t.2.1]
    exact (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)).trans (by simpa using mem_closedBall_zero_iff.1 hζ)
  have hfc:Continuous f:=continuous_subtype_val.smul continuous_const
  have hC:Continuous (F∘f):=continuousOn_univ.1 (hF.comp hfc.continuousOn hMap)
  let Q:Path A.center b:=
    { toFun:=F∘f
      continuous_toFun:=hC
      source':=by
        change F ((0:ℝ)•ζ)=A.center
        rw[zero_smul,hEq (mem_ball_self one_pos),A.ψ_zero]
      target':=by
        change F ((1:ℝ)•ζ)=b
        rw[one_smul,hFb] }
  refine ⟨Q,?_⟩
  intro t ht
  have ht':(t:ℝ)<1:=lt_of_le_of_ne t.2.2 (fun h=>ht (Subtype.ext h))
  have hBall:f t∈ball (0:ℂ) 1:=by
    rw[mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg t.2.1]
    calc (t:ℝ)*‖ζ‖≤(t:ℝ)*1:=mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hζ) t.2.1
      _<1:=by simpa
  change F (f t)∈connectedComponentIn (hyperbolicLocus d) c
  rw[hEq hBall]
  exact A.ψ_maps hBall

/-- If a low-period chamber path starts at the actual center a and
ends outside the closure of its actual component, every genuine
exact-period p root at the endpoint is repelling. Otherwise the
endpoint lies in some period-p component closure; its radial path
to that genuine center stays low-safe (hyperbolic before the endpoint),
contradicting actual same-chamber center uniqueness. -/
theorem actual_low_chamber_outside_center_closure_repelling
    {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:IsCenter d a p)(P:Path a b)
    (hOutside:b∉closure (connectedComponentIn (hyperbolicLocus d) a))
    (hAvoid:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀t:unitInterval,P t∉forbiddenPeriodicPhaseSet d hd p u):
    ∀z:ℂ,ExactPeriodicPoint d b z p→1<‖cycleMultiplier d b z p‖:=by
  intro z hz
  by_contra! hNon
  obtain ⟨c,hc,hb⟩:=nonrepelling_exact_in_same_period_component_closure hd hz hNon
  obtain ⟨A⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd hc
  obtain ⟨Q,hQ⟩:=actual_hyperbolic_center_to_closure_path hd hc A hb
  let R:=P.trans Q.symm
  have hR:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀t:unitInterval,R t∉forbiddenPeriodicPhaseSet d hd p u:=by
    intro u hu hPer t hBad
    have ht:R t∈range P∪range Q.symm:=by
      rw[←Path.trans_range]
      exact mem_range_self t
    rcases ht with h|h
    · obtain ⟨s,hs⟩:=h
      exact hAvoid u hu hPer s (hs.symm ▸ hBad)
    · obtain ⟨s,hs⟩:=h
      have hs':Q (unitInterval.symm s)=R t:=hs
      by_cases h1:unitInterval.symm s=1
      · rw[h1,Q.target] at hs'
        exact hAvoid u hu hPer 1 (by rw[P.target,hs'];exact hBad)
      · exact actual_hyperbolic_avoids_low_phase hd (by omega:0<p) E hE (connectedComponentIn_subset _ _ (hQ _ h1)) hu hPer (hs'.symm ▸ hBad)
  have he:=actual_same_low_chamber_center_unique hd hp E hE ha A.center_exact R hR
  apply hOutside
  rw[he,←connectedComponentIn_eq A.center_mem]
  exact hb

end GeneralMultibrot.ActualNoDecorationLowChamber
