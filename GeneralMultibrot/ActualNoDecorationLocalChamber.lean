/- The finite physical forbidden atlas of actual period-p phases and
period-p multiplier-one parameters. All its ray endpoints are literal
periodic landings. Near a point of the genuine hyperbolic closure, at
most one of these rays remains (except the actual original root, where
exactly its two rays remain). The local path-connected complement is
constructed by the genuine slit/half-plane chart; no MLC is used. -/
module
public import GeneralMultibrot.ActualNoDecorationLocalSafeTopology
public import GeneralMultibrot.ActualNoDecorationLowChamber
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Connected
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualCenterRayWitness
public import GeneralMultibrot.ActualRootDoubleRayUnique
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.PeriodicParameterLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationLowChamber
open GeneralMultibrot.ActualNoDecorationSingleRayLine GeneralMultibrot.ActualNoDecorationLocalSafeTopology
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCenterRayWitness GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.PeriodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualNoDecorationLocalChamber
set_option maxHeartbeats 4000000

abbrev LowPhase (d p:ℕ):=eventualPhaseSet d 0 p

structure Atlas (d p:ℕ)(E:ExteriorData d) where
  r:LowPhase d p→ℂ
  α:LowPhase d p→ℝ
  phase:∀i,phaseAngle (α i)=i.val
  land:∀i,Tendsto (ParameterRaysCore.rayPt E i.val) (𝓝[>]0) (𝓝 (r i))
  par:∀i,r i∈parabolicReturnParameters d p

namespace Atlas
variable {d p:ℕ}{E:ExteriorData d}(L:Atlas d p E)
def ray(i:LowPhase d p):Set ℂ:=actualClosedParameterRay E (L.α i) (L.r i)
def forbidden:Set ℂ:=parabolicReturnParameters d p∪⋃i,L.ray i

theorem ray_eq_closedRay (hd:2≤d)(i:LowPhase d p):L.ray i=closedRay E i.val (L.r i):=by
  rw[ray,completed_parameterRay_eq hd E,strip_zero_phaseAngle,L.phase]

theorem ray_closed (hd:2≤d)(i:LowPhase d p):IsClosed (L.ray i):=by
  rw[L.ray_eq_closedRay hd]
  exact isClosed_closedRay hd E i.2.1 (L.land i)

theorem forbidden_of_mem_M (hd:2≤d)(h:ℂ)(hh:h∈multibrotSet d)
    (hF:h∈L.forbidden):h∈parabolicReturnParameters d p:=by
  rcases hF with hP|hP
  · exact hP
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hP
    rw[L.ray_eq_closedRay hd] at hi
    have he:h=L.r i:=mem_singleton_iff.1
      (closedRay_inter_multibrot hd E i.2.1 (L.land i) ▸ ⟨hh,hi⟩)
    exact he.symm ▸ L.par i

theorem safe_outside (hd:2≤d)(hp:0<p)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c u:ℂ}(hc:c∉L.forbidden)(hu:‖u‖=1)(hP:u^(d^p)=u):
    c∉forbiddenPeriodicPhaseSet d hd p u:=by
  intro h
  rcases h with h|h
  · exact hc (Or.inl h)
  · obtain ⟨j,hj⟩:=mem_iUnion.1 h
    let v:=u^(d^j.val)
    have hv:‖v‖=1:=by simp[v,norm_pow,hu]
    have hvP:v^(d^p)=v:=by dsimp[v];rw[←pow_mul,mul_comm,pow_mul,hP]
    let i:LowPhase d p:=⟨v,hv,by simpa using hvP⟩
    have he:L.ray i=closure (phaseParameters d (fun q=>globalPhi d hd q.1 q.2) v):=by
      rw[L.ray_eq_closedRay hd,closedRay_eq_closure hd E hv (L.land i),←phaseParameters_eq_ray hd E hE hv]
    exact hc (Or.inr (mem_iUnion.2 ⟨i,he.symm ▸ hj⟩))

theorem ray_forbidden (i:LowPhase d p):L.ray i⊆L.forbidden:=fun x hx=>Or.inr (mem_iUnion.2 ⟨i,hx⟩)

end Atlas

theorem actual_low_atlas_exists {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c):Nonempty (Atlas d p E):=by
  have hR(i:LowPhase d p):∃r:ℂ,r∈parabolicReturnParameters d p∧
      Tendsto (ParameterRaysCore.rayPt E i.val) (𝓝[>]0) (𝓝 r):=by
    obtain ⟨r,hrM,hrP,hrL⟩:=actual_periodic_parameter_ray_lands hd E hE i.2.1 hp
      (by simpa using i.2.2)
    exact ⟨r,hrP,hrL⟩
  choose r hPar hLand using hR
  have hA(i:LowPhase d p):∃A:ℝ,phaseAngle A=i.val:=exists_real_angle i.2.1
  choose α hα using hA
  exact ⟨⟨r,α,hα,hLand,hPar⟩⟩

/-- At a given point h all finite rays whose landing is not h,
and all other finite parabolic points, can be excluded from one
open neighborhood. Its only surviving forbidden geometry is h
itself and the genuine rays landing there. -/
theorem actual_local_forbidden_atlas {d p:ℕ}(hd:2≤d)(hp:0<p)
    {E:ExteriorData d}(L:Atlas d p E){h:ℂ}(hh:h∈multibrotSet d):
    ∃O:Set ℂ,IsOpen O∧h∈O∧
      ∀x∈O,x∈L.forbidden→x=h∨∃i:LowPhase d p,L.r i=h∧x∈L.ray i:=by
  classical
  let I:={i:LowPhase d p//L.r i≠h}
  haveI:Finite (LowPhase d p):=(eventualPhaseSet_finite hd hp).to_subtype
  let F: Set ℂ:=(parabolicReturnParameters d p\{h})∪⋃i:I,L.ray i.1
  have hPfin:(parabolicReturnParameters d p\{h}).Finite:=(parabolicReturnParameters_finite hd hp).sdiff
  have hF:IsClosed F:=hPfin.isClosed.union
    (isClosed_iUnion_of_finite fun i:I=>L.ray_closed hd i.1)
  have hhF:h∉F:=by
    rintro (hP|hP)
    · exact hP.2 rfl
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hP
      rw[L.ray_eq_closedRay hd] at hi
      exact i.2 (mem_singleton_iff.1 (closedRay_inter_multibrot hd E i.1.2.1 (L.land i.1) ▸ ⟨hh,hi⟩)).symm
  refine ⟨Fᶜ,hF.isOpen_compl,hhF,?_⟩
  intro x hx h
  rcases h with hP|hP
  · left;by_contra hn;exact hx (Or.inl ⟨hP,hn⟩)
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hP
    right;refine ⟨i,?_ ,hi⟩
    by_contra hn
    exact hx (Or.inr (mem_iUnion.2 ⟨⟨i,hn⟩,hi⟩))

/-- On the actual hyperbolic closure, a double active low-ray
endpoint is its own actual root. Other boundary points are
therefore empty or single-slit for the finite atlas. -/
theorem actual_double_low_ray_at_own_root {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)(L:Atlas d p E)
    {a r h:ℂ}(ha:IsCenter d a p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hh:h∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrPar:r∈parabolicReturnParameters d p)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    {i j:LowPhase d p}(hij:i≠j)(hi:L.r i=h)(hj:L.r j=h):
    h=r:=by
  have hP:0<p:=by omega
  have hL(i:LowPhase d p):PeriodicLanded E (L.r i) i.val:=⟨i.2.1,⟨p,hP,by simpa using i.2.2⟩,L.land i⟩
  exact actual_two_ray_boundary_unique hd hP E hE ha (by omega) hh hr (hi ▸ L.par i) hrPar
    ⟨i.val,j.val,fun he=>hij (Subtype.ext he),hi ▸ hL i,hj ▸ hL j⟩
    ⟨phaseAngle A,phaseAngle B,phaseAngle_ne_of_strict_turn hAB hB1,
      ⟨norm_phaseAngle A,⟨p,hP,hAP⟩,hA⟩,⟨norm_phaseAngle B,⟨p,hP,hBP⟩,hB⟩⟩

/-- Actual atlas rays agree when the chosen angle representatives
represent the same phase and the same physical landing. -/
theorem actual_atlas_ray_eq {d p:ℕ}(hd:2≤d)
    {E:ExteriorData d}(L:Atlas d p E)(i:LowPhase d p){A:ℝ}{r:ℂ}
    (he:L.r i=r)(hA:i.val=phaseAngle A):
    L.ray i=actualClosedParameterRay E A r:=by
  rw[L.ray_eq_closedRay hd,he,hA,completed_parameterRay_eq hd E,strip_zero_phaseAngle]

/-- The true period-p center at every actual closure point has a
local low-safe path-connected approach from the original wake.
At the old root use its own two-ray half-plane; at a different
two-ray candidate use actual boundary-root uniqueness to exclude
that case; one ray is flattened by the true hyperbolic chord;
zero rays use a punctured ball. -/
theorem actual_center_local_safe_approach {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)(L:Atlas d p E)
    {a r h:ℂ}(ha:IsCenter d a p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hh:h∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrPar:r∈parabolicReturnParameters d p)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2))):
    let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
    ∃N U:Set ℂ,IsOpen N∧h∈N∧IsPathConnected U∧U⊆L.forbiddenᶜ∧
      (N∩W)\({h}∪L.forbidden)⊆U∧
      ∀x∈N,x∈multibrotSet d→x∈L.forbidden→x=h:=by
  classical
  let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let G:=Cut E A B r
  let H:=connectedComponentIn (hyperbolicLocus d) a
  have hp₀:0<p:=by omega
  have hLine:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  have hWo:IsOpen W:=hLine.1.isOpen_compl.connectedComponentIn
  have hHW:H⊆W:=fun c hc=>(actual_hyperbolic_component_inside_wake hd E (ha.hasAttractingCycle hd)
    hrPar hA hB haW hc).1
  have hhM:h∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd a hh
  have haP:a∈attractingPeriodLocus d p:=⟨0,ha,by rw[ha.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨O,hOo,hhO,hO⟩:=actual_local_forbidden_atlas hd hp₀ L hhM
  have hOnlyM(x:ℂ)(hx:x∈O)(hxM:x∈multibrotSet d)(hxF:x∈L.forbidden):x=h:=by
    rcases hO x hx hxF with he|⟨i,hi,hR⟩
    · exact he
    · rw[L.ray_eq_closedRay hd] at hR
      exact (mem_singleton_iff.1 (closedRay_inter_multibrot hd E i.2.1 (L.land i) ▸ ⟨hxM,hR⟩)).trans hi
  by_cases he:h=r
  · subst h
    obtain ⟨u,v,huv⟩:=actual_periodic_ray_fibers_at_most_two hd hp₀ E hE r hrPar
    have hLA:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p,hp₀,hAP⟩,hA⟩
    have hLB:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p,hp₀,hBP⟩,hB⟩
    have hDiff:=phaseAngle_ne_of_strict_turn hAB hB1
    have hAll(i:LowPhase d p)(hi:L.r i=r):i.val=phaseAngle A∨i.val=phaseAngle B:=by
      have hL:PeriodicLanded E r i.val:=⟨i.2.1,⟨p,hp₀,by simpa using i.2.2⟩,hi ▸ L.land i⟩
      rcases huv _ hLA with hA'|hA' <;> rcases huv _ hLB with hB'|hB'
      · exact (hDiff (hA'.trans hB'.symm)).elim
      · rcases huv _ hL with h|h
        · exact Or.inl (h.trans hA'.symm)
        · exact Or.inr (h.trans hB'.symm)
      · rcases huv _ hL with h|h
        · exact Or.inr (h.trans hB'.symm)
        · exact Or.inl (h.trans hA'.symm)
      · exact (hDiff (hA'.trans hB'.symm)).elim
    have hOsub:∀x∈O,x∈L.forbidden→x∈G:=by
      intro x hx hF
      rcases hO x hx hF with he|⟨i,hi,hray⟩
      · exact Or.inl ⟨0,le_rfl,by simp[completedParameterRay,extendLanding,he]⟩
      · rcases hAll i hi with h|h
        · exact Or.inl (actual_atlas_ray_eq hd L i hi h ▸ hray)
        · exact Or.inr (actual_atlas_ray_eq hd L i hi h ▸ hray)
    have hx:(parameterStrip E (1,(A+B)/2))∉G:=connectedComponentIn_nonempty_iff.1 ⟨a,haW⟩
    obtain ⟨N,hNo,hrN,hNO,hNU⟩:=actual_wake_local_pathConnected_side hd E hAB hB1 hA hB hx hOo hhO
    exact ⟨N,N∩W,hNo,hrN,hNU,fun x hx hF=>connectedComponentIn_subset _ _ hx.2
      (hOsub x (hNO hx.1) hF),fun x hx=>hx.1,fun x hx=>hOnlyM x (hNO hx)⟩
  · have hhW:h∈W:=by
      have h: h∈W∪G:=CutTopology.closure_comp hLine.1 _ (closure_mono hHW hh)
      rcases h with h|h
      · exact h
      · exact (he (mem_singleton_iff.1 (hLine.2 ▸ ⟨hhM,h⟩))).elim
    let O':=O∩W
    have hO'o:IsOpen O':=hOo.inter hWo
    have hhO':h∈O':=⟨hhO,hhW⟩
    by_cases hActive:∃i:LowPhase d p,L.r i=h
    · obtain ⟨i,hi⟩:=hActive
      have hOnly(j:LowPhase d p)(hj:L.r j=h):j=i:=by
        by_contra hn
        exact he (actual_double_low_ray_at_own_root hd hp E hE L ha hr hh hrPar hAB hB1 hAP hBP hA hB hn hj hi)
      have hOsub:∀x∈O',x∈L.forbidden→x∈L.ray i:=by
        intro x hx hF
        rcases hO x hx.1 hF with he|⟨j,hj,hR⟩
        · subst x
          exact ⟨0,le_rfl,by simp[Atlas.ray,completedParameterRay,extendLanding,hi]⟩
        · rwa[hOnly j hj] at hR
      have hrM:r∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd a hr
      have hneRH:r≠h:=fun hp=>he hp.symm
      obtain ⟨J,hJ,hJM⟩:=actual_hyperbolic_closure_simple_chord hd haP hr hh hneRH
      have hLand:Tendsto (ParameterRaysCore.rayPt E (phaseAngle (L.α i))) (𝓝[>]0) (𝓝 h):=by rw[L.phase,←hi];exact L.land i
      obtain ⟨k,hkh,hEq⟩:=actual_positive_ray_flattened hd E hrM hhM hneRH hLand hA J hJ hJM
      have hRay:k '' L.ray i=posRealRay:=by rw[Atlas.ray,hi];exact hEq
      obtain ⟨N,hNo,hhN,hNO,hU⟩:=flattened_ray_local_pathConnected hkh hRay hO'o hhO'
      exact ⟨N,N\L.ray i,hNo,hhN,hU,fun x hx hF=>hx.2 (hOsub x (hNO hx.1) hF),
        fun x hx=>⟨hx.1.1,fun hR=>hx.2 (Or.inr (L.ray_forbidden i hR))⟩,
        fun x hx=>hOnlyM x (hNO hx).1⟩
    · have hOsub:∀x∈O',x∈L.forbidden→x=h:=by
        intro x hx hF
        rcases hO x hx.1 hF with he|⟨i,hi,_⟩
        · exact he
        · exact (hActive ⟨i,hi⟩).elim
      obtain ⟨ε,hε,hεO⟩:=Metric.isOpen_iff.1 hO'o h hhO'
      have hBP:IsPathConnected (ball h ε\{h}):=
        TauCeti.isPathConnected_ball_sdiff_singleton (E:=ℂ) (by rw[Complex.rank_real_complex];norm_num) h hε
      exact ⟨ball h ε,ball h ε\{h},isOpen_ball,mem_ball_self hε,hBP,
        fun x hx hF=>hx.2 (hOsub x (hεO hx.1) hF),
        fun x hx=>⟨hx.1.1,fun he=>hx.2 (Or.inl he)⟩,
        fun x hx=>hOnlyM x (hεO hx).1⟩

end GeneralMultibrot.ActualNoDecorationLocalChamber
