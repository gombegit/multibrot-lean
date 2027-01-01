/- A satellite portrait detected by continuation from an actual center
belongs to that SAME parent. If path enters a satellite wake, it must
meet its high-period ray boundary: otherwise the genuine repelling
wake mark would equal the original attracting mark already at the
center. The high-period closed ray pair itself is entirely low-safe,
including its root (parent multiplier primitive q-th root ≠1).
Join the original path to that very root along its high rays, then
the genuine parent's radial path to its center; the one-center
low-chamber theorem identifies the parent. -/
module
public import GeneralMultibrot.ActualNoDecorationLowChamber
public import GeneralMultibrot.ActualNoDecorationSatelliteAttribution
public import GeneralMultibrot.ActualWakeFullMarkBranch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationLowChamber
open GeneralMultibrot.ActualNoDecorationRayCensus GeneralMultibrot.ActualNoDecorationSatelliteAttribution
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualWakeFullMarkBranch GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualCharacteristicCenterRealization
namespace GeneralMultibrot.ActualNoDecorationSameParent
set_option maxHeartbeats 3000000

/-- Root of true satellite period p*q cannot be a multiplier-one
root for the old period p, by genuine nonrepelling uniqueness. -/
theorem actual_satellite_root_low_safe {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {r z:ℂ}(hz:ExactPeriodicPoint d r z p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r z p) q):
    r∉parabolicReturnParameters d p:=by
  rintro ⟨w,hw,hμ⟩
  have hn:‖cycleMultiplier d r z p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  have he:=nonrepelling_same_period_multiplier_unique hd hz.periodic hw hn.le (by rw[hμ,norm_one])
  have h1:cycleMultiplier d r z p=1:=he.trans hμ
  exact (by omega:¬q≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one 1 (by rw[h1,one_pow])))

/-- The entire closed parameter ray at a genuinely non-low phase
with a low-safe root avoids every actual low-period forbidden set. -/
theorem actual_high_closed_ray_low_safe {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {r:ℂ}(hr:r∈multibrotSet d)(hrN:r∉parabolicReturnParameters d p)
    {A:ℝ}(hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hHigh:(phaseAngle A)^(d^p)≠phaseAngle A)
    {u:ℂ}(hu:‖u‖=1)(hPer:u^(d^p)=u):
    actualClosedParameterRay E A r⊆(forbiddenPeriodicPhaseSet d hd p u)ᶜ:=by
  rw[completed_parameterRay_eq hd E,strip_zero_phaseAngle]
  rintro x (hRoot|⟨t,ht,rfl⟩) hBad
  · have he:x=r:=mem_singleton_iff.1 hRoot
    subst x
    exact hrN (forbiddenPeriodicPhaseSet_on_M hd hp E hE hu hPer ⟨hr,hBad⟩)
  · let c:=ParameterRaysCore.rayPt E (phaseAngle A) t
    have hPE:=actual_parameter_ray_in_phase hd E hE (norm_phaseAngle A) ht
    have hcM:c∉multibrotSet d:=hPE.1
    have hPar:c∉parabolicReturnParameters d p:=by
      rintro ⟨w,hw,hμ⟩
      exact hcM (neutral_mem_multibrotSet hd ⟨p,w,hw,by rw[hμ,norm_one]⟩)
    rcases hBad with h|h
    · exact hPar h
    · obtain ⟨i,hi⟩:=mem_iUnion.1 h
      let v:=u^(d^i.val)
      have hv:‖v‖=1:=by simp[v,norm_pow,hu]
      have hvP:v^(d^p)=v:=by dsimp[v];rw[←pow_mul,mul_comm,pow_mul,hPer]
      rcases phase_closure_subset_phase_or_parabolic hd E hE hv hp hvP hi with hC|hP
      · have he:(phaseAngle A)=v:=by
          have h:=hPE.2.symm.trans hC.2
          exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_ne_zero ((d:ℝ)*greenPotential d c 0))) h
        exact hHigh (by rw[he,hvP])
      · exact hPar hP

/-- The exact high satellite boundary pair is path connected. -/
theorem actual_closed_high_pair_pathConnected {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {r:ℂ}{A B:ℝ}
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r)):
    IsPathConnected (Cut E A B r):=by
  have hPA:IsPathConnected (actualClosedParameterRay E A r):=
    ((convex_Ici (0:ℝ)).isPathConnected ⟨0,le_rfl⟩).image (completedParameterRay_continuous E (parameterStrip_lands_phase hd E hA))
  have hPB:IsPathConnected (actualClosedParameterRay E B r):=
    ((convex_Ici (0:ℝ)).isPathConnected ⟨0,le_rfl⟩).image (completedParameterRay_continuous E (parameterStrip_lands_phase hd E hB))
  exact hPA.union hPB ⟨r,⟨0,le_rfl,by simp[completedParameterRay,extendLanding]⟩,
    ⟨0,le_rfl,by simp[completedParameterRay,extendLanding]⟩⟩

/-- The original actual path from an attracting mark to a satellite
ray landing must meet that very satellite wake boundary. -/
theorem actual_continued_branch_hits_its_satellite_boundary
    {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b r:ℂ}(P:Path a b)(Z:unitInterval→ℂ)(hZ:Continuous Z)
    (hFix:∀t:unitInterval,orbitPoint d (P t) (Z t) p=Z t)
    (hAtt:‖cycleMultiplier d (P 0) (Z 0) p‖<1)
    (hb:b∈multibrotSet d)(hbZ:ExactPeriodicPoint d b (Z 1) p)
    {A B:ℝ}(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hA:A∈landingAngles d hd b (Z 1))
    (hrA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hrB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=Cut E A B r
      let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∃t:unitInterval,P t∈Cut E A B r:=by
  by_contra! hAvoid
  let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) (Cut E A B r) r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hrA) (parameterStrip_lands_phase hd E hrB)
  have hWo:IsOpen W:=hLine.1.isOpen_compl.connectedComponentIn
  have hPR:range P⊆(Cut E A B r)ᶜ:=by rintro _ ⟨t,rfl⟩;exact hAvoid t
  have hPW:range P⊆W:=by
    have h:=(isPreconnected_range P.continuous).subset_connectedComponentIn (show b∈range P from ⟨1,P.target⟩) hPR
    rwa[←connectedComponentIn_eq hbW] at h
  have hLand:Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) b (phaseAngle A) (p*q))
    (𝓝[>]0) (𝓝 (Z 1)):=by rw[unbroken_periodic_ray_eq_connected hd hb];exact hA
  obtain ⟨Y,hYa,hYb,hY⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle A) (Nat.mul_pos hp (by omega)) hAP
    hWo isPreconnected_connectedComponentIn hW hbW hbZ hLand
  have hYY:Continuous (Y∘P):=continuousOn_univ.1 (hYa.continuousOn.comp P.continuous.continuousOn
    (fun t _=>hPW (mem_range_self t)))
  have hEq:Z 1=Y (P 1):=by rw[P.target,hYb]
  have hAll:=branch_agreement_of_preconnected (P:=P) (Z:=Z) (W:=Y∘P) P.continuous hZ hYY hFix
    (fun t=>(hY (P t) (hPW (mem_range_self t))).1.periodic.2)
    (fun t he=>by
      have h:1<‖cycleMultiplier d (P t) (Y (P t)) (p*q)‖:=(hY (P t) (hPW (mem_range_self t))).2.1
      change cycleMultiplier d (P t) (Y (P t)) p=1 at he
      rw[cycleMultiplier_period_mul (hY (P t) (hPW (mem_range_self t))).1.periodic,he,norm_pow,norm_one,one_pow] at h
      exact (lt_irrefl _ h)) 1 hEq
  have hRep:1<‖cycleMultiplier d (P 0) (Y (P 0)) (p*q)‖:=(hY (P 0) (hPW (mem_range_self 0))).2.1
  have hAtt':‖cycleMultiplier d (P 0) (Z 0) (p*q)‖<1:=by
    rw[cycleMultiplier_period_mul ⟨hp,hFix 0⟩,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hAtt (by omega:q≠0)
  rw[hAll 0] at hAtt'
  exact (not_lt_of_gt hRep) hAtt'

/-- Literal same-parent satellite attribution for the original
low-safe path. The child root and child center are those of the
actual detected characteristic wake; neither is reselected
independently after the branch continuation. -/
theorem actual_continued_satellite_wake_has_same_parent
    {d p q:ℕ}(hd:2≤d)(hp:2≤p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b r:ℂ}(ha:IsCenter d a p)(P:Path a b)(Z:unitInterval→ℂ)(hZ:Continuous Z)
    (hFix:∀t:unitInterval,orbitPoint d (P t) (Z t) p=Z t)
    (hAtt:‖cycleMultiplier d (P 0) (Z 0) p‖<1)
    (hb:b∈multibrotSet d)(hbZ:ExactPeriodicPoint d b (Z 1) p)
    (hSafe:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀t:unitInterval,
      P t∉forbiddenPeriodicPhaseSet d hd p u)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hBM:∀j,0<j→(phaseAngle B)^(d^j)=phaseAngle B→p*q≤j)
    (hA:A∈landingAngles d hd b (Z 1))
    (hPar:r∈parabolicReturnParameters d (p*q))
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=Cut E A B r
      let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∃b' z:ℂ,Link d p q a b'∧ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) b')∧
      b'∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      b∈Limb E A B r (parameterStrip E (1,(A+B)/2)):=by
  obtain ⟨a',b',z,hLink,hz,hPrim,hrA',hrB',hb'W,hbL,_⟩:=
    actual_satellite_portrait_parameter_link_all_connected hd hq E hE hb hbZ hAB hShort hA hAP hAM hPar hrA hrB hbW hW
  have hp₀:0<p:=by omega
  have hHighA:(phaseAngle A)^(d^p)≠phaseAngle A:=fun he=>by
    have h:=hAM p hp₀ he
    nlinarith
  have hHighB:(phaseAngle B)^(d^p)≠phaseAngle B:=fun he=>by
    have h:=hBM p hp₀ he
    nlinarith
  have hrSafe:=actual_satellite_root_low_safe hd hq hz hPrim
  have hrM:r∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd a' hrA'
  obtain ⟨t,ht⟩:=actual_continued_branch_hits_its_satellite_boundary hd hp₀ hq E hE P Z hZ hFix hAtt hb hbZ hAP hA hrA.2.2 hrB.2.2 hbW hW
  let G:=Cut E A B r
  have hGpc:IsPathConnected G:=actual_closed_high_pair_pathConnected hd E hrA.2.2 hrB.2.2
  have hrG:r∈G:=Or.inl ⟨0,le_rfl,by simp[completedParameterRay,extendLanding]⟩
  have hGsafe:∀u:ℂ,‖u‖=1→u^(d^p)=u→G⊆(forbiddenPeriodicPhaseSet d hd p u)ᶜ:=by
    intro u hu hPer
    exact union_subset
      (actual_high_closed_ray_low_safe hd hp₀ E hE hrM hrSafe hrA.2.2 hHighA hu hPer)
      (actual_high_closed_ray_low_safe hd hp₀ E hE hrM hrSafe hrB.2.2 hHighB hu hPer)
  letI:PathConnectedSpace unitInterval:=isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  have hRG:IsPathConnected (range P∪G):=(isPathConnected_range P.continuous).union hGpc ⟨P t,mem_range_self t,ht⟩
  have ja:=hRG.joinedIn a (Or.inl ⟨0,P.source⟩) r (Or.inr hrG)
  have ha'P:a'∈attractingPeriodLocus d p:=⟨0,hLink.ha,by rw[hLink.ha.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨M⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha'P
  have hcEq:M.center=a':=by
    have he:=M.center_unique hd (mem_connectedComponentIn (hLink.ha.hasAttractingCycle hd))
      (show attractingMultiplier d p a'=0 by
        rw[attractingMultiplier_eq_of_exact_attracting hd hLink.ha
          (by rw[hLink.ha.multiplier_zero hd,norm_zero];norm_num),hLink.ha.multiplier_zero hd])
    exact he.symm
  obtain ⟨Q,hQ⟩:=actual_hyperbolic_center_to_closure_path hd ha'P M hrA'
  let T:=ja.somePath.trans Q.symm
  have hT:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀s:unitInterval,T s∉forbiddenPeriodicPhaseSet d hd p u:=by
    intro u hu hPer s hs
    have hs':T s∈range ja.somePath∪range Q.symm:=by rw[←Path.trans_range];exact mem_range_self s
    rcases hs' with h|h
    · obtain ⟨v,hv⟩:=h
      rcases ja.somePath_mem v with hP|hG
      · obtain ⟨w,hw⟩:=hP
        exact hSafe u hu hPer w (by rw[hw,hv];exact hs)
      · exact hGsafe u hu hPer hG (by rwa[hv])
    · rw[Path.symm_range] at h
      obtain ⟨v,hv⟩:=h
      by_cases he:v=1
      · subst v
        rw[Q.target] at hv
        exact hGsafe u hu hPer hrG (by rwa[hv])
      · exact actual_hyperbolic_avoids_low_phase hd hp₀ E hE (connectedComponentIn_subset _ _ (hQ v he)) hu hPer (by rwa[hv])
  have haM:=actual_same_low_chamber_center_unique hd hp E hE ha M.center_exact T hT
  have hae:a=a':=haM.trans hcEq
  subst a'
  exact ⟨b',z,hLink,hz,hPrim,hrA',hrB',hb'W,hbL⟩

end GeneralMultibrot.ActualNoDecorationSameParent
