/-
Private actual characteristic portrait -> physical satellite edge.
The source repelling point's minimal period is compared to the
independently realized center's true radial mark on the connected
actual characteristic wake (minus a finite parabolic set).
This proves the single-stage true parameter Link and closed-limb
membership; no assertion that the entire nested renormalizable
parameter copy is constructed, nor that arbitrary wakes suffice.
-/
module
public import GeneralMultibrot.ActualShortWakeCenterMatching
public import GeneralMultibrot.UnboundedSiblingChildChart
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.ActualSatelliteClosedLimb

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.ActualShortWakeCenterMatching
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualSatelliteContactMarkMatching
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnboundedSiblingChildChart
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualSatellitePortraitWakeRoot
set_option maxHeartbeats 2200000

/-- An actual characteristic wake's complete periodic mark has
constant physical minimal period on all actual nonparabolic
parameters in that wake, including its independently realized
hyperbolic center. Motion takes place in the connected open
parameter region minus the finite multiplier-one set. -/
theorem actual_wake_landing_exact_period_same {d n p g:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A B:ℝ}{r a b x y:ℂ}
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B))
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (haW:a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d n)
    (hbW:b∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d n)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y g)
    (hxa:A∈landingAngles d hd a x)(hya:A∈landingAngles d hd b y):p=g := by
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let S:=parabolicReturnParameters d n
  let V:=U\S
  let D:=LandingDomain d (fun v=>globalPhi d hd v.1 v.2) (phaseAngle A) n
  have hL:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  have hUo:IsOpen U:=hL.1.isOpen_compl.connectedComponentIn
  have hSFin:S.Finite:=parabolicReturnParameters_finite hd hn
  have hVo:IsOpen V:=hUo.sdiff hSFin.isClosed
  have hVc:IsPreconnected V:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E:=ℂ) (by simp [Complex.rank_real_complex]) hUo isPreconnected_connectedComponentIn
    hSFin.isClosed hSFin.isDiscrete
  have hVD:V⊆D:=fun t ht=>(hW ht).1
  obtain ⟨Y,hYc,hYs⟩:=analytic_periodic_landing_actual hd E hE (norm_phaseAngle A) hn hAP
  have hYP(t:ℂ)(ht:t∈V):orbitPoint d t (Y t) n=Y t:=(hYs _ (hVD ht)).1.2
  have hYM(t:ℂ)(ht:t∈V):cycleMultiplier d t (Y t) n≠1:=by
    intro he
    have h:= (hYs _ (hVD ht)).2.1
    rw [he,norm_one] at h
    exact (lt_irrefl _ h)
  have hYx:Y a=x:=by
    have h:= (hYs _ (hVD haW)).2.2
    rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) a (phaseAngle A) n=
      rayPt (fun v=>globalChi d hd v.1 v.2) a (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left ha]] at h
    exact tendsto_nhds_unique h hxa
  have hYy:Y b=y:=by
    have h:= (hYs _ (hVD hbW)).2.2
    rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) b (phaseAngle A) n=
      rayPt (fun v=>globalChi d hd v.1 v.2) b (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left hb]] at h
    exact tendsto_nhds_unique h hya
  have hPersist(m:ℕ){c₀:ℂ}(hc₀:c₀∈V)(h0:orbitPoint d c₀ (Y c₀) m=Y c₀):
      ∀c∈V,orbitPoint d c (Y c) m=Y c:=by
    let Z:ℂ→ℂ:=fun c=>orbitPoint d c (Y c) m
    have hY:ContinuousOn Y V:=hYc.continuousOn.mono hVD
    have hZ:ContinuousOn Z V:=(continuous_orbitPoint_joint d m).continuousOn.comp
      (continuousOn_id.prodMk hY) (fun _ _=>mem_univ _)
    have hZF(c:ℂ)(hc:c∈V):orbitPoint d c (Z c) n=Z c:=by
      dsimp [Z]
      rw [←orbitPoint_add,add_comm n m,orbitPoint_add,hYP _ hc]
    have he:=continuous_periodic_marks_agree hVo hVc hY hZ hYP hZF hYM hc₀ h0.symm
    exact fun c hc=>(he hc).symm
  have hBp:=hPersist p haW (by rw [hYx];exact hx.periodic.2) b hbW
  rw [hYy] at hBp
  have hAg:=hPersist g hbW (by rw [hYy];exact hy.periodic.2) a haW
  rw [hYx] at hAg
  have hDiv:g∣p:=by rw [←hy.2];exact (show IsPeriodicPt (criticalIter d b) p y from hBp).minimalPeriod_dvd
  have hDiv':p∣g:=by rw [←hx.2];exact (show IsPeriodicPt (criticalIter d a) g x from hAg).minimalPeriod_dvd
  exact Nat.dvd_antisymm hDiv' hDiv

/-- The genuine radial mark of smaller period g approaching a
parabolic parameter of type s*l must be the parent mark g=s;
in particular the root is satellite, not primitive. -/
theorem actual_radial_smaller_period_parent {d n g s l:ℕ}(hd:2≤d)(hn:0<n)(hl:0<l)
    {r b:ℂ}(hb:ExactPeriodicPoint d r b s)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b s) l)
    (hN:s*l=n)
    {C Z:ℝ→ℂ}(hC:ContinuousOn C (Ico 0 1))(hZ:ContinuousOn Z (Ico 0 1))
    (hHyp:∀ t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hFix:∀ t∈Ico (0:ℝ) 1,orbitPoint d (C t) (Z t) n=Z t)
    (hg:ExactPeriodicPoint d (C 0) (Z 0) g)(hgN:g<n)
    (hEnd:Tendsto C (𝓝[<] (1:ℝ)) (𝓝 r))
    (hNorm:Tendsto (fun t=>‖cycleMultiplier d (C t) (Z t) n‖) (𝓝[<] (1:ℝ)) (𝓝 1)):
    g=s∧2≤l := by
  by_cases hh:2≤l
  · rw [←hN] at hFix hgN hNorm
    exact ⟨(actual_contact_matches_parent_mark_along_path hd hh hb hPrim hC hZ hHyp hFix hg hgN hEnd hNorm).1,hh⟩
  · have h1:l=1:=by omega
    have hsN:s=n:=by simpa [h1] using hN
    have hG:=hyperbolic_path_return_persists hd hn hC hZ hHyp hFix
      (t₀:=0) (by norm_num) hg.periodic.2
    let 𝒰:Ultrafilter ℝ:=Ultrafilter.of (𝓝[<](1:ℝ))
    have h𝒰:(𝒰:Filter ℝ)≤𝓝[<](1:ℝ):=Ultrafilter.of_le _
    have hEv:∀ᶠ t in 𝒰,t∈Ico (0:ℝ) 1:=(show ∀ᶠ t:ℝ in 𝓝[<](1:ℝ),t∈Ico 0 1 from Ico_mem_nhdsLT zero_lt_one).filter_mono h𝒰
    have hCt:Tendsto C 𝒰 (𝓝 r):=hEnd.mono_left h𝒰
    have hB:∀ᶠ t in 𝒰,‖Z t‖≤max 2 (‖r‖+1):=by
      filter_upwards [hEv,hCt.eventually (ball_mem_nhds r one_pos)] with t ht hc
      have he:‖C t‖≤‖r‖+1:=by
        have h:=norm_add_le (C t-r) r
        rw [sub_add_cancel] at h
        linarith [mem_ball_iff_norm.1 hc]
      exact (norm_periodicPoint_le_max hd ⟨hn,hFix _ ht⟩).trans (max_le_max_left _ he)
    obtain ⟨v,hv,_⟩:=RayNormalFamily.exists_lim hB
    have hvP:PeriodicPointOfPeriod d r v n:=by
      have hT:= (continuous_orbitPoint_joint d n).continuousAt.tendsto.comp (hCt.prodMk_nhds hv)
      exact ⟨hn,tendsto_nhds_unique hT (hv.congr' (hEv.mono fun t ht=>(hFix _ ht).symm))⟩
    have hvG:orbitPoint d r v g=v:=by
      have hT:= (continuous_orbitPoint_joint d g).continuousAt.tendsto.comp (hCt.prodMk_nhds hv)
      exact tendsto_nhds_unique hT (hv.congr' (hEv.mono fun t ht=>(hG _ ht).symm))
    have hvμ:‖cycleMultiplier d r v n‖=1:=
      tendsto_nhds_unique ((continuous_cycleMultiplier_joint d n).norm.continuousAt.tendsto.comp (hCt.prodMk_nhds hv))
        (hNorm.mono_left h𝒰)
    have hbμ:‖cycleMultiplier d r b s‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hl.ne'
    obtain ⟨i,he⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hvP hbμ.le hvμ.le
    have hvE:ExactPeriodicPoint d r v s:=he ▸ exact_periodic_shift hb i
    have hdiv:s∣g:=by rw [←hvE.2];exact (show IsPeriodicPt (criticalIter d r) g v from hvG).minimalPeriod_dvd
    exact False.elim ((not_le_of_gt hgN) (hsN ▸ Nat.le_of_dvd hg.1 hdiv))

/-- Construct the actual physical Link from two actual centers
having a shared genuine satellite root. No choice of an unnamed
child chart root is assumed: actual_child_root_chart fixes it. -/
theorem actual_link_from_attached_centers {d p q:ℕ}(hd:2≤d)(hq:2≤q){a c r z:ℂ}
    (ha:IsCenter d a p)(hc:IsCenter d c (p*q))
    (hra:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrc:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hz:ExactPeriodicPoint d r z p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r z p) q):
    Link d p q a c := by
  have haA:=actual_center_mem_locus hd ha
  have hcA:=actual_center_mem_locus hd hc
  obtain ⟨A⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd haA
  obtain ⟨F,hF,hFE,hFImg,_,hFRel⟩:=A.continuous_closedDisk_extension hd haA
  have hrImg:r∈F '' closedBall (0:ℂ) 1:=by rwa [hFImg]
  obtain ⟨ξ,hξ,hFξ⟩:=hrImg
  obtain ⟨w,hw,hM⟩:=hFRel ξ hξ
  rw [hFξ] at hw hM
  have hμN:‖cycleMultiplier d r z p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  have hwμ:‖cycleMultiplier d r w p‖≤1:=by rw [hM,norm_pow];exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hξ)
  have hMu:cycleMultiplier d r z p=ξ^(d-1):=(nonrepelling_same_period_multiplier_unique hd hz.periodic hw hμN.le hwμ).trans hM
  have hξN:‖ξ‖=1:=by
    have he:=congrArg norm hMu
    rw [hμN,norm_pow] at he
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega:d-1≠0)).1 (he.symm.trans (one_pow _).symm)
  have hξPrim:IsPrimitiveRoot (ξ^(d-1)) q:=hMu ▸ hPrim
  obtain ⟨B,G,hB0,hG,hGE,_,hG1,_,_⟩:=actual_child_root_chart hd hq hc hrc hz hPrim
  have hAc:A.center=a:=(A.center_unique hd (mem_connectedComponentIn (ha.hasAttractingCycle hd))
    ((attractingMultiplier_eq_of_exact_attracting hd ha (by rw [ha.multiplier_zero hd,norm_zero];norm_num)).trans (ha.multiplier_zero hd))).symm
  refine ⟨ha,hc,hq,a,c,haA,hcA,A,B,F,G,ξ,z,hAc,?_,hF,hFE,hG,hGE,hξN,hξPrim,hG1.trans hFξ.symm,
    hG1.symm ▸ hrc,hG1.symm ▸ hz,?_⟩
  · rw [←B.ψ_zero,hB0]
  · rwa [hG1]

/-- SINGLE actual satellite portrait stage. The genuine source
repelling point has period p, characteristic periodic angles
have exact period p*q>p, and the true wake is the short side.
Then the prescribed actual parameter root has exact parent p
and primitive multiplier order q. Its parent/child centers
are genuine physical Link, the child's center lies in that
same wake, and the original actual source belongs to its
actual closed limb. This does not assert a full tuned copy. -/
theorem actual_satellite_portrait_parameter_link {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c r y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:A∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hPar:r∈parabolicReturnParameters d (p*q))
    (hAL:PeriodicLanded E r (phaseAngle A))(hBL:PeriodicLanded E r (phaseAngle B))
    (hInside:c∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∃ a b z:ℂ,Link d p q a b∧ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧r∈closure (connectedComponentIn (hyperbolicLocus d) b)∧
      b∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      c∈Limb E A B r (parameterStrip E (1,(A+B)/2))∧
      ∃ D:CenterWakeData hd E b (p*q),D.r=r∧D.g=p∧
        phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B := by
  have hn:0<p*q:=Nat.mul_pos hy.1 (by omega)
  have hn2:2≤p*q:=by have:=hy.1;nlinarith
  obtain ⟨s,l,hs,hl,hN,z,hz,hPrim⟩:=actual_typed_ray_root hd hn E hE hPar hAL hAP hAM
  obtain ⟨b,hb,hrb⟩:=actual_center_at_typed_ray_root hd hl hz hPrim
  rw [hN] at hb
  obtain ⟨D,hDr,hDA,hDB,hDbA,hDbB,hbInside⟩:=actual_supplied_short_wake_center hd hn2 E hE hb hrb hPar hAB hShort hAL hBL
  have hcNo:c∉parabolicReturnParameters d (p*q):=by
    rintro ⟨w,hw,hμ⟩
    have he:=hc.2.1 w (p*q) hw
    rw [hμ,norm_one] at he
    exact (lt_irrefl _ he)
  have hbNo:b∉parabolicReturnParameters d (p*q):=hyperbolic_not_parabolicReturn hd (hb.hasAttractingCycle hd)
  have hDG:p=D.g:=actual_wake_landing_exact_period_same hd hn E hE hAP hAL.2.2 hBL.2.2 hW hc.1
    (attracting_mem_multibrotSet hd (hb.hasAttractingCycle hd)) ⟨hInside,hcNo⟩ ⟨hbInside,hbNo⟩ hy D.hy hA hDbA
  have hgN:D.g<p*q:=by rw [←hDG];have:=hy.1;nlinarith
  obtain ⟨hgS,hl2⟩:=actual_radial_smaller_period_parent hd hn hl hz hPrim hN D.hC D.hZ D.hHyp D.hFix D.hZ0 hgN (hDr ▸ D.hEnd) D.hNorm
  have hsP:s=p:=hgS.symm.trans hDG.symm
  rw [hsP] at hz hPrim hN
  have hlQ:l=q:=Nat.eq_of_mul_eq_mul_left hy.1 hN
  rw [hlQ] at hPrim
  have hμN:‖cycleMultiplier d r z p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  obtain ⟨a₀,ha₀,hra₀⟩:=nonrepelling_exact_in_same_period_component_closure hd hz hμN.le
  obtain ⟨P⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha₀
  have hra:r∈closure (connectedComponentIn (hyperbolicLocus d) P.center):=by rwa [←connectedComponentIn_eq P.center_mem]
  have hLink:=actual_link_from_attached_centers hd hq P.center_exact hb hra hrb hz hPrim
  exact ⟨P.center,b,z,hLink,hz,hPrim,hra,hrb,hbInside,⟨hc.1,Or.inl hInside⟩,D,hDr,hDG.symm,hDA,hDB⟩

end GeneralMultibrot.ActualSatellitePortraitWakeRoot
