/-
Actual uniform center-return multiplier estimate (Jaswal Lemma5.3(c),
source Center.Data der/der_k). The simple parent mark is the physical
shared contact, the anchored logarithm uses the true local
parent/child multiplier strip, and transfer to the center is through
the actual disk's positive harmonic logarithm.
-/
module
public import GeneralMultibrot.UnboundedActualMarkedStrip
public import GeneralMultibrot.UnboundedCenterCapMarkIdentity
public import GeneralMultibrot.UnboundedCenterContactBranch
public import GeneralMultibrot.UnboundedCenterMarkedMultiplierGerm
public import GeneralMultibrot.UnboundedCenterScaledLog
public import GeneralMultibrot.UnboundedAnnularNoncriticality

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedCenterMultiplierTransfer GeneralMultibrot.UnboundedCenterMultiplierAnchor
open GeneralMultibrot.UnboundedCenterContactBranch GeneralMultibrot.UnboundedCenterMarkedMultiplierGerm
open GeneralMultibrot.UnboundedCenterCapMarkIdentity GeneralMultibrot.UnboundedCenterScaledLog
open GeneralMultibrot.ActualSatelliteContactMarkMatching
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactUniqueness
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.UnboundedCenterOmission GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.UnboundedActualCenterMultiplier
set_option maxHeartbeats 2500000

/-- Genuine degree-d uniform parent inverse-return multiplier
at the actual satellite center. All parameters, periods and
denominators are quantified after the one degree-dependent constant. -/
theorem actual_uniform_satellite_center_inverse_multiplier {d:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ K:ℝ,1≤K∧∀ p k:ℕ,2≤k→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus d p→∀ hc:IsCenter d c (p*k),
      ∀ (APar:HyperbolicMultiplierChart d p cPar) (A:HyperbolicMultiplierChart d (p*k) c),
      ∀ FPar F:ℂ→ℂ,
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      InjOn F (closedBall (0:ℂ) 1)→F 1∈closure (connectedComponentIn (hyperbolicLocus d) c)→
      ∀ ζ:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→F 1=FPar ζ→
      ∀q∈phaseContacts d c (p*k) 1,
        ‖(cycleMultiplier d c q p)⁻¹-conj (ζ^(d-1))‖≤K/(k:ℝ)^2 ∧
        1/(K*k)≤1-‖(cycleMultiplier d c q p)⁻¹‖^k ∧
        1-‖(cycleMultiplier d c q p)⁻¹‖^k≤K/k:=by
  have hm:0<d-1:=by omega
  obtain ⟨s₀,B₀,η,C,hS₀,hB₀,hη,hC,hStrip⟩:=
    actual_uniform_satellite_parameter_strip_marked hd (UnboundedA2.actual_uniform_annular_noncriticality hd)
  obtain ⟨β,r₀,l,B,hβ,hr₀,hr₀1,hl,hB,hr₀β,hβpow,hAnchor⟩:=exists_uniform_log_anchor hm hη hC
  obtain ⟨K,hK,hBounds⟩:=center_derivative_fields_from_anchor hr₀.le hr₀1 hl hB
  refine ⟨K,hK,?_⟩
  intro p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hrCl ζ hζ hξ hAttach q hq
  have hN:0<p*k:=hc.1
  have hζM:ζ^(d-1)≠1:=by
    intro he
    exact (by omega:¬k≤1) (Nat.le_of_dvd one_pos (hξ.dvd_of_pow_eq_one _ (by rw [pow_one,he])))
  have hcAt:c∈attractingPeriodLocus d (p*k):=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hcH:c∈hyperbolicLocus d:=hc.hasAttractingCycle hd
  obtain ⟨b,hb,hbμ,_⟩:=boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hζM
  let r:=F 1
  have hb':ExactPeriodicPoint d r b p:=by change ExactPeriodicPoint d (F 1) b p;rw [hAttach];exact hb
  have hbμ':cycleMultiplier d r b p=ζ^(d-1):=by change cycleMultiplier d (F 1) b p=ζ^(d-1);rw [hAttach];exact hbμ
  have hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k:=hbμ'.symm ▸ hξ
  have hContact:(phaseContacts d c (p*k) 0).Nonempty:=by
    -- The actual contact step is a bijection, so the critical phase is nonempty.
    obtain ⟨q₀,hq₀,hFq⟩:=(phase_contacts_step_bijective hd hc 0).surjOn hq
    exact ⟨q₀,hq₀⟩
  obtain ⟨q',hq',hqP,Cpath,z,hC0,hz0,hCp,hz,hH,hZP,hEnd,i,γ,hγ0,hγ,hγF,𝒰,h𝒰,hzγT,hγT⟩:=
    actual_satellite_center_physical_parent_match hd hk E hE hc hContact hrCl hb' hPrim
  have hqq:q'=q:=actual_center_phase_contacts_subsingleton hd hc 1 hq' hq
  obtain ⟨Y,hY,hY0,hYper,hMatch,hwT⟩:=actual_center_chart_branch_from_contact_path hd hN hc hqP A
    hF hEq hFInj rfl hC0 hz0 hCp hz hH hZP hEnd h𝒰 hγT
  obtain ⟨Ψ,P,I,Z,hΨ0,hP0,hΨEq,hP,hZ,hZ0,hZd,hZB,_,hΨA,hI0,hIc,s,hs,hPEq⟩:=
    hStrip p k hk cPar c hcPar hcAt APar A FPar F hFPar hEqPar hF hEq ζ hζ hξ hAttach
  have hγP:ExactPeriodicPoint d r (γ r) p:=hγ0.symm ▸ exact_periodic_shift hb' i
  have hγμ:cycleMultiplier d r (γ r) p=ζ^(d-1):=by rw [hγ0,cycleMultiplier_periodic_shift hb'.periodic,hbμ']
  have hr:r=FPar ζ:=hAttach
  have hγα:AnalyticAt ℂ γ (FPar ζ):=hr ▸ hγ
  have hγper:ExactPeriodicPoint d (FPar ζ) (γ (FPar ζ)) p:=hr ▸ hγP
  have hγmul:cycleMultiplier d (FPar ζ) (γ (FPar ζ)) p=ζ^(d-1):=hr ▸ hγμ
  have hγfix:∀ᶠ a in 𝓝 (FPar ζ),orbitPoint d a (γ a) p=γ a:=hr ▸ hγF
  have hGerm:=actual_parent_multiplier_marked_germ hd hcPar APar hFPar hEqPar hζ hζM hΨA hΨEq
    hγα hγper hγmul hγfix
  have hP1':P 1=Ψ ζ:=hP0.trans (hAttach.trans hΨ0.symm)
  have hLocal:=actual_child_chart_parent_log_germ hd (by omega:0<k) hζ hη hP hP1' hI0 hIc hGerm
    (fun μ hμ=>⟨(hZB μ hμ).1,(hZB μ hμ).2.1⟩)
  have hCap:=actual_positive_child_cap_mark_identity hd A hY hYper hγ hγF hη hβ hs hP hZ hβpow hPEq hLocal
    hwT (hEnd.mono_left h𝒰) hMatch
  let g:=fun w=>cycleMultiplier d (A.ψ w) (Y w) p
  let ξ:=ζ^(d-1)
  have hξN:‖ξ‖=1:=by dsimp [ξ];rw [norm_pow,hζ,one_pow]
  have hg:AnalyticOnNhd ℂ g (ball 0 1):=fun w hw=>AnalyticAt.comp_of_eq
    (g:=fun v : ℂ × ℂ=>cycleMultiplier d v.1 v.2 p) (analyticAt_cycleMultiplier_joint d p (A.ψ w,Y w))
    ((A.ψ_analytic _ hw).prod (hY _ hw)) rfl
  have hAt:connectedComponentIn (hyperbolicLocus d) c⊆attractingPeriodLocus d (p*k):=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) hcAt
  have hRep:∀w∈ball (0:ℂ) 1,1<‖g w‖:=by
    intro w hw
    by_contra! hle
    have hGne:‖g w‖≠1:=no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (A.ψ_maps hw)) (hYper w hw).periodic
    have hGat:‖g w‖<1:=lt_of_le_of_ne hle hGne
    obtain ⟨a,ha,hm⟩:=hAt (A.ψ_maps hw)
    have hEq:=exact_attracting_period_unique hd (hYper w hw) ha hGat hm
    have hp:=hb'.1
    nlinarith
  have hrB:(r₀:ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr₀.le];exact hr₀1
  have hAnchorEq:g (r₀:ℂ)=ξ*exp (Z ((r₀:ℂ)^(d-1))/(k:ℂ)^2):=hCap ⟨hr₀β,hrB⟩
  obtain ⟨hAnchorL,hAnchorU⟩:=hAnchor Z hZ hZ0 hZd (fun μ hμ=>(hZB μ hμ).2.2.1)
  obtain ⟨L,hL,hLpos,hL0,hLexp⟩:=UnboundedCenterScaledLog.actual_scaled_log_with_anchor (by omega:0<k) hξN hg hRep hrB hAnchorEq
  have hCzero:attractingMultiplier d (p*k) c=0:=
    (attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num)).trans (hc.multiplier_zero hd)
  have hψ0:A.ψ 0=c:=A.ψ_zero.trans (A.center_unique hd (mem_connectedComponentIn hcH) hCzero).symm
  have hμ0:g 0=cycleMultiplier d c q p:=by unfold g;rw [hψ0,hY0,hqq]
  have hμne:cycleMultiplier d c q p≠0:=by
    rw [←hμ0]
    exact norm_pos_iff.1 (zero_lt_one.trans (hRep 0 (mem_ball_self one_pos)))
  have hrN:‖(r₀:ℂ)‖≤r₀:=by rw [Complex.norm_real,Real.norm_of_nonneg hr₀.le]
  have hμExp:cycleMultiplier d c q p=ξ*exp (L 0/(k:ℂ)^2):=hμ0.symm.trans (hLexp 0 (mem_ball_self one_pos))
  exact hBounds k hk ξ (cycleMultiplier d c q p) ((cycleMultiplier d c q p)⁻¹) L (r₀:ℂ)
    hξN hL hLpos hrN (hL0.symm ▸ hAnchorL) (hL0.symm ▸ hAnchorU) hμExp (inv_mul_cancel₀ hμne)

end GeneralMultibrot.UnboundedActualCenterMultiplier
