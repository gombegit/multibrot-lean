/- A connected genuine repelling branch with no short ray cannot
have multiplier limit 1. The rational rotation is extracted from
one actual ray orbit, then gets transported without rechoosing it.
Adapted from the already verified ActualNeutralRepellingSmall and
the boundary-root argument of Kurik's MLC/SepA.lean (Apache-2.0). -/
module
public import GeneralMultibrot.ActualNeutralRepellingSmall
public import GeneralMultibrot.ActualRootBoundaryArm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ParameterRayClassification
open GeneralMultibrot.ActualOrderedReturnRayOrbit GeneralMultibrot.ActualPeriodicRayBranchLocus
open GeneralMultibrot.ActualGlobalPLY GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualRootBoundaryArm
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.UnboundedPLYActualRays GeneralMultibrot.UnbrokenPeriodicProfile
namespace GeneralMultibrot.ActualRootFixedRotationBranch
set_option maxHeartbeats 2200000

theorem actual_coprime_rotation_exp_ne_one {k:ℕ}(hk:2≤k){a:ℤ}(ha:IsCoprime a (k:ℤ)):
    exp (2*π*I*((a:ℂ)/k))≠1:=by
  intro h
  obtain ⟨v,hv⟩:=Complex.exp_eq_one_iff.1 h
  have hkC:(k:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hV:(2*π*I:ℂ)*((a:ℂ)/k)=(2*π*I:ℂ)*(v:ℂ):=by
    rw [hv]
    ring
  have hE:(a:ℂ)/(k:ℂ)=v:=mul_left_cancel₀ Complex.two_pi_I_ne_zero hV
  have haC:(a:ℂ)=(v:ℂ)*k:=(div_eq_iff hkC).1 hE
  have haI:a=v*(k:ℤ):=by exact_mod_cast haC
  obtain ⟨x,y,hxy⟩:=ha
  have hdiv:(k:ℤ)∣1:=by
    refine ⟨x*v+y,?_⟩
    rw [←hxy,haI]
    ring
  have hkNat:k∣1:=Int.natCast_dvd_natCast.1 hdiv
  have hle:=Nat.le_of_dvd one_pos hkNat
  omega

theorem actual_repelling_connected_branch_not_limit_one {d n:ℕ}(hd:2≤d)(hn:0<n)
    {E:Set ℂ}{r:ℂ}(hE:IsPreconnected E)(hEr:r∈closure E)(hEM:E⊆multibrotSet d)
    {X:ℂ→ℂ}(hX:∀c∈E,ContinuousAt X c)
    (hExact:∀c∈E,ExactPeriodicPoint d c (X c) n)
    (hRep:∀c∈E,1<‖cycleMultiplier d c (X c) n‖)
    (hFix:∀c∈E,∀ᶠ t in 𝓝 c,orbitPoint d t (X t) n=X t)
    (hShort:∀c∈E,∀u:ℂ,‖u‖=1→u^(d^n)=u→
      ¬Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (X c)))
    (hLim:Tendsto (fun c=>cycleMultiplier d c (X c) n) (𝓝[E]r) (𝓝 1)):False:=by
  have hF:(𝓝[E]r).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hEr
  obtain ⟨c₀,hc₀⟩:E.Nonempty:=closure_nonempty_iff.1 ⟨r,hEr⟩
  obtain ⟨u,hu,⟨m,hm,hAP⟩,huL⟩:=repelling_periodic_ray_accessible hd hn
    (globalChart d hd) (hEM hc₀) (hExact c₀ hc₀).periodic.2 (hRep c₀ hc₀)
  obtain ⟨A,hA⟩:=exists_real_angle hu
  have hAL:A∈landingAngles d hd c₀ (X c₀):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ (phaseAngle A)) _ _
    rwa [hA]
  let k:=Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)
  have hk:0<k:=relative_phase_period_pos hm (by rwa [hA])
  have hk2:2≤k:=by
    by_contra! h
    have he:k=1:=by omega
    have hP:IsPeriodicPt (fun z:ℂ=>z^(d^n)) k (phaseAngle A):=Function.iterate_minimalPeriod
    rw [he,IsPeriodicPt,Function.iterate_one,hA] at hP
    exact hShort c₀ hc₀ u hu hP huL
  have hμ:cycleMultiplier d c₀ (X c₀) n≠0:=
    norm_ne_zero_iff.1 ((zero_lt_one.trans (hRep c₀ hc₀)).ne')
  obtain ⟨a,θ,hcop,hθ,_,hPhases⟩:=actual_ordered_return_orbit hd hk (hEM hc₀)
    (hExact c₀ hc₀).periodic.2 hμ hAL (show Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)=k from rfl)
  have hLandAll(c:ℂ)(hc:c∈E):A∈landingAngles d hd c (X c):=
    actual_lands_const_on_branch hd hk2 hE hEM hX hExact hRep hFix hc₀ hAL rfl c hc
  have hFilled(c:ℂ)(hc:c∈E):X c∈filledJuliaSet d c:=by
    have h:=frontier_subset_closure (repelling_point_frontier hd hn (hExact c hc).periodic.2 (hRep c hc))
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hDisk(c:ℂ)(hc:c∈E):∃ L:ℂ,exp L=cycleMultiplier d c (X c) n∧
      ‖L-2*π*I*((a:ℂ)/k)‖^2≤(2*((n:ℝ)*Real.log d)/(k:ℝ))*L.re:=by
    have hLandOrbit(j:ℤ):θ j∈landingAngles d hd c (X c):=by
      obtain ⟨i,hi⟩:=hPhases j
      have hL:=phase_lands_iterate hd (hEM hc) (hLandAll c hc) (n*i.val)
      have hIt:orbitPoint d c (X c) (n*i.val)=X c:=
        (show IsPeriodicPt (criticalIter d c) n (X c) from (hExact c hc).periodic.2).mul_const i.val
      rw [hIt] at hL
      have hp:phaseAngle ((d:ℝ)^(n*i.val)*A)=phaseAngle (θ j):=by
        rw [show (d:ℝ)^(n*i.val)=((d^(n*i.val):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hi]
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^(n*i.val)*A))) (𝓝[>]0) (𝓝 (X c)) at hL
      rw [hp] at hL
      exact hL
    exact actual_global_PLY_disk hd hn (hEM hc) (hExact c hc).periodic.2 (hRep c hc)
      (hFilled c hc) hk hcop hθ hLandOrbit
  choose! L hL using hDisk
  exact actual_fixed_rotation_PLY_obstruction (F:=𝓝[E]r)
    (actual_coprime_rotation_exp_ne_one hk2 hcop)
    ( (show ∀ᶠ c in 𝓝[E]r,c∈E from self_mem_nhdsWithin).mono fun c hc=>hL c hc) hLim

end GeneralMultibrot.ActualRootFixedRotationBranch
