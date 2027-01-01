/- Actual old disk mark starts on the finite satellite contact cycle. -/
module
public import GeneralMultibrot.UnboundedCenterContactBranch
public import GeneralMultibrot.CenterContactClassification
public import GeneralMultibrot.UnboundedActualCenterPortraitRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.UnboundedActualDiskParentContact
open ActualParameterBoettcher ActualDynamicalBoettcher ActualWakeHyperbolicSupport
open ParameterRaysCore CenterContactDynamics ActualShortestPortraitSector UnboundedParameterChart UnboundedCenterOmission
open ActualSatelliteContactMarkMatching UnboundedCenterContactBranch CenterContactClassification
set_option maxHeartbeats 1800000

/-- A genuine old period-p branch approaching the old parabolic cycle
in the physical child cap is on the contact cycle at the center.
The phase is not assumed to be the critical Fatou phase. -/
theorem actual_parent_disk_starts_contact {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c r b : ℂ} (hc : IsCenter d c (p*k))
    (hContact : (phaseContacts d c (p*k) 0).Nonempty)
    (hr : r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb : ExactPeriodicPoint d r b p) (hPrim : IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (A : HyperbolicMultiplierChart d (p*k) c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall 0 1)) (hEq : EqOn F A.ψ (ball 0 1))
    (hInj : InjOn F (closedBall 0 1)) (hF1 : F 1=r)
    {O : ℂ→ℂ} (hO : ContinuousOn O (ball 0 1))
    (hOp : ∀ w∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ w) (O w) p)
    {a : ℕ} (hLimit : Tendsto O (𝓝[ball (0:ℂ) 1] 1) (𝓝 (orbitPoint d r b a))) :
    ∃ j : ℕ,j<p*k ∧ O 0∈phaseContacts d c (p*k) j := by
  have hp := hb.1
  have hn : 0<p*k := Nat.mul_pos hp (by omega)
  obtain ⟨q,hq,hqp,C,z,hC0,hz0,hC,hz,hH,hZ,hEnd,i,γ,hγ,hγa,hγp,𝒰,h𝒰,hzt,hGerm⟩ :=
    actual_satellite_center_physical_parent_match hd hk E hE hc hContact hr hb hPrim
  obtain ⟨L,hL,hL0,hLp,hNear,hT⟩ :=
    actual_center_chart_branch_from_contact_path hd hn hc hqp A hF hEq hInj hF1
      hC0 hz0 hC hz hH hZ hEnd h𝒰 hGerm
  let w := fun t : ℝ=>A.χ (C t)
  have hW : ∀ᶠ t in 𝒰,w t∈ball (0:ℂ) 1 := hNear.mono fun _ ht=>ht.1
  have hWT : Tendsto w 𝒰 (𝓝[ball (0:ℂ) 1] 1) := tendsto_nhdsWithin_iff.2 ⟨hT,hW⟩
  have hOT : Tendsto (fun t=>O (w t)) 𝒰 (𝓝 (orbitPoint d r b a)) := hLimit.comp hWT
  have hCT : Tendsto C 𝒰 (𝓝 r) := hEnd.mono_left h𝒰
  let e : ℕ := ((i%p+p)-(a%p))%p
  have he : (e+a)%p=i%p := by
    dsimp [e]
    have h1 := Nat.mod_lt i hp
    have h2 := Nat.mod_lt a hp
    have he : i%p+p-a%p+a%p=i%p+p := by omega
    calc
      ((i%p+p-a%p)%p+a)%p=(i%p+p-a%p+a)%p := Nat.mod_add_mod _ _ _
      _=(i%p+p-a%p+a%p)%p := (Nat.add_mod_mod _ _ _).symm
      _=(i%p+p)%p := by rw [he]
      _=i%p := by simp [Nat.add_mod]
  have hqEq : orbitPoint d r (orbitPoint d r b a) e=γ r := by
    rw [←orbitPoint_add,hγ]
    rw [orbitPoint_mod_period hb.periodic (e+a),orbitPoint_mod_period hb.periodic i,he]
  let M := fun ζ : ℂ=>orbitPoint d (A.ψ ζ) (O ζ) e
  have hMC : ContinuousOn M (ball 0 1) :=
    (continuous_orbitPoint_joint d e).continuousOn.comp (A.ψ_analytic.continuousOn.prodMk hO) (mapsTo_univ _ _)
  have hMP : ∀ ζ∈ball (0:ℂ) 1,orbitPoint d (A.ψ ζ) (M ζ) p=M ζ :=
    fun ζ hζ=>(exact_periodic_shift (hOp ζ hζ) e).periodic.2
  have hMT : Tendsto (fun t=>M (w t)) 𝒰 (𝓝 (γ r)) := by
    rw [←hqEq]
    refine ((continuous_orbitPoint_joint d e).continuousAt.tendsto.comp (hCT.prodMk_nhds hOT)).congr' ?_
    exact hNear.mono fun t ht=>by change orbitPoint d (C t) (O (w t)) e=orbitPoint d (A.ψ (w t)) (O (w t)) e;rw [ht.2.1]
  have hGT : Tendsto (fun t=>γ (C t)) 𝒰 (𝓝 (γ r)) := hγa.continuousAt.tendsto.comp hCT
  have hμ : cycleMultiplier d r (γ r) p≠1 := by
    rw [hγ,cycleMultiplier_periodic_shift hb.periodic]
    intro h
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one 1 (by rw [h,one_pow])))
  have hUnique := (hCT.prodMk_nhds (hMT.prodMk_nhds hGT)).eventually (simplePeriodic_unique_near hμ)
  have hAgree : ∀ᶠ t in 𝒰,M (w t)=L (w t) := by
    filter_upwards [hNear,hUnique,hCT.eventually hγp] with t ht hu hg
    rw [ht.2.2]
    have h := hMP _ ht.1
    rw [ht.2.1] at h
    exact hu h hg
  obtain ⟨t,ht,hEqAt⟩ := (hW.and hAgree).exists
  let U := ball (0:ℂ) 1
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.1 ((convex_ball (0:ℂ) 1).isConnected (nonempty_ball.2 one_pos))
  let aC : U→ℂ := fun ζ=>A.ψ ζ
  let x : U→ℂ := fun ζ=>M ζ
  let y : U→ℂ := fun ζ=>L ζ
  have haC : Continuous aC := continuousOn_iff_continuous_domRestrict.1 A.ψ_analytic.continuousOn
  have hx : Continuous x := continuousOn_iff_continuous_domRestrict.1 hMC
  have hy : Continuous y := continuousOn_iff_continuous_domRestrict.1 hL.continuousOn
  have hSep : ∀ ζ : U,cycleMultiplier d (aC ζ) (x ζ) p≠1 := by
    intro ζ he
    have hHyp := connectedComponentIn_subset _ _ (A.ψ_maps ζ.2)
    have hh := no_unit_multiplier_on_hyperbolic hd hHyp ⟨hp,hMP ζ ζ.2⟩
    exact hh (he ▸ norm_one)
  have hXY := continuous_mark_lifts_agree (d:=d) (n:=p) haC hx hy
    (fun ζ=>hMP ζ ζ.2) (fun ζ=>(hLp ζ ζ.2).periodic.2) hSep
    (show x (⟨w t,ht⟩:U)=y (⟨w t,ht⟩:U) from hEqAt)
  have hEq0 : M 0=L 0 := hXY ⟨0,mem_ball_self one_pos⟩
  have hcHyp := hc.hasAttractingCycle hd
  have hCenter : A.center=c := (A.center_unique hd (mem_connectedComponentIn hcHyp)
    ((attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num)).trans (hc.multiplier_zero hd))).symm
  have hψ0 : A.ψ 0=c := A.ψ_zero.trans hCenter
  have hqO : orbitPoint d c (O 0) e=q := by rw [←hψ0,←hL0];exact hEq0
  let e' := p-e
  have he' : e'+e=p := by unfold e';have := Nat.mod_lt ((i%p+p)-(a%p)) hp;dsimp [e] at *;omega
  have hOq : O 0=orbitPoint d c q e' := by
    rw [←hqO,←orbitPoint_add,he',←hψ0]
    exact (hOp 0 (mem_ball_self one_pos)).periodic.2.symm
  obtain ⟨q₀,g,hq₀,hg,hgN,hRep,hContacts,_⟩ := actual_center_contact_classification hd hc hContact
  have hq1 : q=orbitPoint d c q₀ 1 := mem_singleton_iff.1 (hContacts 1 ▸ hq)
  let j := (e'+1)%(p*k)
  have hq₀N : PeriodicPointOfPeriod d c q₀ (p*k) := ⟨hn,by
    obtain ⟨l,hl⟩ := hgN
    rw [hl]
    exact (show IsPeriodicPt (criticalIter d c) g q₀ from hq₀.periodic.2).mul_const l⟩
  refine ⟨j,Nat.mod_lt _ hn,?_⟩
  rw [hContacts j,hOq,hq1,←orbitPoint_add,mem_singleton_iff]
  exact orbitPoint_mod_period hq₀N (e'+1)

end GeneralMultibrot.UnboundedActualDiskParentContact
