/- Genuine endpoint removal for a finite multi-star parameter base.
Every marked parameter endpoint has a distinct co-landing companion
on the true interior base. Satellite roots have one neutral short
angular orbit; primitive roots two at most. No continuity across the
parabolic endpoint is assumed for the old marked rays. -/
module
public import GeneralMultibrot.ActualBornShortPhaseSelection
public import GeneralMultibrot.ActualPrimitiveBoundarySections
public import GeneralMultibrot.ActualSatelliteBoundarySectionGeneral
public import GeneralMultibrot.ActualRepellingShortPhaseConst
public import GeneralMultibrot.ActualRootFixedRotationBranch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRootBoundaryArm GeneralMultibrot.ActualRootFixedRotationBranch
open GeneralMultibrot.ActualBornShortPhaseSelection GeneralMultibrot.ActualNeutralShortOrbits
open GeneralMultibrot.ActualPrimitiveBoundarySections GeneralMultibrot.ActualSatelliteBoundarySectionGeneral
open GeneralMultibrot.ActualRepellingShortPhaseConst GeneralMultibrot.UnboundedActualNamedNeutralOrbit
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualDividingBaseRootOff
set_option maxHeartbeats 3300000

theorem actual_primitive_born_cycles_distinct {d p:ℕ}{U:Set ℂ}{r b:ℂ}
    (hb:ExactPeriodicPoint d r b p){X Y:ℂ→ℂ}
    (hXt:Tendsto X (𝓝[U]r) (𝓝 b))(hYt:Tendsto Y (𝓝[U]r) (𝓝 b))
    (hNe:∀ᶠ c in 𝓝[U]r,X c≠Y c):
    ∀ᶠ c in 𝓝[U]r,∀i < p,Y c≠orbitPoint d c (X c) i:=by
  have hFor(i:ℕ)(hi:i∈Finset.range p):∀ᶠ c in 𝓝[U]r,Y c≠orbitPoint d c (X c) i:=by
    by_cases h0:i=0
    · simpa [h0,orbitPoint_zero,ne_comm] using hNe
    · have hB:b≠orbitPoint d r b i:=by
        intro he
        have hP:IsPeriodicPt (criticalIter d r) i b:=he.symm
        have hDiv:=hP.minimalPeriod_dvd
        rw [hb.2] at hDiv
        exact (not_le_of_gt (Finset.mem_range.1 hi)) (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hDiv)
      have hF:Tendsto (fun c=>orbitPoint d c (X c) i) (𝓝[U]r) (𝓝 (orbitPoint d r b i)):=
        (continuous_orbitPoint_joint d i).continuousAt.tendsto.comp ((show Tendsto (id:ℂ→ℂ) (𝓝[U]r) (𝓝 r) from nhdsWithin_le_nhds).prodMk_nhds hXt)
      exact (hYt.prodMk_nhds hF).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds (show (b,orbitPoint d r b i)∈(diagonal ℂ)ᶜ from hB))
  exact ((Finset.eventually_all (Finset.range p)).2 hFor).mono fun c hc i hi=>hc i (Finset.mem_range.2 hi)

/-- On an actual connected repelling arm, once a genuine exact branch
has no short rays at one point, it has none everywhere on the arm. -/
theorem actual_no_short_branch_arm_contradiction {d n:ℕ}(hd:2 ≤ d)(hn:0 < n)
    {L:Set ℂ}{r:ℂ}(hLc:IsPreconnected L)(hrL:r∈closure L)(hLM:L⊆multibrotSet d)
    (hRep:∀c∈L,∀z:ℂ,∀k:ℕ,PeriodicPointOfPeriod d c z k→1<‖cycleMultiplier d c z k‖)
    {X:ℂ→ℂ}(hXC:∀c∈L,ContinuousAt X c)(hExact:∀c∈L,ExactPeriodicPoint d c (X c) n)
    (hFix:∀c∈L,∀ᶠ t in 𝓝 c,orbitPoint d t (X t) n=X t)
    (hμ:Tendsto (fun c=>cycleMultiplier d c (X c) n) (𝓝[L]r) (𝓝 1))
    {c₀:ℂ}(hc₀:c₀∈L)(hNo:∀u:ℂ,¬ShortLanding d hd c₀ (X c₀) n u):False:=by
  apply actual_repelling_connected_branch_not_limit_one hd hn hLc hrL hLM hXC hExact
    (fun c hc=>hRep c hc _ _ (hExact c hc).periodic) hFix ?_ hμ
  intro c hc u hu huP hL
  have he:=actual_short_phase_const_on_all_repelling_branch hd hn hLc hLM hRep hXC hExact hFix hu huP hc₀ hc
  exact hNo u ⟨hu,huP,he.mpr hL⟩

theorem actual_dividing_root_off {d p q:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {U K:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {r b a:ℂ}(hr:r∉U)(hrM:r∈multibrotSet d)
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    {A:ℝ}(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    {v:ℂ}(hv:‖v‖=1)(hvP:v^(d^(p*q))=v)(hAv:phaseAngle A≠v)
    (hCol:∀c∈U∩multibrotSet d,∃y:ℂ,
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A)) (𝓝[>]0) (𝓝 y)∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 y))
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKM:K⊆multibrotSet d)
    (ha:a∈K∩U)(hRep:∀c∈K∩U,c∈RepellingInfinite d)
    {ρ:ℝ}(hρ:0 < ρ)(hKU:K\{r}∩ball r ρ⊆U):r∉K:=by
  intro hrK
  have hn:0 < p*q:=Nat.mul_pos hb.1 hq
  have har:a≠r:=fun he=>hr (he ▸ ha.2)
  have hRoot:cycleMultiplier d r b (p*q)=1:=by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  by_cases hSat:2 ≤ q
  · obtain ⟨ε,hε,X,hXc,hXt,hμt,hExact⟩:=actual_satellite_boundary_section_general hd hSat hUo hUs hr hb hPrim
    have hNo:=actual_born_short_from_neutral hd hn hrM hRoot hXt
    obtain ⟨δ,hδ,hδN⟩:=Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hNo)
    obtain ⟨L,hLK,hLr,hLc,hrL⟩:=actual_boundary_arm hK hKc hrK ha.1 har (lt_min hρ (lt_min hε hδ))
    have hLU:L⊆U:=fun c hc=>hKU ⟨hLK hc,ball_subset_ball (min_le_left _ _) (hLr hc)⟩
    have hLε:L⊆U∩ball r ε:=fun c hc=>⟨hLU hc,ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hLr hc)⟩
    have hLδ:L⊆ball r δ:=fun c hc=>ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hLr hc)
    have hLopen:IsOpen (U∩ball r ε):=hUo.inter isOpen_ball
    have hLM:L⊆multibrotSet d:=fun c hc=>hKM (hLK hc).1
    have hXC:∀c∈L,ContinuousAt X c:=fun c hc=>(hXc c (hLε hc)).continuousAt (hLopen.mem_nhds (hLε hc))
    have hFix:∀c∈L,∀ᶠ t in 𝓝 c,orbitPoint d t (X t) (p*q)=X t:=
      fun c hc=>(show ∀ᶠ t in 𝓝 c,t∈U∩ball r ε from hLopen.mem_nhds (hLε hc)).mono fun t ht=>(hExact t ht).periodic.2
    have hOne:neutralShortPhases d hd r (p*q)⊆phaseOrbit d (p*q) (phaseAngle A):=by
      intro u hu
      exact actual_neutral_rays_named_orbit hd hSat E hE hb hPrim hAP hAL u hu.1 hu.2.2
    have hShort:∀c∈L,∀u:ℂ,‖u‖=1→u^(d^(p*q))=u→
      ¬Tendsto (rayPt χ c u) (𝓝[>]0) (𝓝 (X c)):=by
      intro c hc u hu huP hL
      apply actual_satellite_born_no_short hd (hLM hc) (hExact c (hLε hc))
        (norm_phaseAngle A) hv hAP hvP hAv (hCol c ⟨hLU hc,hLM hc⟩)
        (fun w hw=>hδN c (hLδ hc) (hLU hc) (hLM hc) w hw.1 hw.2.1 hw.2.2) hOne u
      exact ⟨hu,huP,hL⟩
    exact actual_repelling_connected_branch_not_limit_one hd hn hLc hrL hLM hXC
      (fun c hc=>hExact c (hLε hc))
      (fun c hc=>(hRep c ⟨(hLK hc).1,hLU hc⟩).2.1 _ _ (hExact c (hLε hc)).periodic)
      hFix hShort (hμt.mono_left (nhdsWithin_mono _ hLU))
  · have hq1:q=1:=by omega
    subst q
    simp only [Nat.mul_one] at hAP hvP hn hRoot
    have hμ:cycleMultiplier d r b p=1:=IsPrimitiveRoot.one_right_iff.1 hPrim
    obtain ⟨B,hBN,hBP,hTwo⟩:=actual_primitive_short_neutral_two_orbits hd E hE hb hμ
      ⟨norm_phaseAngle A,⟨p,hb.1,hAP⟩,hAL⟩
    obtain ⟨ε,hε,X,Y,hXc,hYc,hXt,hYt,hμXt,hμYt,hExact⟩:=
      actual_primitive_boundary_sections hd hUo hUs hr hb hμ
    have hE:∀ᶠ c in 𝓝[U]r,X c≠Y c:=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds r hε)] with c hc hcε
      exact (hExact c ⟨hc,hcε⟩).2.2
    have hDiff:=actual_primitive_born_cycles_distinct hb hXt hYt hE
    have hXn:=actual_born_short_from_neutral hd hb.1 hrM hμ hXt
    have hYn:=actual_born_short_from_neutral hd hb.1 hrM hμ hYt
    obtain ⟨δ,hδ,hδN⟩:=Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hDiff.and (hXn.and hYn)))
    obtain ⟨L,hLK,hLr,hLc,hrL⟩:=actual_boundary_arm hK hKc hrK ha.1 har (lt_min hρ (lt_min hε hδ))
    have hLU:L⊆U:=fun c hc=>hKU ⟨hLK hc,ball_subset_ball (min_le_left _ _) (hLr hc)⟩
    have hLε:L⊆U∩ball r ε:=fun c hc=>⟨hLU hc,ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hLr hc)⟩
    have hLδ:L⊆ball r δ:=fun c hc=>ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hLr hc)
    have hLopen:IsOpen (U∩ball r ε):=hUo.inter isOpen_ball
    have hLM:L⊆multibrotSet d:=fun c hc=>hKM (hLK hc).1
    have hAll:∀c∈L,∀z:ℂ,∀k:ℕ,PeriodicPointOfPeriod d c z k→1<‖cycleMultiplier d c z k‖:=
      fun c hc=>(hRep c ⟨(hLK hc).1,hLU hc⟩).2.1
    obtain ⟨c₀,hc₀⟩:L.Nonempty:=closure_nonempty_iff.1 ⟨r,hrL⟩
    have hN:=hδN c₀ (hLδ hc₀) (hLU hc₀)
    obtain hNoX|hNoY:=actual_primitive_one_born_no_short hd (hLM hc₀) (hExact c₀ (hLε hc₀)).1 (hExact c₀ (hLε hc₀)).2.1
      hN.1 (norm_phaseAngle A) hv hAP hvP hAv hBN hBP (hCol c₀ ⟨hLU hc₀,hLM hc₀⟩)
      (fun u hu=>hN.2.1 (hLM hc₀) u hu.1 hu.2.1 hu.2.2)
      (fun u hu=>hN.2.2 (hLM hc₀) u hu.1 hu.2.1 hu.2.2) hTwo
    · exact actual_no_short_branch_arm_contradiction hd hb.1 hLc hrL hLM hAll
        (fun c hc=>(hXc c (hLε hc)).continuousAt (hLopen.mem_nhds (hLε hc)))
        (fun c hc=>(hExact c (hLε hc)).1)
        (fun c hc=>(show ∀ᶠ t in 𝓝 c,t∈U∩ball r ε from hLopen.mem_nhds (hLε hc)).mono fun t ht=>(hExact t ht).1.periodic.2)
        (hμXt.mono_left (nhdsWithin_mono _ hLU)) hc₀ hNoX
    · exact actual_no_short_branch_arm_contradiction hd hb.1 hLc hrL hLM hAll
        (fun c hc=>(hYc c (hLε hc)).continuousAt (hLopen.mem_nhds (hLε hc)))
        (fun c hc=>(hExact c (hLε hc)).2.1)
        (fun c hc=>(show ∀ᶠ t in 𝓝 c,t∈U∩ball r ε from hLopen.mem_nhds (hLε hc)).mono fun t ht=>(hExact t ht).2.1.periodic.2)
        (hμYt.mono_left (nhdsWithin_mono _ hLU)) hc₀ hNoY

end GeneralMultibrot.ActualDividingBaseRootOff
