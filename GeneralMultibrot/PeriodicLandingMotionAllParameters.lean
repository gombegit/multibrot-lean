/-
Continuous actual periodic landing point over all parameters outside the
finite forbidden phase set and actual multiplier-one fibers. The ray itself
is the genuinely extended holomorphic periodic wedge for escaping c.
-/
module

public import GeneralMultibrot.UnbrokenRayContinuity
public import GeneralMultibrot.RepellingRayStability
public import GeneralMultibrot.ParameterFatou

@[expose] public section

open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

/-- Every actual unicritical polynomial has a nonempty filled Julia set, including
escaping-critical-point parameters. -/
theorem filledJulia_nonempty_all {d : ℕ} (hd : 2≤d) (c : ℂ) :
    (filledJuliaSet d c).Nonempty := by
  let P : Polynomial ℂ := formalOrbit d c 1-X
  have hdeg : P.natDegree=d := by
    obtain ⟨hmon,hdeg⟩ := monic_degree_formalOrbit hd 1 c
    rw [pow_one] at hdeg
    have hlt : (X:Polynomial ℂ).natDegree<(formalOrbit d c 1).natDegree := by rw [natDegree_X,hdeg];omega
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,hdeg]
  have hp : 0<P.degree := natDegree_pos_iff_degree_pos.1 (by rw [hdeg];omega)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hp.ne'
  have hfix : PeriodicPointOfPeriod d c z 1 := by
    have he : P.eval z=0 := hz
    dsimp [P] at he
    rw [eval_sub,eval_X,eval_formalOrbit,sub_eq_zero] at he
    exact ⟨by norm_num,he⟩
  exact ⟨z,periodicPoint_bounded_orbit hfix⟩

section
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
include hd C

/-- The genuine physical extended ray is continuous at every positive height. -/
theorem actualPeriodicRay_continuousOn {c u : ℂ} (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) :
    ContinuousOn (actualPeriodicRay d χ c u m) (Ioi 0) := by
  by_cases hc : c∈multibrotSet d
  · have h := continuousOn_ray_any C hu (c:=c)
    rw [greenPotential_zero_of_mem hd hc] at h
    exact h.congr (fun t ht=>by rw [actualPeriodicRay,dite_eq_left hc])
  · obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
    have hH := height_pos_of_escape hd hc
    have hcont : Continuous (fun t : ℝ=>((t/profileHeight d c 0:ℝ):ℂ)) := by fun_prop
    have H : ContinuousOn (fun t : ℝ=>B.R ((t/profileHeight d c 0:ℝ):ℂ)) (Ioi 0) :=
      B.holo.continuousOn.comp hcont.continuousOn
        (fun t (ht : t∈Ioi (0:ℝ))=>rayWedge_real B.ηpos (div_pos ht hH))
    exact H.congr (fun t ht=>escaping_ray_eq_wedge hd hc B ht)

/-- Joint continuity on a parameter subtype of allowed phases, at positive physical height.
At connectedness parameters this follows from high-coordinate agreement; at escaping
parameters the actual jointly lifted profile theorem supplies it. -/
theorem actualPeriodicRay_joint_continuousAt_subtype {u : ℂ} (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    {U : Set ℂ} (hU : ∀ c∈U,PhaseAllowed d φ c u) {c₀ : U} {t₀ : ℝ} (ht₀ : 0<t₀) :
    ContinuousAt (fun v : U × ℝ=>actualPeriodicRay d χ v.1 u m v.2) (c₀,t₀) := by
  by_cases hc₀ : (c₀:ℂ)∈multibrotSet d
  · have hG0 := greenPotential_zero_of_mem hd hc₀
    let J : U × ℝ→ℂ × ℂ := fun v=>(v.1,(Real.exp v.2:ℂ)*u)
    have hJ : Continuous J := by unfold J;fun_prop
    have hJDom : J (c₀,t₀)∈dynamicalRound d :=
      target_any hu (by rw [hG0];exact ht₀)
    have hDopen : IsOpen (dynamicalRound d) := by
      change IsOpen {p : ℂ × ℂ | Real.exp (greenPotential d p.1 0)<‖p.2‖}
      exact isOpen_lt (Real.continuous_exp.comp ((continuous_parameterPotential d hd).comp continuous_fst)) continuous_snd.norm
    have hcomp : ContinuousAt (χ ∘ J) (c₀,t₀) :=
      (C.chi_cont.continuousAt (hDopen.mem_nhds hJDom)).comp hJ.continuousAt
    have hheight : ∀ᶠ v : U × ℝ in 𝓝 (c₀,t₀),greenPotential d v.1 0<v.2 := by
      have hc : Continuous (fun v : U × ℝ=>greenPotential d v.1 0) :=
        (continuous_parameterPotential d hd).comp (continuous_subtype_val.comp continuous_fst)
      exact ((isOpen_lt hc continuous_snd).mem_nhds (by change greenPotential d c₀ 0<t₀;rw [hG0];exact ht₀))
    have he : (fun v : U × ℝ=>actualPeriodicRay d χ v.1 u m v.2)=ᶠ[𝓝 (c₀,t₀)] χ ∘ J := by
      filter_upwards [hheight] with v hv
      exact actualPeriodicRay_eq_high hd C hu hm hper (hU _ v.1.2) hv
    exact hcomp.congr_of_eventuallyEq he
  · exact ContinuousAt.comp
      (f:=fun v : U × ℝ=>((v.1:ℂ),v.2)) (g:=fun v : ℂ × ℝ=>actualPeriodicRay d χ v.1 u m v.2)
      (x:=(c₀,t₀)) (actualPeriodicRay_continuousAt_escape hd C hc₀ hu hm hper (hU _ c₀.2) ht₀)
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- Domain on which the periodic ray must land at a repelling fixed point of its return:
the phase orbit is avoided, and there is no actual multiplier-one return. -/
def LandingDomain (d : ℕ) (φ : ℂ × ℂ→ℂ) (u : ℂ) (m : ℕ) : Set ℂ :=
  {c | PhaseAllowed d φ c u ∧ ¬∃ z,PeriodicPointOfPeriod d c z m ∧ cycleMultiplier d c z m=1}

theorem actualPeriodicRay_repelling_lands {u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) {c : ℂ} (hc : c∈LandingDomain d φ u m) :
    ∃ z,PeriodicPointOfPeriod d c z m ∧ 1<‖cycleMultiplier d c z m‖ ∧
      Tendsto (actualPeriodicRay d χ c u m) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨z,hz,hland⟩ := actualPeriodicRay_lands hd C hu hm hper hc.1 (filledJulia_nonempty_all hd c)
  refine ⟨z,hz,?_,hland⟩
  by_cases hM : c∈multibrotSet d
  · have hland' : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := by
      apply hland.congr'
      exact Eventually.of_forall (fun t=>by rw [actualPeriodicRay,dite_eq_left hM])
    have hsnail := PeriodicRaySnail.periodic_ray_snail hd C hM hu hm hper hland'
    rw [deriv_iterate_eq_cycleMultiplier] at hsnail
    exact hsnail.resolve_left (fun he=>hc.2 ⟨z,hz,he⟩)
  · exact exterior_allFiniteCyclesRepelling hd hM m z hz

/-- The actual periodic landing point is continuous on the full allowed repelling
domain, including paths that leave the Multibrot set. -/
theorem exists_continuous_periodic_landing_all_parameters {u : ℂ} (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) :
    ∃ Y : LandingDomain d φ u m→ℂ,Continuous Y ∧
      ∀ c : LandingDomain d φ u m,PeriodicPointOfPeriod d c (Y c) m ∧
        1<‖cycleMultiplier d c (Y c) m‖ ∧
        Tendsto (actualPeriodicRay d χ c u m) (𝓝[>] 0) (𝓝 (Y c)) := by
  let U := LandingDomain d φ u m
  have hU (c : ℂ) (hc : c∈U) : PhaseAllowed d φ c u := hc.1
  choose Y hY using (fun c : U=>actualPeriodicRay_repelling_lands hd C hu hm hper c.2)
  refine ⟨Y,?_,hY⟩
  rw [continuous_iff_continuousAt]
  intro c₀
  let z₀ := Y c₀
  have hfix := (hY c₀).1.2
  have hrep := (hY c₀).2.1
  have hland := (hY c₀).2.2
  have hne : cycleMultiplier d c₀ z₀ m≠1 := by intro he;rw [he,norm_one] at hrep;exact (lt_irrefl 1) hrep
  obtain ⟨ψ,hψ0,hψ,hperiod⟩ := exists_analytic_periodic_branch hfix hne
  obtain ⟨L,hL,η,hη,δ,hδ,hexp⟩ := uniform_repelling_expansion hrep hψ.continuousAt hψ0 hperiod
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let r := min δ (ε/3)
  have hr : 0<r := lt_min hδ (by positivity)
  have hrδ : r≤δ := min_le_left _ _
  have hrε : r≤ε/3 := min_le_right _ _
  let q : ℝ := (d:ℝ)^m
  have hq : 1<q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
  have hclose : ∀ᶠ t in 𝓝[>] (0:ℝ),‖actualPeriodicRay d χ c₀ u m t-z₀‖<r/4 := by
    simpa only [dist_eq_norm] using hland.eventually (ball_mem_nhds _ (by positivity : 0<r/4))
  obtain ⟨s,hs,hsin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hclose
  change 0<s at hs
  let T := s/(q+1)
  have hT : 0<T := div_pos hs (by linarith)
  have hTs : q*T≤s := by
    dsimp [T]
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0<q+1)]
    nlinarith
  have hseg0 : ∀ t∈Icc T (q*T),‖actualPeriodicRay d χ c₀ u m t-z₀‖<r/2 := by
    intro t ht
    have h := hsin ⟨hT.trans_le ht.1,ht.2.trans hTs⟩
    change ‖actualPeriodicRay d χ c₀ u m t-z₀‖<r/4 at h
    linarith
  have hseg : ∀ᶠ c : U in 𝓝 c₀,∀ t∈Icc T (q*T),‖actualPeriodicRay d χ c u m t-z₀‖<r/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont := actualPeriodicRay_joint_continuousAt_subtype hd C hu hm hper hU (c₀:=c₀)
      (t₀:=t) (hT.trans_le ht.1)
    have hnorm := (hcont.sub (continuousAt_const (y:=z₀))).norm
    exact hnorm.eventually (Iio_mem_nhds (hseg0 t ht))
  have hψlim : Tendsto ψ (𝓝 (c₀:ℂ)) (𝓝 z₀) := by change Tendsto ψ (𝓝 (c₀:ℂ)) (𝓝 (Y c₀)); rw [← hψ0];exact hψ.continuousAt.tendsto
  have hψlimU : Tendsto (fun c : U=>ψ c) (𝓝 c₀) (𝓝 z₀) := hψlim.comp continuous_subtype_val.continuousAt.tendsto
  have hψnear : ∀ᶠ c : U in 𝓝 c₀,‖ψ c-z₀‖<r/2 := by
    simpa only [dist_eq_norm] using hψlimU.eventually (ball_mem_nhds _ (half_pos hr))
  have hηnear : ∀ᶠ c : U in 𝓝 c₀,(c:ℂ)∈ball (c₀:ℂ) η :=
    continuous_subtype_val.continuousAt.tendsto.eventually (ball_mem_nhds _ hη)
  filter_upwards [hseg,hψnear,hηnear] with c hseg' hψ' hc
  change ‖ψ c-z₀‖<r/2 at hψ'
  have hseg'' : ∀ t∈Icc T (q*T),‖actualPeriodicRay d χ c u m t-ψ c‖<r := by
    intro t ht
    have h := hseg' t ht
    have hn := norm_sub_le (actualPeriodicRay d χ c u m t-z₀) (ψ c-z₀)
    rw [sub_sub_sub_cancel_right] at hn
    linarith
  have hC : ContinuousOn (actualPeriodicRay d χ c u m) (Ioi 0) :=
    actualPeriodicRay_continuousOn hd C hu hm hper c.2.1
  have htrap : ∀ t∈Ioc 0 T,‖actualPeriodicRay d χ c u m t-ψ c‖<r := by
    refine lower_ray_tail_trapped hq (by norm_num) hT hr hC hseg'' ?_
    intro t ht he
    have hex := hexp c hc (actualPeriodicRay d χ c u m t)
      (mem_closedBall_iff_norm.2 (he.le.trans hrδ))
    rw [show orbitPoint d c (actualPeriodicRay d χ c u m t) m=actualPeriodicRay d χ c u m (q*t)
      from actualPeriodicRay_shift hd C hu hm hper c.2.1 ht.1,he] at hex
    nlinarith
  have hEvent : ∀ᶠ t : ℝ in 𝓝[>] 0,actualPeriodicRay d χ c u m t∈closedBall (ψ c) r := by
    filter_upwards [mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨T,hT,Subset.rfl⟩] with t ht
    exact mem_closedBall_iff_norm.2 (htrap t ht).le
  have hy := isClosed_closedBall.mem_of_tendsto (hY c).2.2 hEvent
  have hyr : ‖Y c-ψ c‖≤r := mem_closedBall_iff_norm.1 hy
  rw [dist_eq_norm]
  calc
    ‖Y c-z₀‖ ≤ ‖Y c-ψ c‖+‖ψ c-z₀‖ := by
      have h := norm_add_le (Y c-ψ c) (ψ c-z₀)
      rwa [sub_add_sub_cancel] at h
    _ < ε := by linarith

end
end GeneralMultibrot.UnbrokenPeriodicProfile
