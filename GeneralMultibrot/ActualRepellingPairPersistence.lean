/-
A genuine repelling co-landing pair persists locally, even when the
initial parameter happens to have some different multiplier-one return.
Only the finite exceptional fiber is removed from nearby parameters.
-/
module
public import GeneralMultibrot.ActualRepellingColandingLocus
public import GeneralMultibrot.RepellingRayContinuation
public import GeneralMultibrot.HyperbolicComponents

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RepellingRayContinuation
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ActualLandingPhasePeriod

namespace GeneralMultibrot.ActualRepellingPairPersistence
set_option maxHeartbeats 1500000

theorem eventual_phaseAllowed_of_repelling {d n : ℕ} (hd : 2≤d) {c₀ z₀ u : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1) (hn : 0<n)
    (hP : u^(d^n)=u) (hfix : orbitPoint d c₀ z₀ n=z₀)
    (hRep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u) (𝓝[>] 0) (𝓝 z₀)) :
    ∀ᶠ c in 𝓝 c₀,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u := by
  let C := globalChart d hd
  have hp (i : Fin n) : c₀∉closure (phaseParameters d
    (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) := by
    let z := orbitPoint d c₀ z₀ i.val
    let v := u^(d^i.val)
    have hv : ‖v‖=1 := by dsimp [v];rw [norm_pow,hu,one_pow]
    have hVP : v^(d^n)=v := by dsimp [v];rw [← pow_mul,mul_comm,pow_mul,hP]
    have hz : orbitPoint d c₀ z n=z := by
      dsimp [z]
      rw [← orbitPoint_add,Nat.add_comm n i.val,orbitPoint_add,hfix]
    have hRep' : 1<‖cycleMultiplier d c₀ z n‖ := by
      dsimp [z]
      rwa [cycleMultiplier_periodic_shift (show PeriodicPointOfPeriod d c₀ z₀ n from ⟨hn,hfix⟩)]
    have hvL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ v) (𝓝[>] 0) (𝓝 z) :=
      image_ray_lands hd C hc₀ hu i.val hL
    exact periodic_phase_cannot_accumulate_at_repelling_landing hd C hc₀ hv hn hVP hz hRep' hvL
  have hE : ∀ᶠ c in 𝓝 c₀,∀ i : Fin n,c∉phaseParameters d
    (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)) := by
    apply Filter.eventually_all.2
    intro i
    have H : ∀ᶠ c in 𝓝 c₀,c∉closure (phaseParameters d
      (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) :=
      isClosed_closure.isOpen_compl.mem_nhds (hp i)
    exact H.mono (fun c hc h=>hc (subset_closure h))
  filter_upwards [hE] with c hc
  intro i
  rw [periodic_phase_mod hd hP i]
  exact hc ⟨i%n,Nat.mod_lt _ hn⟩

/-- An allowed periodic ray at a repelling connectedness parameter
continues to the same analytic repelling branch across all nearby
parameters, even when other branches happen to be parabolic. -/
theorem eventually_unbroken_ray_lands_on_repelling_branch {d n : ℕ}
    (hd : 2≤d) {c₀ z₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hn : 0<n) (hP : u^(d^n)=u) (hfix : orbitPoint d c₀ z₀ n=z₀)
    (hRep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u) (𝓝[>] 0) (𝓝 z₀))
    {ψ : ℂ→ℂ} (hψ : ContinuousAt ψ c₀) (hψ0 : ψ c₀=z₀)
    (hψfix : ∀ᶠ c in 𝓝 c₀,orbitPoint d c (ψ c) n=ψ c) :
    ∀ᶠ c in 𝓝 c₀,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u ∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n)
        (𝓝[>] 0) (𝓝 (ψ c)) := by
  let C := globalChart d hd
  let χ := fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ := fun p : ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hAllow := eventual_phaseAllowed_of_repelling hd hc₀ hu hn hP hfix hRep hL
  obtain ⟨L,hL1,η,hη,r,hr,hexp⟩ := uniform_repelling_expansion hRep hψ hψ0 hψfix
  obtain ⟨T₀,hT₀,hTail⟩ := periodic_ray_persistent_tail hd C hc₀ hu hn hP hfix hRep hL
    (r/2) (half_pos hr)
  let q := (d:ℝ)^n
  have hq : 1<q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hq0 : 0<q := zero_lt_one.trans hq
  let T := T₀/q
  have hT : 0<T := div_pos hT₀ hq0
  have hQT : q*T=T₀ := by dsimp [T];field_simp
  have hG : ∀ᶠ c in 𝓝 c₀,greenPotential d c 0<T :=
    (continuous_parameterPotential d hd).continuousAt.eventually
      (Iio_mem_nhds (show greenPotential d c₀ 0<T by rw [greenPotential_zero_of_mem hd hc₀];exact hT))
  have hψnear : ∀ᶠ c in 𝓝 c₀,‖ψ c-z₀‖<r/2 := by
    have h := hψ.tendsto
    rw [hψ0] at h
    simpa only [dist_eq_norm] using h.eventually (ball_mem_nhds _ (half_pos hr))
  filter_upwards [hAllow,hTail,hG,hψnear,ball_mem_nhds c₀ hη] with c hA hTail' hG' hψ' hη'
  let R := actualPeriodicRay d χ c u n
  have hSegment (t : ℝ) (ht : t∈Icc T (q*T)) : ‖R t-ψ c‖<r := by
    have hgt : greenPotential d c 0<t := hG'.trans_le ht.1
    have hHigh := actualPeriodicRay_eq_high hd C hu hn hP hA hgt
    have hnear := hTail' t ⟨hgt,ht.2.trans_eq hQT⟩
    change ‖rayPt χ c u t-z₀‖<r/2 at hnear
    change R t=rayPt χ c u t at hHigh
    rw [hHigh]
    have htri := norm_sub_le (rayPt χ c u t-z₀) (ψ c-z₀)
    rw [sub_sub_sub_cancel_right] at htri
    linarith
  have htrap : ∀ t∈Ioc 0 T,‖R t-ψ c‖<r := by
    refine lower_ray_tail_trapped hq le_rfl hT hr
      (actualPeriodicRay_continuousOn hd C hu hn hP hA) hSegment ?_
    intro t ht he
    have h := hexp c hη' (R t) (mem_closedBall_iff_norm.2 he.le)
    rw [show orbitPoint d c (R t) n=R (q*t) from actualPeriodicRay_shift hd C hu hn hP hA ht.1,he] at h
    nlinarith
  obtain ⟨w,hw,hWL⟩ := actualPeriodicRay_lands hd C hu hn hP hA (filledJulia_nonempty_all hd c)
  have hwBall : w∈closedBall (ψ c) r := by
    apply isClosed_closedBall.mem_of_tendsto hWL
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    exact mem_closedBall_iff_norm.2 (htrap t ht).le
  have h := hexp c hη' w hwBall
  rw [hw.2] at h
  have he : w=ψ c := by
    by_contra he
    have hp : 0<‖w-ψ c‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
    nlinarith
  exact ⟨hA,he ▸ hWL⟩

theorem eventually_repelling_pair_colands_off_parabolic {d n : ℕ} (hd : 2≤d)
    {c₀ z₀ u v : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hn : 0<n) (hP : u^(d^n)=u) (hP' : v^(d^n)=v)
    (hfix : orbitPoint d c₀ z₀ n=z₀) (hRep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    (hL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ u) (𝓝[>] 0) (𝓝 z₀))
    (hL' : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c₀ v) (𝓝[>] 0) (𝓝 z₀)) :
    ∀ᶠ c in 𝓝 c₀,c∉parabolicReturnParameters d n→c∈repellingColandingLocus d hd n u v := by
  have hne : cycleMultiplier d c₀ z₀ n≠1 := by intro he;rw [he,norm_one] at hRep;exact lt_irrefl _ hRep
  obtain ⟨ψ,hψ0,hψ,hper⟩ := exists_analytic_periodic_branch hfix hne
  have hψC := hψ.continuousAt
  have h1 := eventually_unbroken_ray_lands_on_repelling_branch hd hc₀ hu hn hP hfix hRep hL
    hψC hψ0 hper
  have h2 := eventually_unbroken_ray_lands_on_repelling_branch hd hc₀ hv hn hP' hfix hRep hL'
    hψC hψ0 hper
  have hμC : ContinuousAt (fun c=>cycleMultiplier d c (ψ c) n) c₀ :=
    (continuous_cycleMultiplier_joint d n).continuousAt.comp (continuousAt_id.prodMk hψC)
  have hμ : ∀ᶠ c in 𝓝 c₀,1<‖cycleMultiplier d c (ψ c) n‖ :=
    hμC.norm.eventually (Ioi_mem_nhds (by change 1<‖cycleMultiplier d c₀ (ψ c₀) n‖;rw [hψ0];exact hRep))
  filter_upwards [h1,h2,hper,hμ] with c hc hc' hper' hμ' hNoPar
  exact ⟨⟨hc.1,hNoPar⟩,⟨hc'.1,hNoPar⟩,ψ c,⟨hn,hper'⟩,hμ',hc.2,hc'.2⟩

end GeneralMultibrot.ActualRepellingPairPersistence
