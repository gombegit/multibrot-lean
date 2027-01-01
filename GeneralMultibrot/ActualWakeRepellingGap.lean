/-
The actual repelling co-landing branch inside a characteristic wake
cannot tend to a neutral cycle at a finite interior exceptional
parameter. This rules out spurious root assignment inside the wake.
The reciprocal multiplier has a removable puncture and a strict
maximum modulus bound, which gives a uniform local repelling gap.
-/
module
public import GeneralMultibrot.ActualRepellingWakeSeparator
public import GeneralMultibrot.UnboundedParameterChart
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualWakeRepellingGap
set_option maxHeartbeats 1600000

/-- Holomorphic, not merely continuous, landing of the actual periodic
external phase on the genuine permitted repelling parameter domain. -/
theorem analytic_periodic_landing_actual {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) (hn : 0<n) (hP : u^(d^n)=u) :
    let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n
    ∃ Y : ℂ→ℂ,AnalyticOnNhd ℂ Y D∧∀ c∈D,
      PeriodicPointOfPeriod d c (Y c) n ∧ 1<‖cycleMultiplier d c (Y c) n‖ ∧
        Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n) (𝓝[>] 0) (𝓝 (Y c)) := by
  classical
  let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n
  have hDo : IsOpen D := actual_landingDomain_open hd E hE hu hn hP
  obtain ⟨Y,hY,hYspec⟩ := exists_continuous_periodic_landing_all_parameters hd (globalChart d hd) hu hn hP
  let P : ℂ→ℂ := fun c=>if h : c∈D then Y ⟨c,h⟩ else 0
  have hPe (c : ℂ) (hc : c∈D) : P c=Y ⟨c,hc⟩ := dite_eq_left hc
  have hPc : ContinuousOn P D := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact hY.congr (fun c=>(hPe c c.2).symm)
  have hPspec (c : ℂ) (hc : c∈D) :
      PeriodicPointOfPeriod d c (P c) n ∧ 1<‖cycleMultiplier d c (P c) n‖ ∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n) (𝓝[>] 0) (𝓝 (P c)) := by
    rw [hPe c hc];exact hYspec ⟨c,hc⟩
  refine ⟨P,?_,hPspec⟩
  intro c hc
  have hPcont := hPc.continuousAt (hDo.mem_nhds hc)
  have hM1 : cycleMultiplier d c (P c) n≠1 := by
    intro he;have h := (hPspec c hc).2.1;rw [he,norm_one] at h;exact (lt_irrefl _) h
  obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch (hPspec c hc).1.2 hM1
  have hψlim : Tendsto ψ (𝓝 c) (𝓝 (P c)) := by rw [← hψ0];exact hψ.continuousAt.tendsto
  have hnear := (tendsto_id.prodMk_nhds (hPcont.tendsto.prodMk_nhds hψlim)).eventually
    (simplePeriodic_unique_near hM1)
  have hEq : P=ᶠ[𝓝 c] ψ := by
    filter_upwards [hnear,hfix,hDo.mem_nhds hc] with b hb hbψ hbD
    exact hb (hPspec b hbD).1.2 hbψ
  exact hψ.congr hEq.symm

/-- Uniform repelling multiplier gap on the punctured neighborhood of
any point in an open co-landing wake. In particular the associated
repelling mark cannot tend to any neutral multiplier in its interior. -/
theorem actual_wake_uniform_repelling_gap {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u v : ℂ} (hu : ‖u‖=1) (hn : 0<n) (hP : u^(d^n)=u)
    {U : Set ℂ} (hUo : IsOpen U)
    (hUT : U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n u v)
    {c₀ : ℂ} (hc₀ : c₀∈U) :
    ∃ δ>0,∃ K>1,∀ c∈ball c₀ δ,c≠c₀→∀ z : ℂ,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n) (𝓝[>] 0) (𝓝 z)→
      K<‖cycleMultiplier d c z n‖ := by
  let S := parabolicReturnParameters d n
  let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n
  have hSfin : S.Finite := parabolicReturnParameters_finite hd hn
  have hcN : c₀∈U∩(S\{c₀})ᶜ := ⟨hc₀,by simp⟩
  have hNo := hUo.inter (hSfin.sdiff (t:={c₀})).isClosed.isOpen_compl
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.1 hNo _ hcN
  have hBD : ball c₀ r\{c₀}⊆D := by
    intro c hc
    have hh := hsub hc.1
    have hN : c∉S := fun h=>hh.2 ⟨h,hc.2⟩
    exact (hUT ⟨hh.1,hN⟩).1
  obtain ⟨Y,hYa,hYs⟩ := analytic_periodic_landing_actual hd E hE hu hn hP
  let μ : ℂ→ℂ := fun c=>cycleMultiplier d c (Y c) n
  let R : ℂ→ℂ := fun c=>(μ c)⁻¹
  have hμa (c : ℂ) (hc : c∈D) : AnalyticAt ℂ μ c :=
    analyticAt_branch_multiplier (hYa c hc)
  have hRdiff : DifferentiableOn ℂ R (ball c₀ r\{c₀}) := by
    intro c hc
    have hμp : 0<‖μ c‖ := zero_lt_one.trans (hYs c (hBD hc)).2.1
    exact ((hμa c (hBD hc)).differentiableAt.inv (norm_pos_iff.1 hμp)).differentiableWithinAt
  have hRbound (c : ℂ) (hc : c∈ball c₀ r\{c₀}) : ‖R c‖<1 := by
    have h := (hYs c (hBD hc)).2.1
    change 1<‖μ c‖ at h
    rw [show R c=(μ c)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ h
  have hRbounded : BddAbove (norm ∘ R '' (ball c₀ r\{c₀})) := by
    refine ⟨1,?_⟩
    rintro _ ⟨c,hc,rfl⟩
    exact (hRbound c hc).le
  let P := Function.update R c₀ (limUnder (𝓝[≠] c₀) R)
  have hPdiff : DifferentiableOn ℂ P (ball c₀ r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr) hRdiff hRbounded
  have hPcont : ContinuousAt P c₀ := hPdiff.continuousOn.continuousAt (ball_mem_nhds _ hr)
  have hPe (c : ℂ) (hc : c≠c₀) : P c=R c := Function.update_of_ne hc _ _
  have hPbound (c : ℂ) (hc : c∈ball c₀ r\{c₀}) : ‖P c‖<1 := by rw [hPe c hc.2];exact hRbound c hc
  have hevP : ∀ᶠ c in 𝓝[≠] c₀,‖P c‖<1 := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c₀ hr),self_mem_nhdsWithin] with c hc hc'
    exact hPbound c ⟨hc,hc'⟩
  have hP0le : ‖P c₀‖≤1 := le_of_tendsto ((hPcont.tendsto.mono_left nhdsWithin_le_nhds).norm)
    (hevP.mono fun _ h=>h.le)
  have hP0 : ‖P c₀‖<1 := by
    by_contra! hB
    have he : ‖P c₀‖=1 := le_antisymm hP0le hB
    have hMax : IsLocalMax (norm∘P) c₀ := by
      filter_upwards [ball_mem_nhds c₀ hr] with c hc
      change ‖P c‖≤‖P c₀‖
      by_cases h : c=c₀
      · rw [h]
      · rw [he];exact (hPbound c ⟨hc,h⟩).le
    have hEvent : ∀ᶠ c in 𝓝 c₀,c∈ball c₀ r := ball_mem_nhds c₀ hr
    have hLocal := Complex.eventually_eq_of_isLocalMax_norm
      (hEvent.mono fun c hc=>hPdiff.differentiableAt (isOpen_ball.mem_nhds hc)) hMax
    have hFalse : ∀ᶠ c in 𝓝[≠] c₀,False := by
      filter_upwards [hLocal.filter_mono nhdsWithin_le_nhds,hevP] with c hEq hlt
      rw [hEq,he] at hlt;exact lt_irrefl _ hlt
    obtain ⟨_,h⟩ := hFalse.exists
    exact h
  let L := (1+‖P c₀‖)/2
  have hL0 : 0<L := by dsimp [L];positivity
  have hL1 : L<1 := by dsimp [L];linarith
  have hLP : ‖P c₀‖<L := by dsimp [L];linarith
  have hEv : ∀ᶠ c in 𝓝 c₀,‖P c‖<L := hPcont.norm.eventually (Iio_mem_nhds hLP)
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.1 hEv
  refine ⟨min r η,lt_min hr hη,1/L,(one_lt_div hL0).2 hL1,?_⟩
  intro c hc hne z hLz
  have hcr := ball_subset_ball (min_le_left r η) hc
  have hcη := ball_subset_ball (min_le_right r η) hc
  have hcD := hBD ⟨hcr,hne⟩
  have he : Y c=z := tendsto_nhds_unique (hYs c hcD).2.2 hLz
  have hnorm := hηsub hcη
  change ‖P c‖<L at hnorm
  rw [hPe c hne,show R c=(μ c)⁻¹ from rfl,norm_inv] at hnorm
  have hμp : 0<‖μ c‖ := zero_lt_one.trans (hYs c hcD).2.1
  have hK := (inv_lt_comm₀ hμp hL0).1 hnorm
  change 1/L<‖cycleMultiplier d c z n‖
  rw [← he]
  rw [one_div]
  exact hK
end GeneralMultibrot.ActualWakeRepellingGap
