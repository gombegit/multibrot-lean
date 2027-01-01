module

public import GeneralMultibrot.PeriodicParameterExclusion
public import GeneralMultibrot.RationalRayLanding
public import GeneralMultibrot.ParameterFatou

@[expose] public section

/-! Actual periodic parameter-ray accumulation and its finite-cluster
landing criterion. Only the final classification of the indifferent
dynamical landing multiplier remains to be added; no periodic parameter
landing is postulated here. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.ActualPeriodicParameterLanding
open ActualDynamicalBoettcher ActualParameterBoettcher
open GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ExteriorCovering

set_option maxHeartbeats 1000000

/-- Attracting periodic points are interior to the actual filled set:
the return disk contracts, and the verified Green scaling excludes any
escaping point in that disk. -/
theorem attracting_point_interior_filled {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hfix : PeriodicPointOfPeriod d c z n) (hm : ‖cycleMultiplier d c z n‖<1) :
    z∈interior (filledJuliaSet d c) := by
  obtain ⟨r,κ,hr,hκ0,hκ1,hret⟩ := attracting_return_disk hfix hm
  have hsub : ball z r ⊆ filledJuliaSet d c := by
    intro w hw
    apply (mem_filledJuliaSet_iff_green hd).2
    by_contra hne
    have hpos : 0<greenPotential d c w :=
      lt_of_le_of_ne (greenPotential_nonneg d hd c w) (Ne.symm hne)
    have hbounded : ∀ k : ℕ,greenPotential d c (((criticalIter d c)^[n])^[k] w) ≤
        Real.log (max 1 (‖z‖+r)) + Real.log (1+‖c‖) := by
      intro k
      let x := ((criticalIter d c)^[n])^[k] w
      have hB : ‖x‖≤‖z‖+r := by
        have h1 := hret w hw k
        have h2 : κ^k*‖w-z‖≤r := (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0 hκ1.le)).trans (mem_ball_iff_norm.1 hw).le
        have h3 := norm_sub_norm_le x z
        change ‖x-z‖≤_ at h1
        linarith
      have hlog : logPlus x ≤ Real.log (max 1 (‖z‖+r)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl hB)
      have herr := greenPotential_error d hd c x
      change greenPotential d c x≤_
      linarith [neg_le_abs (logPlus x-greenPotential d c x)]
    have hdq : 1<(d:ℝ)^n := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hfix.1.ne'
    have hinfty := (tendsto_pow_atTop_atTop_of_one_lt hdq).const_mul_atTop hpos
    have hinfty' : Tendsto (fun k : ℕ=>(d:ℝ)^(n*k)*greenPotential d c w) atTop atTop := by
      simpa only [pow_mul,mul_comm] using hinfty
    obtain ⟨k,hk⟩ := (hinfty'.eventually_gt_atTop
      (Real.log (max 1 (‖z‖+r))+Real.log (1+‖c‖))).exists
    have hb := hbounded k
    rw [← Function.iterate_mul,greenPotential_iterate d hd] at hb
    exact not_lt_of_ge hb hk
  exact mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds _ hr) hsub)

/-- A genuine periodic parameter-ray accumulation parameter has an
indifferent periodic dynamical landing point of the same phase. The
repelling case is rigorously excluded by the previous actual tail
persistence theorem; attracting points cannot lie on the Julia frontier. -/
theorem periodic_phase_cluster_has_indifferent_landing {d : ℕ} (hd : 2≤d) {c u : ℂ}
    (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u)
    (hcl : c∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u)) :
    ∃ z : ℂ,PeriodicPointOfPeriod d c z n ∧ ‖cycleMultiplier d c z n‖=1 ∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z) := by
  let C := globalChart d hd
  obtain ⟨z,hfix,hJ,hland⟩ := periodic_ray_lands hd C hc hu hn hphase
  have hfix' : PeriodicPointOfPeriod d c z n := ⟨hn,hfix⟩
  have hle : ‖cycleMultiplier d c z n‖≤1 := by
    by_contra! hrep
    exact periodic_phase_cannot_accumulate_at_repelling_landing hd C hc hu hn hphase hfix hrep hland hcl
  have hge : 1≤‖cycleMultiplier d c z n‖ := by
    by_contra! hatt
    have hinter := attracting_point_interior_filled hd hfix' hatt
    exact Set.disjoint_left.mp disjoint_interior_frontier hinter hJ
  exact ⟨z,hfix',le_antisymm hle hge,hland⟩

theorem actual_parameter_ray_in_phase {d : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) {t : ℝ} (ht : 0<t) :
    ParameterRaysCore.rayPt E u t∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u := by
  let c := ParameterRaysCore.rayPt E u t
  have hmem := ParameterRaysCore.rayPt_not_mem hd E hu ht
  have h1 := ParameterRaysCore.chart_rayPt hd E hu ht
  have h2 := ParameterRaysCore.rayPt_green hd E hu ht
  rw [hE] at h1
  refine ⟨hmem,?_⟩
  change parameterPhi d hd c = (Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u
  rw [show greenPotential d c 0=t from h2]
  exact h1

/-- A finite restriction on actual boundary cluster parameters suffices
to give true parameter-ray landing, with no local-connectivity assumption.
This will be applied to the finite fixed-multiplier resultant locus after
the dynamical landing multiplier is identified. -/
theorem parameter_ray_lands_of_finite_phase_cluster {d : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) {S : Set ℂ} (hS : S.Finite)
    (hcluster : closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u) ∩ multibrotSet d ⊆ S) :
    ∃ c ∈ S, Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>] 0) (𝓝 c) := by
  let ray : ℝ→ℂ := ParameterRaysCore.rayPt E u
  let A := phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u
  let G := fun c:ℂ=>greenPotential d c 0
  have hG : Continuous G := continuous_parameterPotential d hd
  have hK : IsCompact {c | G c≤1} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hG continuous_const) (isBounded_parameterPotential_sublevel hd 1)
  have hnear : ∀ ε>0,∀ᶠ s : ℝ in atBot,∃ z∈S,‖ray (Real.exp s)-z‖<ε := by
    intro ε hε
    let B := ({c | G c≤1}∩closure A)∩ {c | ∀ z∈S, ε≤‖c-z‖}
    have hBclosed : IsClosed {c : ℂ | ∀ z∈S,ε≤‖c-z‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun z=>isClosed_iInter fun _=>isClosed_le continuous_const (by fun_prop)
    have hBc : IsCompact B := (hK.inter_right isClosed_closure).inter_right hBclosed
    have hBpos : ∀ c∈B,0<G c := by
      intro c hc
      apply lt_of_le_of_ne (greenPotential_nonneg d hd c 0)
      intro he
      have hcM := (greenPotential_zero_iff_mem hd).1 he.symm
      have hcS := hcluster ⟨hc.1.2,hcM⟩
      have h := hc.2 c hcS
      rw [sub_self,norm_zero] at h
      exact not_le_of_gt hε h
    obtain ⟨η,hη,hout⟩ : ∃ η>0,∀ c∈B,η≤G c := by
      rcases B.eq_empty_or_nonempty with he|hne
      · exact ⟨1,one_pos,by simp [he]⟩
      · obtain ⟨c,hc,hmin⟩ := hBc.exists_isMinOn hne hG.continuousOn
        exact ⟨G c,hBpos c hc,fun _ hw=>hmin hw⟩
    have hl := Real.tendsto_exp_atBot
    filter_upwards [hl.eventually_lt_const (lt_min hη one_pos)] with s hs
    let c := ray (Real.exp s)
    have hcG : G c=Real.exp s := ParameterRaysCore.rayPt_green hd E hu (Real.exp_pos _)
    have hcA : c∈A := actual_parameter_ray_in_phase hd E hE hu (Real.exp_pos _)
    by_contra! hno
    have hcB : c∈B := ⟨⟨hcG.trans_le (hs.le.trans (min_le_right _ _)),subset_closure hcA⟩,hno⟩
    have h := hout c hcB
    rw [hcG] at h
    exact (not_lt_of_ge h) (hs.trans_le (min_le_left _ _))
  have hcont : Continuous (fun s : ℝ=>ray (Real.exp s)) := by
    rw [← continuousOn_univ]
    exact (ParameterRaysCore.continuousOn_rayPt hd E hu).comp Real.continuous_exp.continuousOn
      (fun s _=>Real.exp_pos s)
  obtain ⟨z,hz,hlim⟩ := tendsto_of_finite hcont hS hnear
  refine ⟨z,hz,?_⟩
  have hlog : Tendsto Real.log (𝓝[>] (0:ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  apply (hlim.comp hlog).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [Real.exp_log ht]

end GeneralMultibrot.ActualPeriodicParameterLanding
