/-
Private GeneralMultibrot research development.
Exact phase, not only its exponential readout, of the moving real
critical visits in a normalized source basin chart.
-/
module

public import GeneralMultibrot.UnboundedBasinTransfer

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedPhaseVisits

open Filter Topology Set
open GeneralMultibrot.UnboundedPhaseChart GeneralMultibrot.UnboundedBasinTransfer

def reciprocalCayley (z : ℂ) : ℂ := (1-z)/(1+z)

theorem reciprocalCayley_re_pos {z : ℂ} (hz : z∈unitDisk) : 0<(reciprocalCayley z).re := by
  have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  have hp := one_add_ne hzN
  have hnorm : 0<Complex.normSq (1+z) := Complex.normSq_pos.2 hp
  have he : (reciprocalCayley z).re=(1-‖z‖^2)/Complex.normSq (1+z) := by
    unfold reciprocalCayley
    rw [Complex.div_re,← Complex.normSq_eq_norm_sq,Complex.normSq_apply z]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    field_simp [hnorm.ne']
    ring
  rw [he]
  exact div_pos (by nlinarith [norm_nonneg z]) hnorm

theorem diskReadout_reciprocalCayley {z : ℂ} (hz : z∈unitDisk) :
    diskReadout z=1-(reciprocalCayley z)^2 := by
  have hp := one_add_ne (show ‖z‖<1 by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz)
  unfold diskReadout reciprocalCayley
  field_simp [hp]
  ring

theorem diskReadout_injectiveOn : InjOn diskReadout unitDisk := by
  intro z hz w hw heq
  have hpz := one_add_ne (show ‖z‖<1 by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz)
  have hpw := one_add_ne (show ‖w‖<1 by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hw)
  rw [diskReadout_reciprocalCayley hz,diskReadout_reciprocalCayley hw] at heq
  have hsq : (reciprocalCayley z)^2=(reciprocalCayley w)^2 := by linear_combination -heq
  have hprod : (reciprocalCayley z-reciprocalCayley w)*(reciprocalCayley z+reciprocalCayley w)=0 := by linear_combination hsq
  have hsum : reciprocalCayley z+reciprocalCayley w≠0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [Complex.add_re,Complex.zero_re] at hr
    linarith [reciprocalCayley_re_pos hz,reciprocalCayley_re_pos hw]
  have he := sub_eq_zero.1 ((mul_eq_zero.mp hprod).resolve_right hsum)
  unfold reciprocalCayley at he
  field_simp [hpz,hpw] at he
  linear_combination -(1/2:ℂ)*he

/-- Once the actual immediate-basin argument puts the whole incoming
phase disk into the limiting chart image, injectivity of the true
readout Q fixes the unique principal phase without a periodic ambiguity. -/
theorem normalized_source_phase_branch (Φ : ℂ→ℂ)
    (hnorm : ∀ z∈unitDisk, phaseReadout (Φ z)=diskReadout z)
    (himage : ∀ w : ℂ, ‖w‖<1 → ∃ z∈unitDisk, Φ z=inversePhase w)
    {z : ℂ} (hz : z∈unitDisk) (hQ : ‖diskReadout z‖<1) :
    Φ z=inversePhase (diskReadout z) := by
  obtain ⟨w,hw,he⟩ := himage (diskReadout z) hQ
  have h := hnorm w hw
  rw [he,inversePhase_readout hQ] at h
  have heq : z=w := diskReadout_injectiveOn hz hw h
  subst w
  exact he

/-- Along a physical scaled-time sequence converging to τ>0, the actual
critical Q readout converges to exp(-τ). -/
theorem criticalQ_tendsto_at_physical_time {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 2≤d)
    (t : ι→ℝ) (k : ι→ℕ) (τ : ℝ) (hτ : 0<τ)
    (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    (htime : Tendsto (fun j => (k j:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d (t j)) 0)) p (𝓝 τ)) :
    Tendsto (fun j => UnboundedReturnModel.criticalQ d (t j) (k j)) p (𝓝 (Real.exp (-τ))) := by
  let K := τ+1
  have hK : 0<K := by unfold K; positivity
  have htimeK := htime.eventually_lt tendsto_const_nhds (show τ<K by unfold K; linarith)
  let e := fun j => Real.exp (-(k j:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d (t j)) 0))
  have he : Tendsto e p (𝓝 (Real.exp (-τ))) := by
    have hh := Real.continuous_exp.continuousAt.tendsto.comp htime.neg
    exact hh.congr (fun j => by unfold e Function.comp; congr 1; ring)
  have hdiff : Tendsto (fun j => UnboundedReturnModel.criticalQ d (t j) (k j)-e j) p (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := UnboundedReturnModel.criticalQ_physical_neutral_limit hd K ε hK hε
    have hsmall := hscale.eventually_lt tendsto_const_nhds hδ
    filter_upwards [ht,hsmall,htimeK] with j hj hjδ hjK
    rw [Real.dist_eq,sub_zero]
    exact H (t j) hj.1 hj.2 hjδ (k j) hjK.le
  have hh := hdiff.add he
  simp only [zero_add] at hh
  exact hh.congr (fun j => sub_add_cancel _ _)

theorem actual_source_phase_visit_tendsto {ι : Type*} {p : Filter ι} [p.NeBot]
    {d : ℕ} (hd : 2≤d) (t : ι→ℝ) (k : ι→ℕ) (τ : ℝ) (hτ : 0<τ)
    (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    (htime : Tendsto (fun j => (k j:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d (t j)) 0)) p (𝓝 τ))
    (Φj Rj Ψj : ι→ℂ→ℂ) (Φ : ℂ→ℂ)
    (hΦj : ∀ᶠ j in p, DifferentiableOn ℂ (Φj j) unitDisk)
    (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk) (hΦ0 : deriv Φ 0≠0)
    (hR : ∀ᶠ j in p, Differentiable ℂ (Rj j) ∧ Rj j 0=0)
    (hRfield : TendstoLocallyUniformlyOn
      (fun j x => (Rj j x-x)/UnboundedPhaseConjugacy.returnStepScale d (t j)) directedField p univ)
    (hconj : ∀ᶠ j in p, ∀ z∈unitDisk, UnboundedComplexTransfer.complexReturn d (t j:ℂ) z∈unitDisk →
      Rj j (Φj j z)=Φj j (UnboundedComplexTransfer.complexReturn d (t j:ℂ) z))
    (hBasinInv : ∀ᶠ j in p,
      DifferentiableOn ℂ (Ψj j) (immediateBasin (Rj j)) ∧ Ψj j 0=0 ∧
      MapsTo (Ψj j) (immediateBasin (Rj j)) unitDisk ∧
      ∀ x∈immediateBasin (Rj j), Φj j (Ψj j x)=x) :
    Tendsto (fun j => Φj j (UnboundedReturnModel.criticalOrbit d (t j) (k j):ℂ)) p
      (𝓝 (inverseRay (Real.exp (-τ)))) := by
  have hdp : 0<d := by omega
  have hnorm := actual_source_basin_normalized_readout hd t ht hscale Φj Rj Ψj Φ hΦj hΦconv hΦ0 hR hRfield hconj hBasinInv
  have hΦ := (hΦconv.differentiableOn hΦj (show IsOpen unitDisk from Metric.isOpen_ball)).analyticOnNhd (show IsOpen unitDisk from Metric.isOpen_ball)
  have hA := real_returnScale_tendsto_zero hdp t ht hscale
  have ha := real_returnScale_eventually_negative hd t ht hscale
  have hImg := source_limit_phase_disk_in_image hA ha hR hRfield hΦ hΦconv hBasinInv
  let y := fun j => UnboundedReturnModel.criticalOrbit d (t j) (k j)
  let Q := fun j => UnboundedReturnModel.criticalQ d (t j) (k j)
  have hQ := criticalQ_tendsto_at_physical_time hd t k τ hτ ht hscale htime
  have hQC : Tendsto (fun j => (Q j:ℂ)) p (𝓝 (Real.exp (-τ):ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hQ
  have hE0 : 0<Real.exp (-τ) := Real.exp_pos _
  have hE1 : Real.exp (-τ)<1 := Real.exp_lt_one_iff.2 (by linarith)
  have hEnorm : ‖(Real.exp (-τ):ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE0]; exact hE1
  have hInv := (inversePhase_continuousAt hEnorm).tendsto.comp hQC
  rw [inversePhase_eq_realRay hE0 hE1] at hInv
  have hphase : (fun j => Φ (y j:ℂ)) =ᶠ[p] (fun j => inversePhase (Q j:ℂ)) := by
    filter_upwards [ht] with j hj
    obtain ⟨hy0,hy1⟩ := UnboundedReturnModel.criticalOrbit_range hdp hj.1 hj.2 (k j)
    have hy1' : y j<1 := lt_of_le_of_lt hy1 hj.2
    have hyN : ‖(y j:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤y j from hy0)]; exact hy1'
    have hyD : (y j:ℂ)∈unitDisk := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hyN
    have hq0 : 0≤Q j := (UnboundedReturnModel.criticalQ_bounds hdp hj.1 hj.2 (k j)).1
    have hq1 : Q j<1 := by
      unfold Q UnboundedReturnModel.criticalQ
      linarith [UnboundedReturnModel.recipSquare_pos hy0 hy1']
    have hQeq : diskReadout (y j:ℂ)=(Q j:ℂ) := diskReadout_ofReal_eq hy0 hy1'
    have hQN : ‖diskReadout (y j:ℂ)‖<1 := by rw [hQeq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0]; exact hq1
    rw [normalized_source_phase_branch Φ hnorm hImg hyD hQN,hQeq]
  have hΦy : Tendsto (fun j => Φ (y j:ℂ)) p (𝓝 (inverseRay (Real.exp (-τ)))) := hInv.congr' hphase.symm
  let K0 := τ+1
  have hK0 : 0<K0 := by unfold K0; positivity
  obtain ⟨δ,R,hδ,hR0,hR1,H⟩ := criticalOrbit_compact_at_positive_time hd (τ/2) K0 (by positivity) hK0
  have hsmall := hscale.eventually_lt tendsto_const_nhds hδ
  have htimeLow := htime.eventually_const_lt (show τ/2<τ by linarith)
  have htimeHigh := htime.eventually_lt tendsto_const_nhds (show τ<K0 by unfold K0; linarith)
  let K := Metric.closedBall (0:ℂ) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K⊆unitDisk := by intro z hz; exact Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hR1)
  have hyK : ∀ᶠ j in p, (y j:ℂ)∈K := by
    filter_upwards [ht,hsmall,htimeLow,htimeHigh] with j hj hjδ hjL hjU
    have hy0 := (UnboundedReturnModel.criticalOrbit_range hdp hj.1 hj.2 (k j)).1
    have hyR := H (t j) hj.1 hj.2 hjδ (k j) hjL.le hjU.le
    exact Metric.mem_closedBall.2 (by rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy0]; exact hyR)
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).1 hΦconv K hKU hK
  have hdiff : Tendsto (fun j => Φj j (y j:ℂ)-Φ (y j:ℂ)) p (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hE := Metric.tendstoUniformlyOn_iff.1 hUniform ε hε
    filter_upwards [hE,hyK] with j hj hjK
    have he := hj (y j:ℂ) hjK
    rw [dist_comm,dist_eq_norm] at he
    rwa [dist_zero_right]
  have hsum := hdiff.add hΦy
  simp only [zero_add] at hsum
  exact hsum.congr (fun _ => sub_add_cancel _ _)

end GeneralMultibrot.UnboundedPhaseVisits
