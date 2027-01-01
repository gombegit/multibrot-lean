/- Private GeneralMultibrot research development.
Physical exterior chart for the parameter ray slippage proof.
Every field is derived from the canonical actual Böttcher coordinate. -/
module
public import GeneralMultibrot.ActualRootRayBot
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 750000

structure ExtMap {d : ℕ} (hd:2≤d) (Φ:ℂ→ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ {w | 1<‖w‖}
  inj : InjOn Φ {w | 1<‖w‖}
  image : Φ '' {w | 1<‖w‖}=(multibrotSet d)ᶜ
  infty : Tendsto Φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  green : ∀ w, 1<‖w‖ → greenPotential d (Φ w) 0=Real.log ‖w‖/(d:ℝ)
  coord : ∀ w, 1<‖w‖ → parameterPhi d hd (Φ w)=w

theorem actual_parameter_extMap {d : ℕ} (hd:2≤d) :
    ∃ Φ : ℂ→ℂ, ExtMap hd Φ := by
  obtain ⟨E,hE,_⟩ := actual_exteriorData d hd
  let Φ := E.chart.symm
  let W : Set ℂ := {w | 1<‖w‖}
  have hDiff : DifferentiableOn ℂ E.chart E.chart.source := by
    rw [E.source_eq]
    exact (differentiableOn_parameterPhi d hd).congr (fun c _=>hE c)
  have hΦ : DifferentiableOn ℂ Φ W := by
    rw [show W=E.chart.target from E.target_eq.symm];exact TauCeti.OpenPartialHomeomorph.differentiableOn_symm hDiff
  have hInj : InjOn Φ W := by rw [show W=E.chart.target from E.target_eq.symm];exact E.chart.symm.injOn
  have hImg : Φ '' W=(multibrotSet d)ᶜ := by
    rw [show W=E.chart.target from E.target_eq.symm,←E.source_eq];exact E.chart.symm.image_source_eq_target
  have hCoord (w : ℂ) (hw:1<‖w‖) : parameterPhi d hd (Φ w)=w := by
    rw [←hE]
    exact E.chart.right_inv (by rwa [E.target_eq])
  have hMod (w : ℂ) (hw:1<‖w‖) : ‖w‖=Real.exp ((d:ℝ)*greenPotential d (Φ w) 0) := by
    have hn : Φ w∉multibrotSet d := by
      have he := E.chart.map_target (by rwa [E.target_eq] : w∈E.chart.target)
      rwa [E.source_eq] at he
    have h := E.modulus_eq (Φ w) hn
    rwa [hE,hCoord w hw] at h
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hGreen (w : ℂ) (hw:1<‖w‖) : greenPotential d (Φ w) 0=Real.log ‖w‖/(d:ℝ) := by
    rw [hMod w hw,Real.log_exp,mul_div_cancel_left₀ _ hd0.ne']
  have hInf : Tendsto Φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    apply Filter.tendsto_atTop.2
    intro B
    let T := max 1 (Real.exp ((d:ℝ)*Real.log (1+max B 0)))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop T] with w hw
    have hw1 : 1<‖w‖ := (le_max_left _ _).trans_lt hw
    by_contra! hbad
    have hnorm : ‖Φ w‖≤max B 0 := hbad.le.trans (le_max_left _ _)
    have hg := greenPotential_error d hd (Φ w) 0
    have hg' : greenPotential d (Φ w) 0≤Real.log (1+‖Φ w‖) := by
      have h : |-(greenPotential d (Φ w) 0)|≤Real.log (1+‖Φ w‖) := by
        simpa [logPlus] using hg
      rw [abs_neg,abs_of_nonneg (greenPotential_nonneg d hd (Φ w) 0)] at h
      exact h
    have hlog : Real.log (1+‖Φ w‖)≤Real.log (1+max B 0) :=
      Real.log_le_log (by positivity) (by linarith)
    have hmaj : ‖w‖≤Real.exp ((d:ℝ)*Real.log (1+max B 0)) := by
      rw [hMod w hw1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg'.trans hlog) hd0.le)
    exact (not_lt_of_ge (hmaj.trans (le_max_right _ _))) hw
  exact ⟨Φ,hΦ,hInj,hImg,hInf,hGreen,hCoord⟩

/-- Physical parameter coordinate agrees exactly with the dynamical
coordinate of the critical value, hence the ray point is c itself. -/
theorem ExtMap.actual_critical_value {d:ℕ} {hd:2≤d} {Φ:ℂ→ℂ} (hΦ:ExtMap hd Φ)
    {L:ℂ} (hL:0<L.re) :
    logRay d hd (Φ (exp L)) L=Φ (exp L) := by
  let w := exp L
  let c := Φ w
  have hw : 1<‖w‖ := by dsimp [w];rw [norm_exp];exact Real.one_lt_exp_iff.mpr hL
  have hc : c∉multibrotSet d := by
    have h : c∈Φ '' ({w:ℂ | 1<‖w‖}:Set ℂ) := mem_image_of_mem Φ hw
    rwa [hΦ.image] at h
  have hDom := diagonal_mem_dynamicalDomain hd hc
  have he := (globalChart d hd).chi_phi (c,c) hDom
  change globalChi d hd c (parameterPhi d hd c)=c at he
  rw [hΦ.coord w hw] at he
  exact he

end GeneralMultibrot.ActualParamRayExterior
