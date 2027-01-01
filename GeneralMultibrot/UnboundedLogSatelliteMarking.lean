/-
Private GeneralMultibrot research development.
Actual globally continued logarithmic satellite marking on a
period-uniform multiplier neighborhood. The marked phase is the
true ramified local graph, not an arbitrary orbit label.
-/
module
public import GeneralMultibrot.UnboundedMultiplierPowerCoordinate
public import GeneralMultibrot.UnboundedRootUnconditional

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedLogSatelliteMarking
open UnboundedMarkedMultiplierCover UnboundedMultiplierPowerCoordinate UnboundedDirectedParabolicLimit
set_option maxHeartbeats 1700000

/-- Two actual lifts on a convex connected domain with identical
initial marks coincide. This uses the actual exact-period covering. -/
theorem actual_mark_lift_unique_convex {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hU1 : (1:ℂ)∉U)
    (hcrit : ∀ v∈exactMarkedLocus d n U,∀ γ : ℂ→ℂ,γ v.1=v.2→
      AnalyticAt ℂ γ v.1→(∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a)→
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0)
    {W : Set ℂ} (hW : IsOpen W) (hWcv : Convex ℝ W)
    {L C Z C' Z' : ℂ→ℂ} (hL : ContinuousOn L W) (hLU : MapsTo L W U)
    (hC : ContinuousOn C W) (hZ : ContinuousOn Z W)
    (hC' : ContinuousOn C' W) (hZ' : ContinuousOn Z' W)
    (hG : ∀ w∈W,ExactPeriodicPoint d (C w) (Z w) n ∧ cycleMultiplier d (C w) (Z w) n=L w)
    (hG' : ∀ w∈W,ExactPeriodicPoint d (C' w) (Z' w) n ∧ cycleMultiplier d (C' w) (Z' w) n=L w)
    {w₀ : ℂ} (hw₀ : w₀∈W) (hC₀ : C w₀=C' w₀) (hZ₀ : Z w₀=Z' w₀) :
    ∀ w∈W,C w=C' w ∧ Z w=Z' w := by
  classical
  let S := exactMarkedLocus d n U
  let _ : ContractibleSpace W := hWcv.contractibleSpace ⟨w₀,hw₀⟩
  let _ : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  let l : C(W,U) := ⟨fun w=>⟨L w.1,hLU w.2⟩,
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hL) _⟩
  let M : C(W,S) := ⟨fun w=>⟨(C w.1,Z w.1),(hG w.1 w.2).1,by
      change cycleMultiplier d (C w.1) (Z w.1) n∈U;rw [(hG w.1 w.2).2];exact hLU w.2⟩,
    Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.1 hC).prodMk (continuousOn_iff_continuous_domRestrict.1 hZ)) _⟩
  let M' : C(W,S) := ⟨fun w=>⟨(C' w.1,Z' w.1),(hG' w.1 w.2).1,by
      change cycleMultiplier d (C' w.1) (Z' w.1) n∈U;rw [(hG' w.1 w.2).2];exact hLU w.2⟩,
    Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.1 hC').prodMk (continuousOn_iff_continuous_domRestrict.1 hZ')) _⟩
  let v₀ := M ⟨w₀,hw₀⟩
  have hMark : markedMultiplierMap d n U v₀=l ⟨w₀,hw₀⟩ := Subtype.ext (hG _ hw₀).2
  obtain ⟨Q,hQ,hUnique⟩ := (markedMultiplier_covering hd hn hU1 hcrit).existsUnique_continuousMap_lifts
    l ⟨w₀,hw₀⟩ v₀ hMark
  have hM : M=Q := hUnique M ⟨rfl,funext (fun w=>Subtype.ext (hG _ w.2).2)⟩
  have hM' : M'=Q := hUnique M' ⟨Subtype.ext (Prod.ext hC₀.symm hZ₀.symm),funext (fun w=>Subtype.ext (hG' _ w.2).2)⟩
  intro w hw
  have he := congrArg (fun m : C(W,S)=>(m ⟨w,hw⟩).1) (hM.trans hM'.symm)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

private theorem log_power_tendsto {k : ℕ} (hk : 0<k) :
    Tendsto (fun s : ℂ=>Complex.exp (s/(k:ℂ))) (comap Complex.re atBot)
      (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,Eventually.of_forall (fun _=>Complex.exp_ne_zero _)⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : ∀ᶠ s : ℂ in comap Complex.re atBot,s.re<(k:ℝ)*Real.log ε :=
    tendsto_comap.eventually_lt_atBot _
  filter_upwards [hE] with s hs
  rw [dist_zero_right,Complex.norm_exp,Complex.div_natCast_re,← Real.exp_log hε,Real.exp_lt_exp]
  exact (div_lt_iff₀ (by positivity : 0<(k:ℝ))).2 (by rwa [mul_comm])

/-- Actual all-period log-half-plane continuation around a primitive
satellite attachment. Includes fixed cyclic monodromy and the true
directed-return limit at the entire left end, all imaginary heights. -/
theorem actual_log_satellite_marking_moving {d : ℕ} (hd : 2≤d) :
    ∃ R : ℝ,0<R ∧ R<1/2 ∧ ∀ p k : ℕ,2≤k→∀ c₀ z₀ : ℂ,
      ExactPeriodicPoint d c₀ z₀ p→ IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k →
      ∃ C Z : ℂ→ℂ,∃ h : ℕ,AnalyticOnNhd ℂ C (logHalfPlane R) ∧
        AnalyticOnNhd ℂ Z (logHalfPlane R) ∧ h<p*k ∧ p∣h ∧ p*k∣k*h ∧
        (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
        (∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
          cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
          C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h) ∧
        Tendsto C (comap Complex.re atBot) (𝓝 c₀) ∧ Tendsto Z (comap Complex.re atBot) (𝓝 z₀) ∧
        ∀ x : ℂ,Tendsto (fun v : ℂ × ℂ=>
          let δ := Z (v.1+logTurn)-Z v.1
          let y := Z v.1+δ*v.2
          (orbitPoint d (C v.1) y (p*k)-y)/(δ*Complex.exp v.1))
          ((comap Complex.re atBot) ×ˢ (𝓝 x)) (𝓝 (directedPetal k (Complex.exp (logTurn/(k:ℂ))) x)) := by
  obtain ⟨R,hR,hR2,hCrit⟩ := UnboundedA2.actual_uniform_near_one_branch_deriv hd
  refine ⟨R,hR,hR2,?_⟩
  intro p k hk c₀ z₀ hz hξ
  have hk0 : 0<k := by omega
  have hn : 0<p*k := Nat.mul_pos hz.1 hk0
  let ω := Complex.exp (logTurn/(k:ℂ))
  have hω : IsPrimitiveRoot ω k := by exact Complex.isPrimitiveRoot_exp k hk0.ne'
  obtain ⟨C₀,Z₀,h,hC,hZ,hC0,hZ0,hh,hph,hkh,hord,hData,hLim⟩ :=
    actual_multiplier_power_marking_moving hd hk hz hξ hω
  obtain ⟨r,hr,Hr⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.eventually_analyticAt.and (hZ.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hData)))
  let ρ := min R (r^k)/2
  have hρ : 0<ρ := by unfold ρ;positivity
  have hρR : ρ<R := by have hh := min_le_left R (r^k);unfold ρ;linarith
  have hρr : ρ<r^k := by have hh := min_le_right R (r^k);unfold ρ;linarith [pow_pos hr k]
  let W := logHalfPlane R
  let W₀ := logHalfPlane ρ
  have hWsub : W₀⊆W := fun s hs=> (logHalfPlane_mem_iff hR s).2 (((logHalfPlane_mem_iff hρ s).1 hs).trans hρR)
  let D := fun s : ℂ=>Complex.exp (s/(k:ℂ))
  have hDa : ∀ s : ℂ,AnalyticAt ℂ D s := fun _=>(analyticAt_id.fun_div analyticAt_const (Nat.cast_ne_zero.2 hk0.ne')).cexp
  have hDpow (s : ℂ) : (D s)^k=Complex.exp s := by unfold D;rw [← Complex.exp_nat_mul];congr 1;field_simp [Nat.cast_ne_zero.2 hk0.ne']
  have hDt (s : ℂ) : D (s+logTurn)=ω*D s := by unfold D ω;rw [add_div,Complex.exp_add,mul_comm]
  have hDsmall (s : ℂ) (hs : s∈W₀) : D s∈ball (0:ℂ) r := by
    apply mem_ball_zero_iff.2
    by_contra! hh
    have he := pow_le_pow_left₀ hr.le hh k
    rw [← norm_pow,hDpow] at he
    exact (not_le_of_gt (((logHalfPlane_mem_iff hρ s).1 hs).trans hρr)) he
  let c := C₀ ∘ D
  let z := Z₀ ∘ D
  have hc : AnalyticOnNhd ℂ c W₀ := fun s hs=>(Hr (D s) (hDsmall s hs)).1.comp (hDa s)
  have hz' : AnalyticOnNhd ℂ z W₀ := fun s hs=>(Hr (D s) (hDsmall s hs)).2.1.comp (hDa s)
  have hLocal (s : ℂ) (hs : s∈W₀) := (Hr (D s) (hDsmall s hs)).2.2 (Complex.exp_ne_zero _)
  let L := fun s : ℂ=>1+Complex.exp s
  have hMarks : ∀ s∈W₀,ExactPeriodicPoint d (c s) (z s) (p*k) ∧ cycleMultiplier d (c s) (z s) (p*k)=L s := by
    intro s hs
    have H := hLocal s hs
    exact ⟨H.1,by change cycleMultiplier d (C₀ (D s)) (Z₀ (D s)) (p*k)=_;rw [H.2.1,hDpow]⟩
  have hCTurnLocal : ∀ s∈W₀,c (s+logTurn)=c s := by intro s hs;unfold c;rw [Function.comp_apply,Function.comp_apply,hDt];exact (hLocal s hs).2.2.1
  have hZTurnLocal : ∀ s∈W₀,z (s+logTurn)=orbitPoint d (c s) (z s) h := by
    intro s hs;unfold z c;rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,hDt];exact (hLocal s hs).2.2.2.1
  let U := ball (1:ℂ) R\{1}
  have hU1 : (1:ℂ)∉U := fun hh=>hh.2 rfl
  have hcrit : ∀ v∈exactMarkedLocus d (p*k) U,∀ γ : ℂ→ℂ,γ v.1=v.2→
      AnalyticAt ℂ γ v.1→(∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) (p*k)=γ a)→
      deriv (fun a=>cycleMultiplier d a (γ a) (p*k)) v.1≠0 := by
    intro v hv γ hg0 hg hf
    exact hCrit _ _ _ hv.1 hv.2.2 (mem_ball_iff_norm.1 hv.2.1) γ hg0 hg hf
  have hL : AnalyticOnNhd ℂ L W := fun _ _=>analyticAt_const.fun_add analyticAt_cexp
  have hLU : MapsTo L W U := by
    intro s hs
    refine ⟨?_,?_⟩
    · rw [mem_ball_iff_norm,show L s-1=Complex.exp s by unfold L;ring]
      exact (logHalfPlane_mem_iff hR s).1 hs
    · intro he;apply Complex.exp_ne_zero s;change 1+Complex.exp s=1 at he;linear_combination he
  let s₀ : ℂ := ((Real.log ρ-1:ℝ):ℂ)
  have hs₀ : s₀∈W₀ := by change s₀.re<Real.log ρ;dsimp [s₀];linarith
  obtain ⟨C,Z,hCG,hZG,hCinit,hZinit,hG⟩ :=
    actual_mark_lift_on_convex hd hn hU1 hcrit (logHalfPlane_open R) (logHalfPlane_convex R) hL hLU
      (hWsub hs₀) (hMarks s₀ hs₀).1 (hMarks s₀ hs₀).2
  have heq : ∀ s∈W₀,C s=c s ∧ Z s=z s := actual_mark_lift_unique_convex hd hn hU1 hcrit
    (logHalfPlane_open ρ) (logHalfPlane_convex ρ) (hL.continuousOn.mono hWsub) (fun _ hs=>hLU (hWsub hs))
    (hCG.continuousOn.mono hWsub) (hZG.continuousOn.mono hWsub) hc.continuousOn hz'.continuousOn
    (fun s hs=>hG s (hWsub hs)) hMarks hs₀ hCinit hZinit
  have hCTa : AnalyticOnNhd ℂ (fun s=>C (s+logTurn)) W := fun s hs=>
    (hCG _ (logTurn_shift hs)).comp_of_eq (analyticAt_id.fun_add analyticAt_const) rfl
  have hZTa : AnalyticOnNhd ℂ (fun s=>Z (s+logTurn)) W := fun s hs=>
    (hZG _ (logTurn_shift hs)).comp_of_eq (analyticAt_id.fun_add analyticAt_const) rfl
  have hOrbitA : AnalyticOnNhd ℂ (fun s=>orbitPoint d (C s) (Z s) h) W := fun s hs=>
    AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>orbitPoint d v.1 v.2 h)
      (analyticAt_orbitPoint_joint d h (C s,Z s)) ((hCG s hs).prod (hZG s hs)) rfl
  have hCTurn : ∀ s∈W,C (s+logTurn)=C s := by
    apply hCTa.eqOn_of_preconnected_of_eventuallyEq hCG (logHalfPlane_convex R).isPreconnected (hWsub hs₀)
    filter_upwards [(logHalfPlane_open ρ).eventually_mem hs₀] with s hs
    rw [(heq _ (logTurn_shift hs)).1,(heq _ hs).1,hCTurnLocal s hs]
  have hZTurn : ∀ s∈W,Z (s+logTurn)=orbitPoint d (C s) (Z s) h := by
    apply hZTa.eqOn_of_preconnected_of_eventuallyEq hOrbitA (logHalfPlane_convex R).isPreconnected (hWsub hs₀)
    filter_upwards [(logHalfPlane_open ρ).eventually_mem hs₀] with s hs
    rw [(heq _ (logTurn_shift hs)).2,(heq _ hs).1,(heq _ hs).2,hZTurnLocal s hs]
  have hEnd : ∀ᶠ s : ℂ in comap Complex.re atBot,s∈W₀ := tendsto_comap.eventually_lt_atBot _
  have hDto : Tendsto D (comap Complex.re atBot) (𝓝[≠] (0:ℂ)) := log_power_tendsto hk0
  have hD0 : Tendsto D (comap Complex.re atBot) (𝓝 0) := hDto.mono_right nhdsWithin_le_nhds
  have hCto : Tendsto C (comap Complex.re atBot) (𝓝 c₀) := by
    apply ((hC0 ▸ hC.continuousAt.tendsto).comp hD0).congr'
    exact hEnd.mono (fun s hs=>(heq s hs).1.symm)
  have hZto : Tendsto Z (comap Complex.re atBot) (𝓝 z₀) := by
    apply ((hZ0 ▸ hZ.continuousAt.tendsto).comp hD0).congr'
    exact hEnd.mono (fun s hs=>(heq s hs).2.symm)
  refine ⟨C,Z,h,hCG,hZG,hh,hph,hkh,hord,fun s hs=>⟨(hG s hs).1,(hG s hs).2,hCTurn s hs,hZTurn s hs⟩,hCto,hZto,?_⟩
  intro x
  have hf : Tendsto Prod.fst ((comap Complex.re atBot) ×ˢ (𝓝 x)) (comap Complex.re atBot) := tendsto_fst
  have hs : Tendsto Prod.snd ((comap Complex.re atBot) ×ˢ (𝓝 x)) (𝓝 x) := tendsto_snd
  apply ((hLim x).comp ((hDto.comp hf).prodMk hs)).congr'
  filter_upwards [hf.eventually hEnd] with v hv
  simp only [Function.comp_apply]
  rw [(heq _ hv).1,(heq _ hv).2,(heq _ (logTurn_shift hv)).2]
  unfold c z
  simp only [Function.comp_apply,hDt,hDpow]

theorem actual_log_satellite_marking {d : ℕ} (hd : 2≤d) :
    ∃ R : ℝ,0<R ∧ R<1/2 ∧ ∀ p k : ℕ,2≤k→∀ c₀ z₀ : ℂ,
      ExactPeriodicPoint d c₀ z₀ p→ IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k →
      ∃ C Z : ℂ→ℂ,∃ h : ℕ,AnalyticOnNhd ℂ C (logHalfPlane R) ∧
        AnalyticOnNhd ℂ Z (logHalfPlane R) ∧ h<p*k ∧ p∣h ∧ p*k∣k*h ∧
        (∀ j : ℕ,0<j→j<k→¬p*k∣j*h) ∧
        (∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
          cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
          C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h) ∧
        Tendsto C (comap Complex.re atBot) (𝓝 c₀) ∧ Tendsto Z (comap Complex.re atBot) (𝓝 z₀) ∧
        ∀ x : ℂ,Tendsto (fun s : ℂ=>
          let δ := Z (s+logTurn)-Z s
          let y := Z s+δ*x
          (orbitPoint d (C s) y (p*k)-y)/(δ*Complex.exp s))
          (comap Complex.re atBot) (𝓝 (directedPetal k (Complex.exp (logTurn/(k:ℂ))) x)) := by
  obtain ⟨R,hR,hR2,H⟩ := actual_log_satellite_marking_moving hd
  refine ⟨R,hR,hR2,?_⟩
  intro p k hk c₀ z₀ hz hξ
  obtain ⟨C,Z,h,hC,hZ,hh,hph,hkh,hord,hG,hCto,hZto,hLim⟩ := H p k hk c₀ z₀ hz hξ
  refine ⟨C,Z,h,hC,hZ,hh,hph,hkh,hord,hG,hCto,hZto,?_⟩
  intro x
  exact (hLim x).comp (tendsto_id.prodMk (tendsto_const_nhds : Tendsto (fun _ : ℂ=>x) (comap Complex.re atBot) (𝓝 x)))

end GeneralMultibrot.UnboundedLogSatelliteMarking
