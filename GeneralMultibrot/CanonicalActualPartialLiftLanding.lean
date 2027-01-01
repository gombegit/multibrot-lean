/-
Private general-degree Multibrot. Actual source-coordinate
completed lift landing is separated from positive-time
liftability. Finite genuine lifted area gives finite length
for almost all complete positive-time leaves even when the
open liftability locus is not a rectangular domain. Geometric
terminal compact-end selection is measurable and calibrated
to the actual limit, not imposed as an automatic consequence
of positive-time liftability.
-/
module
public import GeneralMultibrot.CanonicalActualLeafALEndpoints
public import GeneralMultibrot.CanonicalActualPartialLiftDomain

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 1800000

/-- Finite true derivative length along a vertical line contained
in an arbitrary open liftability locus, not necessarily a rectangle. -/
theorem actual_finite_length_open_vertical_limits {O:Set ℂ} (hO:IsOpen O) {x:ℝ} {q:ℂ→ℂ}
    (hq:DifferentiableOn ℂ q O) (hline:∀ y∈Ioo (0:ℝ) 1,(x:ℂ)+y*Complex.I∈O)
    (hFin:(∫⁻ y in Ioo (0:ℝ) 1,‖deriv q ((x:ℂ)+y*Complex.I)‖ₑ)≠⊤) :
    ∃ p r:ℂ,Tendsto (fun y:ℝ=>q ((x:ℂ)+y*Complex.I)) (𝓝[>] 0) (𝓝 p)∧
      Tendsto (fun y:ℝ=>q ((x:ℂ)+y*Complex.I)) (𝓝[<] 1) (𝓝 r) := by
  let g:ℝ→ℂ:=fun y=>q ((x:ℂ)+y*Complex.I)
  let w:ℝ→ℝ≥0∞:=fun y=>‖deriv q ((x:ℂ)+y*Complex.I)‖ₑ
  let D:=Ioo (0:ℝ) 1
  let γ:ℝ→ℂ:=fun t=>(x:ℂ)+t*Complex.I
  have hDom : ∀ s∈D,∀ t∈D,s≤t→edist (g s) (g t)≤∫⁻ u in Ioc s t,w u := by
    intro s hs t ht hst
    have hg:ContDiffOn ℝ 1 γ (Icc s t) := (show ContDiff ℝ 1 γ from by
      exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
    have hM(u:ℝ)(hu:u∈Icc s t):γ u∈O:=hline u ⟨hs.1.trans_le hu.1,hu.2.trans_lt ht.2⟩
    have hVel(u:ℝ):deriv γ u=Complex.I:=by
      have hD:HasDerivAt γ (1*Complex.I) u:=((hasDerivAt_id u).ofReal_comp.mul_const Complex.I).const_add _
      simpa using hD.deriv
    have he := TauCeti.edist_comp_le_lintegral_Ioc hO hq hg hst hM
    have hI : ‖Complex.I‖ₑ = 1 := by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one]
    simp_rw [hVel,hI,one_mul] at he
    exact he
  have hUC : UniformContinuousOn g D := Set.OrdConnected.uniformContinuousOn_of_edist_le_setLIntegral
    (Set.ordConnected_Ioo : D.OrdConnected) hDom hFin
  have hBound : IsBounded (g '' D) := Set.OrdConnected.isBounded_image_of_edist_le_setLIntegral
    (Set.ordConnected_Ioo : D.OrdConnected) hDom hFin
  have hAt (a:ℝ)(ha:a∈Icc 0 1) : ∃ z:ℂ,Tendsto g (𝓝[D] a) (𝓝 z) := by
    have hSub : (TauCeti.clusterSetOn g D a).Subsingleton := by
      apply TauCeti.subsingleton_clusterSetOn_of_forall_exists
      intro ε hε
      obtain ⟨δ,hδ,hS⟩:=Metric.uniformContinuousOn_iff.mp hUC ε hε
      refine ⟨δ/2,half_pos hδ,fun s hs t ht=>?_⟩
      refine (hS s hs.1 t ht.1 ?_).le
      exact (dist_triangle s a t).trans_lt (by
        have hsa:=mem_ball.mp hs.2
        have hta:=mem_ball.mp ht.2
        rw [dist_comm a t];linarith)
    apply TauCeti.exists_tendsto_of_clusterSetOn_subsingleton hBound.isCompact_closure
      (fun y hy=>subset_closure (mem_image_of_mem _ hy)) ?_ hSub
    simpa [D,closure_Ioo (show (0:ℝ)≠1 by norm_num)] using ha
  obtain ⟨p,hp⟩:=hAt 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨r,hr⟩:=hAt 1 ⟨zero_le_one,le_rfl⟩
  have h0:𝓝[>] (0:ℝ)≤𝓝[D] (0:ℝ):=le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Ioo_mem_nhdsGT one_pos))
  have h1:𝓝[<] (1:ℝ)≤𝓝[D] (1:ℝ):=le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Ioo_mem_nhdsLT one_pos))
  exact ⟨p,r,hp.mono_left h0,hr.mono_left h1⟩


namespace MarkedInitialLift
variable {X:ℝ} {q f:ℂ→ℂ} {D:Set ℂ} (A:MarkedInitialLift X q f D)

/-- True source-coordinate endpoint map is measurable as its
holomorphic function on actual open Good and zero off Good. -/
theorem actual_endpoint_measurable : Measurable A.endpoint := by
  classical
  have hG := A.actual_partial_lift_open_holomorphic
  have he : A.Good.piecewise A.endpoint (fun _=>0)=A.endpoint := by
    funext z
    by_cases hz:z∈A.Good
    · simp [hz]
    · simp only [piecewise_eq_of_notMem _ _ _ hz]
      unfold endpoint
      rw [dite_eq_right hz]
  rw [←he]
  exact hG.2.2.1.continuousOn.measurable_piecewise continuousOn_const hG.1.measurableSet

/-- Almost every actual complete positive-time source lift has
finite true derivative length, hence actual two physical chart
limits. This uses the bounded SOURCE chart, not the possibly
noninjective physical projection. -/
theorem actual_ae_complete_source_limits (hDb:IsBounded D)
    (hQI:InjOn q (Bx X)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 X),
      (∀ y∈Ioo (0:ℝ) 1,linePt x y∈A.Good)→
      ∃ p r:ℂ,Tendsto (fun y:ℝ=>A.endpoint (linePt x y)) (𝓝[>] 0) (𝓝 p)∧
        Tendsto (fun y:ℝ=>A.endpoint (linePt x y)) (𝓝[<] 1) (𝓝 r) := by
  have hG:=A.actual_partial_lift_open_holomorphic
  have hInj:InjOn A.endpoint A.Good:=by
    intro z hz w hw he
    exact hQI (hG.2.1 hz) (hG.2.1 hw) ((hG.2.2.2.2 z hz).symm.trans ((congrArg f he).trans (hG.2.2.2.2 w hw)))
  let L:ℂ→ℝ≥0∞:=A.Good.indicator (fun z=>‖deriv A.endpoint z‖ₑ)
  have hL:Measurable L:=(measurable_deriv A.endpoint).eNorm.indicator hG.1.measurableSet
  have hFin:(∫⁻ z in A.Good,‖deriv A.endpoint z‖ₑ^2)≠⊤:=
    TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
      (fun z hz=>hG.2.2.1.differentiableAt (hG.1.mem_nhds hz))
      hG.1.measurableSet.nullMeasurableSet hInj (hDb.subset hG.2.2.2.1.image_subset)
  have hSq : (fun z=>L z^2)=A.Good.indicator (fun z=>‖deriv A.endpoint z‖ₑ^2):=by
    funext z;by_cases hz:z∈A.Good <;> simp [L,hz]
  have hBoxFin:(∫⁻ z in Bx X,L z^2)≠⊤:=by
    rw [hSq,lintegral_indicator hG.1.measurableSet,Measure.restrict_restrict hG.1.measurableSet,
      inter_eq_left.2 hG.2.1]
    exact hFin
  have hFub:=box_int (x:=X) (hL.pow_const 2)
  have hMeas:Measurable (fun x:ℝ=>∫⁻ y in Ioo (0:ℝ) 1,L (linePt x y)^2):=
    ((hL.pow_const 2).comp (show Measurable (fun z:ℝ×ℝ=>linePt z.1 z.2) from by unfold linePt;fun_prop)).lintegral_prod_right'
  have hJ:(∫⁻ x in Ioo 0 X,∫⁻ y in Ioo (0:ℝ) 1,L (linePt x y)^2)≠⊤:=hFub.symm ▸ hBoxFin
  filter_upwards [ae_lt_top hMeas hJ] with x hx hComplete
  have hS:=sq_lintegral_unit_le (hL.comp (linePt_continuous x).measurable)
  change (∫⁻ y in Ioo (0:ℝ) 1,L (linePt x y))^2≤∫⁻ y in Ioo (0:ℝ) 1,L (linePt x y)^2 at hS
  have hLen:(∫⁻ y in Ioo (0:ℝ) 1,‖deriv A.endpoint (linePt x y)‖ₑ)≠⊤:=by
    intro hTop
    have he:(∫⁻ y in Ioo (0:ℝ) 1,L (linePt x y))=⊤:=by
      rw [←hTop]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro y hy
      exact indicator_of_mem (hComplete y hy) _
    rw [he] at hS
    exact (not_le_of_gt hx) (by simpa using hS)
  exact actual_finite_length_open_vertical_limits hG.1 hG.2.2.1 hComplete hLen

/-- The exact countable terminal-height samples. -/
def terminalSample (n:ℕ):ℝ:=1-(1/2:ℝ)^(n+1)

lemma terminalSample_mem (n:ℕ):terminalSample n∈Ioo (0:ℝ) 1:=by
  have h0:0<(1/2:ℝ)^(n+1):=by positivity
  have h1:(1/2:ℝ)^(n+1)<1:=pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ⟨by unfold terminalSample;linarith,by unfold terminalSample;linarith⟩

lemma terminalSample_tendsto:Tendsto terminalSample atTop (𝓝[<] (1:ℝ)):=by
  have hPow:Tendsto (fun n:ℕ=>(1/2:ℝ)^(n+1)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n=>(terminalSample_mem n).2⟩
  change Tendsto (fun n:ℕ=>1-(1/2:ℝ)^(n+1)) atTop (𝓝 1)
  simpa only [sub_zero] using (show Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hPow

/-- Measurable terminal actual marked collar approach, defined
via countably many positive-time samples; its meaning is
proved below wherever the actual positive-time lift has a
true source endpoint. -/
def terminalSelector (K:Set ℂ) : Set ℝ :=
  {x| (∀ y∈Ioo (0:ℝ) 1,linePt x y∈A.Good)∧
      ∀ k:ℕ,∃ n:ℕ,∀ m≥n,infDist (A.endpoint (linePt x (terminalSample m))) K < (1/2:ℝ)^(k+1)}

theorem actual_terminalSelector_measurable (K:Set ℂ) :
    MeasurableSet (A.terminalSelector K) := by
  have he : A.terminalSelector K =
      ({x:ℝ|∀y∈Ioo (0:ℝ) 1,linePt x y∈A.Good})∩
        ⋂ k:ℕ,⋃ n:ℕ,⋂m:ℕ,{x:ℝ|n≤m→infDist (A.endpoint (linePt x (terminalSample m))) K < (1/2:ℝ)^(k+1)} := by
    ext x
    simp [terminalSelector,mem_iInter,mem_iUnion]
  rw [he]
  apply A.actual_complete_lift_measurable.inter
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro m
  by_cases hnm:n≤m
  · simp only [hnm,true_implies]
    exact measurableSet_lt ((continuous_infDist_pt K).measurable.comp
      (A.actual_endpoint_measurable.comp (show Measurable (fun x:ℝ=>linePt x (terminalSample m)) by unfold linePt;fun_prop))) measurable_const
  · simp [hnm]

/-- At a true positive-time endpoint this countable test
means exactly landing in the marked compact set. -/
theorem actual_terminalSelector_iff {K:Set ℂ} (hK:IsClosed K) (hKn:K.Nonempty)
    {x:ℝ} (hFull:∀ y∈Ioo (0:ℝ) 1,linePt x y∈A.Good)
    {r:ℂ} (hLim:Tendsto (fun y:ℝ=>A.endpoint (linePt x y)) (𝓝[<] (1:ℝ)) (𝓝 r)) :
    x∈A.terminalSelector K↔r∈K := by
  have hD:Tendsto (fun m:ℕ=>infDist (A.endpoint (linePt x (terminalSample m))) K) atTop (𝓝 (infDist r K)):=
    ((continuous_infDist_pt K).tendsto r).comp (hLim.comp terminalSample_tendsto)
  constructor
  · intro hx
    have h0:infDist r K=0:=by
      by_contra h
      have hp:0 < infDist r K:=lt_of_le_of_ne infDist_nonneg (Ne.symm h)
      have hPow:Tendsto (fun n:ℕ=>(1/2:ℝ)^(n+1)) atTop (𝓝 0):=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num)).comp (tendsto_add_atTop_nat 1)
      obtain ⟨k,hk⟩:=(hPow.eventually (gt_mem_nhds hp)).exists
      obtain ⟨n,hn⟩:=hx.2 k
      have hEv:∀ᶠ m:ℕ in atTop,(1/2:ℝ)^(k+1) < infDist (A.endpoint (linePt x (terminalSample m))) K:=
        hD.eventually (lt_mem_nhds hk)
      obtain ⟨m,hm,hlt⟩:=( (eventually_ge_atTop n).and hEv).exists
      exact (not_lt_of_ge hlt.le) (hn m hm)
    exact (hK.mem_iff_infDist_zero hKn).mpr h0
  · intro hr
    refine ⟨hFull,fun k=>?_⟩
    rw [infDist_zero_of_mem hr] at hD
    exact eventually_atTop.mp (hD.eventually (gt_mem_nhds (show 0<(1/2:ℝ)^(k+1) by positivity)))

end MarkedInitialLift
end GeneralMultibrot.CanonicalJointOpenLift
