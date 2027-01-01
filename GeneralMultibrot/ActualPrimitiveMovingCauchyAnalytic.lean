/- Analytic Cauchy recovery along the literal physical moving contour.
The fixed integration parameter is real; neither the moving anchor
nor any interior principal MRMT value is assumed holomorphic.
SOURCE ONLY. -/
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticLimit
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import GeneralMultibrot.TauCeti.Analysis.Contour.HomologyCauchy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical Interval BigOperators
namespace GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- Recover analyticity of an actual compact-path integral in a complex Banach
parameter by bounded finite analytic sampling and dominated convergence.
Compactness is used only for the real path parameter, not the Banach ball. -/
theorem actual_parametric_path_integral {V:Set E}(hV:IsOpen V)
    {O:Set (E × ℂ)}{F:(E × ℂ) → ℂ}(hF:AnalyticOnNhd ℂ F O)
    {a b:ℝ}(hab:a≤b)(γ ω:ℝ→ℂ)
    (hγ:ContinuousOn γ (Icc a b))(hω:ContinuousOn ω (Icc a b))
    (hImage:∀p∈V,∀t∈Icc a b,(p,γ t)∈O):
    AnalyticOnNhd ℂ (fun p=>∫ t in a..b,ω t*F (p,γ t)) V:=by
  let I := Icc a b
  let f : E → ℝ → ℂ := fun p t => ω t * F (p,γ t)
  let m : (E × ℝ) → E × ℂ := fun q => (q.1,γ q.2)
  have hm : ContinuousOn m (V ×ˢ I) := continuous_fst.continuousOn.prodMk
    (hγ.comp continuous_snd.continuousOn (fun q hq => hq.2))
  have hmap : MapsTo m (V ×ˢ I) O := fun q hq => hImage q.1 hq.1 q.2 hq.2
  have hωc : ContinuousOn (fun q : E × ℝ => ω q.2) (V ×ˢ I) :=
    hω.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have hc : ContinuousOn f.uncurry (V ×ˢ I) := hωc.mul (hF.continuousOn.comp hm hmap)
  have hT (p : E) (hp : p ∈ V) : ContinuousOn (f p) I :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hp,ht⟩)
  have haI : a ∈ I := ⟨le_rfl,hab⟩
  let μ : Measure ℝ := volume.restrict I
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_ne_top
  let S : ℕ → MeasureTheory.SimpleFunc ℝ ℝ := fun n => SimpleFunc.approxOn id measurable_id I a haI n
  have hS (n : ℕ) (t : ℝ) : S n t ∈ I :=
    SimpleFunc.approxOn_mem measurable_id haI n t
  have hSR (n : ℕ) (t : ℝ) (ht : t ∈ (S n).range) : t ∈ I := by
    obtain ⟨u,rfl⟩ := SimpleFunc.mem_range.1 ht
    exact hS n u
  let A : ℕ → E → ℂ := fun n p => ∑ t ∈ (S n).range, μ.real ((S n) ⁻¹' {t}) • f p t
  have hAeq (n : ℕ) (p : E) : A n p = ∫ t, f p (S n t) ∂μ := by
    have hfun : ∀ u : ℝ, (∑ t ∈ (S n).range,
        ((S n) ⁻¹' {t}).indicator (fun _ : ℝ => f p t) u) = f p (S n u) := by
      intro u
      rw[Finset.sum_eq_single (S n u)]
      · simp
      · intro t ht hne
        have hnot : u ∉ (S n) ⁻¹' {t} := by
          simpa only[mem_preimage,mem_singleton_iff] using hne.symm
        exact indicator_of_notMem hnot _
      · exact fun h => (h ((S n).mem_range_self u)).elim
    have hInt : (∫ u, ∑ t ∈ (S n).range,
        ((S n) ⁻¹' {t}).indicator (fun _ : ℝ => f p t) u ∂μ) =
        ∫ u, f p (S n u) ∂μ := integral_congr_ae (Eventually.of_forall hfun)
    rw[←hInt, integral_finsetSum _ (fun t _ =>
      (integrable_const (f p t)).indicator ((S n).measurableSet_fiber t))]
    change (∑ t ∈ (S n).range, μ.real ((S n) ⁻¹' {t}) • f p t) = _
    apply Finset.sum_congr rfl
    intro t ht
    exact (integral_indicator_const (f p t) ((S n).measurableSet_fiber t)).symm
  have hAn (n : ℕ) : AnalyticOnNhd ℂ (A n) V := by
    dsimp [A]
    apply Finset.analyticOnNhd_fun_sum
    intro t ht p hp
    have hline : AnalyticAt ℂ (fun q : E => (q,γ t)) p :=
      analyticAt_id.prod analyticAt_const
    have hFline : AnalyticAt ℂ (fun q : E => F (q,γ t)) p :=
      AnalyticAt.comp (f := fun q : E => (q,γ t))
        (hF (p,γ t) (hImage p hp t (hSR n t ht))) hline
    have h : AnalyticAt ℂ (fun q : E => f q t) p :=
      analyticAt_const.mul hFline
    have hmul : AnalyticAt ℂ (fun q : E => (μ.real ((S n) ⁻¹' {t}) : ℂ) * f q t) p :=
      analyticAt_const.mul h
    have heq : (fun q : E => μ.real ((S n) ⁻¹' {t}) • f q t) =
        (fun q : E => (μ.real ((S n) ⁻¹' {t}) : ℂ) * f q t) := by
      funext q
      exact Complex.real_smul
    rw[←heq] at hmul
    exact hmul
  have he (p : E) : (∫ t in a..b,ω t*F (p,γ t)) = ∫ t, f p t ∂μ := by
    rw[intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  intro p₀ hp₀
  obtain ⟨t₀,ht₀,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show I.Nonempty from ⟨a,haI⟩) (hT p₀ hp₀).norm
  let M : ℝ := ‖f p₀ t₀‖ + 1
  let G : E × ↥I → ℂ := fun q => f q.1 q.2
  have hG : ContinuousOn G (V ×ˢ (univ : Set ↥I)) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1,q.2.2⟩)
  let N : Set (E × ↥I) := (V ×ˢ (univ : Set ↥I)) ∩ G ⁻¹' ball 0 M
  have hNo : IsOpen N := hG.isOpen_inter_preimage (hV.prod isOpen_univ) isOpen_ball
  have hSub : ({p₀} : Set E) ×ˢ (univ : Set ↥I) ⊆ N := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have e : p = p₀ := mem_singleton_iff.1 hp
    subst p
    refine ⟨⟨hp₀,mem_univ t⟩,?_⟩
    change f p₀ t ∈ ball 0 M
    apply mem_ball_zero_iff.2
    exact lt_of_le_of_lt (hMax t.2) (by dsimp[M];linarith)
  letI : CompactSpace ↥I := isCompact_iff_compactSpace.mp
    (show IsCompact I from isCompact_Icc)
  obtain ⟨U,W,hU,hW,hpU,hIW,hUW⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_univ : IsCompact (univ : Set ↥I)) hNo hSub
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hpU rfl))
  have hBound (p : E) (hp : p ∈ ball p₀ r) (t : ℝ) (ht : t ∈ I) : ‖f p t‖ ≤ M := by
    have hN := hUW (show (p,⟨t,ht⟩) ∈ U ×ˢ W from ⟨hR hp,hIW (mem_univ _)⟩)
    exact (mem_ball_zero_iff.1 hN.2).le
  have hBV : ball p₀ r ⊆ V := by
    intro p hp
    exact (hUW (show (p,⟨a,haI⟩) ∈ U ×ˢ W from ⟨hR hp,hIW (mem_univ _)⟩)).1.1
  have hAb (n : ℕ) (p : E) (hp : p ∈ ball p₀ r) :
      ‖A n p‖ ≤ M * μ.real univ := by
    rw[hAeq]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun t => hBound p hp _ (hS n t))
  have hL (p : E) (hp : p ∈ ball p₀ r) :
      Tendsto (fun n => A n p) atTop (𝓝 (∫ t in a..b,ω t*F (p,γ t))) := by
    simp_rw[hAeq,he]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => M)
    · intro n
      exact ((S n).map (f p)).measurable.aestronglyMeasurable
    · exact integrable_const M
    · intro n
      exact Eventually.of_forall fun t => hBound p hp _ (hS n t)
    · filter_upwards[ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
      have hST : Tendsto (fun n => S n t) atTop (𝓝[I] t) :=
        tendsto_nhdsWithin_iff.2 ⟨SimpleFunc.tendsto_approxOn measurable_id haI
          (subset_closure ht),Eventually.of_forall fun n => hS n t⟩
      exact (hT p (hBV hp) t ht).tendsto.comp hST
  exact (GeneralMultibrot.ActualPrimitiveBanachAnalyticLimit.analytic_lim
    (fun n => (hAn n).mono hBV) hAb hL) p₀ (mem_ball_self hr)

/-- The literal Cauchy expression through moving A and B on one
fixed physical trace γ. B is actual conjugate-return boundary value,
not an assumed independent analytic projector. -/
def movingCauchy (A B:(E × ℂ) → ℂ)(γ:ℝ→ℂ)(a b:ℝ)(q:E × ℂ):ℂ:=
  (2*(Real.pi:ℂ)*I)⁻¹ * ∫ t in a..b,
    deriv γ t * (B (q.1,γ t)/(A (q.1,γ t)-q.2) *
      fderiv ℂ A (q.1,γ t) (0,1))

theorem actual_moving_cauchy_analytic
    {V:Set E}{W L:Set ℂ}(hV:IsOpen V)(hW:IsOpen W)
    {A B:(E × ℂ) → ℂ}(hA:AnalyticOnNhd ℂ A (V×ˢL))(hB:AnalyticOnNhd ℂ B (V×ˢL))
    {a b:ℝ}(hab:a≤b)(γ:ℝ→ℂ)
    (hγ:ContinuousOn γ (Icc a b))(hdγ:ContinuousOn (deriv γ) (Icc a b))
    (hγL:MapsTo γ (Icc a b) L)
    (hSep:∀p∈V,∀z∈W,∀t∈Icc a b,A (p,γ t)≠z):
    AnalyticOnNhd ℂ (movingCauchy A B γ a b) (V×ˢW):=by
  let M:((E × ℂ) × ℂ) → E × ℂ:=fun q=>(q.1.1,q.2)
  let S:((E × ℂ) × ℂ) → ℂ:=fun q=>A (M q)-q.1.2
  let O: Set ((E × ℂ) × ℂ):=M⁻¹'(V×ˢL)∩S⁻¹'({0}:Set ℂ)ᶜ
  let K:((E × ℂ) × ℂ) → ℂ:=fun q=>B (M q)/S q*fderiv ℂ A (M q) (0,1)
  have hK:AnalyticOnNhd ℂ K O:=by
    intro q hq
    have hM:AnalyticAt ℂ M q:=(analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have ha:AnalyticAt ℂ (A∘M) q:=(hA (M q) hq.1).comp hM
    have hb:AnalyticAt ℂ (B∘M) q:=(hB (M q) hq.1).comp hM
    have hs:AnalyticAt ℂ S q:=ha.sub (analyticAt_snd.comp analyticAt_fst)
    have hn:S q≠0:=hq.2
    have hD:AnalyticAt ℂ (fun q=>fderiv ℂ A (M q) (0,1)) q:=
      ((ContinuousLinearMap.apply ℂ ℂ ((0,1):E × ℂ)).analyticAt _).comp
        ((hA.fderiv (M q) hq.1).comp hM)
    exact (hb.div hs hn).mul hD
  have hI:=actual_parametric_path_integral (hV.prod hW) hK hab γ (deriv γ) hγ hdγ
    (fun q hq t ht=>show (q,γ t)∈O from ⟨⟨hq.1,hγL ht⟩,sub_ne_zero.2 (hSep q.1 hq.1 q.2 hq.2 t ht)⟩)
  exact analyticOnNhd_const.mul hI

/-- Exact Cauchy formula after verifying geometric winding and
null homology of the genuine moving contour. The formula evaluates
into the actual analytic interior return G; not a new return. -/
theorem actual_moving_cauchy_value
    {V:Set E}{W L:Set ℂ}{A B:(E × ℂ) → ℂ}(hA:AnalyticOnNhd ℂ A (V×ˢL))
    {a b:ℝ}(hab:a≤b)(γ:ℝ→ℂ)(hγ:∀t∈Icc a b,DifferentiableAt ℝ γ t)
    (hγL:MapsTo γ (Icc a b) L){p:E}(hp:p∈V){z:ℂ}(hz:z∈W)
    {U:Set ℂ}(hU:IsOpen U){G:ℂ→ℂ}(hG:DifferentiableOn ℂ G U)
    (hTrace:∀t∈Icc a b,A (p,γ t)∈U)
    (hBoundary:∀t∈Icc a b,B (p,γ t)=G (A (p,γ t)))
    (hCurve:ContinuousOn (fun t=>A (p,γ t)) (Icc a b))
    (hD:IntervalIntegrable (deriv (fun t=>A (p,γ t))) volume a b)
    (hClosed:A (p,γ a)=A (p,γ b))
    (hNull:TauCeti.Contour.IsNullHomologous (fun t=>A (p,γ t)) a b U)
    (hWind:TauCeti.Contour.windingNumber (fun t=>A (p,γ t)) a b z=1)
    (hOff:∀t∈Icc a b,A (p,γ t)≠z):movingCauchy A B γ a b (p,z)=G z:=by
  let Γ:ℝ→ℂ:=fun t=>A (p,γ t)
  have hγD:∀t∈Icc a b,HasDerivAt Γ
      (deriv γ t*fderiv ℂ A (p,γ t) (0,1)) t:=by
    intro t ht
    have hL:HasDerivAt (fun w:ℂ=>A (p,w)) (fderiv ℂ A (p,γ t) (0,1)) (γ t):=
      (hA (p,γ t) ⟨hp,hγL ht⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_const (γ t) p).prodMk (hasDerivAt_id (γ t)))
    have hh:=((hL.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt t (hγ t ht).hasDerivAt
    apply hh.congr_deriv
    simp [smul_eq_mul]
  have he:=TauCeti.Contour.dixonH2_eq_windingNumber_mul_f_of_nullHomologous
    (f:=G) (γ:=Γ) (w:=z) (P:=∅) hU hG
    (by rwa[uIcc_of_le hab]) (by rwa[uIcc_of_le hab]) hD hClosed countable_empty
    (fun t ht=>(hγD t (by simpa [min_eq_left hab,max_eq_right hab] using Ioo_subset_Icc_self ht.1)).differentiableAt)
    hNull (by rwa[uIcc_of_le hab])
  rw[hWind,mul_one] at he
  have hEq:(∫ t in a..b,deriv γ t*(B (p,γ t)/(A (p,γ t)-z)*fderiv ℂ A (p,γ t) (0,1)))=
      TauCeti.Contour.dixonH2 G Γ a b z:=by
    rw[TauCeti.Contour.dixonH2_def]
    apply intervalIntegral.integral_congr
    intro t ht
    rw[uIcc_of_le hab] at ht
    change deriv γ t * (B (p,γ t) / (A (p,γ t)-z) * fderiv ℂ A (p,γ t) (0,1)) =
      G (Γ t) / (Γ t-z) * deriv Γ t
    rw[(hγD t ht).deriv, hBoundary t ht]
    dsimp[Γ];ring
  unfold movingCauchy
  rw[hEq,he]
  have hπ:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) _
end GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
