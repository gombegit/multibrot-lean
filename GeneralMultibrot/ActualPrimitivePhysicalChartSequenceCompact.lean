/- Genuine variable-period and variable-cap physical chart
sequences. Fixed chart extraction + uniform local holomorphic
compactness produces an actual normalized return limit. A compact
operating slice has a genuine Tan limit, not a formal coefficient
or assumed fixed-degree parameter limit. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Montel.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.RigidityQuantitative
namespace GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
set_option maxHeartbeats 4000000

theorem actual_fixed_chart_on_cofinal_subsequence
    {I:Type*}[Finite I](P:ℕ→I→Prop)
    (h:∀ᶠ j in atTop,∃i,P j i):
    ∃i:I,∃s:ℕ→ℕ,StrictMono s∧∀j,P (s j) i:=by
  obtain ⟨i,hi⟩:=frequently_exists.1 h.frequently
  obtain ⟨s,hs,hP⟩:=extraction_of_frequently_atTop hi
  exact ⟨i,s,hs,hP⟩

theorem actual_physical_chart_sequence_montel
    {d:ℕ}(hd:2≤d)(X:JetChart d hd)
    (n:ℕ→ℕ)(σ a c:ℕ→ℂ)(L:ℕ→ℝ)
    (hp:∀j,3≤n j+1)(hCap:∀j,X.cap/2<L j)
    (ha:∀j,‖(normalizedCriticalPolynomial d (n j) (σ j)).eval (a j)‖<L j)
    (hU:∀j,IsOpen (domain (normalizedCriticalPolynomial d (n j) (σ j)) (L j) (a j)))
    (hc:∀j,c j∈closure (physicalOO (n:=n j) X (σ j) (a j) (L j))):
    ∃s:ℕ→ℕ,StrictMono s∧∃G:ℂ→ℂ,DifferentiableOn ℂ G X.Up∧
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) G atTop X.Up∧
      (∀j,(scalePolynomial d (n (s j)) (σ (s j))).eval (c (s j))≠0)∧
      (∀z∈X.Up,‖G z‖≤X.cap/2):=by
  have hData(j:ℕ): (scalePolynomial d (n j) (σ j)).eval (c j)≠0∧‖c j‖≤4∧
      ∀z∈closure X.Up,‖actualReturn d (n j) (σ j) (c j) z‖≤X.cap/2:=
    (actual_physicalOO_geometry hd (hp j) X (σ j) (a j) (hCap j) (ha j) (hU j)).2.2.2.1 _ (hc j)
  have hF:∀j,DifferentiableOn ℂ (actualReturn d (n j) (σ j) (c j)) X.Up:=
    fun j=>(actual_return_holomorphic d (n j) (σ j) (c j)).differentiableOn
  obtain ⟨s,G,hs,hG,hConv⟩:=TauCeti.montel X.Upopen hF
    (TauCeti.isLocallyBoundedOn_def.2 fun _ hK _=>
      ⟨X.cap/2,fun j z hz=>(hData j).2.2 z (subset_closure (hK hz))⟩)
  exact ⟨s,hs,G,hG,hConv,fun j=>(hData (s j)).1,
    fun z hz=>le_of_tendsto (hConv.tendsto_at hz).norm
      (Eventually.of_forall fun j=>(hData (s j)).2.2 z (subset_closure hz))⟩

/-- The exact physical Tan maps converge on every specified compact
operating slice contained in the source of the holomorphic limit.
No extra normalization of the limiting map is postulated: it is
the actual complete Tan-space limit of the normalized sample maps. -/
theorem actual_physical_return_limit_in_common_tan
    {d:ℕ}(hd:2≤d){V Up:Set ℂ}(hV:IsOpen V)(hV0:(0:ℂ)∈V)
    (hVc:IsCompact (closure V))(hVUp:closure V⊆Up)
    {n:ℕ→ℕ}{σ c:ℕ→ℂ}
    (hσ:∀j,(σ j)^(d-1)=(d:ℂ)^(n j))
    (hScale:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    {G:ℂ→ℂ}(hConv:TendstoLocallyUniformlyOn
      (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Up):
    ∃p:Tan d V,EqOn (fn p) G (closure V)∧∃q:ℕ→ℂ→Tan d V,
      (∀j,AnalyticAt ℂ (q j) (c j))∧
      (∀j,∀ᶠ t in 𝓝 (c j),EqOn (fn (q j t)) (actualReturn d (n j) (σ j) t) (closure V))∧
      Tendsto (fun j=>q j (c j)) atTop (𝓝 p):=by
  letI:=GeneralMultibrot.ActualPrimitiveBanachSlice.complete (show 0<d by omega) hV hV0
  let U(j:ℕ):Set ℂ:={t|(scalePolynomial d (n j) (σ j)).eval t≠0}
  have hU(j:ℕ):IsOpen (U j):=isOpen_ne_fun ((scalePolynomial d (n j) (σ j)).differentiable.continuous) continuous_const
  have hc(j:ℕ):c j∈U j:=hScale j
  have hFam(j:ℕ):∃q:ℂ→Tan d V,AnalyticOnNhd ℂ q (U j)∧
      ∀t∈U j,EqOn (fn (q t)) (actualReturn d (n j) (σ j) t) (closure V):=
    actual_original_normalized_Banach_family hd (σ j) (hσ j)
      (hVc.isBounded.subset subset_closure) (fun t ht=>ht)
  choose q hq hEq using hFam
  have hUConv:=Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hVc).1 (hConv.mono hVUp))
  have hCauchy:CauchySeq (fun j=>q j (c j)):=by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hUConv (ε/4) (by positivity))
    refine ⟨N,fun k hk j hj=>?_⟩
    rw[dist_eq_norm]
    apply lt_of_le_of_lt (tan_dist_le (show 0≤ε/2 by positivity) ?_) (by linarith)
    intro z hz
    rw[hEq k _ (hc k) hz,hEq j _ (hc j) hz]
    have h₁:=hN k hk z hz
    have h₂:=hN j hj z hz
    rw[dist_comm,dist_eq_norm] at h₁ h₂
    calc
      ‖actualReturn d (n k) (σ k) (c k) z-actualReturn d (n j) (σ j) (c j) z‖
        =‖(actualReturn d (n k) (σ k) (c k) z-G z)-
          (actualReturn d (n j) (σ j) (c j) z-G z)‖:=by congr 1;ring
      _≤‖actualReturn d (n k) (σ k) (c k) z-G z‖+
          ‖actualReturn d (n j) (σ j) (c j) z-G z‖:=norm_sub_le _ _
      _≤ε/2:=by linarith
  obtain ⟨p,hp⟩:=cauchySeq_tendsto_of_complete hCauchy
  have hpG:EqOn (fn p) G (closure V):=by
    intro z hz
    have hA:Tendsto (fun j=>fn (q j (c j)) z) atTop (𝓝 (fn p z)):=by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards[Metric.tendsto_nhds.1 hp ε hε] with j hj
      rw[dist_eq_norm] at *
      exact (fn_sub_le (q j (c j)) p hz).trans_lt hj
    have hB:Tendsto (fun j=>fn (q j (c j)) z) atTop (𝓝 (G z)):=
      (hConv.tendsto_at (hVUp hz)).congr (fun j=>(hEq j _ (hc j) hz).symm)
    exact tendsto_nhds_unique hA hB
  exact ⟨p,hpG,q,fun j=>hq j _ (hc j),
    fun j=>by
      filter_upwards [(hU j).mem_nhds (hc j)] with t ht
      exact hEq j t ht,hp⟩

end GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
