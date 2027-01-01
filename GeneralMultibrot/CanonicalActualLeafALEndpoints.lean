/-
Private general-degree Multibrot. Genuine canonical leaves
have actual finite physical endpoint limits for almost every
leaf. This is the elementary length-area proof of AL4.3,
avoiding Fatou boundary extension and local connectivity:
true injective holomorphic area, Tonelli, square-integrable
vertical speed, then actual finite-length uniform continuity.
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LengthArea
public import GeneralMultibrot.TauCeti.MeasureTheory.Integral.DominatedIncrement
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory Bornology unitInterval
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 2000000

/-- A genuine finite-length vertical physical curve has both
actual ordinary plane limits (not just impression continua).
No holomorphy at the rectangle boundary is used. -/
theorem actual_finite_length_vertical_limits {B x:ℝ} {q:ℂ→ℂ}
    (hq:DifferentiableOn ℂ q (Bx B)) (hx:x∈Ioo 0 B)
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
    have hM(u:ℝ)(hu:u∈Icc s t):γ u∈Bx B:=by
      exact ⟨by simpa [γ] using hx,by simp [γ];exact ⟨hs.1.trans_le hu.1,hu.2.trans_lt ht.2⟩⟩
    have hVel(u:ℝ):deriv γ u=Complex.I:=by
      have hD:HasDerivAt γ (1*Complex.I) u:=((hasDerivAt_id u).ofReal_comp.mul_const Complex.I).const_add _
      simpa using hD.deriv
    have he := TauCeti.edist_comp_le_lintegral_Ioc (isOpen_Bx B) hq hg hst hM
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

/-- Finite true injective holomorphic area implies almost every
vertical section has finite physical derivative length. -/
theorem actual_ae_vertical_finite_length {B:ℝ} {Y:Set ℂ}
    (hY:IsBounded Y) {q:ℂ→ℂ} (hq:DifferentiableOn ℂ q (Bx B))
    (hi:InjOn q (Bx B)) (hm:MapsTo q (Bx B) Y) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 B),
      x∈Ioo 0 B∧(∫⁻ y in Ioo (0:ℝ) 1,‖deriv q ((x:ℂ)+y*Complex.I)‖ₑ)≠⊤ := by
  let L:ℂ→ℝ≥0∞:=fun z=>‖deriv q z‖ₑ
  have hL:Measurable L:=(measurable_deriv q).eNorm
  have hFin:(∫⁻ z in Bx B,L z^2)≠⊤:=
    TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
      (fun z hz=>hq.differentiableAt ((isOpen_Bx B).mem_nhds hz))
      (isOpen_Bx B).measurableSet.nullMeasurableSet hi
      (hY.subset hm.image_subset)
  have hFub:=box_int (x:=B) (hL.pow_const 2)
  have hMeas:Measurable (fun x:ℝ=>∫⁻ y in Ioo (0:ℝ) 1,L ((x:ℂ)+y*Complex.I)^2) :=
    ((hL.pow_const 2).comp (show Measurable (fun z:ℝ × ℝ=>(z.1:ℂ)+z.2*Complex.I) from by fun_prop)).lintegral_prod_right'
  have hJ:(∫⁻ x in Ioo 0 B,(∫⁻ y in Ioo (0:ℝ) 1,L ((x:ℂ)+y*Complex.I)^2))≠⊤:=hFub.symm ▸ hFin
  filter_upwards [ae_lt_top hMeas hJ,ae_restrict_mem measurableSet_Ioo] with x hx hX
  refine ⟨hX,?_⟩
  have hS := sq_lintegral_unit_le (hL.comp (show Measurable (fun y:ℝ=>(x:ℂ)+y*Complex.I) from by fun_prop))
  intro hTop
  change (∫⁻ y in Ioo (0:ℝ) 1,L ((x:ℂ)+y*Complex.I))^2 ≤
    (∫⁻ y in Ioo (0:ℝ) 1,L ((x:ℂ)+y*Complex.I)^2) at hS
  change (∫⁻ y in Ioo (0:ℝ) 1,L ((x:ℂ)+y*Complex.I))=⊤ at hTop
  rw [hTop] at hS
  exact (not_le_of_gt hx) (by simpa using hS)

/-- Actual almost-everywhere endpoint landing of a genuine
canonical measured family in a bounded physical surface. The
measurable transversal is exactly the verified lamination's
lm measure, not Lebesgue in an unrelated parameter. -/
theorem MeasuredCanonicalFamily.actual_ae_leaf_landing
    {ι:Type*} {Y:Set ℂ} {N:ι→Filter ℂ} {P:ι→ℂ→ℂ} {h:ι→ℝ}
    {H:Sys Y N P h} {m:ℕ} {a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a) (hY:IsBounded Y) :
    ∀ᵐ ell ∂lm D.X,ell∈Lv D.X∧
      ∃ p r:ℂ,Tendsto (fun y:ℝ=>D.q ell.1 ((ell.2:ℂ)+y*Complex.I)) (𝓝[>] 0) (𝓝 p)∧
        Tendsto (fun y:ℝ=>D.q ell.1 ((ell.2:ℂ)+y*Complex.I)) (𝓝[<] 1) (𝓝 r) := by
  rw [lm,ae_finsetSum_measure_iff]
  intro i _
  rw [(measurableEmbedding_prodMk_left i).ae_map_iff]
  filter_upwards [actual_ae_vertical_finite_length hY (D.rect.hol i) (D.rect.inj i) (D.rect.maps i)] with x hx
  exact ⟨hx.1,actual_finite_length_vertical_limits (D.rect.hol i) hx.1 hx.2⟩


/-- Actual physical limit together with the full compact
end-neighborhood filter is membership in the prescribed compact
end, not just in an arbitrary boundary impression. -/
theorem actual_compact_end_limit_mem {K:Set ℂ} (hK:IsCompact K)
    {g:ℝ→ℂ} {l:Filter ℝ} [l.NeBot] {p:ℂ}
    (hp:Tendsto g l (𝓝 p)) (hEnd:Tendsto g l (𝓝ˢ K)) : p∈K := by
  by_contra hNo
  have hDis:Disjoint K ({p}:Set ℂ):=by rw [disjoint_singleton_right];exact hNo
  obtain ⟨U,V,hU,hV,hKU,hPV,hUV⟩:=normal_separation hK.isClosed (isClosed_singleton (x:=p)) hDis
  have hGU:=hEnd.eventually (hU.mem_nhdsSet.mpr hKU)
  have hGV:=hp.eventually (hV.mem_nhds (hPV (mem_singleton p)))
  obtain ⟨t,ht,ht'⟩:=(hGU.and hGV).exists
  exact disjoint_left.mp hUV ht ht'

/-- Almost every true measured canonical leaf admits an actual
completed physical path joining its two prescribed compact ends,
with precisely the original open-height parametrization. -/
theorem MeasuredCanonicalFamily.actual_ae_completed_leaf
    {ι:Type*} {Y:Set ℂ} {K:ι→Set ℂ} {P:ι→ℂ→ℂ} {h:ι→ℝ}
    {H:Sys Y (fun i=>𝓝ˢ (K i)) P h} {m:ℕ} {a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a) (hY:IsBounded Y) (hK:∀i,IsCompact (K i)) :
    ∀ᵐ ell ∂lm D.X,ell∈Lv D.X∧
      ∃ p∈K (a ell.1).e,∃ q∈K (a ell.1).f,∃ γ:Path p q,
        ∀ t∈Ioo (0:I) 1,γ t=D.q ell.1 ((ell.2:ℂ)+(t:ℝ)*Complex.I) := by
  filter_upwards [D.actual_ae_leaf_landing hY] with ell hell
  obtain ⟨p,q,hp,hq⟩:=hell.2
  let g:ℝ→ℂ:=fun y=>D.q ell.1 ((ell.2:ℂ)+y*Complex.I)
  have hEnd₀:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ (K (a ell.1).e)) :=
    fun O hO=>D.start ell.1 ell.2 hell.1 O hO
  have hEnd₁:Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ (K (a ell.1).f)) :=
    fun O hO=>D.finish ell.1 ell.2 hell.1 O hO
  have hpK:=actual_compact_end_limit_mem (hK (a ell.1).e) hp hEnd₀
  have hqK:=actual_compact_end_limit_mem (hK (a ell.1).f) hq hEnd₁
  have hc:ContinuousOn g (Ioo (0:ℝ) 1):=
    (D.rect.hol ell.1).continuousOn.comp (by fun_prop)
      (fun y hy=>by
        change ((ell.2:ℂ)+y*Complex.I).re∈Ioo 0 (D.X ell.1)∧((ell.2:ℂ)+y*Complex.I).im∈Ioo (0:ℝ) 1
        have hx:ell.2∈Ioo 0 (D.X ell.1):=hell.1
        simpa using And.intro hx hy)
  let γ:=Path.ofContinuousOnIoo one_pos hc hp hq
  refine ⟨hell.1,p,hpK,q,hqK,γ,fun t ht=>?_⟩
  have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hc hp hq ht
  simpa [γ,g,AffineMap.lineMap_apply_ring] using he

end GeneralMultibrot.CanonicalIdeal
