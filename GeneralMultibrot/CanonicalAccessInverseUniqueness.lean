/-
Private general-degree Multibrot.
An actual prime end cannot carry two different physical landing values
along genuine approach arcs. The inverse ordinary exterior chart is
used only on a compact-height annular collar. This is the short crosscut
argument (compare TauCeti/Analysis/Complex/Conformal/ShortCrosscut.lean,
Apache-2.0), not an assertion of full boundary continuity.
-/
module
public import GeneralMultibrot.CanonicalAccessZeroSide
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ShortCrosscut
public import GeneralMultibrot.TauCeti.Topology.Circle.Metric

@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex Function Bornology
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

/-- Localized version of the round circular crosscut chord lemma: only
the actual crosscut, not the entire disc, need be in the holomorphy
domain. -/
lemma local_crosscut_chord {O : Set ℂ} (hO : IsOpen O) {f : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f O) {q : ℂ} {r : ℝ} (hr : 0<r)
    (hcut : ball (0:ℂ) 1∩sphere q r⊆O)
    {z w : ℂ} (hz : z∈ball (0:ℂ) 1∩sphere q r) (hw : w∈ball (0:ℂ) 1∩sphere q r) :
    ENNReal.ofReal (dist (f z) (f w))≤TauCeti.circleImageLength f O q r := by
  suffices hh : ∀ z' w' : ℂ, z'∈ball (0:ℂ) 1∩sphere q r→w'∈ball (0:ℂ) 1∩sphere q r→
      ∀ t₁∈Icc (-π) π,∀ t₂∈Icc (-π) π,t₁≤t₂→
      circleMap q r (((0:ℂ)-q).arg+t₁)=z'→circleMap q r (((0:ℂ)-q).arg+t₂)=w'→
      ENNReal.ofReal (dist (f z') (f w'))≤TauCeti.circleImageLength f O q r by
    obtain ⟨t₁,ht₁,hz'⟩ := TauCeti.exists_mem_Icc_circleMap_eq ((0:ℂ)-q).arg hz.2
    obtain ⟨t₂,ht₂,hw'⟩ := TauCeti.exists_mem_Icc_circleMap_eq ((0:ℂ)-q).arg hw.2
    rcases le_total t₁ t₂ with h|h
    · exact hh z w hz hw t₁ ht₁ t₂ ht₂ h hz' hw'
    · rw [dist_comm]; exact hh w z hw hz t₂ ht₂ t₁ ht₁ h hw' hz'
  rintro z' w' hz' hw' t₁ ht₁ t₂ ht₂ hle rfl rfl
  have harc : ∀ t∈Icc (((0:ℂ)-q).arg+t₁) (((0:ℂ)-q).arg+t₂),circleMap q r t∈O := by
    intro t ht
    apply hcut
    refine ⟨TauCeti.circleMap_mem_ball_of_mem_Icc hr.le
      (by rw [add_sub_cancel_left]; exact ht₁.1)
      (by rw [add_sub_cancel_left]; exact ht₂.2) ht hz'.1 hw'.1,?_⟩
    exact circleMap_mem_sphere q hr.le _
  exact TauCeti.ofReal_dist_le_circleImageLength hO hf q hr (by linarith) harc harc

/-- Continuous approach arc in the open unit disc crosses every
sufficiently small circle about its ideal endpoint. -/
lemma approach_hits_all_small_circles {γ : ℝ→ℂ} {q : ℂ}
    (hγ : ContinuousOn γ (Ioi 0)) (hl : Tendsto γ (𝓝[>] 0) (𝓝 q))
    {T : ℝ} (hT : 0<T) (hqT : γ T≠q) {r : ℝ} (hr : 0<r)
    (hrT : r<dist (γ T) q) :
    ∃ t∈Ioc 0 T,γ t∈sphere q r := by
  have hev := hl.eventually (ball_mem_nhds q hr)
  haveI : (𝓝[>] (0:ℝ)).NeBot := inferInstance
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t∧t<T :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and ((nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (gt_mem_nhds hT))
  obtain ⟨s,hs,hsr⟩ := (hsmall.and hev).exists
  have hc : ContinuousOn (fun t=>dist (γ t) q) (Icc s T) :=
    continuous_dist.continuousOn.comp ((hγ.mono (show Icc s T⊆Ioi 0 from fun t ht=>hs.1.trans_le ht.1)).prodMk continuousOn_const) (mapsTo_univ _ _)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.2.le hc ⟨(mem_ball.mp hsr).le,hrT.le⟩
  exact ⟨t,⟨hs.1.trans_le ht.1,ht.2⟩,mem_sphere.mpr he⟩

/-- Local finite-energy holomorphic map on an annular disc collar has
at most one physical landing value per ideal point along continuous
arcs. All approaching arcs remain in the true collar near their end. -/
theorem unique_landing_in_disk_collar {O : Set ℂ} (hO : IsOpen O)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f O)
    (hfin : ∫⁻ z in O,‖deriv f z‖ₑ^2≠⊤)
    {q u v : ℂ} (hq : ‖q‖=1) {R : ℝ} (hR : 0<R)
    (hcut : ∀ r∈Ioo 0 R,ball (0:ℂ) 1∩sphere q r⊆O)
    {γ η : ℝ→ℂ} (hγ : ContinuousOn γ (Ioi 0)) (hη : ContinuousOn η (Ioi 0))
    (hγd : ∀ t>0,γ t∈ball (0:ℂ) 1) (hηd : ∀ t>0,η t∈ball (0:ℂ) 1)
    (hγq : Tendsto γ (𝓝[>] 0) (𝓝 q)) (hηq : Tendsto η (𝓝[>] 0) (𝓝 q))
    (hγu : Tendsto (f∘γ) (𝓝[>] 0) (𝓝 u)) (hηv : Tendsto (f∘η) (𝓝[>] 0) (𝓝 v)) :
    u=v := by
  by_contra huv
  let ε := dist u v/4
  have hε : 0<ε := by dsimp [ε]; exact div_pos (dist_pos.mpr huv) (by norm_num)
  obtain ⟨T,hT,hγT,hηT⟩ : ∃ T>0, (∀ t∈Ioc 0 T, dist (f (γ t)) u<ε) ∧
      ∀ t∈Ioc 0 T, dist (f (η t)) v<ε := by
    obtain ⟨a,ha,hfa⟩ := Metric.tendsto_nhdsWithin_nhds.mp hγu ε hε
    obtain ⟨b,hb,hfb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hηv ε hε
    let T := min a b/2
    have hT : 0<T := half_pos (lt_min ha hb)
    have hTa : T<a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
    have hTb : T<b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
    refine ⟨T,hT,fun t ht=>hfa ht.1 ?_,fun t ht=>hfb ht.1 ?_⟩
    · rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans_lt hTa
    · rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans_lt hTb
  have hγne : γ T≠q := fun e=>by
    have he := mem_ball_zero_iff.mp (hγd T hT)
    rw [e,hq] at he; exact (lt_irrefl _) he
  have hηne : η T≠q := fun e=>by
    have he := mem_ball_zero_iff.mp (hηd T hT)
    rw [e,hq] at he; exact (lt_irrefl _) he
  let D := min R (min (dist (γ T) q) (dist (η T) q))
  have hD : 0<D := lt_min hR (lt_min (dist_pos.mpr hγne) (dist_pos.mpr hηne))
  obtain ⟨r,hr,hshort⟩ := TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top f q hfin
    (c:=ENNReal.ofReal ε) (by simpa using hε) hD
  have hrR := hr.2.trans_le (min_le_left _ _)
  have hrγ := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrη := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s,hs,hsr⟩ := approach_hits_all_small_circles hγ hγq hT hγne hr.1 hrγ
  obtain ⟨t,ht,htr⟩ := approach_hits_all_small_circles hη hηq hT hηne hr.1 hrη
  have hd := local_crosscut_chord hO hf hr.1 (hcut r ⟨hr.1,hrR⟩)
    ⟨hγd s hs.1,hsr⟩ ⟨hηd t ht.1,htr⟩
  have hclose : dist (f (γ s)) (f (η t))<ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg)).mp (hd.trans_lt hshort)
  have h1 := dist_triangle u (f (γ s)) v
  have h2 := dist_triangle (f (γ s)) (f (η t)) v
  have h3 := hγT s hs
  have h4 := hηT t ht
  rw [dist_comm u (f (γ s))] at h1
  dsimp [ε] at hclose h3 h4
  linarith [dist_pos.mpr huv]

/-- Genuine ordinary inverse exterior chart: two curves with same
unit ideal direction and physical landing values necessarily land at
the same point. Inverting the source circle reduces to the local disc
lemma above; no behaviour at the puncture 0 is required. -/
theorem actual_inverse_landing_unique {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {q u v : ℂ} (hq : ‖q‖=1) {γ η : ℝ→ℂ}
    (hγ : ContinuousOn γ (Ioi 0)) (hη : ContinuousOn η (Ioi 0))
    (hγe : ∀ t>0,γ t∈exterior) (hηe : ∀ t>0,η t∈exterior)
    (hγq : Tendsto γ (𝓝[>] 0) (𝓝 q)) (hηq : Tendsto η (𝓝[>] 0) (𝓝 q))
    (hγu : Tendsto (φ∘γ) (𝓝[>] 0) (𝓝 u)) (hηv : Tendsto (φ∘η) (𝓝[>] 0) (𝓝 v)) :
    u=v := by
  let O : Set ℂ := ball 0 1∩{z:ℂ|1/2<‖z‖}
  let f := fun z : ℂ=>φ z⁻¹
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hinv : MapsTo Inv.inv O exterior := by
    intro z hz
    have hn := mem_ball_zero_iff.mp hz.1
    change 1<‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)).mpr hn
  have hf : DifferentiableOn ℂ f O := E.phi_diff.comp
    (differentiableOn_id.inv fun z hz=>norm_pos_iff.mp (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)) hinv
  have hfi : InjOn f O := fun x hx y hy he=>inv_injective (E.phi_inj (hinv hx) (hinv hy) he)
  obtain ⟨M,hM⟩ := E.phi_bdd 2
  have hfb : IsBounded (f '' O) := isBounded_closedBall.subset fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    have hn : ‖w⁻¹‖<2 := by
      have hwN : (1/2:ℝ)<‖w‖ := hw.2
      rw [norm_inv]
      have he := (inv_lt_inv₀ (by linarith : 0<‖w‖) (by norm_num : 0<(1/2:ℝ))).2 hwN
      norm_num at he ⊢
      exact he
    exact mem_closedBall_zero_iff.mpr (hM _ (hinv hw) hn)
  have hfin := TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>hf.differentiableAt (hO.mem_nhds hz)) hO.measurableSet.nullMeasurableSet hfi hfb
  have hqi : ‖q⁻¹‖=1 := by rw [norm_inv,hq,inv_one]
  have hcut : ∀ r∈Ioo (0:ℝ) (1/2),ball (0:ℂ) 1∩sphere q⁻¹ r⊆O := by
    intro r hr w hw
    refine ⟨hw.1,?_⟩
    have he := norm_sub_norm_le q⁻¹ w
    have he' := mem_sphere.mp hw.2
    rw [dist_comm,dist_eq_norm] at he'
    rw [hqi,he'] at he
    change 1/2<‖w‖
    linarith [hr.2]
  let γ' := fun t=> (γ t)⁻¹
  let η' := fun t=> (η t)⁻¹
  have nzγ : ∀ t>0,γ t≠0 := fun t ht=>norm_pos_iff.mp (one_pos.trans (hγe t ht))
  have nzη : ∀ t>0,η t≠0 := fun t ht=>norm_pos_iff.mp (one_pos.trans (hηe t ht))
  have hγ' : ContinuousOn γ' (Ioi 0) := hγ.inv₀ nzγ
  have hη' : ContinuousOn η' (Ioi 0) := hη.inv₀ nzη
  have hγ'd : ∀ t>0,γ' t∈ball (0:ℂ) 1 := fun t ht=>by
    rw [mem_ball_zero_iff,show γ' t=(γ t)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hγe t ht)
  have hη'd : ∀ t>0,η' t∈ball (0:ℂ) 1 := fun t ht=>by
    rw [mem_ball_zero_iff,show η' t=(η t)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hηe t ht)
  have qnz : q≠0 := norm_pos_iff.mp (hq.symm ▸ one_pos)
  have hγ'q : Tendsto γ' (𝓝[>] 0) (𝓝 q⁻¹) := hγq.inv₀ qnz
  have hη'q : Tendsto η' (𝓝[>] 0) (𝓝 q⁻¹) := hηq.inv₀ qnz
  have hγ'u : Tendsto (f∘γ') (𝓝[>] 0) (𝓝 u) := by simpa [f,γ',Function.comp_def] using hγu
  have hη'v : Tendsto (f∘η') (𝓝[>] 0) (𝓝 v) := by simpa [f,η',Function.comp_def] using hηv
  exact unique_landing_in_disk_collar hO hf hfin hqi (by norm_num) hcut hγ' hη' hγ'd hη'd hγ'q hη'q hγ'u hη'v

end GeneralMultibrot.CanonicalFullContinuum
