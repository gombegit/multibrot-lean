module

public import GeneralMultibrot.ProperExterior
public import GeneralMultibrot.TopologyCore
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

/-! The actual parameter-ray construction from the actual exterior chart.
No ray landing theorem is assumed globally: each landing limit required
to obtain a closed cut is explicitly part of its statement. -/

open Set Filter Topology Metric Complex

namespace GeneralMultibrot.ParameterRaysCore

structure ExteriorData (d : ℕ) where
  chart : OpenPartialHomeomorph ℂ ℂ
  source_eq : chart.source = (multibrotSet d)ᶜ
  target_eq : chart.target = {w | 1 < ‖w‖}
  modulus_eq : ∀ c ∉ multibrotSet d, ‖chart c‖ = Real.exp ((d:ℝ)*greenPotential d c 0)

/-- Construct the ray coordinate interface from the holomorphic parameter
Böttcher chart and its actual Green identity. No additional topological
assumption about the parameter set is needed. -/
theorem exteriorData_of_chart {d : ℕ} (hd : 2 ≤ d) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (multibrotSet d)ᶜ)
    (hG : ∀ c ∉ multibrotSet d, ‖F c‖ = Real.exp ((d:ℝ)*greenPotential d c 0))
    (hinf : ∃ R : ℝ, InjOn F ({c : ℂ | R < ‖c‖})) :
    ∃ E : ExteriorData d, (∀ c : ℂ, E.chart c = F c) ∧ IsConnected (multibrotSet d) := by
  let U := (multibrotSet d)ᶜ
  let W : Set ℂ := {w | 1 < ‖w‖}
  have hU : IsOpen U := (isClosed_multibrotSet d).isOpen_compl
  obtain ⟨hbij,hconn⟩ := ProperExterior.parameter_chart_bij_and_connected hd F hF hG hinf
  let e := hbij.toPartialEquiv F U W
  have hOp : IsOpenMap (U.domRestrict F) := by
    intro S hS
    have hS' := hU.isOpenMap_subtype_val S hS
    have eq : (U.domRestrict F) '' S = F '' ((Subtype.val : U → ℂ) '' S) := by
      rw [image_image]; rfl
    rw [eq]
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hc
    have hdiff := (hF.analyticAt (hU.mem_nhds x.property)).hasStrictDerivAt
    have hne := ProperExterior.deriv_ne_zero_of_injOn hU hF hbij.injOn x.property
    rw [← hdiff.map_nhds_eq hne]
    exact image_mem_map (hS'.mem_nhds ⟨x,hx,rfl⟩)
  let E : ExteriorData d :=
    ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e hF.continuousOn hOp hU,rfl,rfl,hG⟩
  exact ⟨E,fun _ => rfl,hconn⟩

variable {d : ℕ} (hd : 2 ≤ d) (E : ExteriorData d)

/-- External rays parametrized by their genuine Green potential. -/
noncomputable def rayPt (u : ℂ) (t : ℝ) : ℂ :=
  E.chart.symm (((Real.exp ((d:ℝ)*t)) : ℂ)*u)

include hd

theorem rayPt_target {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    ((Real.exp ((d:ℝ)*t) : ℂ)*u) ∈ E.chart.target := by
  rw [E.target_eq]
  change 1 < ‖((Real.exp ((d:ℝ)*t) : ℂ)*u)‖
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu,mul_one,Real.one_lt_exp_iff]
  exact mul_pos (by exact_mod_cast (show 0<d by omega)) ht

theorem rayPt_not_mem {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    rayPt E u t ∉ multibrotSet d := by
  have h := E.chart.map_target (rayPt_target hd E hu ht)
  rwa [E.source_eq] at h

theorem chart_rayPt {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    E.chart (rayPt E u t) = (Real.exp ((d:ℝ)*t):ℂ)*u :=
  E.chart.right_inv (rayPt_target hd E hu ht)

theorem rayPt_green {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    greenPotential d (rayPt E u t) 0 = t := by
  have h := E.modulus_eq _ (rayPt_not_mem hd E hu ht)
  rw [chart_rayPt hd E hu ht,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hu,mul_one,Real.exp_eq_exp] at h
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  exact (mul_left_cancel₀ hd' h).symm

theorem continuousOn_rayPt {u : ℂ} (hu : ‖u‖ = 1) :
    ContinuousOn (rayPt E u) (Ioi 0) := by
  unfold rayPt
  have h : Continuous (fun t : ℝ => ((Real.exp ((d:ℝ)*t)):ℂ)*u) := by fun_prop
  exact E.chart.symm.continuousOn.comp h.continuousOn
    (fun t ht => rayPt_target hd E hu ht)

theorem rayPt_injOn {u : ℂ} (hu : ‖u‖ = 1) :
    InjOn (rayPt E u) (Ioi 0) := by
  intro s hs t ht h
  rw [← rayPt_green hd E hu hs,← rayPt_green hd E hu ht,h]

theorem rayPt_disjoint {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) :
    Disjoint (rayPt E u '' Ioi 0) (rayPt E v '' Ioi 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,h⟩
  have he := (rayPt_green hd E hu hs).symm.trans ((congrArg (fun c => greenPotential d c 0) h.symm).trans (rayPt_green hd E hv ht))
  subst t
  have h1 := chart_rayPt hd E hu hs
  have h2 := chart_rayPt hd E hv hs
  rw [← h] at h1
  have h3 := h1.symm.trans h2
  exact hn (mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') h3)

theorem ray_landing_mem {u v : ℂ} (hu : ‖u‖ = 1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) : v ∈ multibrotSet d := by
  have hG := continuous_parameterPotential d hd
  have hlim := (hG.tendsto v).comp hland
  have he : (fun t : ℝ => greenPotential d (rayPt E u t) 0) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact rayPt_green hd E hu ht
  have h0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have eq := tendsto_nhds_unique (hlim.congr' he) h0
  exact (greenPotential_zero_iff_mem hd).1 eq

noncomputable def closedRay (u v : ℂ) : Set ℂ :=
  {v} ∪ (rayPt E u '' Ioi 0)

/-- The closure of a genuinely landing ray is exactly the ray with its landing
point. The proof uses the actual potential, so no artificial boundedness
of the ray or angular derivatives are needed. -/
theorem isClosed_closedRay {u v : ℂ} (hu : ‖u‖ = 1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) :
    IsClosed (closedRay E u v) := by
  apply IsSeqClosed.isClosed
  intro x l hx hl
  by_cases hv : l = v
  · exact Or.inl hv
  · have hne : ∀ᶠ n in atTop, x n ≠ v := hl.eventually_ne hv
    have hp : ∀ᶠ n in atTop, x n = rayPt E u (greenPotential d (x n) 0) ∧ 0 < greenPotential d (x n) 0 := by
      filter_upwards [hne] with n hn
      rcases hx n with h | ⟨t,ht,h⟩
      · exact False.elim (hn h)
      · rw [← h,rayPt_green hd E hu ht]
        exact ⟨rfl,ht⟩
    let t := fun n : ℕ => greenPotential d (x n) 0
    have ht : Tendsto t atTop (𝓝 (greenPotential d l 0)) :=
      ((continuous_parameterPotential d hd).tendsto l).comp hl
    have hpos : 0 ≤ greenPotential d l 0 := greenPotential_nonneg d hd l 0
    by_cases hzero : greenPotential d l 0 = 0
    · rw [hzero] at ht
      have ht' : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ht,hp.mono fun _ h => h.2⟩
      have hv' := (hland.comp ht').congr' (hp.mono fun _ h => h.1.symm)
      exact False.elim (hv (tendsto_nhds_unique hl hv'))
    · have hlt : 0 < greenPotential d l 0 := lt_of_le_of_ne hpos (Ne.symm hzero)
      have ht' : Tendsto t atTop (𝓝[Ioi (0:ℝ)] (greenPotential d l 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨ht,hp.mono fun _ h => h.2⟩
      have hr := (((continuousOn_rayPt hd E hu) _ hlt).tendsto.comp ht').congr' (hp.mono fun _ h => h.1.symm)
      exact Or.inr ⟨greenPotential d l 0,hlt,(tendsto_nhds_unique hl hr).symm⟩

theorem closedRay_inter_multibrot {u v : ℂ} (hu : ‖u‖ = 1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) :
    multibrotSet d ∩ closedRay E u v = {v} := by
  ext c
  constructor
  · rintro ⟨hc,h|⟨t,ht,rfl⟩⟩
    · exact h
    · exact False.elim (rayPt_not_mem hd E hu ht hc)
  · intro hc
    rw [mem_singleton_iff.mp hc]
    exact ⟨ray_landing_mem hd E hu hland,Or.inl rfl⟩

/-- A pair of actual parameter rays with a common landing point defines a
valid closed parameter cut, without requiring MLC. -/
theorem actual_ray_pair_line {u w v : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖=1)
    (h1 : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v))
    (h2 : Tendsto (rayPt E w) (𝓝[>] 0) (𝓝 v)) :
    GeneralMultibrot.CutTopology.Line (multibrotSet d)
      (closedRay E u v ∪ closedRay E w v) v := by
  refine ⟨(isClosed_closedRay hd E hu h1).union (isClosed_closedRay hd E hw h2),?_⟩
  rw [inter_union_distrib_left,closedRay_inter_multibrot hd E hu h1,
    closedRay_inter_multibrot hd E hw h2,union_self]


theorem closedRay_eq_closure {u v : ℂ} (hu : ‖u‖ = 1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) :
    closedRay E u v = closure (rayPt E u '' Ioi 0) := by
  have hvc : v ∈ closure (rayPt E u '' Ioi 0) := by
    apply mem_closure_of_tendsto hland
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨t,ht,rfl⟩
  apply Subset.antisymm
  · intro x hx
    rcases hx with h | h
    · exact (mem_singleton_iff.mp h) ▸ hvc
    · exact subset_closure h
  · exact closure_minimal (subset_union_right) (isClosed_closedRay hd E hu hland)

theorem connected_closedRay {u v : ℂ} (hu : ‖u‖ = 1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) :
    IsConnected (closedRay E u v) := by
  rw [closedRay_eq_closure hd E hu hland]
  exact ((isConnected_Ioi.image _ (continuousOn_rayPt hd E hu))).closure

theorem connected_actual_ray_pair {u w v : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖=1)
    (h1 : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v))
    (h2 : Tendsto (rayPt E w) (𝓝[>] 0) (𝓝 v)) :
    IsConnected (closedRay E u v ∪ closedRay E w v) := by
  exact IsConnected.union ⟨v,Or.inl rfl,Or.inl rfl⟩ (connected_closedRay hd E hu h1) (connected_closedRay hd E hw h2)

/-- Disjoint exterior phases have exactly their common landing point in common. -/
theorem closedRay_pair_inter {u w v : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖=1)
    (huw : u ≠ w) :
    closedRay E u v ∩ closedRay E w v = {v} := by
  ext c
  constructor
  · rintro ⟨h|h,h'|h'⟩
    · exact h
    · exact h
    · exact h'
    · exact False.elim (Set.disjoint_left.1 (rayPt_disjoint hd E hu hw huw) h h')
  · intro h
    exact ⟨Or.inl h,Or.inl h⟩


/-- Two actual exterior rays, joined at their common landing point, define
a parametrized curve on the entire real line. -/
noncomputable def pairPt (u w v : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then rayPt E u t else if t < 0 then rayPt E w (-t) else v

omit hd in theorem pairPt_pos {u w v : ℂ} {t : ℝ} (ht : 0<t) :
    pairPt E u w v t = rayPt E u t := by simp [pairPt,ht]

omit hd in theorem pairPt_neg {u w v : ℂ} {t : ℝ} (ht : t<0) :
    pairPt E u w v t = rayPt E w (-t) := by simp [pairPt,ht,not_lt.mpr ht.le]

omit hd in @[simp] theorem pairPt_zero (u w v : ℂ) : pairPt E u w v 0 = v := by simp [pairPt]

theorem pairPt_green {u w v : ℂ} (hu : ‖u‖=1) (hw : ‖w‖=1)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) (t : ℝ) :
    greenPotential d (pairPt E u w v t) 0 = |t| := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [pairPt_neg E h,rayPt_green hd E hw (by linarith),abs_of_neg h]
  · rw [h,pairPt_zero,abs_zero,greenPotential_zero_of_mem hd (ray_landing_mem hd E hu hland)]
  · rw [pairPt_pos E h,rayPt_green hd E hu h,abs_of_pos h]

theorem continuous_pairPt {u w v : ℂ} (hu : ‖u‖=1) (hw : ‖w‖=1)
    (h1 : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v))
    (h2 : Tendsto (rayPt E w) (𝓝[>] 0) (𝓝 v)) :
    Continuous (pairPt E u w v) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h := ((continuousOn_rayPt hd E hw) (-t) (show 0< -t by linarith)).continuousAt
        (Ioi_mem_nhds (show 0< -t by linarith))
    have he : ContinuousAt (fun s : ℝ => rayPt E w (-s)) t := h.comp continuous_neg.continuousAt
    apply he.congr
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (pairPt_neg E hs).symm
  · subst t
    rw [continuousAt_iff_continuous_left'_right']
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      have h := continuous_neg.tendsto (0:ℝ)
      simp only [neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_pos.mpr ht
    constructor
    · change Tendsto (pairPt E u w v) (𝓝[<] 0) (𝓝 (pairPt E u w v 0))
      rw [pairPt_zero]
      apply (h2.comp hneg).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (pairPt_neg E ht).symm
    · change Tendsto (pairPt E u w v) (𝓝[>] 0) (𝓝 (pairPt E u w v 0))
      rw [pairPt_zero]
      apply h1.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (pairPt_pos E ht).symm
  · have h := ((continuousOn_rayPt hd E hu) t ht).continuousAt (Ioi_mem_nhds ht)
    apply h.congr
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (pairPt_pos E hs).symm

theorem injective_pairPt {u w v : ℂ} (hu : ‖u‖=1) (hw : ‖w‖=1) (huw : u ≠ w)
    (hland : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v)) :
    Function.Injective (pairPt E u w v) := by
  intro s t he
  have ha : |s|=|t| := by rw [← pairPt_green hd E hu hw hland s,← pairPt_green hd E hu hw hland t,he]
  rcases abs_eq_abs.mp ha with h|h
  · exact h
  · by_contra hn
    have hs : s ≠ 0 := by intro e; rw [e,zero_eq_neg] at h; exact hn (e.trans h.symm)
    rcases lt_or_gt_of_ne hs with hp|hp
    · have ht : 0<t := by linarith
      rw [pairPt_neg E hp,pairPt_pos E ht] at he
      exact Set.disjoint_left.1 (rayPt_disjoint hd E hw hu huw.symm) ⟨-s,neg_pos.mpr hp,rfl⟩ ⟨t,ht,he.symm⟩
    · have ht : t<0 := by linarith
      rw [pairPt_pos E hp,pairPt_neg E ht] at he
      exact Set.disjoint_left.1 (rayPt_disjoint hd E hu hw huw) ⟨s,hp,rfl⟩ ⟨-t,neg_pos.mpr ht,he.symm⟩

omit hd in theorem pairPt_range (u w v : ℂ) :
    range (pairPt E u w v) = closedRay E u v ∪ closedRay E w v := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    rcases lt_trichotomy t 0 with h|h|h
    · rw [pairPt_neg E h]
      exact Or.inr (Or.inr ⟨-t,neg_pos.mpr h,rfl⟩)
    · rw [h,pairPt_zero]
      exact Or.inl (Or.inl rfl)
    · rw [pairPt_pos E h]
      exact Or.inl (Or.inr ⟨t,h,rfl⟩)
  · rintro ((h|⟨t,ht,rfl⟩)|(h|⟨t,ht,rfl⟩))
    · exact ⟨0,by rw [pairPt_zero]; exact h.symm⟩
    · exact ⟨t,pairPt_pos E ht⟩
    · exact ⟨0,by rw [pairPt_zero]; exact h.symm⟩
    · exact ⟨-t,by rw [pairPt_neg E (neg_lt_zero.mpr (show 0<t from ht)),neg_neg]⟩

/-- Actual joined rays form a proper embedded copy of the real line in the
parameter plane. The conclusion is stronger than being a closed cut. No
Jordan separation or rational landing is assumed in its proof. -/
theorem pairPt_proper_embedding {u w v : ℂ} (hu : ‖u‖=1) (hw : ‖w‖=1) (huw : u ≠ w)
    (h1 : Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 v))
    (h2 : Tendsto (rayPt E w) (𝓝[>] 0) (𝓝 v)) :
    IsClosedEmbedding (pairPt E u w v) ∧ IsProperMap (pairPt E u w v) := by
  have hcont := continuous_pairPt hd E hu hw h1 h2
  have hinj := injective_pairPt hd E hu hw huw h1
  have hprop : IsProperMap (pairPt E u w v) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont,fun K hK => ?_⟩
    obtain ⟨B,hB⟩ := hK.bddAbove_image (continuous_parameterPotential d hd).continuousOn
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hcont) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨B,fun t ht => ?_⟩
    rw [Real.norm_eq_abs,← pairPt_green hd E hu hw h1 t]
    exact hB ⟨pairPt E u w v t,ht,rfl⟩
  exact ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hprop.isClosedMap,hprop⟩

end GeneralMultibrot.ParameterRaysCore
