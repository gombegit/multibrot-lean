module

public import GeneralMultibrot.MisiurewiczRayLanding

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RepellingRayContinuation GeneralMultibrot.PeriodicParameterExclusion

namespace GeneralMultibrot.PullbackTailPersistence

set_option maxHeartbeats 1000000

/-- True finite fibers of all actual polynomial iterates, including
critical values, without counted multiplicity. -/
theorem finite_actual_iterate_fiber {d : ℕ} (hd : 2≤d) (c w : ℂ) (m : ℕ) :
    {z : ℂ | orbitPoint d c z m=w}.Finite := by
  have hf : ∀ y : ℂ,{z : ℂ | criticalIter d c z=y}.Finite := by
    intro y
    have he : {z : ℂ | criticalIter d c z=y}={z : ℂ | z^d=y-c} := by
      ext z
      simp [criticalIter,eq_sub_iff_add_eq]
    rw [he]
    by_cases hy : y-c=0
    · rw [hy]
      apply (finite_singleton (0:ℂ)).subset
      intro z hz
      exact eq_zero_of_pow_eq_zero hz
    · exact powerFiber_finite d (by omega) _ hy
  induction m generalizing w with
  | zero=>simpa [Set.setOf_eq_eq_singleton] using finite_singleton w
  | succ m ih=>
    have he : {z : ℂ | orbitPoint d c z (m+1)=w}=
        ⋃ y∈{y : ℂ | orbitPoint d c y m=w},{z : ℂ | criticalIter d c z=y} := by
      ext z
      simp only [mem_setOf_eq,mem_iUnion,exists_prop]
      rw [show orbitPoint d c z (m+1)=orbitPoint d c (criticalIter d c z) m from
        Function.iterate_succ_apply _ _ _]
      exact ⟨fun h=>⟨criticalIter d c z,h,rfl⟩,fun ⟨y,hy,hzy⟩=>hzy.symm ▸ hy⟩
    rw [he]
    exact (ih w).biUnion (fun y _=>hf y)

/-- Isolation of a particular true preimage, with positive uniform image
separation on a sufficiently small circle even at a critical point. -/
theorem uniform_preimage_boundary {d m : ℕ} (hd : 2≤d) {c₀ z₀ w₀ : ℂ}
    (hm : orbitPoint d c₀ z₀ m=w₀) {ε : ℝ} (hε : 0<ε) :
    ∃ r>0,∃ b>0,r<ε ∧ ∀ᶠ c in 𝓝 c₀,∀ z∈sphere z₀ r,b<‖orbitPoint d c z m-w₀‖ := by
  let A := {z : ℂ | orbitPoint d c₀ z m=w₀} \ {z₀}
  have hA : A.Finite := (finite_actual_iterate_fiber hd c₀ w₀ m).subset sdiff_subset
  have hA0 : z₀∉A := by simp [A]
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds hA0)
  let r := min δ ε/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrδ : r<δ := by dsimp [r]; linarith [min_le_left δ ε]
  have hrε : r<ε := by dsimp [r]; linarith [min_le_right δ ε]
  have hne : ∀ z∈sphere z₀ r,orbitPoint d c₀ z m≠w₀ := by
    intro z hz he
    have hzA : z∈A := by
      refine ⟨he,?_⟩
      intro h
      have h' : z=z₀ := h
      rw [h',mem_sphere,dist_self] at hz
      exact hr.ne hz
    exact hδB (sphere_subset_ball hrδ hz) hzA
  have hcont : Continuous (fun z : ℂ=>‖orbitPoint d c₀ z m-w₀‖) :=
    (((continuous_orbitPoint_joint d m).comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hcont.continuousOn
  let b := ‖orbitPoint d c₀ y m-w₀‖/2
  have hb : 0<b := half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne y hy)))
  refine ⟨r,hr,b,hb,hrε,?_⟩
  apply (isCompact_sphere z₀ r).eventually_forall_of_forall_eventually
  intro z hz
  have hj : Continuous (fun p : ℂ × ℂ=>‖orbitPoint d p.1 p.2 m-w₀‖) :=
    ((continuous_orbitPoint_joint d m).sub continuous_const).norm
  have hv : b<‖orbitPoint d c₀ z m-w₀‖ := by
    have hh := hmin hz
    change ‖orbitPoint d c₀ y m-w₀‖≤‖orbitPoint d c₀ z m-w₀‖ at hh
    dsimp [b]
    linarith [norm_pos_iff.2 (sub_ne_zero.2 (hne y hy))]
  exact hj.continuousAt.eventually (lt_mem_nhds hv)

/-- True pullback persistence through arbitrary (possibly critical)
preimages. Only finiteness and separation of the selected preimage
on a small disk boundary are needed, not a nonzero derivative. -/
theorem pullback_persistent_tail {d m : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c₀ z₀ w₀ u : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hm : orbitPoint d c₀ z₀ m=w₀)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀))
    (himage : ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,
      ‖rayPt χ c (u^(d^m)) t-w₀‖<ε) :
    ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,‖rayPt χ c u t-z₀‖<ε := by
  intro ε hε
  obtain ⟨r,hr,b,hb,hrε,hsep⟩ := uniform_preimage_boundary hd hm hε
  obtain ⟨T₀,hT₀,himg⟩ := himage b hb
  have hnear0 : ∀ᶠ t in 𝓝[>] (0:ℝ),‖rayPt χ c₀ u t-z₀‖<r := by
    simpa only [dist_eq_norm] using hland.eventually (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hsin⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hnear0
  let q : ℝ := (d:ℝ)^m
  have hq : 1≤q := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hq0 : 0<q := by linarith
  let T := min s (T₀/q)
  have hT : 0<T := lt_min hs (div_pos hT₀ hq0)
  have hTs : T≤s := min_le_left _ _
  have hTq : q*T≤T₀ := by rw [mul_comm]; exact (le_div_iff₀ hq0).1 (min_le_right _ _)
  have hseg0 : ∀ t∈Icc T (1*T),‖rayPt χ c₀ u t-z₀‖<r := by
    intro t ht
    exact hsin ⟨hT.trans_le ht.1,by simpa using ht.2.trans (by simpa using hTs)⟩
  have hseg := uniform_segment hd C hc₀ hu hT hseg0
  refine ⟨T,hT,?_⟩
  filter_upwards [himg,hsep,hseg] with c himg' hsep' hseg'
  intro t ht
  have hTinside : ‖rayPt χ c u T-z₀‖<r := hseg' T ⟨le_rfl,by simp⟩
  suffices hin : ‖rayPt χ c u t-z₀‖<r from hin.trans hrε
  by_contra! hout
  let U := fun t : ℝ=>‖rayPt χ c u t-z₀‖
  have hU : ContinuousOn U (Icc t T) :=
    ((continuousOn_ray_any C hu).mono (show Icc t T⊆Ioi (greenPotential d c 0) from
      fun v hv=>ht.1.trans_le hv.1)).sub continuousOn_const |>.norm
  have hconn : IsPreconnected (U '' Icc t T) := isPreconnected_Icc.image _ hU
  obtain ⟨a,ha,he⟩ := hconn.ordConnected.out
    (mem_image_of_mem U (right_mem_Icc.2 ht.2)) (mem_image_of_mem U (left_mem_Icc.2 ht.2))
    (show r∈Icc (U T) (U t) from ⟨hTinside.le,hout⟩)
  have hag : greenPotential d c 0<a := ht.1.trans_le ha.1
  have ha0 := (greenPotential_nonneg d hd c 0).trans_lt hag
  have haq : greenPotential d c 0<q*a := hag.trans_le (by simpa using mul_le_mul_of_nonneg_right hq ha0.le)
  have haqT : q*a≤T₀ := (mul_le_mul_of_nonneg_left ha.2 hq0.le).trans hTq
  have him := himg' (q*a) ⟨haq,haqT⟩
  have hbound := hsep' (rayPt χ c u a) (mem_sphere_iff_norm.2 he)
  rw [map_iterate_ray_any hd C hu hag] at hbound
  exact not_lt_of_ge hbound.le him

end GeneralMultibrot.PullbackTailPersistence
