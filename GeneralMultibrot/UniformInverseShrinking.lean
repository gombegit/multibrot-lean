module

public import GeneralMultibrot.MisiurewiczFilledInterior

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RayNormalFamily GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.UniformInverseShrinking

set_option maxHeartbeats 1000000

/-- Every holomorphic inverse branch of a sufficiently high actual
iterate is uniformly small on a prescribed compact subset of an
ordinary disk when the actual filled Julia set has empty interior.
No critical-value avoidance is postulated beyond actual existence of
the inverse branches. -/
theorem uniform_shrink_inverse_branches {d : ℕ} (hd : 2≤d) (c a : ℂ) {r : ℝ}
    (hr : 0<r) (hEmpty : interior (filledJuliaSet d c)=∅)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K⊆ball a r) :
    ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball a r) →
      (∀ w∈ball a r,(criticalIter d c)^[n] (G w)=w) →
      ∀ x∈K,∀ y∈K,dist (G x) (G y)<ε := by
  intro ε hε
  by_contra! h
  choose n hn G hhol hInv x hx y hy hdist using h
  have hnlim : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨𝒰,h𝒰⟩ := Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  let R := max (2+‖c‖) (‖a‖+r)
  have hbd : ∀ i,∀ w∈ball a r,‖G i w‖≤R := by
    intro i w hw
    apply backward_bound hd (c:=c) (N:=n i) (le_max_left _ _)
    rw [hInv i w hw]
    have hw' := mem_ball_iff_norm.1 hw
    calc
      ‖w‖≤‖w-a‖+‖a‖ := norm_le_norm_sub_add w a
      _≤‖a‖+r := by linarith
      _≤R := le_max_right _ _
  obtain ⟨g,hg,hgl⟩ := montel (𝒰:=𝒰) (F:=G) isOpen_ball (by
    intro w hw
    obtain ⟨s,hs,hss⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    exact ⟨s,hs,R,Eventually.of_forall fun i=>⟨(hhol i).mono hss,fun u hu=>hbd i u (hss hu)⟩⟩)
  have hnU : Tendsto n (𝒰:Filter ℕ) atTop := hnlim.mono_left h𝒰
  have hd1 : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hpow : Tendsto (fun i : ℕ=>(d:ℝ)^(n i)) (𝒰:Filter ℕ) atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hd1).comp hnU
  have hgK : ∀ w∈ball a r,g w∈filledJuliaSet d c := by
    intro w hw
    have hcont : Continuous (greenPotential d c) :=
      (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    have hlim := (hcont.continuousAt.tendsto).comp (hgl.tendsto_at hw)
    have hh : ∀ i,greenPotential d c (G i w)=greenPotential d c w/(d:ℝ)^(n i) := by
      intro i
      have he := greenPotential_iterate d hd c (G i w) (n i)
      rw [hInv i w hw] at he
      have hp : (d:ℝ)^(n i)≠0 := pow_ne_zero _ (zero_lt_one.trans hd1).ne'
      rw [he]
      exact (mul_div_cancel_left₀ _ hp).symm
    have hlim' : Tendsto (fun i : ℕ=>greenPotential d c (G i w)) (𝒰:Filter ℕ) (𝓝 0) := by
      exact (tendsto_const_nhds.div_atTop hpow).congr (fun i=>(hh i).symm)
    exact (mem_filledJuliaSet_iff_green hd).2 (tendsto_nhds_unique hlim hlim')
  have hconst : EqOn g (fun _=>g a) (ball a r) := by
    have ha : a∈ball a r := mem_ball_self hr
    have haA := hg.analyticAt (ball_mem_nhds a hr)
    rcases haA.eventually_constant_or_nhds_le_map_nhds with h|h
    · exact (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball a r).isPreconnected ha h
    · have him : g '' ball a r∈𝓝 (g a) := h (image_mem_map (ball_mem_nhds a hr))
      have hKmem : filledJuliaSet d c∈𝓝 (g a) :=
        mem_of_superset him (by rintro _ ⟨w,hw,rfl⟩; exact hgK w hw)
      have hbad := mem_interior_iff_mem_nhds.2 hKmem
      rw [hEmpty] at hbad
      exact False.elim hbad
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hgl K hsub hK
  rw [Metric.tendstoUniformlyOn_iff] at huni
  obtain ⟨i,hi⟩ := (huni (ε/2) (half_pos hε)).exists
  have hx' := hi (x i) (hx i)
  have hy' := hi (y i) (hy i)
  rw [hconst (hsub (hx i))] at hx'
  rw [hconst (hsub (hy i))] at hy'
  rw [dist_comm] at hx' hy'
  have htri := dist_triangle_right (G i (x i)) (G i (y i)) (g a)
  linarith [hdist i]

end GeneralMultibrot.UniformInverseShrinking
