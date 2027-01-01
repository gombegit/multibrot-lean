module

public import GeneralMultibrot.ExternalRaySegmentShrink

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ExternalRaySegmentShrink

namespace GeneralMultibrot.ExteriorBoundarySegmentShrink

set_option maxHeartbeats 2000000

/-- A neighborhood of the Julia boundary contains the entire sufficiently
low external Green collar even when the filled set has nonempty interior. -/
theorem low_green_outside_inside {d : ℕ} (hd : 2≤d) (c : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hK : frontier (filledJuliaSet d c)⊆U) :
    ∃ a>0,({z : ℂ | greenPotential d c z≤a}\interior (filledJuliaSet d c))⊆U := by
  let B := ({z : ℂ | greenPotential d c z≤1}\interior (filledJuliaSet d c))\U
  have hB : IsCompact B := ((compact_dynamical_green_sublevel hd c 1).diff isOpen_interior).diff hU
  have hG : Continuous (greenPotential d c) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  by_cases hBn : B.Nonempty
  · obtain ⟨b,hb,hmin⟩ := hB.exists_isMinOn hBn hG.continuousOn
    have hbG : 0<greenPotential d c b := by
      have hpos := greenPotential_nonneg d hd c b
      by_contra! h
      have hbK := (mem_filledJuliaSet_iff_green hd).2 (le_antisymm h hpos)
      exact hb.2 (hK (show b∈frontier (filledJuliaSet d c) from ⟨subset_closure hbK,hb.1.2⟩))
    let a := min 1 (greenPotential d c b/2)
    have ha : 0<a := lt_min one_pos (half_pos hbG)
    refine ⟨a,ha,fun z hz=>?_⟩
    by_contra! hn
    have hzB : z∈B := ⟨⟨(show greenPotential d c z≤a from hz.1).trans (min_le_left _ _),hz.2⟩,hn⟩
    have hl := hmin hzB
    change greenPotential d c b≤greenPotential d c z at hl
    have hz' : greenPotential d c z≤greenPotential d c b/2 := (show greenPotential d c z≤a from hz.1).trans (min_le_right _ _)
    linarith
  · refine ⟨1,one_pos,fun z hz=>?_⟩
    by_contra! h
    exact hBn ⟨z,hz,h⟩

/-- Physical exterior segments shrink from a cover of only the actual boundary. -/
theorem actual_ray_boundary_segments_shrink {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {s : Finset ℂ} {R : ℂ→ℝ} {N : ℕ} {D : ℝ}
    (hD : 0<D)
    (hcover : frontier (filledJuliaSet d c)⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d))
    (hshrink : ∀ n : ℕ,∀ a∈s,∀ x,orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
        dist x y≤D*(1/2:ℝ)^(n/N)) :
    ∃ t>0,∃ A>0,∀ u : ℂ,‖u‖=1 → ∀ n : ℕ,∀ x∈Icc t ((d:ℝ)*t),
      ∀ y∈Icc t ((d:ℝ)*t),
        dist (rayPt χ c u (x/(d:ℝ)^n)) (rayPt χ c u (y/(d:ℝ)^n))≤A*(1/2:ℝ)^(n/N) := by
  let U := fun a : ℂ=>ball a (R a*(1/2:ℝ)^d)
  let V := ⋃ a∈s,U a
  have hV : IsOpen V := isOpen_biUnion fun a _=>isOpen_ball
  obtain ⟨T,hT,hTV⟩ := low_green_outside_inside hd c hV hcover
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdR0 : 0<(d:ℝ) := zero_lt_one.trans hdR
  let t := T/(d:ℝ)
  have ht : 0<t := div_pos hT hdR0
  have htT : (d:ℝ)*t=T := by dsimp [t]; field_simp
  have htt : t≤(d:ℝ)*t := by nlinarith
  let K := {z : ℂ | greenPotential d c z≤T}\interior (filledJuliaSet d c)
  have hK : IsCompact K := (compact_dynamical_green_sublevel hd c T).diff isOpen_interior
  have hsub : K⊆⋃ i : s,U i := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.1 (hTV hz)
    exact mem_iUnion.2 ⟨⟨a,ha⟩,hza⟩
  obtain ⟨ε,hε,hεprop⟩ := lebesgue_number_lemma_of_metric hK (fun i : s=>isOpen_ball) hsub
  let B := sphere (0:ℂ) 1 ×ˢ Icc t ((d:ℝ)*t)
  have hB : IsCompact B := (isCompact_sphere (0:ℂ) 1).prod isCompact_Icc
  let F := fun p : ℂ × ℝ=>rayPt χ c p.1 p.2
  have hF : ContinuousOn F B := by
    apply C.chi_cont.comp
      (show ContinuousOn (fun p : ℂ × ℝ=>(c,(Real.exp p.2:ℂ)*p.1)) B from (by fun_prop : Continuous _).continuousOn)
    intro p hp
    exact ray_target hd hc (mem_sphere_zero_iff_norm.1 hp.1) (ht.trans_le hp.2.1)
  obtain ⟨δ,hδ,hδprop⟩ := Metric.uniformContinuousOn_iff.1
    (hB.uniformContinuousOn_of_continuous hF) ε hε
  obtain ⟨J,hJ,hchain⟩ := uniform_interval_chaining htt hδ
  refine ⟨t,ht,(J:ℝ)*D,mul_pos (by exact_mod_cast hJ) hD,?_⟩
  intro u hu n x hx y hy
  let q := (d:ℝ)^n
  have hq : 0<q := pow_pos hdR0 _
  let P := fun z : ℝ=>rayPt χ c u (z/q)
  let v := u^(d^n)
  have hv : ‖v‖=1 := by simp [v,norm_pow,hu]
  have hstep : ∀ x∈Icc t ((d:ℝ)*t),∀ y∈Icc t ((d:ℝ)*t),x≤y → y-x<δ →
      dist (P x) (P y)≤D*(1/2:ℝ)^(n/N) := by
    intro a ha b hb hab habδ
    have hFa : F (v,a)∈K := by
      refine ⟨?_,?_⟩
      · change greenPotential d c (rayPt χ c v a)≤T
        rw [ray_green hd C hc hv (ht.trans_le ha.1),← htT]
        exact ha.2
      · intro h
        exact ray_not_mem_filledJulia hd C hc hv (ht.trans_le ha.1) (interior_subset h)
    obtain ⟨i,hi⟩ := hεprop (F (v,a)) hFa
    have hArc : ∀ z∈Icc a b,orbitPoint d c (P z) n∈U i := by
      intro z hz
      have hz' : z∈Icc t ((d:ℝ)*t) := ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
      have h1 : (v,z)∈B := ⟨mem_sphere_zero_iff_norm.2 hv,hz'⟩
      have h2 : (v,a)∈B := ⟨mem_sphere_zero_iff_norm.2 hv,ha⟩
      have hdist : dist (v,z) (v,a)<δ := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1),max_eq_right (sub_nonneg.2 hz.1)]
        linarith [hz.2]
      have h3 := hi (mem_ball.2 (hδprop _ h1 _ h2 hdist))
      have he := map_iterate_ray hd C hc hu (div_pos (ht.trans_le hz'.1) hq) n
      change orbitPoint d c (P z) n=rayPt χ c v (q*(z/q)) at he
      rw [show q*(z/q)=z by field_simp] at he
      exact he.symm ▸ h3
    have hP : ContinuousOn P (Icc a b) :=
      (continuousOn_ray hd C hc hu).comp (continuous_id.div_const q).continuousOn
        (fun z hz=>div_pos (ht.trans_le (ha.1.trans hz.1)) hq)
    have hPC : IsPreconnected (P '' Icc a b) := isPreconnected_Icc.image _ hP
    have hsubP : P '' Icc a b⊆(fun z=>orbitPoint d c z n) ⁻¹' U i := by
      rintro _ ⟨z,hz,rfl⟩; exact hArc z hz
    exact hshrink n i i.property (P a) (hArc a ⟨le_rfl,hab⟩) (P b)
      (hPC.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl,hab⟩) hsubP (mem_image_of_mem _ ⟨hab,le_rfl⟩))
  have h := hchain (F:=P) (by positivity : 0≤D*(1/2:ℝ)^(n/N)) hstep x hx y hy
  simpa [P,mul_assoc] using h

end GeneralMultibrot.ExteriorBoundarySegmentShrink
