module

public import GeneralMultibrot.FiniteCoverExponentialShrink

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal

namespace GeneralMultibrot.ExternalRaySegmentShrink

set_option maxHeartbeats 2000000

theorem compact_dynamical_green_sublevel {d : ℕ} (hd : 2≤d) (c : ℂ) (t : ℝ) :
    IsCompact {z : ℂ | greenPotential d c z≤t} := by
  have hc : Continuous (greenPotential d c) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
  refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (t+Real.log (1+‖c‖)),?_⟩
  intro z hz
  have h := greenPotential_error d hd c z
  have hlog : logPlus z≤t+Real.log (1+‖c‖) := by
    change greenPotential d c z≤t at hz
    linarith [le_abs_self (logPlus z-greenPotential d c z)]
  exact (le_max_right (1:ℝ) ‖z‖).trans
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).1 hlog)

/-- Any open neighborhood of the filled Julia set contains a full
positive-height sublevel, not only the portions of some chosen rays. -/
theorem low_green_inside {d : ℕ} (hd : 2≤d) (c : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hK : filledJuliaSet d c⊆U) :
    ∃ a>0,{z : ℂ | greenPotential d c z≤a}⊆U := by
  let B := {z : ℂ | greenPotential d c z≤1}\U
  have hB : IsCompact B := (compact_dynamical_green_sublevel hd c 1).diff hU
  have hG : Continuous (greenPotential d c) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  by_cases hBn : B.Nonempty
  · obtain ⟨b,hb,hmin⟩ := hB.exists_isMinOn hBn hG.continuousOn
    have hbG : 0<greenPotential d c b := by
      have hpos := greenPotential_nonneg d hd c b
      by_contra! h
      exact hb.2 (hK ((mem_filledJuliaSet_iff_green hd).2 (le_antisymm h hpos)))
    let a := min 1 (greenPotential d c b/2)
    have ha : 0<a := lt_min one_pos (half_pos hbG)
    refine ⟨a,ha,fun z hz=>?_⟩
    by_contra! hn
    have hzB : z∈B := ⟨(show greenPotential d c z≤a from hz).trans (min_le_left _ _),hn⟩
    have hl := hmin hzB
    change greenPotential d c b≤greenPotential d c z at hl
    have hz' : greenPotential d c z≤greenPotential d c b/2 := (show greenPotential d c z≤a from hz).trans (min_le_right _ _)
    linarith
  · refine ⟨1,one_pos,fun z hz=>?_⟩
    by_contra! h
    exact hBn ⟨z,hz,h⟩

/-- Uniformly many short steps join any two points in one fixed
real interval. The subdivision count depends on the interval and the
threshold, never on the function being measured. -/
theorem uniform_interval_chaining {a b δ : ℝ} (hab : a≤b) (hδ : 0<δ) :
    ∃ J : ℕ,0<J ∧ ∀ {F : ℝ→ℂ} {A : ℝ},0≤A →
      (∀ x∈Icc a b,∀ y∈Icc a b,x≤y → y-x<δ → dist (F x) (F y)≤A) →
      ∀ x∈Icc a b,∀ y∈Icc a b,dist (F x) (F y)≤(J:ℝ)*A := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 ((b-a)/δ))
  have hJpos : 0<J := by
    have hJ1 := (le_max_left (1:ℝ) ((b-a)/δ)).trans_lt hJ
    exact_mod_cast (show (0:ℝ)<J by linarith)
  have hJr : 0<(J:ℝ) := by exact_mod_cast hJpos
  have hJδ : (b-a)/J<δ := by
    apply (div_lt_iff₀ hJr).2
    have hh := (div_lt_iff₀ hδ).1 ((le_max_right (1:ℝ) ((b-a)/δ)).trans_lt hJ)
    simpa [mul_comm] using hh
  refine ⟨J,hJpos,?_⟩
  intro F A hA hstep
  have hordered : ∀ x∈Icc a b,∀ y∈Icc a b,x≤y → dist (F x) (F y)≤(J:ℝ)*A := by
    intro x hx y hy hxy
    let p := fun i : ℕ=>x+(y-x)*((i:ℝ)/J)
    have hp : ∀ i≤J,p i∈Icc a b := by
      intro i hi
      have hratio : (i:ℝ)/J≤1 := (div_le_iff₀ hJr).2 (by simpa using (show (i:ℝ)≤J by exact_mod_cast hi))
      have hratio0 : 0≤(i:ℝ)/J := by positivity
      have h1 := mul_nonneg (sub_nonneg.2 hxy) hratio0
      have h2 := mul_le_of_le_one_right (sub_nonneg.2 hxy) hratio
      exact ⟨hx.1.trans (by dsimp [p]; linarith), (show p i≤y by dsimp [p]; linarith).trans hy.2⟩
    have hp0 : p 0=x := by simp [p]
    have hpJ : p J=y := by dsimp [p]; rw [div_self hJr.ne']; ring
    have hdist := dist_le_range_sum_of_dist_le (f:=fun i=>F (p i)) J (d:=fun _=>A) (by
      intro i hi
      have hip : i+1≤J := Nat.succ_le_of_lt hi
      have hpstep : p (i+1)-p i=(y-x)/J := by dsimp [p]; push_cast; ring
      have hdiff : p (i+1)-p i<δ := by
        rw [hpstep]
        exact (div_le_div_of_nonneg_right (by linarith [hx.1,hy.2] : y-x≤b-a) hJr.le).trans_lt hJδ
      exact hstep (p i) (hp i (by omega)) (p (i+1)) (hp _ hip)
        (by rw [← sub_nonneg,hpstep]; positivity) hdiff)
    simpa [hp0,hpJ] using hdist
  intro x hx y hy
  rcases le_total x y with h|h
  · exact hordered x hx y hy h
  · rw [dist_comm]; exact hordered y hy x hx h

/-- A full fundamental height segment of EVERY actual exterior ray
contracts exponentially under every inverse iterate, using the finite
physical disk cover and its Lebesgue number. -/
theorem actual_ray_segments_shrink {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {s : Finset ℂ} {R : ℂ→ℝ} {N : ℕ} {D : ℝ}
    (hD : 0<D)
    (hcover : filledJuliaSet d c⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d))
    (hshrink : ∀ n : ℕ,∀ a∈s,∀ x,orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
        dist x y≤D*(1/2:ℝ)^(n/N)) :
    ∃ t>0,∃ A>0,∀ u : ℂ,‖u‖=1 → ∀ n : ℕ,∀ x∈Icc t ((d:ℝ)*t),
      ∀ y∈Icc t ((d:ℝ)*t),
        dist (rayPt χ c u (x/(d:ℝ)^n)) (rayPt χ c u (y/(d:ℝ)^n))≤A*(1/2:ℝ)^(n/N) := by
  let U := fun a : ℂ=>ball a (R a*(1/2:ℝ)^d)
  let V := ⋃ a∈s,U a
  have hV : IsOpen V := isOpen_biUnion fun a _=>isOpen_ball
  obtain ⟨T,hT,hTV⟩ := low_green_inside hd c hV hcover
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdR0 : 0<(d:ℝ) := zero_lt_one.trans hdR
  let t := T/(d:ℝ)
  have ht : 0<t := div_pos hT hdR0
  have htT : (d:ℝ)*t=T := by dsimp [t]; field_simp
  have htt : t≤(d:ℝ)*t := by nlinarith
  let K := {z : ℂ | greenPotential d c z≤T}
  have hK : IsCompact K := compact_dynamical_green_sublevel hd c T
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
      change greenPotential d c (rayPt χ c v a)≤T
      rw [ray_green hd C hc hv (ht.trans_le ha.1),← htT]
      exact ha.2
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

end GeneralMultibrot.ExternalRaySegmentShrink
