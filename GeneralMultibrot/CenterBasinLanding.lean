/-
SPDX-License-Identifier: Apache-2.0
Actual internal landing of the superattracting center Fatou chart,
using genuine exponential inverse-component shrinking. The generic
uniform-limit argument adapts UniformDynamicalLanding in this project.
-/
module
public import GeneralMultibrot.CenterBasinChart
public import GeneralMultibrot.CenterDynamicalLC
public import GeneralMultibrot.ActualJuliaJordanHull

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterExponentialExpansion
open GeneralMultibrot.RayGeometricDecay GeneralMultibrot.ExternalRaySegmentShrink

namespace GeneralMultibrot.CenterBasinLanding

noncomputable section

set_option maxHeartbeats 3000000

/-- Exponentially shrinking full fundamental segments give continuous
landing at ALL unit phases of a general radial family, uniformly over the phase. -/
theorem generic_uniform_landing_of_segments {d : ℕ} (hd : 2≤d) (F : ℂ→ℝ→ℂ)
    (hcont : ∀ h : ℝ,0<h→Continuous (fun u : sphere (0:ℂ) 1=>F u h))
    {t A : ℝ} (ht : 0<t) (hA : 0<A) {N : ℕ} (hN : 0<N)
    (hsegments : ∀ u : ℂ,‖u‖=1 → ∀ n : ℕ,∀ x∈Icc t ((d:ℝ)*t),
      ∀ y∈Icc t ((d:ℝ)*t),
        dist (F u (x/(d:ℝ)^n)) (F u (y/(d:ℝ)^n))≤A*(1/2:ℝ)^(n/N)) :
    ∃ L : sphere (0:ℂ) 1→ℂ,Continuous L ∧
      ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
        dist (F u h) (L u)<ε := by
  obtain ⟨r,hr,hr1,hrbound⟩ := geometric_block_bound hN
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdR0 := zero_lt_one.trans hdR
  have htD : t≤(d:ℝ)*t := by nlinarith
  let S := sphere (0:ℂ) 1
  let g := fun (n : ℕ) (u : S)=>F u (t/(d:ℝ)^n)
  have gbound : ∀ u : S,∀ n : ℕ,dist (g n u) (g (n+1) u)≤(2*A)*r^n := by
    intro u n
    have h := hsegments u (mem_sphere_zero_iff_norm.1 u.property) (n+1)
      ((d:ℝ)*t) ⟨htD,le_rfl⟩ t ⟨le_rfl,htD⟩
    have he : (d:ℝ)*t/(d:ℝ)^(n+1)=t/(d:ℝ)^n := by rw [pow_succ]; field_simp
    rw [he] at h
    calc
      _≤A*(1/2:ℝ)^((n+1)/N) := h
      _≤A*(2*r^(n+1)) := mul_le_mul_of_nonneg_left (hrbound (n+1)) hA.le
      _≤(2*A)*r^n := by
        rw [pow_succ]
        nlinarith [pow_nonneg hr.le n,mul_nonneg (pow_nonneg hr.le n) (sub_nonneg.2 hr1.le),
          mul_nonneg hA.le (mul_nonneg (pow_nonneg hr.le n) (sub_nonneg.2 hr1.le))]
  have hL : ∀ u : S,∃ L : ℂ,Tendsto (fun n=>g n u) atTop (𝓝 L) :=
    fun u => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (2*A) hr1 (gbound u))
  choose L hlim using hL
  let T := (2*A)/(1-r)
  have hT : 0<T := div_pos (by positivity) (sub_pos.2 hr1)
  have hunif : ∀ u : S,∀ n : ℕ,dist (g n u) (L u)≤T*r^n := by
    intro u n
    have h := dist_le_of_le_geometric_of_tendsto r (2*A) hr1 (gbound u) (hlim u) n
    simpa [T,mul_div_right_comm] using h
  have hlim0 : Tendsto (fun n : ℕ=>T*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul T
  have huni : TendstoUniformly g L atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn
    intro u
    rw [dist_comm]
    exact (hunif u n).trans_lt hn
  have hg : ∀ n,Continuous (g n) := fun n=>hcont _ (div_pos ht (pow_pos hdR0 _))
  have hLc : Continuous L := huni.continuous (Eventually.of_forall hg).frequently
  refine ⟨L,hLc,?_⟩
  intro ε hε
  have hlim1 : Tendsto (fun n : ℕ=>(2*A+T)*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (2*A+T)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim1.eventually (gt_mem_nhds hε))
  let δ := t/(d:ℝ)^M
  have hδ : 0<δ := div_pos ht (pow_pos hdR0 _)
  refine ⟨δ,hδ,fun u h hh=>?_⟩
  have hht : h≤t := hh.2.le.trans (div_le_self ht.le (one_le_pow₀ hdR.le))
  obtain ⟨n,hn1,hn2⟩ := exists_height_band hdR ht hh.1 hht
  have hMn : M<n := height_band_index_large hdR hn1 hh.2 ht
  have hx : h*(d:ℝ)^n∈Icc t ((d:ℝ)*t) :=
    ⟨(div_le_iff₀ (pow_pos hdR0 _)).1 hn1,(le_div_iff₀ (pow_pos hdR0 _)).1 hn2⟩
  have hseg := hsegments u (mem_sphere_zero_iff_norm.1 u.property) n (h*(d:ℝ)^n) hx t ⟨le_rfl,htD⟩
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hdR0.ne')] at hseg
  calc
    _≤dist (F u h) (g n u)+dist (g n u) (L u) := dist_triangle _ _ _
    _≤A*(1/2:ℝ)^(n/N)+T*r^n := add_le_add hseg (hunif u n)
    _≤(2*A+T)*r^n := by
      have h := mul_le_mul_of_nonneg_left (hrbound n) hA.le
      linarith
    _<ε := hM n hMn.le


/-- Internal radial coordinates have logarithmic positive height. -/
def innerRay {d p : ℕ} {c : ℂ} (G : InternalCenterChart d p c) (u : ℂ) (h : ℝ) : ℂ :=
  G.ψ ((Real.exp (-h):ℂ)*u)

theorem inner_argument_mem {u : ℂ} (hu : ‖u‖=1) {h : ℝ} (hh : 0<h) :
    (Real.exp (-h):ℂ)*u∈ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hu,mul_one]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)

/-- The exact internal return maps all marked radial heights and phases
by multiplication by d and raising to d, respectively. -/
theorem innerRay_return_iterate {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (G : InternalCenterChart d p c) {u : ℂ} (hu : ‖u‖=1) {h : ℝ} (hh : 0<h) (n : ℕ) :
    orbitPoint d c (innerRay G u h) (p*n)=innerRay G (u^(d^n)) ((d:ℝ)^n*h) := by
  induction n with
  | zero => simp [innerRay,orbitPoint]
  | succ n ih =>
    have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have hv : ‖u^(d^n)‖=1 := by simp [norm_pow,hu]
    have hhh : 0<(d:ℝ)^n*h := mul_pos (pow_pos hdR _) hh
    have h1 := inner_argument_mem hv hhh
    rw [Nat.mul_succ,Nat.add_comm (p*n) p,orbitPoint_add,ih]
    change (criticalIter d c)^[p] (G.ψ ((Real.exp (-((d:ℝ)^n*h)):ℂ)*u^(d^n)))=
      G.ψ ((Real.exp (-((d:ℝ)^(n+1)*h)):ℂ)*u^(d^(n+1)))
    rw [G.equation _ h1,mul_pow,←pow_mul,pow_succ d n]
    congr 2
    rw [←Complex.ofReal_pow,←Real.exp_nat_mul]
    push_cast
    congr 2
    ring

/-- Every sufficiently low internal collar is physically contained
in each prescribed open neighborhood of the true Julia boundary. -/
theorem low_inner_collar_inside {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (G : InternalCenterChart d p c) {V : Set ℂ} (hV : IsOpen V)
    (hCover : frontier (filledJuliaSet d c)⊆V) :
    ∃ T>0,∀ u : ℂ,‖u‖=1→∀ h∈Ioc (0:ℝ) T,innerRay G u h∈V := by
  let U := fatouComponent d c 0
  have hUsub : U⊆interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
    simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl (0:ℂ)
  have hclK : closure U⊆filledJuliaSet d c := closure_minimal
    (hUsub.trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hclC := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure hclK
  let C := closure U\V
  have hCc : IsCompact C := hclC.diff hV
  have hCU : C⊆U := by
    intro z hz
    apply (hcl hz.1).resolve_right
    intro h
    exact hz.2 (hCover ⟨subset_closure (hclK hz.1),h⟩)
  let φ := invFunOn G.ψ (ball 0 1)
  have hφ : DifferentiableOn ℂ φ U := by
    have h := DifferentiableOn.invFunOn G.holo isOpen_ball G.bij.injOn
    rwa [G.bij.image_eq] at h
  have hφBij : BijOn φ U (ball 0 1) := G.bij.symm G.bij.invOn_invFunOn.symm
  have hCnorm : IsCompact ((norm ∘ φ) '' C) := hCc.image_of_continuousOn (hφ.continuousOn.mono hCU).norm
  by_cases hCn : C.Nonempty
  · obtain ⟨r,⟨w,hw,rfl⟩,hMax⟩ := hCnorm.exists_isGreatest (hCn.image (norm ∘ φ))
    have hr : ‖φ w‖<1 := mem_ball_zero_iff.mp (hφBij.mapsTo (hCU hw))
    have hcont : Continuous (fun h : ℝ=>Real.exp (-h)) := Real.continuous_exp.comp continuous_neg
    have hE : ∀ᶠ h : ℝ in 𝓝 0,‖φ w‖<Real.exp (-h) :=
      hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hr))
    obtain ⟨e,he,heball⟩ := Metric.mem_nhds_iff.mp hE
    refine ⟨e/2,half_pos he,fun u hu h hh=>?_⟩
    by_contra hn
    have hArg := inner_argument_mem hu hh.1
    have hzC : innerRay G u h∈C := ⟨subset_closure (G.bij.mapsTo hArg),hn⟩
    have hle := hMax (mem_image_of_mem (norm ∘ φ) hzC)
    change ‖φ (G.ψ ((Real.exp (-h):ℂ)*u))‖≤‖φ w‖ at hle
    have hInv : φ (G.ψ ((Real.exp (-h):ℂ)*u))=(Real.exp (-h):ℂ)*u := G.bij.invOn_invFunOn.1 hArg
    rw [hInv,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hu,mul_one] at hle
    have hhball : h∈ball (0:ℝ) e := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hh.1]
      linarith [hh.2]
    have hlt : ‖φ w‖<Real.exp (-h) := heball hhball
    exact not_lt_of_ge hle hlt
  · refine ⟨1,one_pos,fun u hu h hh=>?_⟩
    by_contra hn
    exact hCn ⟨innerRay G u h,subset_closure (G.bij.mapsTo (inner_argument_mem hu hh.1)),hn⟩


/-- All internal fundamental ray bands of the actual center component
shrink uniformly exponentially, using only the actual Julia-cover
inverse component bound. No Fatou boundary local connectivity or
Jordan property is assumed. -/
theorem internal_ray_boundary_segments_shrink {d p : ℕ} (hd : 2≤d) {c : ℂ} (hp : 0<p)
    (G : InternalCenterChart d p c) {s : Finset ℂ} {R : ℂ→ℝ} {N : ℕ} {D : ℝ}
    (hD : 0<D)
    (hcover : frontier (filledJuliaSet d c)⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d))
    (hshrink : ∀ n : ℕ,∀ a∈s,∀ x,orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
        dist x y≤D*(1/2:ℝ)^(n/N)) :
    ∃ t>0,∃ A>0,∀ u : ℂ,‖u‖=1 → ∀ n : ℕ,∀ x∈Icc t ((d:ℝ)*t),
      ∀ y∈Icc t ((d:ℝ)*t),
        dist (innerRay G u (x/(d:ℝ)^n)) (innerRay G u (y/(d:ℝ)^n))≤A*(1/2:ℝ)^(n/N) := by
  let U := fun a : ℂ=>ball a (R a*(1/2:ℝ)^d)
  let V := ⋃ a∈s,U a
  have hV : IsOpen V := isOpen_biUnion fun a _=>isOpen_ball
  obtain ⟨T,hT,hTV⟩ := low_inner_collar_inside hd G hV hcover
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdR0 : 0<(d:ℝ) := zero_lt_one.trans hdR
  let t := T/(d:ℝ)
  have ht : 0<t := div_pos hT hdR0
  have htT : (d:ℝ)*t=T := by dsimp [t]; field_simp
  have htt : t≤(d:ℝ)*t := by nlinarith
  let B := sphere (0:ℂ) 1 ×ˢ Icc t ((d:ℝ)*t)
  have hB : IsCompact B := (isCompact_sphere (0:ℂ) 1).prod isCompact_Icc
  let F := fun q : ℂ × ℝ=>innerRay G q.1 q.2
  have hF : ContinuousOn F B := by
    apply G.holo.continuousOn.comp
      (show ContinuousOn (fun q : ℂ × ℝ=>(Real.exp (-q.2):ℂ)*q.1) B from (by fun_prop : Continuous _).continuousOn)
    intro q hq
    exact inner_argument_mem (mem_sphere_zero_iff_norm.1 hq.1) (ht.trans_le hq.2.1)
  let K := F '' B
  have hK : IsCompact K := hB.image_of_continuousOn hF
  have hsub : K⊆⋃ i : s,U i := by
    rintro z ⟨q,hq,rfl⟩
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.1 (hTV q.1 (mem_sphere_zero_iff_norm.1 hq.1) q.2
      ⟨ht.trans_le hq.2.1,by rw [←htT];exact hq.2.2⟩)
    exact mem_iUnion.2 ⟨⟨a,ha⟩,hza⟩
  obtain ⟨ε,hε,hεprop⟩ := lebesgue_number_lemma_of_metric hK (fun i : s=>isOpen_ball) hsub
  obtain ⟨δ,hδ,hδprop⟩ := Metric.uniformContinuousOn_iff.1
    (hB.uniformContinuousOn_of_continuous hF) ε hε
  obtain ⟨J,hJ,hchain⟩ := uniform_interval_chaining htt hδ
  refine ⟨t,ht,(J:ℝ)*D,mul_pos (by exact_mod_cast hJ) hD,?_⟩
  intro u hu n x hx y hy
  let q := (d:ℝ)^n
  have hq : 0<q := pow_pos hdR0 _
  let P := fun z : ℝ=>innerRay G u (z/q)
  let v := u^(d^n)
  have hv : ‖v‖=1 := by simp [v,norm_pow,hu]
  have hstep : ∀ x∈Icc t ((d:ℝ)*t),∀ y∈Icc t ((d:ℝ)*t),x≤y → y-x<δ →
      dist (P x) (P y)≤D*(1/2:ℝ)^(n/N) := by
    intro a ha b hb hab habδ
    have hFa : F (v,a)∈K := mem_image_of_mem F ⟨mem_sphere_zero_iff_norm.2 hv,ha⟩
    obtain ⟨i,hi⟩ := hεprop (F (v,a)) hFa
    have hArc : ∀ z∈Icc a b,orbitPoint d c (P z) (p*n)∈U i := by
      intro z hz
      have hz' : z∈Icc t ((d:ℝ)*t) := ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
      have h1 : (v,z)∈B := ⟨mem_sphere_zero_iff_norm.2 hv,hz'⟩
      have h2 : (v,a)∈B := ⟨mem_sphere_zero_iff_norm.2 hv,ha⟩
      have hdist : dist (v,z) (v,a)<δ := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1),max_eq_right (sub_nonneg.2 hz.1)]
        linarith [hz.2]
      have h3 := hi (mem_ball.2 (hδprop _ h1 _ h2 hdist))
      have he := innerRay_return_iterate hd G hu (div_pos (ht.trans_le hz'.1) hq) n
      change orbitPoint d c (P z) (p*n)=innerRay G v (q*(z/q)) at he
      rw [show q*(z/q)=z by field_simp] at he
      exact he.symm ▸ h3
    have hP : ContinuousOn P (Icc a b) := by
      apply G.holo.continuousOn.comp
        (show ContinuousOn (fun z : ℝ=>(Real.exp (-(z/q)):ℂ)*u) (Icc a b) from
          (by fun_prop : Continuous _).continuousOn)
      intro z hz
      exact inner_argument_mem hu (div_pos (ht.trans_le (ha.1.trans hz.1)) hq)
    have hPC : IsPreconnected (P '' Icc a b) := isPreconnected_Icc.image _ hP
    have hsubP : P '' Icc a b⊆(fun z=>orbitPoint d c z (p*n)) ⁻¹' U i := by
      rintro _ ⟨z,hz,rfl⟩; exact hArc z hz
    have hSmall := hshrink (p*n) i i.property (P a) (hArc a ⟨le_rfl,hab⟩) (P b)
      (hPC.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl,hab⟩) hsubP (mem_image_of_mem _ ⟨hab,le_rfl⟩))
    have hnle : n/N≤(p*n)/N := Nat.div_le_div_right (by nlinarith)
    exact hSmall.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnle) hD.le)
  have h := hchain (F:=P) (by positivity : 0≤D*(1/2:ℝ)^(n/N)) hstep x hx y hy
  simpa [P,mul_assoc] using h

/-- Uniform actual internal-ray landing at all unit phases and all
sufficiently low positive heights. This is for the physical center
Fatou component, not a model filling or an assumed boundary extension. -/
theorem center_uniform_internal_landing {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (G : InternalCenterChart d p c) :
    ∃ L : sphere (0:ℂ) 1→ℂ,Continuous L ∧
      ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
        dist (innerRay G u h) (L u)<ε := by
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  obtain ⟨s,hs,R,hR,hcover,N,hN,D,hD,hshrink⟩ :=
    center_exponential_disk_components hd c hFin (fun j _=>hPO j)
  obtain ⟨t,ht,A,hA,hseg⟩ := internal_ray_boundary_segments_shrink hd hc.periodic.1 G hD hcover hshrink
  have hcont : ∀ h : ℝ,0<h→Continuous (fun u : sphere (0:ℂ) 1=>innerRay G u h) := by
    intro h hh
    exact G.holo.continuousOn.comp_continuous
      (by fun_prop : Continuous (fun u : sphere (0:ℂ) 1=>(Real.exp (-h):ℂ)*(u:ℂ)))
      (fun u=>inner_argument_mem (mem_sphere_zero_iff_norm.1 u.property) hh)
  exact generic_uniform_landing_of_segments hd (innerRay G) hcont ht hA hN hseg


end
end GeneralMultibrot.CenterBasinLanding
