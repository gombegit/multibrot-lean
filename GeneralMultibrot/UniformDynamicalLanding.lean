module

public import GeneralMultibrot.ExternalRaySegmentShrink
public import GeneralMultibrot.RayGeometricDecay

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RayGeometricDecay GeneralMultibrot.ExternalRaySegmentShrink

namespace GeneralMultibrot.UniformDynamicalLanding

set_option maxHeartbeats 2000000

/-- Exponentially shrinking full fundamental segments give continuous
global landing at ALL unit phases, uniformly over the phase. -/
theorem uniform_landing_of_segments {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {t A : ℝ} (ht : 0<t) (hA : 0<A) {N : ℕ} (hN : 0<N)
    (hsegments : ∀ u : ℂ,‖u‖=1 → ∀ n : ℕ,∀ x∈Icc t ((d:ℝ)*t),
      ∀ y∈Icc t ((d:ℝ)*t),
        dist (rayPt χ c u (x/(d:ℝ)^n)) (rayPt χ c u (y/(d:ℝ)^n))≤A*(1/2:ℝ)^(n/N)) :
    ∃ L : sphere (0:ℂ) 1→ℂ,Continuous L ∧
      ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
        dist (rayPt χ c u h) (L u)<ε := by
  obtain ⟨r,hr,hr1,hrbound⟩ := geometric_block_bound hN
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdR0 := zero_lt_one.trans hdR
  have htD : t≤(d:ℝ)*t := by nlinarith
  let S := sphere (0:ℂ) 1
  let g := fun (n : ℕ) (u : S)=>rayPt χ c u (t/(d:ℝ)^n)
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
  have hg : ∀ n,Continuous (g n) := by
    intro n
    apply C.chi_cont.comp_continuous (show Continuous (fun u : S=>(c,(Real.exp (t/(d:ℝ)^n):ℂ)*(u:ℂ))) from by fun_prop)
    intro u
    exact ray_target hd hc (mem_sphere_zero_iff_norm.1 u.property) (div_pos ht (pow_pos hdR0 _))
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
    _≤dist (rayPt χ c u h) (g n u)+dist (g n u) (L u) := dist_triangle _ _ _
    _≤A*(1/2:ℝ)^(n/N)+T*r^n := add_le_add hseg (hunif u n)
    _≤(2*A+T)*r^n := by
      have h := mul_le_mul_of_nonneg_left (hrbound n) hA.le
      linarith
    _<ε := hM n hMn.le

end GeneralMultibrot.UniformDynamicalLanding
