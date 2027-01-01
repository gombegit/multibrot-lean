/-
Private general-degree Multibrot. A complete compact ideal-mark
interval strictly inside an actual physical fan ray sector has a
uniform genuinely low canonical rectangle inside the actual
fan-avoiding domain. Derives the full approach filter from the
already proved real-parameter approach classification, rather than
assuming a radial or LC extension at a cusp.
-/
module
public import GeneralMultibrot.CanonicalActualAccessPhysicalSide
public import GeneralMultibrot.CanonicalLowMarkedRectangle

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- A real-parameter arbitrary approach classification upgrades to
the entire within-exterior filter. If it failed, a counterexample
sequence parametrized by floor(1/t) would contradict the given
classification. No continuity of the approaching map is required. -/
theorem actual_sector_approach_filter {φ : ℂ→ℂ} {U : Set ℂ} {q : ℂ}
    (hApp : ∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 q)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→
      ∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U) :
    ∀ᶠ w in 𝓝[exterior] q,φ w∈U := by
  by_contra hn
  have hcl : q∈closure (exterior\φ⁻¹' U) := by
    rw [mem_closure_iff_nhds]
    intro O hO
    by_contra! hnone
    apply hn
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨O,hO,fun z hz=>by
      by_contra h
      have hh : z∈O∩(exterior\φ⁻¹' U) := ⟨hz.1,hz.2,h⟩
      rw [hnone] at hh
      exact hh⟩
  obtain ⟨s,hs,hslim⟩ := mem_closure_iff_seq_limit.mp hcl
  let n : ℝ→ℕ := fun t=>⌊t⁻¹⌋₊
  have hnTop : Tendsto n (𝓝[>] (0:ℝ)) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  let w : ℝ→ℂ := s∘n
  have hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 q) := hslim.comp hnTop
  have hExt : ∀ᶠ t : ℝ in 𝓝[>] 0,w t∈exterior := Eventually.of_forall fun t=>(hs (n t)).1
  have hh := hApp w hw hExt
  obtain ⟨t,ht⟩ := hh.exists
  exact (hs (n t)).2 ht

/-- Uniformity of a full strip-side approach on a compact whole
marked ideal interval. Every low rectangle point, not merely one
radial line, projects into D. -/
theorem actual_uniform_low_rectangle {P : ℂ→ℂ} {h a b : ℝ} {D : Set ℂ}
    (hLow : ∀ x∈Icc a b,∀ᶠ z in 𝓝[S h] (x:ℂ),P z∈D) :
    ∃ τ>0,∀ z∈S h,z∈lowRect a b τ→P z∈D := by
  let C : Set ℂ := Complex.ofReal '' Icc a b
  let W : Set ℂ := interior (P⁻¹' D∪(S h)ᶜ)
  have hCW : C⊆W := by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hLow x hx)
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset hV fun w hw=>?_
    by_cases hs : w∈S h
    · exact Or.inl (hsub ⟨hw,hs⟩)
    · exact Or.inr hs
  obtain ⟨τ,hτ,hThick⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open
    isOpen_interior hCW
  refine ⟨τ,hτ,fun z hz hzr=>?_⟩
  have he : z∈Metric.thickening τ C := by
    refine Metric.mem_thickening_iff.mpr ⟨(z.re:ℂ),⟨z.re,hzr.1,rfl⟩,?_⟩
    rw [dist_eq_norm,show z-(z.re:ℂ)=(z.im:ℂ)*Complex.I by exact Complex.ext (by simp) (by simp),
      norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg hzr.2.1.le]
    exact hzr.2.2
  exact (interior_subset (hThick he)).resolve_right (fun h=>h hz)

/-- A real marked compact subinterval of the actual full ordinary
fan-sector side projects to the physical avoiding domain in a
uniform low rectangle. The whole true physical fan collar estimate
is supplied by the previously verified actual fan theorem. -/
theorem actual_marked_sector_low_rectangle {K Y : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ)
    (A : AF Y N P h) (R : ReflectedOrdinaryEnd θ P h)
    {a b : ℝ} {U D : Set ℂ}
    (hApp : ∀ x∈Icc a b,∀ w : ℝ→ℂ,
      Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U)
    {ε : ℝ} (hε : 0<ε)
    (hD : ∀ w∈exterior,‖w‖<Real.exp ε→φ w∈U→φ w∈D) :
    ∃ τ>0,∀ z∈S h,z∈lowRect a b τ→P z∈D := by
  apply actual_uniform_low_rectangle
  intro x hx
  have he : Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝[exterior] (R.axisPhase x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨actual_reflected_general_phase R x,
      eventually_mem_nhdsWithin.mono fun z hz=>E.theta_maps (hYK (A.maps hz))⟩
  have hU := he.eventually (actual_sector_approach_filter (hApp x hx))
  have hN : ∀ᶠ z in 𝓝[S h] (x:ℂ),‖θ (P z)‖<Real.exp ε := by
    exact (actual_reflected_general_phase R x).norm.eventually
      (gt_mem_nhds (by rw [R.axisPhase_norm];exact Real.one_lt_exp_iff.mpr hε))
  filter_upwards [hU,hN,self_mem_nhdsWithin] with z hzU hzN hz
  have hOut := hYK (A.maps hz)
  have h := hD (θ (P z)) (E.theta_maps hOut) hzN hzU
  rwa [E.right _ hOut] at h

end GeneralMultibrot.CanonicalFullContinuum
