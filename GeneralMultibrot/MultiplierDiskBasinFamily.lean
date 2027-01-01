module
public import GeneralMultibrot.CriticalValueBlaschkeMotion
public import GeneralMultibrot.MultiplierChartGlobal
public import GeneralMultibrot.BasinBlaschkeReal

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.BasinBlaschkeReal GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualFirstReturnLifting GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.MultiplierDiskBasinFamily
noncomputable section
set_option maxHeartbeats 2000000
abbrev D := ball (0:ℂ) 1
abbrev H (d : ℕ) (c : ℂ) := connectedComponentIn (hyperbolicLocus d) c

def parameter {d p : ℕ} {c : ℂ} (C : HyperbolicMultiplierChart d p c) (ζ : D) : H d c :=
  ⟨C.ψ ζ,C.ψ_maps ζ.2⟩

theorem parameter_continuous {d p : ℕ} {c : ℂ} (C : HyperbolicMultiplierChart d p c) :
    Continuous (parameter C) := by
  exact (continuousOn_iff_continuous_restrict.1 C.ψ_analytic.continuousOn).subtype_mk _

theorem exists_parameter_family {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) :
    Nonempty (CriticalValueBlaschkeMotion.Family d p (H d c)) := by
  have hc' := hc
  obtain ⟨z,hz,hm⟩ := hc
  have hcH : c∈hyperbolicLocus d := ⟨p,z,hz.periodic,hm⟩
  exact CriticalValueBlaschkeMotion.exists_family hd
    (attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) hc')

/-- A canonical representative of the disk scalar function, equal to
the pulled-back physical scalar on the disk; the outside value is immaterial. -/
def pullScalar {d p : ℕ} {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (f : H d c→ℂ) (ζ : ℂ) : ℂ :=
  if h : ζ∈D then f (parameter C ⟨ζ,h⟩) else 0

@[simp] theorem pullScalar_of_mem {d p : ℕ} {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (f : H d c→ℂ) {ζ : ℂ} (h : ζ∈D) :
    pullScalar C f ζ=f (parameter C ⟨ζ,h⟩) := by simp [pullScalar,h]

theorem pullScalar_continuousOn {d p : ℕ} {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    {f : H d c→ℂ} (hf : Continuous f) : ContinuousOn (pullScalar C f) D := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (fun ζ : D=>pullScalar C f ζ)=f ∘ parameter C := by
    funext ζ; exact pullScalar_of_mem C f ζ.2
  change Continuous (fun ζ : D=>pullScalar C f ζ)
  rw [he]
  exact hf.comp (parameter_continuous C)

theorem chart_motion {d p : ℕ} (hd : 2≤d) {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (F : CriticalValueBlaschkeMotion.Family d p (H d c)) (ζ : D) :
    TendstoLocallyUniformlyOn (fun t : D=>(F.G (parameter C t)).ψ) (F.G (parameter C ζ)).ψ (𝓝 ζ) D ∧
      TendstoLocallyUniformlyOn (fun t : D=>(F.G (parameter C t)).φ) (F.G (parameter C ζ)).φ
        (𝓝 ζ) (fatouComponent d (parameter C ζ) (parameter C ζ)) := by
  have h := F.chart_motion hd (parameter C ζ)
  have hP := (parameter_continuous C).tendsto ζ
  constructor
  · rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
    intro ε hε z hz
    obtain ⟨V,hV,hB⟩ := h.1 ε hε z hz
    exact ⟨V,hV,hP.eventually hB⟩
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨V,hV,hB⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 h.2) ε hε z hz
    exact ⟨V,hV,hP.eventually hB⟩

theorem actual_multiplier {d p : ℕ} (hd : 2≤d) {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (F : CriticalValueBlaschkeMotion.Family d p (H d c)) (ζ : D) :
    cycleMultiplier d (parameter C ζ) (F.a (parameter C ζ)) p=(ζ:ℂ)^(d-1) := by
  rw [←attractingMultiplier_eq_of_exact_attracting hd (F.a_spec _).2.1 (F.a_spec _).2.2]
  exact C.normalize ζ ζ.2

/-- The center of the actual disk family has critical-value base point
and zero normalized critical coordinate. -/
theorem center_data {d p : ℕ} (hd : 2≤d) {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (F : CriticalValueBlaschkeMotion.Family d p (H d c)) :
    let s := parameter C ⟨0,mem_ball_self one_pos⟩
    F.a s=(s:ℂ) ∧ F.u s=0 ∧ F.v s=0 := by
  intro s
  have hs : (s:ℂ)=C.center := C.ψ_zero
  have hcenter : IsCenter d (s:ℂ) p := hs.symm ▸ C.center_exact
  obtain ⟨_,_,_,_,hc,hper,hmin⟩ := actual_attracting_criticalValue_period hd
    (F.a_spec s).2.1 (F.a_spec s).2.2
  have hComp : fatouComponent d s s=fatouComponent d s (F.a s) :=
    connectedComponentIn_eq (F.a_spec s).1
  have hp := hcenter.1
  have hsOrbit : orbitPoint d s 0 1=(s:ℂ) := by simp [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)]
  have hcfix : (criticalIter d s)^[p] (s:ℂ)=(s:ℂ) := by
    have h := (hcenter.periodic.iterate 1).2
    change orbitPoint d s (orbitPoint d s 0 1) p=orbitPoint d s 0 1 at h
    rw [hsOrbit] at h
    exact h
  have ha_eq : (s:ℂ)=F.a s :=
    actual_attracting_return_fixed_unique hd (F.a_spec s).2.1.periodic.1
      (F.a_spec s).2.1.periodic.2 (F.a_spec s).2.2
      (hComp ▸ mem_connectedComponentIn hc) hcfix
  have hφ0 : (F.G s).φ s=0 := (congrArg (F.G s).φ ha_eq).trans (F.G s).normφ.map_base
  have hv : F.v s=0 := (F.data s).2.2.2.1.trans hφ0
  have hPrefix := (criticalValue_firstReturn_prefix hd hc hcenter.1 hper hmin).2.1
  have hpre : orbitPoint d s (s:ℂ) (p-1)=0 := by
    have h := orbitPoint_add d s 0 (p-1) 1
    rw [show p-1+1=p by omega,hcenter.periodic.2] at h
    have hs' : orbitPoint d s 0 1=(s:ℂ) := by simp [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)]
    rw [hs'] at h
    exact h.symm
  have huD : F.u s∈D := mem_ball_zero_iff.2 (F.data s).1
  have hbu : (F.G s).ψ (F.u s)∈fatouComponent d s s := (F.G s).ψbij.mapsTo huD
  have hbe : (F.G s).ψ (F.u s)=(s:ℂ) :=
    hPrefix.injOn hbu (mem_connectedComponentIn hc) ((F.data s).2.2.2.2.1.trans hpre.symm)
  have hu : F.u s=0 := by rw [←(F.G s).inv.1 huD,hbe,hφ0]
  exact ⟨ha_eq.symm,hu,hv⟩

/-- Complex multiplier identity across every actual disk branch; this
is the exact hypothesis used in center-direction enumeration. -/
theorem multiplier_identity {d p : ℕ} (hd : 2≤d) {c : ℂ} (C : HyperbolicMultiplierChart d p c)
    (F : CriticalValueBlaschkeMotion.Family d p (H d c)) (ζ : D) :
    let s := parameter C ζ
    (1-((‖F.v s‖^2:ℝ):ℂ))*(ζ:ℂ)^(d-1)=
      F.χ s*(d:ℂ)*(-F.u s)^(d-1)*(1-((‖F.u s‖^2:ℝ):ℂ)) := by
  intro s
  let G := F.G s
  let f := (criticalIter d s)^[p]
  let B := G.φ ∘ f ∘ G.ψ
  obtain ⟨_,_,_,_,hc,hper,hmin⟩ := actual_attracting_criticalValue_period hd
    (F.a_spec s).2.1 (F.a_spec s).2.2
  have hFm : MapsTo f (fatouComponent d s s) (fatouComponent d s s) := by
    intro x hx; rw [←hper]; exact ⟨x,hx,rfl⟩
  have hBh : DifferentiableOn ℂ B D := G.normφ.differentiableOn.comp
    ((iterate_holo d s p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hFm.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by
    change G.φ (f (G.ψ 0))=0
    rw [G.ψ0,show f (F.a s)=F.a s from (F.a_spec s).2.1.periodic.2,G.normφ.map_base]
  have hRel (z : ℂ) (hz : z∈D) : m (F.v s) (B z)=F.χ s*(m (F.u s) z)^d := by
    have hD := F.data s
    have hPower : F.χ s*(m (F.u s) z)^d∈D := by
      rw [mem_ball_zero_iff,norm_mul,norm_pow,hD.2.2.1,one_mul]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hD.1 hz)) (by omega)
    have hv : ‖-F.v s‖<1 := by simpa using hD.2.1
    have hinv := m_inv hv hPower
    have he : B z=m (-F.v s) (F.χ s*(m (F.u s) z)^d) := hD.2.2.2.2.2.2 z hz
    simp only [neg_neg] at hinv
    rw [he,hinv]
  have h := blaschke_multiplier (F.data s).1 (F.data s).2.1 hBh hB0 hRel
  have he : deriv B 0=cycleMultiplier d s (F.a s) p := by
    rw [chart_multiplier (fatouComponent_isOpen _ _ _) G (iterate_holo d s p).differentiableOn
      (F.a_spec s).2.1.periodic.2]
    exact deriv_iterate_eq_cycleMultiplier _ _ _ _
  rw [he,actual_multiplier hd C F ζ] at h
  exact h

end
end GeneralMultibrot.MultiplierDiskBasinFamily
