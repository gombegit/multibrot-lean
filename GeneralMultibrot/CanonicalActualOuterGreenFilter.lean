/-
Private general-degree Multibrot. Actual normalized exterior-end
geometry for AL: the physical Green equipotential is exactly the
frontier, high Green values uniformly approach that frontier, and
z^d+c carries the outer filter backwards from height H to H/d.
-/
module
public import GeneralMultibrot.CanonicalPeriodicOuterRayExtension
public import GeneralMultibrot.ExteriorCovering

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000
open GeneralMultibrot.ActualRayStripPullback

/-- Actual exact positive equipotential frontier, proved using the
genuine external ray height, not an assumed circular physical chart. -/
theorem actual_green_frontier_level {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H) :
    frontier {z : ℂ|greenPotential d c z<H}={z : ℂ|greenPotential d c z=H} := by
  let G := fun z:ℂ=>greenPotential d c z
  let U : Set ℂ := {z|G z<H}
  have Gc : Continuous G := (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hU : IsOpen U := isOpen_lt Gc continuous_const
  have hClosure : closure U⊆{z:ℂ|G z≤H} :=
    closure_minimal (fun z hz=>(show G z≤H from le_of_lt (show G z<H from hz))) (isClosed_le Gc continuous_const)
  ext z
  constructor
  · intro hz
    change z∈frontier U at hz
    have hcl := hClosure (frontier_subset_closure hz)
    have hnc : z∉U := by
      rw [frontier,hU.interior_eq] at hz
      exact hz.2
    exact le_antisymm hcl (le_of_not_gt hnc)
  · intro hz
    change G z=H at hz
    have hG : 0<G z := by rw [hz];exact hH
    obtain ⟨q,hq,hqG,hqz⟩ := physicalStrip_onto hd hc hG
    rcases q with ⟨a,θ⟩
    have ha : a=H := hqG.trans hz
    subst a
    let g : ℝ→ℂ := fun t=>physicalStrip hd c (H-t,θ)
    have hgc : ContinuousAt g 0 := by
      have he : ContinuousAt (physicalStrip hd c) (H,θ) :=
        (continuousOn_physicalStrip hd hc).continuousAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hH)
      have hp : Continuous (fun t:ℝ=>(H-t,θ)) := by fun_prop
      simpa [g,Function.comp_def] using he.comp_of_eq (hp.continuousAt (x:=(0:ℝ))) (by simp)
    have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 z) := by
      have he : g 0=z := by simpa [g] using hqz
      rw [←he]
      exact hgc.tendsto.mono_left nhdsWithin_le_nhds
    have hEv : ∀ᶠ t in 𝓝[>] (0:ℝ),g t∈U := by
      filter_upwards [Ioo_mem_nhdsGT hH] with t ht
      change greenPotential d c (physicalStrip hd c (H-t,θ))<H
      rw [physicalStrip_green hd hc (sub_pos.mpr ht.2)]
      linarith [ht.1]
    have hcl : z∈closure U := mem_closure_of_tendsto hlim hEv
    change z∈frontier U
    rw [frontier,hU.interior_eq]
    exact ⟨hcl,fun h=>by change G z<H at h;rw [hz] at h;exact (lt_irrefl _ h)⟩

/-- Uniform actual high Green collar inside every neighborhood of the
physical positive equipotential, by compactness of the closed Green
sublevel. -/
theorem actual_green_outer_collar_neighborhood {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H)
    {O : Set ℂ} (hO : O∈𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H})) :
    ∃ δ>0,∀ z:ℂ,greenPotential d c z<H→H-δ<greenPotential d c z→z∈O := by
  let G := fun z:ℂ=>greenPotential d c z
  let V := interior O
  have hV : IsOpen V := isOpen_interior
  have hFront : frontier {z:ℂ|G z<H}⊆V := fun z hz=>
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO z hz)
  let C : Set ℂ := {z|G z∈Icc 0 H}∩Vᶜ
  have hcpt : IsCompact C :=
    (GeneralMultibrot.ExteriorCovering.isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).inter_right hV.isClosed_compl
  by_cases hCn : C.Nonempty
  · have hG : Continuous G := (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    obtain ⟨z,hz,hMax⟩ := hcpt.exists_isMaxOn hCn hG.continuousOn
    have hzH : G z<H := by
      refine lt_of_le_of_ne hz.1.2 fun he=>hz.2 (hFront ?_)
      rw [actual_green_frontier_level hd hc hH]
      exact he
    let δ := (H-G z)/2
    have hδ : 0<δ := half_pos (sub_pos.mpr hzH)
    refine ⟨δ,hδ,?_⟩
    intro w hw hwh
    apply interior_subset
    by_contra hwV
    have hwC : w∈C := ⟨⟨greenPotential_nonneg d hd c w,hw.le⟩,hwV⟩
    have h := hMax hwC
    change G w≤G z at h
    change H-δ<G w at hwh
    dsimp [δ] at hwh
    linarith
  · refine ⟨H,hH,?_⟩
    intro w hw _
    apply interior_subset
    by_contra hwV
    exact hCn ⟨w,⟨⟨greenPotential_nonneg d hd c w,hw.le⟩,hwV⟩⟩

/-- The actual outer physical filter transports through polynomial
inverse: near the target equipotential H, all actual inverse points
in the source sublevel lie in the prescribed neighborhood of H/d. -/
theorem actual_green_cover_outer_filter {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H) :
    ∀ O∈𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H/d}),
      ∃ O'∈𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H}),
        ∀ z:ℂ,greenPotential d c z<H/d→criticalIter d c z∈O'→z∈O := by
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  intro O hO
  obtain ⟨δ,hδ,hδO⟩ := actual_green_outer_collar_neighborhood hd hc (div_pos hH hd') hO
  let O' := {z:ℂ|H-(d:ℝ)*δ<greenPotential d c z}
  have hOpen : IsOpen O' := isOpen_lt continuous_const
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
  have hFront : frontier {z:ℂ|greenPotential d c z<H}⊆O' := by
    intro z hz
    rw [actual_green_frontier_level hd hc hH] at hz
    change H-(d:ℝ)*δ<greenPotential d c z
    rw [show greenPotential d c z=H from hz]
    linarith [mul_pos hd' hδ]
  refine ⟨O',hOpen.mem_nhdsSet.mpr hFront,?_⟩
  intro z hz hz'
  apply hδO z hz
  have h : H-(d:ℝ)*δ<greenPotential d c (criticalIter d c z) := hz'
  rw [greenPotential_step d hd] at h
  by_contra! hBad
  have hmul := mul_le_mul_of_nonneg_right hBad hd'.le
  have hDiv := div_mul_cancel₀ H hd'.ne'
  nlinarith

end GeneralMultibrot.CanonicalFullContinuum
