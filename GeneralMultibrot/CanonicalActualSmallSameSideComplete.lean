/-
Private general-degree Multibrot. Uniform small actual connected
excursion lemma with ALL mark phases and exact real deck. The
analytic compactness argument supplies a uniform positive scale
for the full finite ordinary cusp mark set; the physical paired
cuts, via their already established exact ordinary side transfer,
remove the need to assume that the endpoint circular sides match.
-/
module
public import GeneralMultibrot.CanonicalActualSmallGapAngularCrossing
public import GeneralMultibrot.CanonicalActualPhysicalPairNoCross

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip

/-- Uniform positive separation of a finite genuine mark unit
phase set, free of any numeric bound on the marks. -/
theorem actual_finite_mark_separation {C:Set ℂ} (hC:C.Finite) :
    ∃ ε>0,∀ a∈C,∀ b∈C,a≠b→ε≤dist a b := by
  classical
  let D := (hC.prod hC).toFinset.filter (fun u:ℂ × ℂ=>u.1≠u.2)
  by_cases hD:D.Nonempty
  · obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image D (fun u:ℂ × ℂ=>dist u.1 u.2) hD
    have hu' : u.1≠u.2 := (Finset.mem_filter.mp hu).2
    refine ⟨dist u.1 u.2,dist_pos.mpr hu',fun a ha b hb hne=>?_⟩
    have hab:(a,b)∈D := Finset.mem_filter.mpr ⟨(hC.prod hC).mem_toFinset.mpr ⟨ha,hb⟩,hne⟩
    exact hmin (a,b) hab
  · refine ⟨1,one_pos,fun a ha b hb hne=>?_⟩
    exact False.elim (hD ⟨(a,b),Finset.mem_filter.mpr
      ⟨(hC.prod hC).mem_toFinset.mpr ⟨ha,hb⟩,hne⟩⟩)

/-- Actual uniform low-cell and ordinary oscillation bound for
ALL small connected physical lower-lower excursions. -/
theorem actual_uniform_small_lift_oscillation {K Y:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair K φ θ) (hK:IsCompact K) (hYK:Y⊆Kᶜ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h) (R:ReflectedOrdinaryEnd θ P h)
    {ε:ℝ} (hε:0<ε) :
    ∃ δ>0,∀ p∈K,∀ {e:ℝ} {J L:Set ℝ} (β:ProperIdealPath h 0 e J L),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈ball p δ)→
      (∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ)∧
      (∀ s∈Ioo (0:I) 1,∀ t∈Ioo (0:I) 1,
        dist (intrinsicDirection (θ (P (β.path s)))) (intrinsicDirection (θ (P (β.path t))))<ε) := by
  obtain ⟨r,hr,hOsc⟩ := actual_uniform_small_connected_exterior_oscillation E hK (ε/2) (half_pos hε)
  obtain ⟨u,hu,hFib⟩ := A.af.inj
  let τ := min R.ρ u/2
  have hτ : 0<τ := half_pos (lt_min R.ρpos hu)
  have hτρ : τ<R.ρ := (half_lt_self (lt_min R.ρpos hu)).trans_le (min_le_left _ _)
  have hτu : τ<u := (half_lt_self (lt_min R.ρpos hu)).trans_le (min_le_right _ _)
  have hτh : τ<h := hτρ.trans R.ρlt
  obtain ⟨O,hO,hP⟩ := A.onto (τ/2) (half_pos hτ)
  obtain ⟨W,hWo,hKW,hWO⟩ := mem_nhdsSet_iff_exists.mp hO
  obtain ⟨s,hs,hsub⟩ := hK.exists_thickening_subset_open hWo hKW
  let δ:=min r s
  have hδ:0<δ := lt_min hr hs
  refine ⟨δ,hδ,fun p hp e J L β hβ=>?_⟩
  have hPhys : ∀ t∈Ioo (0:I) 1,P (β.path t)∈P '' S (τ/2) := by
    intro t ht
    have hW : P (β.path t)∈W := hsub (Metric.mem_thickening_iff.mpr
      ⟨p,hp,(mem_ball.mp (hβ t ht)).trans_le (min_le_right _ _)⟩)
    obtain ⟨z,hz,he⟩ := hP ⟨hWO hW,A.af.maps (β.interior t ht)⟩
    exact ⟨z,⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩,he⟩
  have hLow : ∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ := fun t ht=>
    ⟨(β.interior t ht).1,(actual_lower_collar_capture A.af hτ hτu hτh hFib β hPhys t ht).2.trans hτρ⟩
  let D:=P '' (β.path '' Ioo (0:I) 1)
  have hD : IsPreconnected D := (isPreconnected_Ioo.image _ β.path.continuous.continuousOn).image _
    (A.af.diff.continuousOn.mono (by rintro z ⟨t,ht,rfl⟩;exact β.interior t ht))
  have hDK : D⊆Kᶜ∩ball p r := by
    rintro z ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨hYK (A.af.maps (β.interior t ht)),ball_subset_ball (min_le_left _ _) (hβ t ht)⟩
  refine ⟨hLow,fun v hv w hw=>?_⟩
  have hv' : P (β.path v)∈D := ⟨β.path v,⟨v,hv,rfl⟩,rfl⟩
  have hw' : P (β.path w)∈D := ⟨β.path w,⟨w,hw,rfl⟩,rfl⟩
  have he := hOsc p hp D hD hDK _ hv' _ hw'
  have h' := intrinsicDirection_dist_le
    (le_of_lt (E.theta_maps (hDK hv').1)) (le_of_lt (E.theta_maps (hDK hw').1))
  exact h'.trans_lt (by change 2*dist (θ (P (β.path v))) (θ (P (β.path w)))<ε;linarith)

/-- Uniform small gap full same side from genuine finite true pair
side transport. The only topological input hPair is EXACTLY the
pair-side consequence of physical cut avoidance, proved in
actual_physical_ray_pair_same_ordinary_side; it is not assumed
that the fine gap itself has the same original marked side. -/
theorem actual_uniform_small_gap_same_exact_side {K Y:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair K φ θ) (hK:IsCompact K) (hYK:Y⊆Kᶜ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h) (R:ReflectedOrdinaryEnd θ P h)
    {C:Set ℂ} (hC:C.Finite) {m:ℕ} (r:ℕ→ℝ)
    (hCover : ∀ x:ℝ,R.axisPhase x∈C↔∃ i:Fin m,∃ n:ℤ,x=r i+n)
    (hSide : ∀ x:ℝ,R.axisPhase x∉C→∃ i:Fin m,∃ n:ℤ,x∈Ioo (r i+n) (r (i+1)+n))
    (hNext:∀ i:Fin m,∀ n:ℤ,R.axisPhase (r (i+1)+n)∈C) :
    ∃ δ>0,∀ p∈K,∀ {J L:Set ℝ} (β:ProperIdealPath h 0 0 J L),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈ball p δ)→
      R.axisPhase (β.path 0).re∉C→R.axisPhase (β.path 1).re∉C→
      (∀ a:ℝ,R.axisPhase a∈C→∃ b:ℝ,a<b∧b<a+1∧R.axisPhase b∈C∧
        ((R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b∧
          R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)∨
         (R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo b (a+1)∧
          R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo b (a+1))))→
      ∃ i:Fin m,∃ n:ℤ,(β.path 0).re∈Ioo (r i+n) (r (i+1)+n)∧
        (β.path 1).re∈Ioo (r i+n) (r (i+1)+n) := by
  obtain ⟨ε,hε,hSep⟩ := actual_finite_mark_separation hC
  obtain ⟨δ,hδ,hO⟩ := actual_uniform_small_lift_oscillation E hK hYK A R hε
  refine ⟨δ,hδ,fun p hp J L β hβ hx hy hPair=>?_⟩
  obtain ⟨hLow,hOsc⟩ := hO p hp β hβ
  have hTwo := actual_low_path_at_most_one_mark_phase R hSep β hLow hOsc
  have hNone := actual_paired_marks_no_intervening R hx hy hTwo hPair
  exact actual_no_intervening_same_interval R r hCover hSide hNext hx hy hNone

end GeneralMultibrot.CanonicalFullContinuum
