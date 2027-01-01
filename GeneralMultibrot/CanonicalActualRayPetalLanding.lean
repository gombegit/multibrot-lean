/-
Private general-degree Multibrot. An actual accessible safe ordinary
AF marker in a genuine marked global-ray gap lands on the actual
corresponding physical petal. The intrinsic limit is the true
reflected logarithm phase; full ordinary-side approach classification
is supplied by CanonicalActualRayOrdinarySides.
-/
module
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
public import GeneralMultibrot.CanonicalOrdinaryLiftTransfer
public import GeneralMultibrot.CanonicalActualEndLanding

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ExteriorWinding (exterior)

/-- True intrinsic ordinary phase of an actual AF radial marker,
before assuming physical landing or local connectivity. -/
theorem actual_reflected_radial_phase {θ P : ℂ→ℂ} {h : ℝ}
    (R : ReflectedOrdinaryEnd θ P h) (x : ℝ) :
    Tendsto (fun t : ℝ=>θ (P ((x:ℂ)+t*I))) (𝓝[>] 0)
      (𝓝 (exp ((R.b x:ℂ)*I))) := by
  have h := ((continuous_exp.comp (R.Lc.comp (by fun_prop :
      Continuous (fun t : ℝ=>(x:ℂ)+t*I)))).tendsto (0:ℝ)).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have h' : Tendsto (fun t : ℝ=>exp (R.L ((x:ℂ)+t*I))) (𝓝[>] 0)
      (𝓝 (exp ((R.b x:ℂ)*I))) := by
    simpa [Function.comp_def,R.ax] using h
  refine h'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT R.ρpos] with t ht
  have hz : (x:ℂ)+t*I∈S R.ρ := by simpa [S] using ht
  rw [R.Le hz,R.le _ (R.low_mem hz)]

/-- An actual marker with safe physical landing in a genuine compact
bush lands in the physical side indicated by the proven intrinsic
ordinary approach classification. The actual petal incidence then
identifies that petal, without presupposing any boundary extension. -/
theorem actual_ordinary_safe_marker_petal_landing {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {A Y Q : Set ℂ} {ψ θ P : ℂ→ℂ} {h x : ℝ} {N : Filter ℂ}
    (E : ExteriorPair A ψ θ) (hAF : A⊆filledJuliaSet d c)
    (F : AF Y N P h) (hYA : Y⊆Aᶜ) (R : ReflectedOrdinaryEnd θ P h)
    {l : ℂ} (hlA : l∈A) (hlp : l≠p)
    (hL : Tendsto (fun t : ℝ=>P ((x:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l))
    (hGap : A∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2))⊆Q)
    (hSide : ∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (exp ((R.b x:ℂ)*I)))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→
      ∀ᶠ t in 𝓝[>] (0:ℝ),ψ (w t)∈connectedComponentIn
        (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(a+b)/2))) : l∈Q := by
  let G := actualClosedRay hd c a p∪actualClosedRay hd c b p
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(a+b)/2))
  let w : ℝ→ℂ := fun t=>θ (P ((x:ℂ)+t*I))
  have hE : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),P ((x:ℂ)+t*I)∈Aᶜ := by
    filter_upwards [Ioo_mem_nhdsGT F.h_pos] with t ht
    exact hYA (F.maps (by simpa [S] using ht))
  have hWE : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior := hE.mono fun t ht=>E.theta_maps ht
  have hU := hSide w (actual_reflected_radial_phase R x) hWE
  have hU' : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),P ((x:ℂ)+t*I)∈U := by
    filter_upwards [hU,hE] with t ht he
    simpa only [w,E.right _ he] using ht
  have hlCl : l∈closure U := mem_closure_of_tendsto hL hU'
  have hline := actual_closed_pair_line hd hc ha hb
  have hlG : l∉G := fun he=>hlp (mem_singleton_iff.mp (hline.2.subset ⟨hAF hlA,he⟩))
  have hlU := (CutTopology.closure_comp hline.1 (physicalStrip hd c (1,(a+b)/2)) hlCl).resolve_right hlG
  exact hGap ⟨hlA,hlU⟩

end GeneralMultibrot.CanonicalFullContinuum
