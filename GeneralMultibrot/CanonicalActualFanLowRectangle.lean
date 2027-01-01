/-
Private general-degree Multibrot. The genuine full real fan
interval gives actual uniform low rectangles strictly inside any
deck translate of it, including intermediate marked cusp points
of that fan. The physical avoiding fan neighborhood comes from
the actual coarse zero-angle fan construction.  No uniform
continuity of the Julia boundary extension is assumed.
-/
module
public import GeneralMultibrot.CanonicalActualFanIntervalGeometry
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle
public import GeneralMultibrot.CanonicalActualDynamicalFan

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
set_option maxHeartbeats 1900000

/-- Entire compact real subinterval of a genuine fan block maps
into the actual marked fan avoiding domain, once its true bounded
physical sector collar has been constructed. Both the physical
Green cutoff and the ordinary conformal low cutoff follow from
the actual full-end approach, uniformly over the subinterval. -/
theorem actual_fan_interval_avoiding_rectangle {d : ℕ} (hd : 2≤d) {c p : ℂ}
    {K M U Y D : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hKF : K⊆filledJuliaSet d c)
    (hYK : Y⊆Kᶜ) (A : AF Y (𝓝ˢ K) P h)
    (R : ReflectedOrdinaryEnd θ P h)
    (I : PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H : ℝ} (hε : 0<ε) (hH : 0<H)
    (hD : ∀ w∈exterior,‖w‖<Real.exp ε→φ w∈U→ greenPotential d c (φ w)<H→φ w∈D)
    {n : ℤ} {l u : ℝ} (hl : I.lo+(n:ℝ)<l) (hu : u<I.hi+(n:ℝ)) :
    ∃ τ>0,∀ z∈S h,z∈lowRect l u τ→P z∈D := by
  apply actual_uniform_low_rectangle
  intro x hx
  have hx' : x-(n:ℝ)∈Ioo I.lo I.hi := ⟨by linarith [hl,hx.1],by linarith [hu,hx.2]⟩
  have hEq : R.axisPhase (x-(n:ℝ))=R.axisPhase x := by
    have he := R.axisPhase_period (x-(n:ℝ)) n
    rw [show x-(n:ℝ)+(n:ℝ)=x by ring] at he
    exact he.symm
  have hApp : ∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U := by
    rw [←hEq]
    exact I.approach _ hx'
  have he : Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝[exterior] (R.axisPhase x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨actual_reflected_general_phase R x,
      eventually_mem_nhdsWithin.mono fun z hz=>E.theta_maps (hYK (A.maps hz))⟩
  have hV := he.eventually (actual_sector_approach_filter hApp)
  have hN : ∀ᶠ z in 𝓝[S h] (x:ℂ),‖θ (P z)‖<Real.exp ε :=
    (actual_reflected_general_phase R x).norm.eventually
      (gt_mem_nhds (by rw [R.axisPhase_norm];exact Real.one_lt_exp_iff.mpr hε))
  let O := {z : ℂ|greenPotential d c z<H}
  have hO : IsOpen O := isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
    continuous_const
  have hKO : K⊆O := fun z hz=>by
    change greenPotential d c z<H
    rw [greenPotential_zero_of_mem_filled hd (hKF hz)]
    exact hH
  obtain ⟨δ,hδ,hLow⟩ := A.low O (hO.mem_nhdsSet.mpr hKO)
  have hPhys : ∀ᶠ z in 𝓝[S h] (x:ℂ),greenPotential d c (P z)<H := by
    have hIm : ∀ᶠ z in 𝓝[S h] (x:ℂ),z.im<δ :=
      ((continuous_im.tendsto (x:ℂ)).eventually (gt_mem_nhds (by simpa using hδ))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hIm] with z hz hzi
    exact hLow _ hz hzi
  filter_upwards [self_mem_nhdsWithin,hV,hN,hPhys] with z hz hzU hzN hzH
  have hOut := hYK (A.maps hz)
  change φ (θ (P z))∈U at hzU
  have heq := E.right _ hOut
  have h := hD _ (E.theta_maps hOut) hzN hzU (by rwa [heq])
  rwa [heq] at h

/-- Complete converse of the actual fan contact label. Every
noncusp actual landed access whose ordinary real mark lies in a
genuine fan block lands inside its true physical sector. Distinct
physical landing point excludes the pair line, with no LC. -/
theorem actual_fan_interval_landing_in_physical_sector {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {a b : ℝ} (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {K M : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hKF : K⊆filledJuliaSet d c)
    (R : ReflectedOrdinaryEnd θ P h)
    (I : PhysicalFanInterval hd c K M
      (connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(a+b)/2))) (φ:=φ) R p)
    {γ : ℝ→ℂ} (hγ : Continuous γ) (hγ0 : γ 0∈K) (hγp : γ 0≠p)
    (hγE : ∀ t∈Ioc 0 1,γ t∈Kᶜ)
    {x : ℝ} {n : ℤ} (hx : x∈Ioo (I.lo+n) (I.hi+n))
    (hγL : Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x))) :
    γ 0∈connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2)) := by
  let G := actualClosedRay hd c a p∪actualClosedRay hd c b p
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(a+b)/2))
  have hx' : x-(n:ℝ)∈Ioo I.lo I.hi := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hEq : R.axisPhase (x-(n:ℝ))=R.axisPhase x := by
    have he := R.axisPhase_period (x-(n:ℝ)) n
    rw [show x-(n:ℝ)+(n:ℝ)=x by ring] at he
    exact he.symm
  have hOut : ∀ᶠ t:ℝ in 𝓝[>] 0,γ t∈Kᶜ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hγE _ ⟨ht.1,ht.2.le⟩
  have hOrd := I.approach _ hx' (θ∘γ) (hEq.symm ▸ hγL)
    (hOut.mono fun _ ht=>E.theta_maps ht)
  have hU : ∀ᶠ t:ℝ in 𝓝[>] 0,γ t∈U := by
    filter_upwards [hOrd,hOut] with t ht hout
    change φ (θ (γ t))∈U at ht
    rwa [E.right _ hout] at ht
  have hCl : γ 0∈closure U := mem_closure_of_tendsto
    (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hU
  have hLine := actual_closed_pair_line hd hc ha hb
  have hG : γ 0∉G := by
    intro hg
    exact hγp (mem_singleton_iff.mp (hLine.2.subset ⟨hKF hγ0,hg⟩))
  exact (CutTopology.closure_comp hLine.1 (physicalStrip hd c (1,(a+b)/2)) hCl).resolve_right hG

end GeneralMultibrot.CanonicalFullContinuum
