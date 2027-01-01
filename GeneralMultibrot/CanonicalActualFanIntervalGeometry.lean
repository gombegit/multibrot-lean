/-
Private general-degree Multibrot.  Produce the entire genuine
ordinary AF interval of a physical two-ray fan sector, both
actual landed bounding-ray accesses, all positive approach
classification, and the exact unwrapped fan block membership
of ANY completed noncusp physical contact. No symbolic side
labels and no pointwise LC extension of the compact boundary.
-/
module
public import GeneralMultibrot.CanonicalActualFanSectorDisjoint
public import GeneralMultibrot.CanonicalActualAccessPhysicalSide
public import GeneralMultibrot.CanonicalActualRayOrdinarySides

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
set_option maxHeartbeats 2400000

/-- Complete true real interval of a specified physical fan side,
with its genuine actual boundary arms and physical contact recovery. -/
structure PhysicalFanInterval
    {d : ℕ} (hd : 2≤d) (c : ℂ) (A M U : Set ℂ) {φ θ P : ℂ→ℂ} {h : ℝ}
    (R : ReflectedOrdinaryEnd θ P h) (p : ℂ) where
  lo : ℝ
  hi : ℝ
  pos : lo<hi
  short : hi<lo+1
  left : ActualSimpleAccess A θ p
  right : ActualSimpleAccess A θ p
  leftPhase : left.phase=R.axisPhase lo
  rightPhase : right.phase=R.axisPhase hi
  leftMark : lo∈actualRealRayMarks hd c M R
  rightMark : hi∈actualRealRayMarks hd c M R
  approach : ∀ x∈Ioo lo hi,∀ w : ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
    (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U
  landed : ∀ γ : ℝ→ℂ,Continuous γ→γ 0∈U→γ 0≠p→
    (∀ t∈Ioc 0 1,γ t∈Aᶜ)→∀ x : ℝ,
      Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x))→∃ n : ℤ,x∈Ioo (lo+n) (hi+n)

/-- A completed actual dynamical ray has its true ordinary access
record, including injectivity through the physical landing. -/
theorem actual_global_ray_simple_access {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {a : ℝ}
    (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    {A : Set ℂ} {θ : ℂ→ℂ} (hAF : A⊆filledJuliaSet d c) {q : ℂ}
    (hq : ‖q‖=1) (hL : Tendsto (θ∘completedRay hd c a p) (𝓝[>] 0) (𝓝 q)) :
    ∃ r : ActualSimpleAccess A θ p,r.f=completedRay hd c a p∧r.phase=q := by
  let γ := completedRay hd c a p
  have hγ0 : γ 0=p := by simp [γ,completedRay,extendLanding]
  have hOut (t : ℝ) (ht : t∈Ioc 0 1) : γ t∈Aᶜ := by
    intro hz
    have hG := greenPotential_zero_of_mem_filled hd (hAF hz)
    rw [completedRay_green hd hc ha t ht.1.le] at hG
    exact ht.1.ne' hG
  have hInj : InjOn γ (Icc 0 1) := by
    intro s hs t ht he
    have eq := congrArg (greenPotential d c) he
    change greenPotential d c (completedRay hd c a p s)=greenPotential d c (completedRay hd c a p t) at eq
    rwa [completedRay_green hd hc ha s hs.1,completedRay_green hd hc ha t ht.1] at eq
  exact ⟨⟨γ,completedRay_continuous hd hc ha,hγ0,hOut,hInj,q,hq,hL⟩,rfl,rfl⟩

/-- The full actual physical fan sector determines the exact
ordinary real marked interval and every genuine landed contact's
translate. The opposite sector has actual material, so the two
bounding ordinary marks cannot collapse. -/
theorem actual_physical_fan_interval {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {a b : ℝ} (hab : a<b) (hb1 : b<a+1)
    (ha : Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {A M : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ} (E : ExteriorPair A φ θ)
    (hA : IsCompact A) (hAF : A⊆filledJuliaSet d c) (hp : p∈A) (hpM : p∈M)
    (R : ReflectedOrdinaryEnd θ P h)
    (hAU : (A∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(a+b)/2))).Nonempty)
    (hAV : (A∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
      (physicalStrip hd c (1,(b+a+1)/2))).Nonempty) :
    Nonempty (PhysicalFanInterval hd c A M
      (connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(a+b)/2))) (φ:=φ) R p) := by
  let U := connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
    (physicalStrip hd c (1,(a+b)/2))
  let V := connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
    (physicalStrip hd c (1,(b+a+1)/2))
  obtain ⟨hU,hV,hUV,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  obtain ⟨q₁,q₂,S,T,h1,h2,h12,hL1,hL2,hSc,hTc,hST,hFull,hComp,hAppS,hAppT⟩ :=
    actual_finer_ray_marking_full hd hc hab hb1 ha hb E hA hAF hp hAU hAV
  obtain ⟨l,u,hlu,hu1,hPair,hS,hT⟩ := R.actual_ordinary_gap_intervals h1 h2 h12 hSc hTc hST hFull hComp
  obtain ⟨A1,hA1,hAq⟩ := actual_global_ray_simple_access hd hc ha hAF h1 hL1
  obtain ⟨A2,hA2,hBq⟩ := actual_global_ray_simple_access hd hc hb hAF h2 hL2
  have hRayMark (v : ℝ) (hv : R.axisPhase v∈({q₁,q₂}:Set ℂ)) :
      ∃ r : ActualSimpleAccess A θ p,r.phase=R.axisPhase v∧v∈actualRealRayMarks hd c M R := by
    rcases hv with hv|hv
    · refine ⟨A1,hAq.trans hv.symm,stripExp (0,a),p,by simp [PrimitiveHullInversion.stripExp_norm],hpM,?_,?_⟩
      · simpa only [physicalStrip_as_ray] using ha
      · rw [hv]
        refine hL1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        change θ (completedRay hd c a p t)=θ (DynamicalRays.rayPt
          (fun v=>ActualDynamicalBoettcher.globalChi d hd v.1 v.2) c (stripExp (0,a)) t)
        simp only [completedRay,extendLanding,if_pos (show 0<t from ht),physicalStrip_as_ray]
    · have hv' : R.axisPhase v=q₂ := hv
      refine ⟨A2,hBq.trans hv'.symm,stripExp (0,b),p,by simp [PrimitiveHullInversion.stripExp_norm],hpM,?_,?_⟩
      · simpa only [physicalStrip_as_ray] using hb
      · rw [hv']
        refine hL2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        change θ (completedRay hd c b p t)=θ (DynamicalRays.rayPt
          (fun v=>ActualDynamicalBoettcher.globalChi d hd v.1 v.2) c (stripExp (0,b)) t)
        simp only [completedRay,extendLanding,if_pos (show 0<t from ht),physicalStrip_as_ray]
  obtain ⟨r1,hr1,hlM⟩ := hRayMark l (hPair.subset (Or.inl rfl))
  obtain ⟨r2,hr2,huM⟩ := hRayMark u (hPair.subset (Or.inr rfl))
  refine ⟨⟨l,u,hlu,hu1,r1,r2,hr1,hr2,hlM,huM,?_,?_⟩⟩
  · intro x hx w hw hEx
    exact hAppS _ (hS.subset ⟨x,hx,rfl⟩) w hw hEx
  · intro γ hγ hγU hγp hγE x hγL
    have hq1 : Tendsto (θ∘A1.f) (𝓝[>] (0:ℝ)) (𝓝 q₁) := hAq ▸ A1.limit
    have hq2 : Tendsto (θ∘A2.f) (𝓝[>] (0:ℝ)) (𝓝 q₂) := hBq ▸ A2.limit
    have hxS : R.axisPhase x∈S :=
      actual_access_phase_of_physical_side E hA A1.cont A2.cont hγ A1.out A2.out hγE
        (A1.zero.symm ▸ hγp) (A2.zero.symm ▸ hγp) h1 h2 (R.axisPhase_norm x)
        hq1 hq2 hγL hFull hU hUV hγU hAppT
    obtain ⟨v,hv,he⟩ := hS.symm.subset hxS
    obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
    refine ⟨n,?_⟩
    rw [hn]
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩

end GeneralMultibrot.CanonicalFullContinuum
