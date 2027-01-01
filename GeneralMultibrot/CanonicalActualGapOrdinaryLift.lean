/-
Private general-degree Multibrot. Every actual physical gap access
with a known genuine ordinary phase admits a lift on the WHOLE
open time interval into the true fine AF, starting at the specified
finite real mark. No one-hole global fiber hypothesis: local
reflected ordinary inverse fixes a genuine initial tail, then
covering path-lift existence pinned at one actual interior point
and uniqueness extend it to all positive times.
-/
module
public import GeneralMultibrot.CanonicalActualFineShortGaps

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Genuine pinned AF lift on the complete positive interval. -/
theorem actual_AF_open_access_lift_at {Y : Set ℂ} (hY : IsOpen Y)
    {P : ℂ→ℂ} {h : ℝ} {N : Filter ℂ} (A : AF Y N P h)
    {γ : ℝ→ℂ} (hc : ContinuousOn γ (Ioo 0 1)) (hm : MapsTo γ (Ioo 0 1) Y)
    {t₀ : ℝ} (ht₀ : t₀∈Ioo (0:ℝ) 1) {z₀ : ℂ} (hz₀ : z₀∈S h) (he : P z₀=γ t₀) :
    ∃ ζ : ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀ t∈Ioo (0:ℝ) 1,P (ζ t)=γ t)∧ζ t₀=z₀ := by
  let D := Ioo (0:ℝ) 1
  let t : D := ⟨t₀,ht₀⟩
  haveI : ContractibleSpace D := (convex_Ioo _ _).contractibleSpace ⟨t,t.2⟩
  haveI : LocallyPathConnectedSpace D := isOpen_Ioo.locallyPathConnectedSpace
  let g : C(D,Y) := ⟨fun t=>⟨γ t,hm t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _⟩
  let z : S h := ⟨z₀,hz₀⟩
  obtain ⟨L,⟨hL0,hL⟩,_⟩ := (A.actual_cover hY).existsUnique_continuousMap_lifts
    g t z (Subtype.ext he)
  classical
  let ζ : ℝ→ℂ := fun s=>if hs:s∈D then (L ⟨s,hs⟩:ℂ) else z₀
  have hval (s : ℝ) (hs : s∈D) : ζ s=L ⟨s,hs⟩ := dif_pos hs
  have hζ : ContinuousOn ζ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun s=>(hval s s.2).symm
  refine ⟨ζ,hζ,fun s hs=>by rw [hval s hs];exact (L _).2,?_,?_⟩
  · intro s hs
    rw [hval s hs]
    exact congrArg Subtype.val (congrFun hL ⟨s,hs⟩)
  · rw [hval _ ht₀]
    exact congrArg Subtype.val hL0

/-- Actual fine gap starting at an accessible marked ordinary end:
construct the lift on the WHOLE positive open interval, with the
specified lower real mark x. This works in multi-hole AF without
assuming global integer fibers. -/
theorem actual_fine_gap_lift_from_ordinary_mark {K Y : Set ℂ} {φ θ P : ℂ→ℂ}
    {h : ℝ} {N : Filter ℂ} (E : ExteriorPair K φ θ) (hY : IsOpen Y) (hYK : Y⊆Kᶜ)
    (A : AF Y N P h) (R : ReflectedOrdinaryEnd θ P h) (x : ℝ)
    {γ : ℝ→ℂ} (hc : ContinuousOn γ (Ioo 0 1)) (hm : MapsTo γ (Ioo 0 1) Y)
    (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x))) :
    ∃ ζ : ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀ t∈Ioo (0:ℝ) 1,P (ζ t)=γ t)∧
      Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
  let q := R.axisPhase x
  obtain ⟨ε,hε,g,gc,g0,_,_,gP⟩ := actual_local_ordinary_mark_inverse E hYK A R x
  have hBall := hPhase.eventually (ball_mem_nhds q hε)
  obtain ⟨W,hW,hWB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hBall
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
  let δ := min r 1
  have hδ : 0<δ := lt_min hr one_pos
  let D := Ioo (0:ℝ) δ
  have hDI : D⊆Ioo 0 1 := fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hθB : MapsTo (θ∘γ) D (ball q ε) := by
    intro t ht
    have htr : t∈ball (0:ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    exact hWB ⟨hrW htr,ht.1⟩
  let η : ℝ→ℂ := g∘θ∘γ
  have ηm : MapsTo η D (S h) := fun t ht=>(gP _ (hθB ht) (E.theta_maps (hYK (hm (hDI ht))))).1
  have ηP : ∀ t∈D,P (η t)=γ t := by
    intro t ht
    change P (g (θ (γ t)))=γ t
    exact (gP _ (hθB ht) (E.theta_maps (hYK (hm (hDI ht))))).2.trans (E.right _ (hYK (hm (hDI ht))))
  have ηc : ContinuousOn η D := gc.comp
    (E.theta_diff.continuousOn.comp (hc.mono hDI) (fun _ ht=>hYK (hm (hDI ht)))) hθB
  have hg : Tendsto g (𝓝 q) (𝓝 (x:ℂ)) := by
    have he := (gc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hε))).tendsto
    rwa [g0] at he
  let t₀ := δ/2
  have ht₀ : t₀∈D := ⟨half_pos hδ,half_lt_self hδ⟩
  obtain ⟨ζ,ζc,ζm,ζP,ζ0⟩ := actual_AF_open_access_lift_at hY A hc hm
    (hDI ht₀) (ηm ht₀) (ηP _ ht₀)
  have hηζ := A.uniq isPreconnected_Ioo ηc (ζc.mono hDI) ηm
    (fun t ht=>(ηP t ht).trans (ζP t (hDI ht)).symm) ht₀ ζ0.symm
  refine ⟨ζ,ζc,ζm,ζP,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · refine (hg.comp hPhase).congr' ?_
    have hEv : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈D := Ioo_mem_nhdsGT hδ
    exact hEv.mono fun t ht=>hηζ t ht
  · have hEv : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
    exact hEv.mono fun _ ht=>ζm ht

end GeneralMultibrot.CanonicalFullContinuum
