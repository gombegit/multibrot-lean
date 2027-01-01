/-
Private general-degree Multibrot. Specialization of true same-side
ordinary endpoint theorem to a genuine physical dynamical landed
ray pair at one cusp, with both actual island sides occupied. The
ordinary pair may be oriented oppositely to the global rays; the
complete true component correspondence, not an assumed cyclic
tuning order, determines both sides.
-/
module
public import GeneralMultibrot.CanonicalActualPairCutSameSide

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ExteriorWinding

/-- The two genuine actual ordinary directions associated to ANY
genuine physical pair in a fine compact island classify both
endpoints of every actual lower-lower gap missing that physical pair. -/
theorem actual_physical_ray_pair_same_ordinary_side {d:ℕ} (hd:2≤d)
    {c p:ℂ} (hc:c∈multibrotSet d) {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 p))
    {K Y:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ} (E:ExteriorPair K φ θ)
    (hK:IsCompact K) (hKF:K⊆filledJuliaSet d c) (hp:p∈K)
    {N:Filter ℂ} (F:AF Y N P h) (hYK:Y⊆Kᶜ)
    (R:ReflectedOrdinaryEnd θ P h) {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (hMark:
      (Tendsto (θ∘completedRay hd c A p) (𝓝[>] 0) (𝓝 (R.axisPhase a))∧
       Tendsto (θ∘completedRay hd c B p) (𝓝[>] 0) (𝓝 (R.axisPhase b)))∨
      (Tendsto (θ∘completedRay hd c A p) (𝓝[>] 0) (𝓝 (R.axisPhase b))∧
       Tendsto (θ∘completedRay hd c B p) (𝓝[>] 0) (𝓝 (R.axisPhase a))))
    (hKU:(K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(A+B)/2))).Nonempty)
    (hKV:(K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2))).Nonempty)
    {J L:Set ℝ} (β:ProperIdealPath h 0 0 J L)
    (hAvoid:∀ t∈Ioo (0:I) 1,P (β.path t)∉actualClosedRay hd c A p∪actualClosedRay hd c B p)
    (h0:R.axisPhase (β.path 0).re∉({R.axisPhase a,R.axisPhase b}:Set ℂ))
    (h1:R.axisPhase (β.path 1).re∉({R.axisPhase a,R.axisPhase b}:Set ℂ)) :
    (R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo a b∧
       R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo a b)∨
    (R.axisPhase (β.path 0).re∈R.axisPhase '' Ioo b (a+1)∧
       R.axisPhase (β.path 1).re∈R.axisPhase '' Ioo b (a+1)) := by
  let Cuts:=actualClosedRay hd c A p∪actualClosedRay hd c B p
  let U:=connectedComponentIn Cutsᶜ (physicalStrip hd c (1,(A+B)/2))
  let V:=connectedComponentIn Cutsᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨hU,hV,hUV,hCov,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 ha hb
  obtain ⟨q₁,q₂,S₀,S₁,_,_,_,hL₁,hL₂,hS₀,hS₁,hS,hh,hm,hApp₀,hApp₁⟩ :=
    actual_finer_ray_marking_full hd hc hAB hB1 ha hb E hK hKF hp hKU hKV
  have hpairs : ({q₁,q₂}:Set ℂ)={R.axisPhase a,R.axisPhase b} := by
    rcases hMark with ⟨hMarkA,hMarkB⟩|⟨hMarkA,hMarkB⟩
    · rw [tendsto_nhds_unique hL₁ hMarkA,tendsto_nhds_unique hL₂ hMarkB]
    · rw [tendsto_nhds_unique hL₁ hMarkA,tendsto_nhds_unique hL₂ hMarkB,pair_comm]
  rw [hpairs] at hh hm
  have hPhys:∀ t∈Ioo (0:I) 1,P (β.path t)∈U∪V := fun t ht=>hCov.symm ▸ hAvoid t ht
  rcases R.axis_pair_intervals_match hab hb1 hS₀ hS₁ hS hh hm with he|he
  · refine actual_lower_lower_same_pair_side E F hYK R β hab hb1 hU hV hUV hPhys ?_ ?_ h0 h1
    · rw [he.1];exact hApp₀
    · rw [he.2];exact hApp₁
  · refine actual_lower_lower_same_pair_side E F hYK R β hab hb1 hV hU hUV.symm ?_ ?_ ?_ h0 h1
    · rw [union_comm];exact hPhys
    · rw [he.1];exact hApp₁
    · rw [he.2];exact hApp₀

end GeneralMultibrot.CanonicalFullContinuum
