/-
Private general-degree Multibrot. Actual physical completion of a
proper ideal inverse lift of a true continuous target arc. Match one
actual polynomial inverse path at one interior point and use genuine
cover uniqueness on the connected whole open interval. Thus the
source physical endpoints are real inverse landings, not imposed
ideal-boundary values.
-/
module
public import GeneralMultibrot.CanonicalActualProperPeripheralLift
public import GeneralMultibrot.ActualAccessiblePeriodicLift

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPeriodicLiftCrossingCount
set_option maxHeartbeats 1800000

/-- An actual complete polynomial inverse path agrees exactly with
the physical image of the genuine proper ideal lift throughout its
open interval. Positive-time distinctness is sufficient, so the
physical lower endpoint may be a true coalesced critical preimage. -/
theorem actual_proper_inverse_physical_completion {d : ℕ} (hd : 0<d) (c : ℂ)
    {Y Y' : Set ℂ} {P : ℂ→ℂ} {N : Filter ℂ} {h f : ℝ} {J K : Set ℝ}
    (A : AF Y N P h) (Fm : MapsTo (criticalIter d c) Y Y') (Fc : IsCoveringMap Fm.restrict)
    (α : C(I,ℂ)) (hα : ∀ t : I,0<t→α t≠c)
    (hPre : ∀ t∈Ioo (0:I) 1,∀ z,criticalIter d c z=α t→z∈Y)
    (β : ProperIdealPath h 0 f J K)
    (hF : ∀ t∈Ioo (0:I) 1,criticalIter d c (P (β.path t))=α t) :
    ∃ γ : C(I,ℂ),(∀ t,criticalIter d c (γ t)=α t)∧
      ∀ t∈Ioo (0:I) 1,γ t=P (β.path t) := by
  obtain ⟨γ,hγ,hγI⟩ := actual_d_access_lifts hd c α hα
  let D := Ioo (0:I) 1
  let t₀ : I := ⟨1/2,by norm_num,by norm_num⟩
  have ht₀ : t₀∈D := by constructor;change (0:ℝ)<1/2;norm_num;change (1:ℝ)/2<1;norm_num
  obtain ⟨j,hj⟩ := actual_d_distinct_fiber_exhaust hd c (α t₀) (hα t₀ ht₀.1)
    (fun j=>γ j t₀) (hγI t₀ ht₀.1) (fun j=>hγ j t₀)
      (P (β.path t₀)) (hF t₀ ht₀)
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let u : D→Y := fun t=>⟨γ j t,hPre t t.2 _ (hγ j t)⟩
  let v : D→Y := fun t=>⟨P (β.path t),A.maps (β.interior t t.2)⟩
  have hu : Continuous u := ((γ j).continuous.comp continuous_subtype_val).subtype_mk _
  have hv : Continuous v :=
    (continuousOn_iff_continuous_domRestrict.mp
      (A.diff.continuousOn.comp β.path.continuous.continuousOn β.interior)).subtype_mk _
  have heq : Fm.restrict∘u=Fm.restrict∘v := by
    funext t
    exact Subtype.ext ((hγ j t).trans (hF t t.2).symm)
  have hBase : u ⟨t₀,ht₀⟩=v ⟨t₀,ht₀⟩ := Subtype.ext hj
  have h := Fc.eq_of_comp_eq hu hv heq ⟨t₀,ht₀⟩ hBase
  exact ⟨γ j,hγ j,fun t ht=>congrArg Subtype.val (congrFun h ⟨t,ht⟩)⟩

/-- Actual physical completion of a proper lower tail lands on the
designated closed source compact hole. Only the true AF low filter
and actual path continuity are needed. -/
theorem actual_proper_inner_completion_on_hole {L Y : Set ℂ} (hL : IsClosed L)
    {P : ℂ→ℂ} {h f : ℝ} {J K : Set ℝ}
    (A : AF Y (𝓝ˢ L) P h) (β : ProperIdealPath h 0 f J K) (γ : C(I,ℂ))
    (hγ : ∀ t∈Ioo (0:I) 1,γ t=P (β.path t)) :
    γ 0∈L := by
  by_contra hn
  have hDis : Disjoint L ({γ 0}:Set ℂ) := by
    rw [disjoint_singleton_right];exact hn
  obtain ⟨U,V,hU,hV,hLU,h0V,hUV⟩ :=
    normal_separation hL isClosed_singleton hDis
  obtain ⟨δ,hδ,hLow⟩ := A.low U (hU.mem_nhdsSet.mpr hLU)
  have hG : ∀ᶠ t : I in 𝓝 (0:I),γ t∈V :=
    γ.continuous.continuousAt.tendsto.eventually (hV.mem_nhds (h0V (mem_singleton _)))
  have hβ : ∀ᶠ t : I in 𝓝 (0:I),(β.path t).im<δ := by
    have h := (continuous_im.comp β.path.continuous).continuousAt (x:=(0:I)) |>.tendsto
    exact h.eventually (gt_mem_nhds (by change (β.path 0).im<δ;rw [β.start.2];exact hδ))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hG.and hβ)
  let u := min ε 1/2
  have hu : 0<u := half_pos (lt_min hε one_pos)
  have huε : u<ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have hu1 : u<1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  let t : I := ⟨u,hu.le,hu1.le⟩
  have ht : t∈Ioo (0:I) 1 := ⟨hu,hu1⟩
  have htB : t∈ball (0:I) ε := by
    change dist u (0:ℝ)<ε
    simpa [Real.dist_eq,abs_of_pos hu] using huε
  have hB := hεB htB
  have hP := hLow (β.path t) (β.interior t ht) hB.2
  rw [←hγ t ht] at hP
  exact disjoint_left.mp hUV hP hB.1

end GeneralMultibrot.CanonicalFullContinuum
