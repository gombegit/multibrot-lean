/-
Private general-degree Multibrot.
Actual sign of the derivative monodromy at an outer ideal boundary.
Hopf two-point argument using a compact path to an omitted interior
point and the actual filled hull of a higher collar circle. Thus no
conformal boundary extension or derivative asymptotics are needed.
-/
module
public import GeneralMultibrot.CanonicalHopfTurns
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology MeasureTheory
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalIdeal

/-- At a genuine outer end, physical generator winding +1 about any
interior omitted point gives exact derivative turn +1. -/
theorem outer_turn_of_physical_marking {U Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hYU : Y⊆U)
    (A : AF Y (outerF U) P h) {a : ℂ} (ha : a∈U)
    (hw : ∀ y : ℝ, 0 < y → y < h →
      wind (fun t : ℝ => P (t+y*I)) a = 1) :
    Turn P h 1 := by
  have hh := A.h_pos
  obtain ⟨ε₀,hε₀,hI⟩ := A.inj
  let δ := min ε₀ (h/2)
  have hδ0 : 0 < δ := lt_min hε₀ (half_pos hh)
  have hδ : δ≤h := (min_le_right _ _).trans (by linarith)
  have hi : ∀ z∈S δ, ∀ w∈S δ, P z=P w → ∃ n : ℤ, w=z+n :=
    fun z hz w hw he => hI z (S_mono hδ hz) w (S_mono hδ hw)
      (hz.2.trans_le (min_le_left _ _)) (hw.2.trans_le (min_le_left _ _)) he
  let y₂ : ℝ := δ/2
  have hy₂ : 0 < y₂ := by positivity
  have hy₂h : y₂<h := by dsimp [y₂]; linarith
  let J : ℝ→ℂ := fun t=>P (t+y₂*I)
  let K := J '' Icc (0:ℝ) 1
  have hJc : ContinuousOn J (Icc 0 1) :=
    A.diff.continuousOn.comp (by fun_prop) (fun t _=>line_mem hy₂ hy₂h t)
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hJc
  have hKU : K⊆U := by
    rintro _ ⟨t,ht,rfl⟩
    exact hYU (A.maps (line_mem hy₂ hy₂h t))
  let H := TauCeti.filledHull K
  have hHc : IsCompact H :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKc.isClosed.isClosed_filledHull,
      TauCeti.isBounded_filledHull.mpr hKc.isBounded⟩
  have hHU : H⊆U := (TauCeti.filledHull_mono hKU).trans (hUs.filledHull_subset hU)
  let q : ℂ := P (y₂*I)
  have hqU : q∈U := hYU (A.maps (by simpa using line_mem hy₂ hy₂h 0))
  obtain ⟨γ,hγ⟩ := hUs.isPathConnected.joinedIn q hqU a ha
  let Γ : Set ℂ := Set.range γ
  have hΓc : IsCompact Γ := isCompact_range γ.continuous
  have hΓU : Γ⊆U := by rintro _ ⟨t,rfl⟩; exact hγ t
  obtain ⟨ε,hε,havoid⟩ := A.low (H∪Γ)ᶜ
    ⟨H∪Γ,union_subset hHU hΓU,hHc.union hΓc,subset_rfl⟩
  let y₁ : ℝ := min (ε/2) (y₂/2)
  have hy₁ : 0 < y₁ := by positivity
  have h12 : y₁<y₂ := (min_le_right _ _).trans_lt (by linarith)
  have hy₁h := h12.trans hy₂h
  have h1ε : y₁<ε := (min_le_left _ _).trans_lt (by linarith)
  let J₁ : ℝ→ℂ := fun t=>P (t+y₁*I)
  have hJ₁c : ContinuousOn J₁ (Icc 0 1) :=
    A.diff.continuousOn.comp (by fun_prop) (fun t _=>line_mem hy₁ hy₁h t)
  have h01 (y : ℝ) (hy : 0 < y) (hyh : y<h) :
      P ((0:ℝ)+y*I)=P ((1:ℝ)+y*I) := by
    rw [← A.period _ (line_mem hy hyh 0)]
    congr 1
    push_cast
    ring
  have hav (t : ℝ) : J₁ t∉H∪Γ := by
    exact havoid _ (line_mem hy₁ hy₁h t) (by simpa using h1ε)
  have h2 : wind J₁ q = 1 := by
    have hqΓ : q∈Γ := ⟨0,by simp⟩
    have haΓ : a∈Γ := ⟨1,by simp⟩
    rw [wind_const hJ₁c (h01 y₁ hy₁ hy₁h) (isPreconnected_range γ.continuous)
      (fun x hx t _ he => hav t (Or.inr (he.symm ▸ hx))) hqΓ haΓ]
    exact hw y₁ hy₁ hy₁h
  let b : ℂ := P (y₁*I)
  have hb : b∉H := fun h => hav 0 (Or.inl (by simpa [J₁,b] using h))
  have hn : b∉K := fun h => hb (TauCeti.subset_filledHull h)
  have hUb : ¬ IsBounded (connectedComponentIn Kᶜ b) :=
    fun h => hb (TauCeti.mem_filledHull_iff.mpr h)
  obtain ⟨R,hR⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨far,hfar,hRf⟩ : ∃ far∈connectedComponentIn Kᶜ b, |R|+1 < ‖far‖ := by
    by_contra! hn
    exact hUb (isBounded_closedBall.subset fun z hz=>mem_closedBall_zero_iff.mpr (hn z hz))
  have h1 : wind J b=0 := by
    rw [wind_const hJc (h01 y₂ hy₂ hy₂h) isPreconnected_connectedComponentIn
      (fun x hx t ht he =>
        (connectedComponentIn_subset Kᶜ b hx) ⟨t,ht,he⟩)
      (mem_connectedComponentIn hn) hfar]
    exact wind_far hJc (h01 y₂ hy₂ hy₂h) fun t ht =>
      lt_of_le_of_lt (hR _ ⟨t,ht,rfl⟩) ((le_abs_self R).trans_lt (by linarith))
  have ht := turn_of_wind hh A.diff A.period A.deriv_ne hy₁ hy₁h
  rw [two_point A.diff A.period A.deriv_ne hδ hi hy₁ h12 (by dsimp [y₂]; linarith)] at ht
  change Turn P h (wind J b + wind J₁ q) at ht
  rwa [h1,h2,zero_add] at ht

end GeneralMultibrot.CanonicalCoreArea
