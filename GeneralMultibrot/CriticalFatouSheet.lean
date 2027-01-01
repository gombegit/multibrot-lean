/- Actual critical sheet of an arbitrary-degree unicritical Fatou
component. Fullness and the true power fibers were checked separately. -/
module

public import GeneralMultibrot.FatouComponentCover
public import GeneralMultibrot.PolynomialCovering

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.CriticalFatouSheet

/-- Rotation fixes the critical component itself, not simply the
whole filled Julia set. -/
theorem rotation_mapsTo_critical_component {d : ℕ} (hd : 2≤d)
    {c ζ : ℂ} (h0 : (0:ℂ)∈interior (filledJuliaSet d c)) (hζ : ζ^d=1) :
    MapsTo (fun w : ℂ=>ζ*w) (fatouComponent d c 0) (fatouComponent d c 0) := by
  let U := fatouComponent d c 0
  have hU : U ⊆ interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  have hmem0 : (0:ℂ)∈U := mem_connectedComponentIn h0
  have hrot : (fun w : ℂ=>ζ*w) '' U ⊆ interior (filledJuliaSet d c) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [← preimage_interior_filled hd c]
    change criticalIter d c (ζ*w)∈interior (filledJuliaSet d c)
    rw [criticalIter_rotation d c w ζ hζ]
    have hm := hU hw
    rw [← preimage_interior_filled hd c] at hm
    exact hm
  have hpc : IsPreconnected ((fun w : ℂ=>ζ*w) '' U) :=
    isPreconnected_connectedComponentIn.image _ ((continuous_const.mul continuous_id).continuousOn)
  have hcontact : (0:ℂ)∈(fun w : ℂ=>ζ*w) '' U := ⟨0,hmem0,mul_zero _⟩
  exact fun w hw=>hpc.subset_connectedComponentIn hcontact hrot ⟨w,hw,rfl⟩

/-- The whole inverse image of the critical-value component is exactly
the critical component, with all degree-d sheets present. -/
theorem preimage_criticalValue_component {d : ℕ} (hd : 2≤d) {c : ℂ}
    (h0 : (0:ℂ)∈interior (filledJuliaSet d c)) :
    criticalIter d c ⁻¹' fatouComponent d c c = fatouComponent d c 0 := by
  let U := fatouComponent d c 0
  have hImage : criticalIter d c '' U=fatouComponent d c c := by
    simpa [U,criticalIter,zero_pow (show d≠0 by omega)] using image_fatouComponent hd h0
  ext z
  constructor
  · intro hz
    change criticalIter d c z∈fatouComponent d c c at hz
    rw [← hImage] at hz
    obtain ⟨b,hb,hEq⟩ := hz
    by_cases hb0 : b=0
    · rw [hb0,criticalIter,zero_pow (show d≠0 by omega),zero_add] at hEq
      have hz0 : z∈{w : ℂ | criticalIter d c w=c} := hEq.symm
      rw [criticalIter_critical_fiber d (by omega) c] at hz0
      have he : z=0 := by simpa using hz0
      simpa [he,fatouComponent] using (mem_connectedComponentIn h0)
    · obtain ⟨ζ,hζ,_⟩ := (criticalIter_eq_iff_rotation hb0).mp hEq.symm
      rw [hζ.2]
      exact rotation_mapsTo_critical_component hd h0 hζ.1 hb
  · intro hz
    change criticalIter d c z∈fatouComponent d c c
    rw [← hImage]
    exact ⟨z,hz,rfl⟩

/-- Each noncritical value in the critical-value Fatou component has
exactly d preimages in the critical component. -/
theorem critical_component_fiber_card {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (h0 : (0:ℂ)∈interior (filledJuliaSet d c))
    (hy : y∈fatouComponent d c c) (hne : y≠c) :
    Nat.card {z : ℂ // z∈fatouComponent d c 0 ∧ criticalIter d c z=y}=d := by
  let e : {z : ℂ // z∈fatouComponent d c 0 ∧ criticalIter d c z=y} ≃
      {z : ℂ // criticalIter d c z=y} :=
    { toFun := fun z=>⟨z,z.2.2⟩
      invFun := fun z=>⟨z,by
        constructor
        · rw [← preimage_criticalValue_component hd h0]
          change criticalIter d c z∈fatouComponent d c c
          rwa [z.2]
        · exact z.2⟩
      left_inv := fun z=>Subtype.ext rfl
      right_inv := fun z=>Subtype.ext rfl }
  exact (Nat.card_congr e).trans (criticalIter_fiber_natCard d (by omega) c y hne)

/-- Critical-value fiber in the immediate component is precisely zero. -/
theorem critical_component_critical_fiber {d : ℕ} (hd : 2≤d) {c : ℂ}
    (h0 : (0:ℂ)∈interior (filledJuliaSet d c)) :
    {z : ℂ | z∈fatouComponent d c 0 ∧ criticalIter d c z=c}={0} := by
  ext z
  constructor
  · intro hz
    have hh : z∈{w : ℂ | criticalIter d c w=c} := hz.2
    rwa [criticalIter_critical_fiber d (by omega) c] at hh
  · intro hz
    have hz0 : z=0 := by simpa using hz
    subst z
    exact ⟨mem_connectedComponentIn h0,by simp [criticalIter,zero_pow (show d≠0 by omega)]⟩

end GeneralMultibrot.CriticalFatouSheet
