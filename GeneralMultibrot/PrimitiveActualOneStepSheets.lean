/-
SPDX-License-Identifier: Apache-2.0
True local unicritical polynomial sheet counts on arbitrary physical
bounded full connected open target domains, not only center Fatou
components. This supplies the local degree data of the actual
primitive PL inverse-component tower.
-/
module
public import GeneralMultibrot.PrimitivePhysicalTowerDegree
public import GeneralMultibrot.ActualPreimageFullness

@[expose] public section
open Set Topology Filter Metric Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPreimageFullness
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualOneStepSheets
noncomputable section
set_option maxHeartbeats 2500000

variable {d : ℕ} (hd : 2≤d) (c : ℂ)
local notation "F" => criticalIter d c

include hd in
/-- Properness of the true unicritical polynomial, with no restriction
on the parameter. -/
theorem actual_criticalIter_proper : IsProperMap F := by
  have hF : Continuous F := by unfold criticalIter;fun_prop
  refine isProperMap_iff_isCompact_preimage.2 ⟨hF,fun K hK=>?_⟩
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let B := max (2+‖c‖) R
  refine (isCompact_closedBall (0:ℂ) B).of_isClosed_subset (hK.isClosed.preimage hF) ?_
  intro z hz
  exact mem_closedBall_zero_iff.2 (backward_bound hd (le_max_left _ _) (N:=1)
    ((hR _ hz).trans (le_max_right _ _)))

include hd in
/-- Every physical preimage component of a connected open region maps
onto the whole region, by openness and properness of the polynomial. -/
theorem actual_preimage_component_onto {V : Set ℂ} (hVo : IsOpen V) (hV : IsPreconnected V)
    {x : ℂ} (hx : F x∈V) :
    F '' connectedComponentIn (F ⁻¹' V) x = V := by
  let U := connectedComponentIn (F ⁻¹' V) x
  have hf : Continuous F := (actual_criticalIter_proper hd c).continuous
  have ho : IsOpen (F ⁻¹' V) := hVo.preimage hf
  have hUo : IsOpen U := ho.connectedComponentIn
  have hU : U⊆F ⁻¹' V := connectedComponentIn_subset _ _
  have hm : F '' U⊆V := by rintro _ ⟨z,hz,rfl⟩;exact hU hz
  have hc : closure U⊆U∪(F ⁻¹' V)ᶜ := by simpa [U] using CutTopology.closure_comp (X:=ℂ) ho.isClosed_compl x
  have hcl : closure (F '' U)⊆F '' closure U :=
    closure_minimal (image_mono subset_closure) ((actual_criticalIter_proper hd c).isClosedMap _ isClosed_closure)
  have hr : V⊆F '' U∪(closure (F '' U))ᶜ := by
    intro y hy
    by_cases he : y∈closure (F '' U)
    · left
      obtain ⟨z,hz,rfl⟩ := hcl he
      exact ⟨z,(hc hz).resolve_right (fun hn=>hn hy),rfl⟩
    · exact Or.inr he
  have hd' : Disjoint (F '' U) (closure (F '' U))ᶜ :=
    Set.disjoint_left.2 fun y hy hn=>hn (subset_closure hy)
  have hmeet : (V∩F '' U).Nonempty := ⟨F x,hx,mem_image_of_mem _ (mem_connectedComponentIn hx)⟩
  exact hm.antisymm (hV.subset_left_of_subset_union (criticalIter_isOpenMap hd c _ hUo)
    isClosed_closure.isOpen_compl hd' hr hmeet)

include hd in
/-- Each actual bounded full target's physical one-step preimage cell
is itself bounded and full, as needed to recurse the component tower. -/
theorem actual_preimage_component_full_bounded {V : Set ℂ} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ) (x : ℂ) :
    Bornology.IsBounded (connectedComponentIn (F ⁻¹' V) x) ∧
      IsPreconnected (connectedComponentIn (F ⁻¹' V) x)ᶜ := by
  have hb : Bornology.IsBounded (connectedComponentIn (F ⁻¹' V) x) := by
    have hC := (actual_criticalIter_proper hd c).isCompact_preimage hVb.isCompact_closure
    exact hC.isBounded.subset ((connectedComponentIn_subset _ _).trans (preimage_mono subset_closure))
  exact ⟨hb,open_preimage_component_full (actual_criticalIter_proper hd c).continuous
      (criticalIter_isOpenMap hd c) hVo hVb hVf hb⟩

/-- Root-of-unity rotation fixes the actual preimage component
containing the unique critical point, for every physical target set. -/
theorem actual_critical_cell_rotation {V : Set ℂ} {x ζ : ℂ}
    (h0 : (0:ℂ)∈connectedComponentIn (F ⁻¹' V) x) (hζ : ζ^d=1) :
    MapsTo (fun z : ℂ=>ζ*z) (connectedComponentIn (F ⁻¹' V) x) (connectedComponentIn (F ⁻¹' V) x) := by
  let U := connectedComponentIn (F ⁻¹' V) x
  have hU : U⊆F ⁻¹' V := connectedComponentIn_subset _ _
  have hrot : (fun z : ℂ=>ζ*z) '' U⊆F ⁻¹' V := by
    rintro _ ⟨z,hz,rfl⟩
    change F (ζ*z)∈V
    rw [criticalIter_rotation d c z ζ hζ]
    exact hU hz
  have hpc : IsPreconnected ((fun z : ℂ=>ζ*z) '' U) :=
    isPreconnected_connectedComponentIn.image _ (continuous_const.mul continuous_id).continuousOn
  have hmeet : (0:ℂ)∈(fun z : ℂ=>ζ*z) '' U := ⟨0,h0,mul_zero _⟩
  have hEq : U=connectedComponentIn (F ⁻¹' V) 0 := connectedComponentIn_eq h0
  intro z hz
  change ζ*z∈U
  rw [hEq]
  exact hpc.subset_connectedComponentIn hmeet hrot ⟨z,hz,rfl⟩

include hd in
/-- The actual one-step fiber count of every arbitrary physical
bounded full connected target, including all complex roots. The
degree-d alternative is determined by true membership of zero in the
component, not by an assumed return degree. -/
theorem actual_preimage_component_local_card {V : Set ℂ}
    (hVo : IsOpen V) (hV : IsPreconnected V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    {x y : ℂ} (hx : F x∈V) (hy : y∈V) (hne : y≠c) :
    Nat.card {z : ℂ // z∈connectedComponentIn (F ⁻¹' V) x ∧ F z=y}=
      if (0:ℂ)∈connectedComponentIn (F ⁻¹' V) x then d else 1 := by
  let U := connectedComponentIn (F ⁻¹' V) x
  have hImage : F '' U=V := actual_preimage_component_onto hd c hVo hV hx
  have hy' : y∈F '' U := hImage.symm ▸ hy
  obtain ⟨a,ha,hay⟩ := hy'
  by_cases h0 : (0:ℂ)∈U
  · rw [if_pos h0]
    have ha0 : a≠0 := by intro he;apply hne;rw [←hay,he];simp [criticalIter,zero_pow (by omega : d≠0)]
    have he : ∀ z : ℂ,F z=y→z∈U := by
      intro z hz
      obtain ⟨ζ,hζ,-⟩ := (criticalIter_eq_iff_rotation ha0).1 (hz.trans hay.symm)
      rw [hζ.2]
      exact actual_critical_cell_rotation c h0 hζ.1 ha
    let φ : {z:ℂ // z∈U∧F z=y}≃{z:ℂ // F z=y} :=
      ⟨fun z=>⟨z,z.2.2⟩,fun z=>⟨z,he z.val z.2,z.2⟩,
        fun z=>Subtype.ext rfl,fun z=>Subtype.ext rfl⟩
    exact (Nat.card_congr φ).trans (criticalIter_fiber_natCard d (by omega) c y hne)
  · rw [if_neg h0]
    have hcV : c∉V := by
      intro hc
      obtain ⟨z,hz,hzc⟩ : c∈F '' U := hImage.symm ▸ hc
      have hz0 : z∈{w : ℂ | F w=c} := hzc
      rw [criticalIter_critical_fiber d (by omega) c] at hz0
      exact h0 (by simpa [show z=0 from hz0] using hz)
    have hUo : IsOpen U := (hVo.preimage (actual_criticalIter_proper hd c).continuous).connectedComponentIn
    have hUc : IsConnected U := ⟨⟨a,ha⟩,isPreconnected_connectedComponentIn⟩
    have hUp := hUo.isConnected_iff_isPathConnected.1 hUc
    have hI : InjOn F U := by
      intro z hz w hw he
      let J := hUp.joinedIn z hz w hw
      have hγ : ∀ t,J.somePath t^d+c∈V := by
        intro t
        change J.somePath t∈F ⁻¹' V
        exact (connectedComponentIn_subset (F ⁻¹' V) x) (J.somePath_mem t)
      have hp : z^d=w^d := add_right_cancel he
      exact power_lift_closed_of_full (by omega : 0<d) hVb hVf hcV J.somePath hp hγ
    let φ : {z:ℂ // z∈U∧F z=y}≃Unit :=
      ⟨fun _=>(),fun _=>⟨a,ha,hay⟩,
        fun z=>Subtype.ext (hI ha z.2.1 (hay.trans z.2.2.symm)),fun z=>by cases z;rfl⟩
    exact (Nat.card_congr φ).trans (by simp)

end
end GeneralMultibrot.PrimitiveActualOneStepSheets
