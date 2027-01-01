/-
SPDX-License-Identifier: Apache-2.0
Actual regular covering of the full marked PL domain, with true
connectedness of the source and the full actual monodromy action.
The only hypotheses on the outer domain are physical fullness,
bounded connected openness and containment of its actual iterate
critical values.
-/
module
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
public import GeneralMultibrot.PrimitiveActualMarkedTower

@[expose] public section
open Set Topology Filter Metric Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveActualOneStepSheets
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.PrimitivePhysicalPunctureRank
open GeneralMultibrot.PrimitiveActualLocalMonodromy
open scoped Classical
namespace GeneralMultibrot.PrimitiveActualRegularCover
noncomputable section
set_option maxHeartbeats 3000000
variable {d : ℕ} (hd : 2≤d) (c : ℂ)
local notation "F" => criticalIter d c

include hd in
/-- A true connected open target containing c has connected full
one-step preimage: every nonempty component maps onto the target and
therefore contains its actual unique critical preimage 0. -/
theorem preimage_connected_of_has_criticalValue {V : Set ℂ} (hVo : IsOpen V)
    (hV : IsPreconnected V) (hc : c∈V) : IsConnected (F ⁻¹' V) := by
  have h0 : (0:ℂ)∈F ⁻¹' V := by
    change F 0∈V
    simpa [criticalIter,zero_pow (by omega : d≠0)] using hc
  have hU : connectedComponentIn (F ⁻¹' V) 0=F ⁻¹' V := by
    refine (connectedComponentIn_subset _ _).antisymm ?_
    intro x hx
    have hImage := actual_preimage_component_onto hd c hVo hV hx
    obtain ⟨z,hz,hzc⟩ : c∈F '' connectedComponentIn (F ⁻¹' V) x := hImage.symm ▸ hc
    have hz0 : z∈{w : ℂ | F w=c} := hzc
    rw [criticalIter_critical_fiber d (by omega) c] at hz0
    have h0x : (0:ℂ)∈connectedComponentIn (F ⁻¹' V) x := by simpa [show z=0 from hz0] using hz
    rw [←connectedComponentIn_eq h0x]
    exact mem_connectedComponentIn hx
  rw [←hU]
  exact isConnected_connectedComponentIn_iff.2 h0

include hd in
/-- The whole actual inverse domain of f^n remains connected when
the true positive critical orbit values through n lie in the outer
connected open target. -/
theorem iterate_preimage_connected {U : Set ℂ} (hUo : IsOpen U) (hU : IsConnected U)
    (n : ℕ) (hCrit : ∀ k,0<k→k≤n→criticalOrbit d c k∈U) :
    IsConnected (F^[n] ⁻¹' U) := by
  induction n with
  | zero=>simpa using hU
  | succ n ih=>
    have hV := ih (fun k hk hkn=>hCrit k hk (by omega))
    have hVo : IsOpen (F^[n] ⁻¹' U) :=
      hUo.preimage (PrimitiveActualMarkedTower.Marked.iterate_proper (c:=c) hd n).continuous
    have hc : c∈F^[n] ⁻¹' U := by
      change F^[n] c∈U
      have h := hCrit (n+1) (by omega) le_rfl
      change F^[n+1] 0∈U at h
      rw [iterate_succ_apply,show F 0=c by simp [criticalIter,zero_pow (by omega : d≠0)]] at h
      exact h
    have hpre := preimage_connected_of_has_criticalValue hd c hVo hV.isPreconnected hc
    rwa [←preimage_comp,←iterate_succ] at hpre

include hd in
/-- The connected actual inverse domain is full, open and bounded;
its full-component properties are derived from the true proper map. -/
theorem iterate_preimage_full_geometry {U : Set ℂ} (hUo : IsOpen U) (hU : IsConnected U)
    (hUb : Bornology.IsBounded U) (hUf : IsPreconnected Uᶜ)
    (n : ℕ) (hCrit : ∀ k,0<k→k≤n→criticalOrbit d c k∈U) :
    IsOpen (F^[n] ⁻¹' U)∧IsConnected (F^[n] ⁻¹' U)∧Bornology.IsBounded (F^[n] ⁻¹' U)∧
      IsPreconnected (F^[n] ⁻¹' U)ᶜ := by
  have hp := PrimitiveActualMarkedTower.Marked.iterate_proper (c:=c) hd n
  have hOp := PrimitiveActualMarkedTower.Marked.iterate_open (c:=c) hd n
  have hC := iterate_preimage_connected hd c hUo hU n hCrit
  obtain ⟨x,hx⟩ := hC.nonempty
  have hb : Bornology.IsBounded (F^[n] ⁻¹' U) :=
    (hp.isCompact_preimage hUb.isCompact_closure).isBounded.subset (preimage_mono subset_closure)
  have hEq : connectedComponentIn (F^[n] ⁻¹' U) x=F^[n] ⁻¹' U :=
    (connectedComponentIn_subset _ _).antisymm
      (hC.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  have hf := open_preimage_component_full hp.continuous hOp hUo hUb hUf (hEq.symm ▸ hb)
  exact ⟨hUo.preimage hp.continuous,hC,hb,hEq ▸ hf⟩

def regularTarget (n : ℕ) (U : Set ℂ) : Set ℂ := U \ criticalValueSet d c n
def regularSource (n : ℕ) (U : Set ℂ) : Set ℂ := F^[n] ⁻¹' regularTarget (d:=d) c n U
def regularProjection (n : ℕ) (U : Set ℂ) : regularSource (d:=d) c n U → regularTarget (d:=d) c n U :=
  fun z=>⟨F^[n] z,z.2⟩

include hd in
theorem actual_regular_projection_covering (n : ℕ) (U : Set ℂ) :
    IsCoveringMap (regularProjection (d:=d) c n U) :=
  ((iterate_isCoveringMapOn hd c n).mono (show regularTarget (d:=d) c n U⊆(criticalValueSet d c n)ᶜ from fun _ hz=>hz.2)).isCoveringMap_restrictPreimage

include hd in
theorem actual_removed_points_finite (n : ℕ) : (F^[n] ⁻¹' criticalValueSet d c n).Finite := by
  have hf : (criticalValueSet d c n).Finite := (Set.finite_Icc 1 n).image _
  have he : F^[n] ⁻¹' criticalValueSet d c n =
      ⋃ y∈criticalValueSet d c n,{z:ℂ | F^[n] z=y} := by
    ext z
    constructor
    · intro hz;exact mem_iUnion₂.2 ⟨F^[n] z,hz,rfl⟩
    · intro hz
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.1 hz
      change F^[n] z∈criticalValueSet d c n
      exact he.symm ▸ hy
  rw [he]
  exact hf.biUnion fun y _=>GeneralMultibrot.PullbackTailPersistence.finite_actual_iterate_fiber hd c y n

include hd in
/-- The genuine regular source is path connected, not merely its
branched completion. Puncturing the finite actual branch fibers does
not split its connected full inverse domain. -/
theorem actual_regular_source_pathconnected {U : Set ℂ} (hUo : IsOpen U) (hU : IsConnected U)
    (hUb : Bornology.IsBounded U) (hUf : IsPreconnected Uᶜ)
    (n : ℕ) (hCrit : ∀ k,0<k→k≤n→criticalOrbit d c k∈U) :
    PathConnectedSpace (regularSource (d:=d) c n U) := by
  obtain ⟨hOp,hC,hB,hF⟩ := iterate_preimage_full_geometry hd c hUo hU hUb hUf n hCrit
  have hP := actual_removed_points_finite hd c n
  have hpc := actual_full_remove_finite_pathconnected hOp hC hB hF hP
  have he : regularSource (d:=d) c n U=(F^[n] ⁻¹' U)\(F^[n] ⁻¹' criticalValueSet d c n) := rfl
  rw [he]
  exact isPathConnected_iff_pathConnectedSpace.1 hpc

end
end GeneralMultibrot.PrimitiveActualRegularCover
