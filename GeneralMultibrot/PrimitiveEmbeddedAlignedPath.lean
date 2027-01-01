/-
SPDX-License-Identifier: Apache-2.0
Physical nontrivial aligned classes admit genuine embedded
representatives. This bridges the exact HArc embedding requirement,
without assuming injectivity of a parametrized interpolation.
-/
module
public import GeneralMultibrot.PrimitiveAlignedPathHomotopy

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveAlignedPathCore GeneralMultibrot.PrimitiveAlignedPathHomotopy
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveHorizontalGluing

namespace GeneralMultibrot.PrimitiveEmbeddedAlignedPath
noncomputable section
set_option maxHeartbeats 5000000

theorem arc_embedded_path {x y : ℂ} {A : Set ℂ} (hA : Arc x y A) (hne : x≠y) :
    ∃ g : C(unitInterval,ℂ),Function.Injective g∧g 0=x∧g 1=y∧range g=A := by
  obtain ⟨γ,s,t,hst,hc,hi,e0,e1,rfl⟩ := hA
  have hst' : s<t := lt_of_le_of_ne hst (fun e=>hne (e0.symm.trans ((congrArg γ e).trans e1)))
  let θ : unitInterval→ℝ := fun u=>s+(t-s)*(u:ℝ)
  have hθ (u : unitInterval) : θ u∈Icc s t := by
    change s≤s+(t-s)*(u:ℝ) ∧ s+(t-s)*(u:ℝ)≤t
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst) u.property.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 u.property.2)]⟩
  have hθC : Continuous θ := by dsimp [θ];fun_prop
  let g : C(unitInterval,ℂ) := ⟨γ∘θ,hc.comp_continuous hθC hθ⟩
  have hgi : Function.Injective g := by
    intro u v h
    have hh := hi (hθ u) (hθ v) h
    change s+(t-s)*(u:ℝ)=s+(t-s)*(v:ℝ) at hh
    exact Subtype.ext ((mul_left_cancel₀ (sub_ne_zero.2 hst'.ne.symm)) (add_left_cancel hh))
  have h0 : g 0=x := by change γ (θ 0)=x;rw [show θ 0=s by simp [θ],e0]
  have h1 : g 1=y := by change γ (θ 1)=y;rw [show θ 1=t by simp [θ],e1]
  refine ⟨g,hgi,h0,h1,?_⟩
  apply Subset.antisymm
  · rintro w ⟨u,rfl⟩
    exact ⟨θ u,hθ u,rfl⟩
  · rintro w ⟨v,hv,rfl⟩
    let u : unitInterval := ⟨(v-s)/(t-s),div_nonneg (sub_nonneg.2 hv.1) (sub_nonneg.2 hst),
      (div_le_one (sub_pos.2 hst')).2 (sub_le_sub_right hv.2 _)⟩
    have hu : θ u=v := by
      change s+(t-s)*((v-s)/(t-s))=v
      field_simp [sub_ne_zero.2 hst'.ne.symm]
      ring
    exact ⟨u,congrArg γ hu⟩

variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y E : Set ℂ}
variable (B : Dk K φ o Y E)
local notation "Q" => hull K φ o Y
include B

/-- Every actual nontrivial aligned proper arc can be properly
homotoped to an injectively parametrized physical Ed. -/
theorem actual_aligned_embedded {b : C(unitInterval,ℂ)} (hb : PhysicalAligned E Q b) :
    ∃ g : C(unitInterval,ℂ),HorizontalHomotopic E b g∧Function.Injective g∧
      Ed K φ o Y E (g 0) (g 1)∧range g=seg K φ (g 0) (g 1) := by
  obtain ⟨g,hg,X,hX,h0,h1,hOff,hne⟩ := aligned_rep B hb
  obtain ⟨a,ha,ha0,ha1,haR⟩ := arc_embedded_path
    (B.A.H.seg_spec B.A.hAF (B.EK h0.2) (B.EK h1.2)).1 hne
  have hOff' (t : unitInterval) (ht0 : t≠0) (ht1 : t≠1) : a t∈X := by
    have hh : a t∈seg K φ (g 0) (g 1) := haR ▸ mem_range_self t
    exact B.thru hX h0.1 h1.1 hh (fun he=>ht0 (ha (he.trans ha0.symm))) (fun he=>ht1 (ha (he.trans ha1.symm)))
  have hH := hom_same_component B hX g a h0 h1 ha0.symm ha1.symm hOff hOff'
  refine ⟨a,horizontal_trans hg hH,ha,?_,?_⟩
  · rw [ha0,ha1]
    exact B.ed hX h0.1 h1.1 h0.2 h1.2 hne
  · rwa [ha0,ha1]

end
end GeneralMultibrot.PrimitiveEmbeddedAlignedPath
