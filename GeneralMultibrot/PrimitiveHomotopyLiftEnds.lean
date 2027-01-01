/-
SPDX-License-Identifier: Apache-2.0
Actual horizontal and vertical proper homotopy lifting to the universal
plane; uniform physical endpoint approach and preservation of marked
collar component labels throughout homotopies. There is no assumption
that intermediate rays are embedded.
-/
module
public import GeneralMultibrot.PrimitiveIntersectionCompactness
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.PrimitiveIntersectionCompactness
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalRetraction

namespace GeneralMultibrot.PrimitiveHomotopyLiftEnds
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual proper horizontal homotopy with endpoints sliding only on the
physical disk set (including both initial and final slices). -/
def HorizontalHomotopic (D : Set ℂ) (b b' : C(unitInterval,ℂ)) : Prop :=
  ∃ K : C(unitInterval×unitInterval,ℂ),
    (∀ t,K (0,t)=b t)∧(∀ t,K (1,t)=b' t)∧
    ∀ s,HorizontalProper D (fun t=>K (s,t))

def clampS (s : ℝ) : unitInterval := projIcc 0 1 zero_le_one s

theorem clampS_cont : Continuous clampS := continuous_projIcc (h:=zero_le_one)

theorem clampS_zero : clampS 0=0 := Subtype.ext (by norm_num [clampS,projIcc])
theorem clampS_one : clampS 1=1 := Subtype.ext (by norm_num [clampS,projIcc])

def sigmoidHalf (t : ℝ) : Half := ⟨Real.sigmoid t,(Real.sigmoid_pos t).le,Real.sigmoid_lt_one t⟩

theorem sigmoidHalf_cont : Continuous sigmoidHalf := continuous_sigmoid.subtype_mk _

theorem sigmoidHalf_tendsto_lower : Tendsto sigmoidHalf atBot (𝓝 halfZero) :=
  tendsto_subtype_rng.mpr Real.tendsto_sigmoid_atBot

/-- Compact parameter tube: all slices near a fixed endpoint uniformly
stay in any physical open neighborhood of their actual endpoint set. -/
theorem uniform_endpoint_tube {Y : Type*} [TopologicalSpace Y]
    (K : C(unitInterval×Y,ℂ)) {q : Y} {O : Set ℂ} (hO : IsOpen O)
    (hEnd : ∀ s,K (s,q)∈O) : ∃ W : Set Y,IsOpen W∧q∈W∧∀ s t,t∈W→K (s,t)∈O := by
  obtain ⟨U,W,hU,hW,hUa,hWq,hsub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hO.preimage K.continuous) (by rintro ⟨s,t⟩ ⟨_,ht⟩;obtain rfl := mem_singleton_iff.1 ht;exact hEnd s)
  exact ⟨W,hW,hWq rfl,fun s t ht=>hsub ⟨hUa trivial,ht⟩⟩

def horizontalFamily (K : C(unitInterval×unitInterval,ℂ)) : ℝ×ℝ→ℂ :=
  fun z=>K (clampS z.1,unitInterval.sigmoid z.2)

def verticalFamily (K : C(unitInterval×Half,ℂ)) : ℝ×ℝ→ℂ :=
  fun z=>K (clampS z.1,sigmoidHalf z.2)

theorem horizontalFamily_cont (K : C(unitInterval×unitInterval,ℂ)) : Continuous (horizontalFamily K) :=
  K.continuous.comp ((clampS_cont.comp continuous_fst).prodMk (unitInterval.continuous_sigmoid.comp continuous_snd))

theorem verticalFamily_cont (K : C(unitInterval×Half,ℂ)) : Continuous (verticalFamily K) :=
  K.continuous.comp ((clampS_cont.comp continuous_fst).prodMk (sigmoidHalf_cont.comp continuous_snd))

theorem horizontalFamily_avoid {D : Set ℂ} {K : C(unitInterval×unitInterval,ℂ)}
    (hK : ∀ s,HorizontalProper D (fun t=>K (s,t))) : ∀ z,horizontalFamily K z∉D := by
  intro z
  apply (hK (clampS z.1)).2.2
  · exact ne_of_gt (unitInterval.sigmoid_pos _)
  · exact ne_of_lt (unitInterval.sigmoid_lt_one _)

theorem verticalFamily_avoid {D : Set ℂ} {K : C(unitInterval×Half,ℂ)}
    (hK : ∀ (s : unitInterval) (t : Half),0<(t:ℝ)→K (s,t)∉D) : ∀ z,verticalFamily K z∉D :=
  fun z=>hK _ _ (Real.sigmoid_pos _)

theorem horizontalFamily_lower {D : Set ℂ} {K : C(unitInterval×unitInterval,ℂ)}
    (hK : ∀ s,HorizontalProper D (fun t=>K (s,t))) : LowerNear D (horizontalFamily K) := by
  intro O hO hDO
  obtain ⟨W,hW,h0,hW'⟩ := uniform_endpoint_tube K hO (q:=0) (fun s=>hDO (hK s).1)
  obtain ⟨m,hm⟩ := eventually_atBot.1 (unitInterval.tendsto_sigmoid_atBot.eventually (hW.mem_nhds h0))
  exact ⟨m,fun s _ t ht=>hW' (clampS s) _ (hm t ht)⟩

theorem horizontalFamily_upper {D : Set ℂ} {K : C(unitInterval×unitInterval,ℂ)}
    (hK : ∀ s,HorizontalProper D (fun t=>K (s,t))) : UpperNear D (horizontalFamily K) := by
  intro O hO hDO
  obtain ⟨W,hW,h1,hW'⟩ := uniform_endpoint_tube K hO (q:=1) (fun s=>hDO (hK s).2.1)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (unitInterval.tendsto_sigmoid_atTop.eventually (hW.mem_nhds h1))
  exact ⟨m,fun s _ t ht=>hW' (clampS s) _ (hm t ht)⟩

theorem verticalFamily_lower {D : Set ℂ} {K : C(unitInterval×Half,ℂ)}
    (hK : ∀ s,K (s,halfZero)∈D) : LowerNear D (verticalFamily K) := by
  intro O hO hDO
  obtain ⟨W,hW,h0,hW'⟩ := uniform_endpoint_tube K hO (q:=halfZero) (fun s=>hDO (hK s))
  obtain ⟨m,hm⟩ := eventually_atBot.1 (sigmoidHalf_tendsto_lower.eventually (hW.mem_nhds h0))
  exact ⟨m,fun s _ t ht=>hW' (clampS s) _ (hm t ht)⟩

theorem verticalFamily_upper {K : C(unitInterval×Half,ℂ)}
    (hK : ∀ R : ℝ,∃ δ>0,∀ s : unitInterval,∀ t : Half,1-(t:ℝ)<δ→R<‖K (s,t)‖) :
    UpperEscape (verticalFamily K) := by
  intro R
  obtain ⟨δ,hδ,hK⟩ := hK R
  have hEv : ∀ᶠ t : ℝ in atTop,1-Real.sigmoid t<δ :=
    Real.tendsto_sigmoid_atTop.eventually (isOpen_lt (continuous_const.sub continuous_id) continuous_const |>.mem_nhds (show 1-(1:ℝ)<δ by linarith))
  obtain ⟨m,hm⟩ := eventually_atTop.1 hEv
  exact ⟨m,fun s _ t ht=>hK (clampS s) (sigmoidHalf t) (hm t ht)⟩

/-- Full homotopy lift from an already specified actual initial lift. The
clamped homotopy variable extends over all real s; hence its parameter
space is the simply connected actual plane, not a punctured strip. -/
theorem actual_lift_family {D : Set ℂ} {P : ℂ→↥(Dᶜ)} (hP : IsCoveringMap P)
    {F : ℝ×ℝ→ℂ} (hFc : Continuous F) (hFo : ∀ z,F z∉D)
    {A : ℝ→ℂ} (hA : Continuous A) (hAP : ∀ t,(P (A t):ℂ)=F (0,t)) :
    ∃ G : ℝ×ℝ→ℂ,Continuous G∧(∀ z,(P (G z):ℂ)=F z)∧∀ t,G (0,t)=A t := by
  let f : C(ℝ×ℝ,↥(Dᶜ)) := ⟨fun z=>⟨F z,hFo z⟩,hFc.subtype_mk _⟩
  obtain ⟨G,hG,hGu⟩ := hP.existsUnique_continuousMap_lifts f (0,0) (A 0) (Subtype.ext (hAP 0))
  let f₀ : C(ℝ,↥(Dᶜ)) := f.comp ⟨fun t=>(0,t),continuous_const.prodMk continuous_id⟩
  let G₀ : C(ℝ,ℂ) := G.comp ⟨fun t=>(0,t),continuous_const.prodMk continuous_id⟩
  let A₀ : C(ℝ,ℂ) := ⟨A,hA⟩
  obtain ⟨L,hL,hLu⟩ := hP.existsUnique_continuousMap_lifts f₀ 0 (A 0) (Subtype.ext (hAP 0))
  have hL0 : G₀=L := hLu _ ⟨hG.1,funext (fun t=>congrFun hG.2 (0,t))⟩
  have hLA : A₀=L := hLu _ ⟨rfl,funext (fun t=>Subtype.ext (hAP t))⟩
  exact ⟨G,G.continuous,fun z=>congrArg Subtype.val (congrFun hG.2 z),fun t=>congrArg (fun g : C(ℝ,ℂ)=>g t) (hL0.trans hLA.symm)⟩

/-- Uniformly low portions of a genuine lifted homotopy lie in one
component of the lifted collar, necessarily the initial end component. -/
theorem lower_component_preserved {O A : Set ℂ} {G : ℝ×ℝ→ℂ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ univ))
    (hA : ∃ a∈O,A=connectedComponentIn O a)
    (hLow : ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≤m,G (s,t)∈O)
    (hInit : ∃ m : ℝ,∀ t≤m,G (0,t)∈A) :
    ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≤m,G (s,t)∈A := by
  obtain ⟨a,ha,rfl⟩ := hA
  obtain ⟨m,hM⟩ := hLow
  obtain ⟨n,hN⟩ := hInit
  let l := min m n
  let S := Icc (0:ℝ) 1 ×ˢ Iic l
  have hGS : IsPreconnected (G '' S) := (isPreconnected_Icc.prod isPreconnected_Iic).image _
    (hG.mono (prod_mono_right (subset_univ _)))
  have hSO : G '' S⊆O := by
    rintro _ ⟨⟨s,t⟩,ht,rfl⟩
    exact hM s ht.1 t (ht.2.trans (min_le_left _ _))
  have hlS : G (0,l)∈G '' S := ⟨(0,l),⟨by simp,le_rfl⟩,rfl⟩
  have hlA := hN l (min_le_right _ _)
  have hsub := hGS.subset_connectedComponentIn hlS hSO
  rw [←connectedComponentIn_eq hlA] at hsub
  exact ⟨l,fun s hs t ht=>hsub ⟨(s,t),⟨hs,ht⟩,rfl⟩⟩

/-- The analogous actual preservation of the high horizontal end label. -/
theorem upper_component_preserved {O A : Set ℂ} {G : ℝ×ℝ→ℂ}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ univ))
    (hA : ∃ a∈O,A=connectedComponentIn O a)
    (hHigh : ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≥m,G (s,t)∈O)
    (hInit : ∃ m : ℝ,∀ t≥m,G (0,t)∈A) :
    ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≥m,G (s,t)∈A := by
  obtain ⟨a,ha,rfl⟩ := hA
  obtain ⟨m,hM⟩ := hHigh
  obtain ⟨n,hN⟩ := hInit
  let l := max m n
  let S := Icc (0:ℝ) 1 ×ˢ Ici l
  have hGS : IsPreconnected (G '' S) := (isPreconnected_Icc.prod isPreconnected_Ici).image _
    (hG.mono (prod_mono_right (subset_univ _)))
  have hSO : G '' S⊆O := by
    rintro _ ⟨⟨s,t⟩,ht,rfl⟩
    exact hM s ht.1 t ((le_max_left _ _).trans ht.2)
  have hlS : G (0,l)∈G '' S := ⟨(0,l),⟨by simp,le_rfl⟩,rfl⟩
  have hlA := hN l (le_max_right _ _)
  have hsub := hGS.subset_connectedComponentIn hlS hSO
  rw [←connectedComponentIn_eq hlA] at hsub
  exact ⟨l,fun s hs t ht=>hsub ⟨(s,t),⟨hs,ht⟩,rfl⟩⟩

end
end GeneralMultibrot.PrimitiveHomotopyLiftEnds
