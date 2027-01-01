/-
SPDX-License-Identifier: Apache-2.0
A genuine canonical lifted ray separating the actual marked collar-end
components cannot be removed by simultaneous proper horizontal and vertical
homotopies. All uniform endpoint and compact coincidence conditions are
proved from the underlying physical homotopies, not assumed as conclusions.
-/
module
public import GeneralMultibrot.PrimitiveHomotopyLiftEnds

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveIntersectionCompactness
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveLineSimultaneous

namespace GeneralMultibrot.PrimitiveActualSeparator
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual lifted collar endpoint obstruction, for either homotopy of an
actual horizontal proper path and an actual vertical proper ray. The
separator's lower component differs from both arc-end components, and
the initial ends lie on opposite physical sides of the proper lifted ray. -/
theorem actual_separator_blocks {D : Set ℂ} (hD : IsCompact D)
    (P : ℂ→↥(Dᶜ)) (hP : IsCoveringMap P) (e : ℂ≃ₜℂ)
    {N : Set ℂ} (hN : IsOpen N) (hDN : D⊆N)
    {A B C : Set ℂ}
    (hA : ∃ a∈(fun z=>(P z:ℂ)) ⁻¹' N,A=connectedComponentIn ((fun z=>(P z:ℂ)) ⁻¹' N) a)
    (hB : ∃ b∈(fun z=>(P z:ℂ)) ⁻¹' N,B=connectedComponentIn ((fun z=>(P z:ℂ)) ⁻¹' N) b)
    (hC : ∃ c∈(fun z=>(P z:ℂ)) ⁻¹' N,C=connectedComponentIn ((fun z=>(P z:ℂ)) ⁻¹' N) c)
    (hCA : Disjoint C A) (hCB : Disjoint C B)
    (hAside : ∀ z∈A,(e.symm z).im<0) (hBside : ∀ z∈B,0<(e.symm z).im)
    {b b' : C(unitInterval,ℂ)} {v v' : HalfRay D}
    {L : ℝ→ℂ} (hL : Continuous L) (hLP : ∀ t,(P (L t):ℂ)=b (unitInterval.sigmoid t))
    (hLA : ∃ m : ℝ,∀ t≤m,L t∈A) (hLB : ∃ m : ℝ,∀ t≥m,L t∈B)
    (heP : ∀ t : ℝ,(P (e (t:ℂ)):ℂ)=v.path (sigmoidHalf t))
    (heC : ∃ m : ℝ,∀ t≤m,e (t:ℂ)∈C)
    (hHorizontal : HorizontalHomotopic D b b') (hVertical : v.Homotopic v') :
    ∃ t : unitInterval,∃ u : Half,t≠0∧t≠1∧0<(u:ℝ)∧b' t=v'.path u := by
  obtain ⟨K,hK0,hK1,hK⟩ := hHorizontal
  obtain ⟨J,hJ0,hJ1,hJD,hJA,hJT⟩ := hVertical
  have hKF : ∀ t,(P (L t):ℂ)=horizontalFamily K (0,t) := by
    intro t
    rw [hLP]
    change b (unitInterval.sigmoid t)=K (clampS 0,unitInterval.sigmoid t)
    rw [clampS_zero,hK0]
  have hJF : ∀ t : ℝ,(P (e (t:ℂ)):ℂ)=verticalFamily J (0,t) := by
    intro t
    rw [heP]
    change v.path (sigmoidHalf t)=J (clampS 0,sigmoidHalf t)
    rw [clampS_zero,hJ0]
  obtain ⟨H,hH,hHP,hH0⟩ := actual_lift_family hP (horizontalFamily_cont K) (horizontalFamily_avoid hK) hL hKF
  obtain ⟨V,hV,hVP,hV0⟩ := actual_lift_family hP (verticalFamily_cont J) (verticalFamily_avoid hJA)
    (e.continuous.comp continuous_ofReal) hJF
  have hHL : LowerNear D (fun z=>(P (H z):ℂ)) := by
    intro O ho hd
    obtain ⟨m,hm⟩ := horizontalFamily_lower hK O ho hd
    exact ⟨m,fun s hs t ht=>by change (P (H (s,t)):ℂ)∈O;rw [hHP];exact hm s hs t ht⟩
  have hHU : UpperNear D (fun z=>(P (H z):ℂ)) := by
    intro O ho hd
    obtain ⟨m,hm⟩ := horizontalFamily_upper hK O ho hd
    exact ⟨m,fun s hs t ht=>by change (P (H (s,t)):ℂ)∈O;rw [hHP];exact hm s hs t ht⟩
  have hVL : LowerNear D (fun z=>(P (V z):ℂ)) := by
    intro O ho hd
    obtain ⟨m,hm⟩ := verticalFamily_lower hJD O ho hd
    exact ⟨m,fun s hs t ht=>by change (P (V (s,t)):ℂ)∈O;rw [hVP];exact hm s hs t ht⟩
  have hVT : UpperEscape (fun z=>(P (V z):ℂ)) := by
    intro R
    obtain ⟨m,hm⟩ := verticalFamily_upper hJT R
    exact ⟨m,fun s hs t ht=>by change R<‖(P (V (s,t)):ℂ)‖;rw [hVP];exact hm s hs t ht⟩
  let O := (fun z=>(P z:ℂ)) ⁻¹' N
  have hHLo : ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≤m,H (s,t)∈O := hHL N hN hDN
  have hHUo : ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≥m,H (s,t)∈O := hHU N hN hDN
  have hVLo : ∃ m : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t≤m,V (s,t)∈O := hVL N hN hDN
  obtain ⟨a,ha⟩ := hLA
  obtain ⟨b₁,hb₁⟩ := hLB
  obtain ⟨c,hc⟩ := heC
  have hHLA : ∃ m : ℝ,∀ t≤m,H (0,t)∈A := ⟨a,fun t ht=>by rw [hH0];exact ha t ht⟩
  have hHUB : ∃ m : ℝ,∀ t≥m,H (0,t)∈B := ⟨b₁,fun t ht=>by rw [hH0];exact hb₁ t ht⟩
  have hVLC : ∃ m : ℝ,∀ t≤m,V (0,t)∈C := ⟨c,fun t ht=>by rw [hV0];exact hc t ht⟩
  obtain ⟨a',ha'⟩ := lower_component_preserved hH.continuousOn hA hHLo hHLA
  obtain ⟨b',hb'⟩ := upper_component_preserved hH.continuousOn hB hHUo hHUB
  obtain ⟨c',hc'⟩ := lower_component_preserved hV.continuousOn hC hVLo hVLC
  let m := max |c'| (max |a'| |b'|)+1
  have hm : 0<m := by dsimp [m];linarith [abs_nonneg c',le_max_left |c'| (max |a'| |b'|)]
  have hSeparate : ∃ m>0,∀ s∈Icc (0:ℝ) 1,∀ x≤-m,∀ y : ℝ,m≤|y|→V (s,x)≠H (s,y) := by
    refine ⟨m,hm,fun s hs x hx y hy he=>?_⟩
    have hxC : V (s,x)∈C := hc' s hs x (by dsimp [m] at hx;linarith [neg_abs_le c',le_max_left |c'| (max |a'| |b'|)])
    rcases le_abs.1 hy with hy|hy
    · have hyB : H (s,y)∈B := hb' s hs y (by dsimp [m] at hy;linarith [le_abs_self b',le_max_right |a'| |b'|,le_max_right |c'| (max |a'| |b'|)])
      exact disjoint_left.1 hCB hxC (he.symm ▸ hyB)
    · have hyA : H (s,y)∈A := ha' s hs y (by dsimp [m] at hy;linarith [neg_abs_le a',le_max_left |a'| |b'|,le_max_right |c'| (max |a'| |b'|)])
      exact disjoint_left.1 hCA hxC (he.symm ▸ hyA)
  let R := max |a| |b₁|+1
  have hEnds : ∃ B : ℝ,∀ y : ℝ,(y≤-B→(e.symm (H (0,y))).im<0)∧(B≤y→0<(e.symm (H (0,y))).im) := by
    refine ⟨R,fun y=>⟨fun hy=>?_,fun hy=>?_⟩⟩
    · rw [hH0]
      exact hAside _ (ha y (by dsimp [R] at hy;linarith [neg_abs_le a,le_max_left |a| |b₁|]))
    · rw [hH0]
      exact hBside _ (hb₁ y (by dsimp [R] at hy;linarith [le_abs_self b₁,le_max_right |a| |b₁|]))
  obtain ⟨x,y,he⟩ := actual_proper_intersection_obstruction hD P hP.continuous e hV.continuousOn hH.continuousOn
    hVL hVT hHL hHU hSeparate hV0 hEnds
  have he' : verticalFamily J (1,x)=horizontalFamily K (1,y) := by rw [←hVP,←hHP,he]
  change J (clampS 1,sigmoidHalf x)=K (clampS 1,unitInterval.sigmoid y) at he'
  rw [clampS_one,hJ1,hK1] at he'
  exact ⟨unitInterval.sigmoid y,sigmoidHalf x,ne_of_gt (unitInterval.sigmoid_pos _),
    ne_of_lt (unitInterval.sigmoid_lt_one _),Real.sigmoid_pos _,he'.symm⟩

end
end GeneralMultibrot.PrimitiveActualSeparator
