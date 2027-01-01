/-
SPDX-License-Identifier: Apache-2.0
The actual regulated coordinate model can be chosen coherently for
all Fatou components, with exact forward power maps and actual orbit
center equal to zero. No arbitrary coordinate compatibility assumed.
-/
module
public import GeneralMultibrot.CenterComponentDynamics
public import GeneralMultibrot.CenterRegulatedCont

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterComponentDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterRegulatedCont
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.CenterFatouNull

namespace GeneralMultibrot.CenterMarkedCoordinates
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual coordinate model with orbital centering and exact forward
covering exponent in each actual closed Fatou component. -/
structure MarkedCoordinates (d p : ℕ) (c : ℂ) where
  φ : Set ℂ→ℂ→ℂ
  cont : Cont (filledJuliaSet d c) φ
  center_zero : ∀ j<p,φ (fatouComponent d c ((criticalIter d c)^[j] 0)) ((criticalIter d c)^[j] 0)=0
  forwardPow : ∀ V,Comp (filledJuliaSet d c) V→
    letI := Classical.propDecidable (0∈V)
    ∀ w∈closure V,φ (criticalIter d c '' V) (criticalIter d c w)=(φ V w)^(if 0∈V then d else 1)

/-- Construct exact physical coherent coordinates of the entire actual
filled Julia set at every superattracting center of every degree. -/
theorem actual_marked_coordinates {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    Nonempty (MarkedCoordinates d p c) := by
  classical
  let F := criticalIter d c
  let K := filledJuliaSet d c
  obtain ⟨P⟩ := actual_marked_phase_family hd hc
  let G : ∀ V,Comp K V→EntryChart P V := fun V hV=>Classical.choice (actual_entry_chart hd hc P hV)
  have hInv : ∀ V (hV : Comp K V),∃ χ : ℂ→ℂ,ContinuousOn χ (closure V) ∧
      ∀ u∈closedBall (0:ℂ) 1,χ ((G V hV).G.H u)=u := by
    intro V hV
    let B := (G V hV).G
    obtain ⟨χ,hχ,hEq⟩ := exists_inv (isCompact_closedBall (0:ℂ) 1) B.cont B.bijClosed.injOn
    rw [B.bijClosed.image_eq] at hχ
    exact ⟨χ,hχ,hEq⟩
  let φ : Set ℂ→ℂ→ℂ := fun V=>if h : Comp K V then Classical.choose (hInv V h) else fun _=>0
  have hφInfo : ∀ V (hV : Comp K V),ContinuousOn (φ V) (closure V)∧
      ∀ u∈closedBall (0:ℂ) 1,φ V ((G V hV).G.H u)=u := by
    intro V hV
    simpa only [φ,dite_eq_left hV] using Classical.choose_spec (hInv V hV)
  have hφInj : ∀ V,Comp K V→InjOn (φ V) (closure V) := by
    intro V hV a ha b hb he
    obtain ⟨x,hx,rfl⟩ := (G V hV).G.bijClosed.surjOn ha
    obtain ⟨y,hy,rfl⟩ := (G V hV).G.bijClosed.surjOn hb
    rw [(hφInfo V hV).2 x hx,(hφInfo V hV).2 y hy] at he
    exact congrArg (G V hV).G.H he
  have hφClosed : ∀ V,Comp K V→φ V '' closure V=closedBall 0 1 := by
    intro V hV
    have h := (G V hV).G.bijClosed.image_eq
    calc
      _=φ V '' ((G V hV).G.H '' closedBall (0:ℂ) 1) := congrArg (fun S : Set ℂ=>φ V '' S) h.symm
      _=(φ V∘(G V hV).G.H) '' closedBall (0:ℂ) 1 := image_image _ _ _
      _=id '' closedBall (0:ℂ) 1 := (show EqOn (φ V∘(G V hV).G.H) id (closedBall (0:ℂ) 1) from (hφInfo V hV).2).image_eq
      _=_ := image_id _
  have hφOpen : ∀ V,Comp K V→φ V '' V=ball 0 1 := by
    intro V hV
    have h := (G V hV).G.bijInner.image_eq
    calc
      _=φ V '' ((G V hV).G.H '' ball (0:ℂ) 1) := congrArg (fun S : Set ℂ=>φ V '' S) h.symm
      _=(φ V∘(G V hV).G.H) '' ball (0:ℂ) 1 := image_image _ _ _
      _=id '' ball (0:ℂ) 1 := (show EqOn (φ V∘(G V hV).G.H) id (ball (0:ℂ) 1) from fun u hu=>(hφInfo V hV).2 u (ball_subset_closedBall hu)).image_eq
      _=_ := image_id _
  obtain ⟨φ₀,C₀⟩ := actual_center_regulated_cont hd hc
  have C : Cont K φ := ⟨C₀.compact,C₀.conn,C₀.full,C₀.lc,C₀.null,C₀.one,fun V hV=>(hφInfo V hV).1,hφInj,hφClosed,hφOpen⟩
  refine ⟨⟨φ,C,?_,?_⟩⟩
  · intro j hj
    let V := fatouComponent d c (F^[j] 0)
    have hV : Comp K V := ⟨F^[j] 0,center_orbit_interior hd hc.periodic.1 hc.periodic.2 j,rfl⟩
    let B := G V hV
    have hl : B.level=0 := by
      by_contra hne
      exact B.minimal 0 (Nat.pos_of_ne_zero hne) ⟨j,hj⟩ (by simp [V,F])
    have hph : B.phase.val=j := by
      by_contra hne
      have he := B.image
      rw [hl,iterate_zero,image_id] at he
      exact center_actual_phase_distinct hd hc hj B.phase.isLt (Ne.symm hne) he
    have he : B.G.H 0=F^[j] 0 := by
      have h := B.equation 0 (mem_closedBall_self zero_le_one)
      rw [hl,iterate_zero,id_eq,hph] at h
      obtain ⟨D,hD⟩ := P.chart j hj.le
      rw [h,hD,D.base]
    change φ V (F^[j] 0)=0
    rw [←he]
    exact (hφInfo V hV).2 0 (mem_closedBall_self zero_le_one)
  · intro V hV
    let W := F '' V
    have hW : Comp K W := fatou_comp_image hd hV
    intro w hw
    let B := G V hV
    let D := G W hW
    obtain ⟨u,hu,he⟩ := B.G.bijClosed.surjOn hw
    have hStep := entry_forward_chart hd hc hV B D u hu
    letI := Classical.propDecidable (0∈V)
    let e := if 0∈V then d else 1
    have hu' : u^e∈closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hu))
    have hStep' : F (B.G.H u)=D.G.H (u^e) := hStep
    change φ W (F w)=(φ V w)^e
    rw [←he,hStep',(hφInfo W hW).2 _ hu',(hφInfo V hV).2 _ hu]

end
end GeneralMultibrot.CenterMarkedCoordinates
