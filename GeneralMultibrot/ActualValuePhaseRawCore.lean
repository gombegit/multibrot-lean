/-
Actual critical-VALUE source geometry before compact nesting is known.
No source compact nesting or quadratic-like model is assumed. If the
first n−1 actual phases are noncritical, the raw core is connected and
all selected boundary lifts/landing roots belong to its closure by
actual openness. This avoids a guessed list of d marked branches.
-/
module
public import GeneralMultibrot.ActualReturnDegree

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualValuePhaseRawCore

set_option maxHeartbeats 1500000

/-- Earlier critical-free phases imply the actual (n−1)-iterate is
    injective on the source component of a bounded full target.
    This is the critical-VALUE phase, so the zero-avoidance starts at
    i=0 and ends just before the final critical map. -/
theorem value_phase_tail_injective {d n : ℕ} (hd : 2≤d) (c : ℂ) (hn : 0<n)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    {a : ℂ} (ha : (criticalIter d c)^[n] a∈V)
    (hAvoid : ∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a,
      ∀ i<n-1, (criticalIter d c)^[i] z≠0) :
    InjOn ((criticalIter d c)^[n-1])
      (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a) := by
  let f := criticalIter d c
  let U := connectedComponentIn (f^[n] ⁻¹' V) a
  let W : ℕ→Set ℂ := fun i=>f^[i] '' U
  have hWopen (i : ℕ) : IsOpen (W i) := iterate_isOpenMap hd c i _
    (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hWcon (i : ℕ) : IsPreconnected (W i) :=
    (isPreconnected_connectedComponentIn : IsPreconnected U).image _ (return_continuous d c i).continuousOn
  have hWphase (i : ℕ) (hi : i≤n) :
      W i=connectedComponentIn (f^[n-i] ⁻¹' V) (f^[i] a) :=
    phase_image_component hd c hi hVo hVb ha
  have hWb (i : ℕ) (hi : i≤n) : Bornology.IsBounded (W i) := by
    rw [hWphase i hi]
    exact (iterate_preimage_bounded hd c (n-i) hVb).subset (connectedComponentIn_subset _ _)
  have hWfull (i : ℕ) (hi : i≤n) : IsPreconnected (W i)ᶜ := by
    rw [hWphase i hi]; exact actual_return_source_full hd hVo hVb hVf
  have hStep (i : ℕ) : f '' W i=W (i+1) := by
    change f '' (f^[i] '' U)=f^[i+1] '' U
    rw [image_image]; congr 1
    funext z; exact (iterate_succ_apply' f i z).symm
  have hInj (i : ℕ) (hi : i<n-1) : InjOn f (W i) := by
    have hcrit : (0:ℂ)∉W i := by
      rintro ⟨z,hz,he⟩
      exact hAvoid z hz i hi he
    have hcNext : c∉W (i+1) := by
      rw [← hStep i]
      rintro ⟨z,hz,hzF⟩
      change z^d+c=c at hzF
      have hzD : z^d=0 := by linear_combination hzF
      have hz0 : z=0 := by by_contra hh; exact pow_ne_zero d hh hzD
      exact hcrit (hz0 ▸ hz)
    exact noncritical_full_sheet_inj hd c (hWopen i) (hWcon i)
      (hWb (i+1) (by omega)) (hWfull (i+1) (by omega)) hcNext
      (fun z hz => by rw [← hStep i]; exact mem_image_of_mem _ hz)
  have hAll : ∀ i≤n-1, InjOn (f^[i]) U := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi x hx y hy he
      have hEq : f (f^[i] x)=f (f^[i] y) := by simpa only [iterate_succ_apply'] using he
      exact ih (by omega) hx hy (hInj i (by omega) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hEq)
  exact hAll (n-1) le_rfl

/-- Relative compact pullback is already true for a bounded actual
    preimage component, independently of compact containment. -/
theorem component_preimage_compact {d n : ℕ} (hd : 2≤d) (c : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) {a : ℂ}
    {D : Set ℂ} (hDc : IsCompact D) (hDV : D⊆V) :
    IsCompact (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a ∩
      ((criticalIter d c)^[n]) ⁻¹' D) := by
  let F := (criticalIter d c)^[n]
  let U := connectedComponentIn (F ⁻¹' V) a
  have hF := return_continuous d c n
  have hPre : IsOpen (F ⁻¹' V) := hVo.preimage hF
  have hcl : IsCompact (closure U) :=
    ((iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _ : U⊆F ⁻¹' V)).isCompact_closure
  have he : U∩F ⁻¹' D=closure U∩F ⁻¹' D := by
    ext z; constructor
    · exact fun h=>⟨subset_closure h.1,h.2⟩
    · rintro ⟨hz,hzD⟩
      have hclU : closure U⊆U∪(F ⁻¹' V)ᶜ := by
        simpa [U] using CutTopology.closure_comp hPre.isClosed_compl a
      exact ⟨(hclU hz).resolve_right (fun h=>h (hDV hzD)),hzD⟩
  rw [he]
  exact hcl.inter_right (hDc.isClosed.preimage hF)

/-- Actual raw core of a critical-value return component is connected
    before nesting, because its sole critical-value fiber is derived
    from the injectivity of the first n−1 phases. -/
theorem value_phase_raw_core_connected {d n : ℕ} (hd : 2≤d) (c : ℂ) (hn : 0<n)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    {a : ℂ} (ha : (criticalIter d c)^[n] a∈V)
    (hAvoid : ∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a,
      ∀ i<n-1, (criticalIter d c)^[i] z≠0)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hcD : c∈D) (hDV : D⊆V) :
    IsPreconnected (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a ∩
      ((criticalIter d c)^[n]) ⁻¹' D) := by
  let F := (criticalIter d c)^[n]
  let f := criticalIter d c
  let G := f^[n-1]
  let U := connectedComponentIn (F ⁻¹' V) a
  have hUo : IsOpen U := (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hGinj := value_phase_tail_injective hd c hn hVo hVb hVf ha hAvoid
  have hFcomp (z : ℂ) : f (G z)=F z := by
    change f (f^[n-1] z)=f^[n] z
    rw [← iterate_succ_apply' f (n-1) z,show (n-1).succ=n by omega]
  have hIm : F '' U=V := by
    have h := phase_image_component (i:=n) hd c le_rfl hVo hVb ha
    have hcomp : connectedComponentIn V (F a)=V :=
      subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn ha subset_rfl)
    simpa only [F,U,Nat.sub_self,iterate_zero,preimage_id,hcomp] using h
  obtain ⟨e,heU,he⟩ : c∈F '' U := hIm.symm ▸ hDV hcD
  have hUnique : ∀ z∈U,F z=F e → z=e := by
    intro z hz hzF
    have hzC : f (G z)=c := (hFcomp z).trans (hzF.trans he)
    have heC : f (G e)=c := (hFcomp e).trans he
    have h0 (w : ℂ) (hw : f w=c) : w=0 := by
      change w^d+c=c at hw
      have hs : w^d=0 := by linear_combination hw
      by_contra hh
      exact pow_ne_zero d hh hs
    exact hGinj hz heU ((h0 _ hzC).trans (h0 _ heC).symm)
  have heD : F e∈D := by rw [he]; exact hcD
  exact proper_preimage_connected_of_one_fiber (return_continuous d c n) (iterate_isOpenMap hd c n)
    hUo (fun _ hC hCV => component_preimage_compact hd c hVo hVb hC hCV)
    heU hUnique hDo hDc hDV heD

/-- Every selected lifted boundary point belongs to the closure of
    the genuine raw core. This holds for any continuous open map and
    is independent of the number of sheets and the total number of
    exterior angular lifts. -/
theorem selected_boundary_lift_in_raw_core_closure {F : ℂ→ℂ} (hF : Continuous F)
    (hFo : IsOpenMap F) {U D : Set ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z∈U) (hzD : F z∈closure D) :
    z∈closure (U∩F ⁻¹' D) := by
  have hpre : z∈closure (F ⁻¹' D) := by
    rw [← hFo.preimage_closure_eq_closure_preimage hF]
    exact hzD
  exact hU.inter_closure ⟨hz,hpre⟩

/-- If the connected raw core was situated in a marked sector, every
    selected boundary preimage and selected root lies in the closure of
    precisely that physical sector. No degree-two branch selection. -/
theorem selected_boundary_lift_in_side {F : ℂ→ℂ} (hF : Continuous F)
    (hFo : IsOpenMap F) {U D S : Set ℂ} (hU : IsOpen U)
    (hraw : U∩F ⁻¹' D ⊆ S)
    {z : ℂ} (hz : z∈U) (hzD : F z∈closure D) :
    z∈closure S :=
  closure_mono hraw (selected_boundary_lift_in_raw_core_closure hF hFo hU hz hzD)

end GeneralMultibrot.ActualValuePhaseRawCore
