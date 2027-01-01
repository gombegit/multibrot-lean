/-
SPDX-License-Identifier: Apache-2.0
Actual physical regulated continuum for every superattracting center.
All component geometry, null diameters, LC, one-contact and coordinate
maps are established from the actual polynomial dynamics and plane.
-/
module
public import GeneralMultibrot.CenterFatouNull

@[expose] public section

open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.CenterFatouNull GeneralMultibrot.CenterAllFatouCharts
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveRegulatedTopology GeneralMultibrot.PrimitiveFilledLC
open GeneralMultibrot.PrimitivePathArcs

namespace GeneralMultibrot.CenterRegulatedCont
noncomputable section
set_option maxHeartbeats 4000000

/-- Every physical component chart has locally connected closure.
Compact inverse-chart continuity gives actual small neighborhoods. -/
theorem closed_chart_LC {V : Set ℂ} {w : ℂ} (G : ClosedPhaseChart V w) : LC (closure V) := by
  intro x hx O hO
  have hCl := G.bijClosed.image_eq
  rw [←hCl] at hx ⊢
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨χ,x1,x2⟩ := exists_inv (isCompact_closedBall (0:ℂ) 1) G.cont G.bijClosed.injOn
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.1 (G.cont b hb hO)
  refine ⟨G.H '' (ball b r∩closedBall 0 1),?_,((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected.image _ (G.cont.mono inter_subset_right),⟨b,⟨mem_ball_self hr,hb⟩,rfl⟩,?_⟩
  · rintro _ ⟨y,hy,rfl⟩;exact ⟨hr' hy,mem_image_of_mem _ hy.2⟩
  · filter_upwards [x1 (G.H b) (mem_image_of_mem _ hb) (by rw [x2 b hb];exact ball_mem_nhds _ hr),self_mem_nhdsWithin] with y y1 y2
    obtain ⟨b',hb',rfl⟩ := y2
    rw [mem_preimage,x2 b' hb'] at y1
    exact ⟨b',⟨y1,hb'⟩,rfl⟩

/-- True physical closed-disk chart for every Fatou component at a
center, using the first actual entry into the periodic phase cycle. -/
theorem all_center_closed_charts {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∀ V,Comp (filledJuliaSet d c) V→∃ w,Nonempty (ClosedPhaseChart V w) := by
  let P : ∀ j:Fin p,ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[j.val] 0))
      ((criticalIter d c)^[j.val] 0) := fun j=>Classical.choice (actual_center_all_phase_charts hd hc j.val j.isLt)
  intro V hV
  obtain ⟨m,j,w,H,hEq,hMin,hmap⟩ := actual_first_entry_chart hd hc P hV
  exact ⟨w,⟨H⟩⟩

/-- Complete non-dynamical marked continuum data for the actual filled
Julia set of every center. All fields of the pinned generic regulated
model are checked, including its possibly infinitely many Fatou disks. -/
theorem actual_center_regulated_cont {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∃ φ : Set ℂ→ℂ→ℂ,Cont (filledJuliaSet d c) φ := by
  classical
  let K := filledJuliaSet d c
  have hK : IsCompact K := isCompact_filledJuliaSet hd c
  have hFull : IsPreconnected Kᶜ := (filledJuliaSet_compl_connected hd c).isPreconnected
  obtain ⟨hJL,L,hL,hLrange,hNear⟩ := center_dynamical_local_connectivity hd hc
  have hJconn : IsPreconnected (frontier K) := by
    haveI : ConnectedSpace (sphere (0:ℂ) 1) := isConnected_iff_connectedSpace.1 (isJordanCurve_sphere 0 one_pos).isConnected
    rw [←hLrange]
    exact (isConnected_range hL).isPreconnected
  have hConn := fill_conn hK hJconn
  have hNull := actual_center_fatou_null hd hc
  have hCharts := all_center_closed_charts hd hc
  have hClLC : ∀ V,Comp K V→LC (closure V) := by
    intro V hV
    obtain ⟨w,G⟩ := hCharts V hV
    exact closed_chart_LC (Classical.choice G)
  have hLC : LC K := fill_lc hK hNull hClLC (LC.of_space hJL)
  have hInvCharts : ∀ V,Comp K V→∃ χ : ℂ→ℂ,
      ContinuousOn χ (closure V)∧InjOn χ (closure V)∧χ '' closure V=closedBall 0 1∧χ '' V=ball 0 1 := by
    intro V hV
    obtain ⟨w,G⟩ := hCharts V hV
    let B := Classical.choice G
    obtain ⟨χ,hχ,hχinv⟩ := exists_inv (isCompact_closedBall (0:ℂ) 1) B.cont B.bijClosed.injOn
    rw [B.bijClosed.image_eq] at hχ
    have hχClosed : χ '' closure V=closedBall 0 1 := by
      rw [←B.bijClosed.image_eq]
      change (χ '' (B.H '' closedBall (0:ℂ) 1))=closedBall 0 1
      calc
        _=(χ∘B.H) '' closedBall (0:ℂ) 1 := image_image χ B.H _
        _=id '' closedBall (0:ℂ) 1 := (show EqOn (χ∘B.H) id (closedBall (0:ℂ) 1) from hχinv).image_eq
        _=_ := image_id _
    have hχOpen : χ '' V=ball 0 1 := by
      rw [←B.bijInner.image_eq]
      calc
        _=(χ∘B.H) '' ball (0:ℂ) 1 := image_image χ B.H _
        _=id '' ball (0:ℂ) 1 := (show EqOn (χ∘B.H) id (ball (0:ℂ) 1) from fun z hz=>hχinv z (ball_subset_closedBall hz)).image_eq
        _=_ := image_id _
    have hχInj : InjOn χ (closure V) := by
      intro a ha b hb he
      obtain ⟨x,hx,rfl⟩ := B.bijClosed.surjOn ha
      obtain ⟨y,hy,rfl⟩ := B.bijClosed.surjOn hb
      rw [hχinv x hx,hχinv y hy] at he
      exact congrArg B.H he
    exact ⟨χ,hχ,hχInj,hχClosed,hχOpen⟩
  let φ := fun V : Set ℂ=>if h : Comp K V then Classical.choose (hInvCharts V h) else fun _=>0
  have hφ : ∀ V (h : Comp K V), ContinuousOn (φ V) (closure V)∧InjOn (φ V) (closure V)∧
      φ V '' closure V=closedBall 0 1∧φ V '' V=ball 0 1 := by
    intro V h
    simpa only [φ,dite_eq_left h] using Classical.choose_spec (hInvCharts V h)
  refine ⟨φ,⟨hK,hConn,hFull,hLC.space,hNull,?_,?_,?_,?_,?_⟩⟩
  · intro V hV z hz
    obtain ⟨w,G⟩ := hCharts V hV
    let B := Classical.choice G
    exact one jordanFact arcFact hK hLC hFull hV B.cont B.bijClosed.injOn B.bijInner.image_eq B.bijClosed.image_eq
  · intro V hV;exact (hφ V hV).1
  · intro V hV;exact (hφ V hV).2.1
  · intro V hV;exact (hφ V hV).2.2.1
  · intro V hV;exact (hφ V hV).2.2.2

/-- Every pair of points of the actual center filled Julia set has a
unique physical regulated arc, with all supporting geometry proved. -/
theorem actual_center_regulated_arcs {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∃ φ : Set ℂ→ℂ→ℂ,∀ x∈filledJuliaSet d c,∀ y∈filledJuliaSet d c,
      ∃ A,Arc x y A∧Reg (filledJuliaSet d c) φ A∧
      ∀ B,Arc x y B→Reg (filledJuliaSet d c) φ B→A=B := by
  obtain ⟨φ,H⟩ := actual_center_regulated_cont hd hc
  refine ⟨φ,fun x hx y hy=>?_⟩
  obtain ⟨hA,hReg⟩ := H.seg_spec arcFact hx hy
  exact ⟨seg (filledJuliaSet d c) φ x y,hA,hReg,fun B hB hBReg=>H.unique jordanFact hA hB hReg hBReg⟩

end
end GeneralMultibrot.CenterRegulatedCont
