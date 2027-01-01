/-
Private GeneralMultibrot research development.
The actual five-piece sibling-ray barrier construction (source
MLC/Crossing.lean §§piece_a--piece_e, pinned Kurik commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0).
Uses genuine degree-d parameter rays and cut topology. The only
remaining dynamical geometric inputs are the requisite ray profiles
and highest vertical hit localization, stated explicitly.
-/
module
public import GeneralMultibrot.UnboundedParentSide
public import GeneralMultibrot.UnboundedConnectorNearRoot

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedHardBarrierCore
open UnboundedParameterChart UnboundedHardStripCrossing
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.PrimitiveHullInversion
set_option maxHeartbeats 1800000

noncomputable def coord (P : ℂ→ℂ) (z : ℂ) : ℂ := P (Complex.exp (T z))

/-- Continuous injective reciprocal-log physical chart on any
rectangle far to the right. -/
theorem coordinate_cont_inj_far {P : ℂ→ℂ} {r a : ℝ} (hr : 0<r) (ha : 0<a)
    (hSmall : 2*Real.pi/a≤min (r/4) (1/2))
    (hP : ContinuousOn P (ball (1:ℂ) r)) (hInj : InjOn P (ball (1:ℂ) r)) :
    ContinuousOn (coord P) {z : ℂ|a≤z.re} ∧ InjOn (coord P) {z : ℂ|a≤z.re} := by
  let V := {z : ℂ|a≤z.re}
  have hN (z : ℂ) (hz : z∈V) : 0<‖z‖ := ha.trans_le (hz.trans (Complex.re_le_norm z))
  have hTn (z : ℂ) (hz : z∈V) : ‖T z‖≤min (r/4) (1/2) := by
    rw [T_norm]
    exact (div_le_div_of_nonneg_left (by positivity) ha (hz.trans (Complex.re_le_norm z))).trans hSmall
  have hTm (z : ℂ) (hz : z∈V) : Complex.exp (T z)∈ball (1:ℂ) r := by
    have h := hTn z hz
    have h' := Complex.norm_exp_sub_one_le (h.trans ((min_le_right _ _).trans (by norm_num)))
    exact mem_ball_iff_norm.2 (by linarith [h.trans (min_le_left _ _)])
  have hTcont : ContinuousOn T V := fun z hz=>
    (continuousAt_const.div continuousAt_id (norm_pos_iff.1 (hN z hz))).continuousWithinAt
  refine ⟨hP.comp (Complex.continuous_exp.continuousOn.comp hTcont (mapsTo_univ _ _)) hTm,?_⟩
  intro z hz w hw he
  have h := hInj (hTm z hz) (hTm w hw) he
  have hlog : ∀ u∈V,Complex.log (Complex.exp (T u))=T u := by
    intro u hu
    have hb := (Complex.abs_im_le_norm _).trans ((hTn u hu).trans (min_le_right _ _))
    exact Complex.log_exp (by linarith [neg_le_abs (T u).im,Real.pi_gt_three]) (by linarith [le_abs_self (T u).im,Real.pi_gt_three])
  have he' := congrArg Complex.log h
  rw [hlog z hz,hlog w hw] at he'
  have hLast := congrArg T he'
  rw [T_twice (norm_pos_iff.1 (hN z hz)),T_twice (norm_pos_iff.1 (hN w hw))] at hLast
  exact hLast

/-- Lift a physical interval arc through a continuous injection on a
compact parameter rectangle; the target good set need not be closed.
Degree-neutral source proof (Kurik, MLC/Crossing.lean). -/
theorem lift_arc {R S : Set ℂ} (hR : IsCompact R) (hSR : S⊆R) {g : ℂ→ℂ}
    (hg : ContinuousOn g R) (hi : InjOn g R) {p : ℝ→ℂ} {a b : ℝ}
    (hab : a≤b) (hp : ContinuousOn p (Icc a b))
    (h : ∀ r∈Icc a b,∃ z∈S,g z=p r) {x y : ℂ}
    (hx : x∈S) (hy : y∈S) (hxa : g x=p a) (hyb : g y=p b) : JoinedIn S x y := by
  haveI : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have he : IsClosedEmbedding (R.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding (injOn_iff_injective.1 hi)
  choose! τ hτS hτ using h
  have hτc : ContinuousOn τ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let τ' : Icc a b→R := fun r=>⟨τ r,hSR (hτS r r.2)⟩
    have h1 : Continuous τ' := by
      rw [he.isInducing.continuous_iff]
      have : R.domRestrict g ∘ τ'= (Icc a b).domRestrict p := by ext r;exact hτ r r.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 hp
    exact continuous_subtype_val.comp h1
  have hj := (((convex_Icc a b).isPathConnected ⟨a,left_mem_Icc.2 hab⟩).joinedIn a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab)).map hτc
  have ea : τ a=x := hi (hSR (hτS a (left_mem_Icc.2 hab))) (hSR hx)
    ((hτ a (left_mem_Icc.2 hab)).trans hxa.symm)
  have eb : τ b=y := hi (hSR (hτS b (right_mem_Icc.2 hab))) (hSR hy)
    ((hτ b (right_mem_Icc.2 hab)).trans hyb.symm)
  rw [ea,eb] at hj
  exact hj.mono (image_subset_iff.2 fun r hr=>hτS r hr)

/-- Vertical interval path. -/
theorem vertical {S : Set ℂ} {x y₁ y₂ : ℝ} (h : y₁≤y₂)
    (hS : ∀ y∈Icc y₁ y₂,(⟨x,y⟩:ℂ)∈S) : JoinedIn S ⟨x,y₁⟩ ⟨x,y₂⟩ := by
  have hc : Continuous fun y : ℝ => (⟨x,y⟩:ℂ) := by
    have h : (fun y : ℝ=>(⟨x,y⟩:ℂ))=fun y : ℝ=>(x:ℂ)+y*Complex.I := by
      ext y;exact Complex.mk_eq_add_mul_I _ _
    rw [h];fun_prop
  have hj := (((convex_Icc y₁ y₂).isPathConnected ⟨y₁,left_mem_Icc.2 h⟩).joinedIn y₁
    (left_mem_Icc.2 h) y₂ (right_mem_Icc.2 h)).map hc.continuousOn
  exact hj.mono (image_subset_iff.2 hS)

/-- Actual positive-height parameter point is outside M_d. -/
theorem parameterStrip_outside {d : ℕ} (E : ExteriorData d) {G θ : ℝ} (hG : 0<G) :
    parameterStrip E (G,θ)∉multibrotSet d := by
  have hsrc := E.chart.map_target (parameterStrip_target E (q:=(G,θ)) hG)
  rwa [E.source_eq] at hsrc

/-- Actual root-ray pair is closed, including its common landing
point. -/
theorem actual_root_cut_closed {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {θ₀ θ₁ : ℝ} {rH : ℂ}
    (hland₀ : Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>] 0) (𝓝 rH))
    (hland₁ : Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>] 0) (𝓝 rH)) :
    IsClosed (actualClosedParameterRay E θ₀ rH∪actualClosedParameterRay E θ₁ rH) := by
  rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E]
  have hθ (θ : ℝ) : ‖stripExp (0,θ)‖=1 := by rw [stripExp_norm];simp
  exact (isClosed_closedRay hd E (hθ θ₀) (rayPt_lands_of_parameterStrip_lands hd E hland₀)).union
    (isClosed_closedRay hd E (hθ θ₁) (rayPt_lands_of_parameterStrip_lands hd E hland₁))

/-- Actual five-piece barrier with localized genuine ray profile
inputs. Neither a path in the copy nor a fictitious extension of
the parameter Böttcher map to the boundary is assumed.
The last vertical cut hit is selected by compactness. -/
theorem actual_barrier_from_ray_profiles {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {P : ℂ→ℂ} {N : Set ℂ} (hN : N⊆multibrotSet d)
    {θ₀ θ₁ γ q a b H G₀ Glo Ghi : ℝ} {rH center : ℂ}
    (ha : 0<a) (hab : a≤b) (hq : q∈Icc a b) (hH : 0≤H)
    (hθ : θ₀≤γ) (hG₀ : 0<G₀) (hGlo : 0<Glo) (hG₀range : G₀∈Icc Glo Ghi)
    (hland₀ : Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>] 0) (𝓝 rH))
    (hland₁ : Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>] 0) (𝓝 rH))
    (hlandS : Tendsto (fun t=>parameterStrip E (t,γ)) (𝓝[>] 0) (𝓝 (coord P (q:ℂ))))
    (hCont : ContinuousOn (coord P) (Icc a b ×ℂ Icc (-1) (H+1)))
    (hInj : InjOn (coord P) (Icc a b ×ℂ Icc (-1) (H+1)))
    (hBottom : ∀ y∈Icc (-1:ℝ) 0,coord P ⟨q,y⟩∉N)
    (hWake : N⊆connectedComponentIn
      (actualClosedParameterRay E θ₀ rH∪actualClosedParameterRay E θ₁ rH)ᶜ center)
    (hTop : ∀ x∈Icc a b,coord P ⟨x,H+1⟩∉connectedComponentIn
      (actualClosedParameterRay E θ₀ rH∪actualClosedParameterRay E θ₁ rH)ᶜ center)
    (hSib : ∀ G∈Ioc (0:ℝ) G₀,∃ z∈Icc a b ×ℂ Icc (-1) (H+1),coord P z=parameterStrip E (G,γ))
    (hConnector : ∀ θ∈Icc θ₀ γ,∃ z∈Icc a b ×ℂ Icc (-1) (H+1),
      coord P z=parameterStrip E (G₀,θ))
    (hRootProfile : ∀ G∈Icc Glo Ghi,∃ z∈Icc a b ×ℂ Icc (-1) (H+1),
      coord P z=parameterStrip E (G,θ₀))
    (hCutProfile : ∀ z₀∈Icc a b ×ℂ Icc (-1) (H+1),coord P z₀=parameterStrip E (G₀,θ₀) →
      ∀ y∈Icc (-1:ℝ) (H+1),
      coord P ⟨z₀.re,y⟩∈actualClosedParameterRay E θ₀ rH∪actualClosedParameterRay E θ₁ rH →
      ∃ G∈Icc Glo Ghi,coord P ⟨z₀.re,y⟩=parameterStrip E (G,θ₀)) :
    ∃ x : ℝ,JoinedIn {z∈Icc a b ×ℂ Icc (-1) (H+1)|coord P z∉N}
      ⟨q,-1⟩ ⟨x,H+1⟩ := by
  let Rect := Icc a b ×ℂ Icc (-1) (H+1)
  let Good := {z∈Rect|coord P z∉N}
  let cut := actualClosedParameterRay E θ₀ rH∪actualClosedParameterRay E θ₁ rH
  let wake := connectedComponentIn cutᶜ center
  have hRect : IsCompact Rect := isCompact_Icc.reProdIm isCompact_Icc
  have hGoodSub : Good⊆Rect := fun _ h=>h.1
  have hor (y : ℝ) (hy : y∈Icc (-1:ℝ) (H+1)) : (⟨q,y⟩:ℂ)∈Rect := ⟨hq,hy⟩
  have hRayGood {z : ℂ} (hz : z∈Rect) {G θ : ℝ} (hG : 0<G)
      (he : coord P z=parameterStrip E (G,θ)) : z∈Good :=
    ⟨hz,fun hn=>parameterStrip_outside E (θ:=θ) hG (he ▸ hN hn)⟩
  have hBottom' : JoinedIn Good (⟨q,-1⟩:ℂ) (q:ℂ) := by
    have h := vertical (S:=Good) (x:=q) (y₁:= -1) (y₂:=0) (by norm_num) fun y hy=>
      ⟨hor y ⟨hy.1,hy.2.trans (by linarith)⟩,hBottom y hy⟩
    convert h using 1
  obtain ⟨Tγ,hTγRect,hTγ⟩ := hSib G₀ ⟨hG₀,le_rfl⟩
  have hTγG := hRayGood hTγRect hG₀ hTγ
  obtain ⟨T₀,hT₀Rect,hT₀⟩ := hConnector θ₀ (left_mem_Icc.2 hθ)
  have hT₀G := hRayGood hT₀Rect hG₀ hT₀
  have hSibPath : JoinedIn Good (q:ℂ) Tγ := by
    refine lift_arc hRect hGoodSub hCont hInj hG₀.le
      ((completedParameterRay_continuous E hlandS).continuousOn) ?_ hBottom'.target_mem hTγG ?_ ?_
    · intro G hG
      rcases hG.1.eq_or_lt with he|hpos
      · exact ⟨q,hBottom'.target_mem,by simp [← he,completedParameterRay,extendLanding]⟩
      · obtain ⟨w,hw,he⟩ := hSib G ⟨hpos,hG.2⟩
        exact ⟨w,hRayGood hw hpos he,by rw [he,completedParameterRay,extendLanding,if_pos hpos]⟩
    · simp [completedParameterRay,extendLanding]
    · rw [hTγ,completedParameterRay,extendLanding,if_pos hG₀]
  have hConnectorPath : JoinedIn Good T₀ Tγ := by
    refine lift_arc hRect hGoodSub hCont hInj hθ
      ((continuousOn_parameterStrip E).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _=>hG₀)) ?_ hT₀G hTγG hT₀ hTγ
    intro θ hθ'
    obtain ⟨z,hz,he⟩ := hConnector θ hθ'
    exact ⟨z,hRayGood hz hG₀ he,he⟩
  let X := T₀.re
  have hX : X∈Icc a b := hT₀Rect.1
  let v := fun y : ℝ=>(⟨X,y⟩:ℂ)
  have hv : Continuous v := by
    have he : v=fun y : ℝ=>(X:ℂ)+y*Complex.I := by ext y;exact Complex.mk_eq_add_mul_I _ _
    rw [he];fun_prop
  have hvR : ∀ y∈Icc (-1:ℝ) (H+1),v y∈Rect := fun _ hy=>⟨hX,hy⟩
  have hcut : IsClosed cut := actual_root_cut_closed hd E hland₀ hland₁
  let K := {y∈Icc (-1:ℝ) (H+1)|coord P (v y)∈cut}
  have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((hCont.comp hv.continuousOn hvR).preimage_isClosed_of_isClosed isClosed_Icc hcut) (fun _ h=>h.1)
  have hVert0 : v T₀.im=T₀ := by apply Complex.ext <;> rfl
  have hCut0 : coord P T₀∈cut := by
    left
    exact ⟨G₀,hG₀.le,by rw [completedParameterRay,extendLanding,if_pos hG₀,hT₀]⟩
  have hKn : K.Nonempty := ⟨T₀.im,hT₀Rect.2,by rw [hVert0];exact hCut0⟩
  obtain ⟨Y,hY,hmax⟩ := hKcomp.exists_isGreatest hKn
  have hYc : coord P (v Y)∈cut := hY.2
  obtain ⟨G₂,hG₂,hYray⟩ := hCutProfile T₀ hT₀Rect hT₀ Y hY.1 hYc
  have hG₂pos : 0<G₂ := hGlo.trans_le hG₂.1
  have hYgood := hRayGood (hvR Y hY.1) hG₂pos hYray
  have hRootPath : JoinedIn Good T₀ (v Y) := by
    have hLift : ∀ u v' : ℝ,u∈Icc Glo Ghi→v'∈Icc Glo Ghi→u≤v'→
      ∀ z z' : ℂ,z∈Good→z'∈Good→coord P z=parameterStrip E (u,θ₀)→
      coord P z'=parameterStrip E (v',θ₀)→JoinedIn Good z z' := by
      intro u v' hu hv' hle z z' hz hz' he he'
      refine lift_arc hRect hGoodSub hCont hInj hle
        ((continuousOn_parameterStrip E).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun G hG=>hGlo.trans_le (hu.1.trans hG.1))) ?_ hz hz' he he'
      intro G hG
      have hRange : G∈Icc Glo Ghi := ⟨hu.1.trans hG.1,hG.2.trans hv'.2⟩
      obtain ⟨w,hw,he⟩ := hRootProfile G hRange
      exact ⟨w,hRayGood hw (hGlo.trans_le hRange.1) he,he⟩
    by_cases he : G₀≤G₂
    · exact hLift G₀ G₂ hG₀range hG₂ he T₀ (v Y) hT₀G hYgood hT₀ hYray
    · exact (hLift G₂ G₀ hG₂ hG₀range (le_of_not_ge he) (v Y) T₀ hYgood hT₀G hYray hT₀).symm
  have hOff : ∀ y∈Ioc Y (H+1),coord P (v y)∉cut := by
    intro y hy he
    exact (not_le_of_gt hy.1) (hmax ⟨⟨hY.1.1.trans hy.1.le,hy.2⟩,he⟩)
  have hVertical : JoinedIn Good (v Y) (v (H+1)) := by
    refine vertical hY.1.2 fun y hy=>⟨hvR y ⟨hY.1.1.trans hy.1,hy.2⟩,?_⟩
    intro hn
    rcases hy.1.eq_or_lt with he|hlt
    · exact hYgood.2 (he ▸ hn)
    · have hPre : IsPreconnected ((coord P ∘ v) '' Ioc Y (H+1)) :=
        isPreconnected_Ioc.image _ ((hCont.comp hv.continuousOn (fun y hy=>hvR y ⟨hY.1.1.trans hy.1.le,hy.2⟩)))
      have hyWake : coord P (v y)∈wake := hWake hn
      have hSub : ((coord P ∘ v) '' Ioc Y (H+1))⊆cutᶜ := by
        rintro _ ⟨u,hu,rfl⟩
        exact hOff u hu
      have htop : coord P (v (H+1))∈wake := by
        dsimp [wake]
        rw [connectedComponentIn_eq hyWake]
        exact hPre.subset_connectedComponentIn ⟨y,⟨hlt,hy.2⟩,rfl⟩ hSub
          ⟨H+1,⟨hlt.trans_le hy.2,le_rfl⟩,rfl⟩
      exact hTop X hX htop
  exact ⟨X,hBottom'.trans (hSibPath.trans (hConnectorPath.symm.trans (hRootPath.trans hVertical)))⟩

end GeneralMultibrot.UnboundedHardBarrierCore
