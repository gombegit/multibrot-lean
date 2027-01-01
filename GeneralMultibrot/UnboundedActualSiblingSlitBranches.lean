/- Genuine inverse branches on the actual characteristic center slit. -/
module
public import GeneralMultibrot.UnboundedActualSiblingSlit
public import GeneralMultibrot.UnboundedActualSiblingBranchResidue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingSlitBranches
open UnboundedActualSiblingSlit UnboundedActualSiblingBranchResidue
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics
open CenterInternalFixedMarks PolynomialCovering
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualDynamicalSectorSeparation
open ActualRayStripPullback ActualTubeSheetSelection ActualBasedRayTransfer
open UnboundedPunctureCharts
open UnboundedActualCenterWind (centerMarks)
set_option maxHeartbeats 2500000

/-- Actual slit complement is invariant under the forward return; in
particular every inverse path starting in its component remains there. -/
theorem characteristic_cut_return {d n : ℕ} {c : ℂ}
    (hd : 2≤d) (hn : 2≤n) (hc : IsCenter d c n)
    (G : MarkedPhaseFamily d n c) {A B : ℝ} (a b : ℤ)
    (ha : (d:ℝ)^n*A=A+a) (hb : (d:ℝ)^n*B=B+b) :
    let q:=G.H 1 1
    let Cut:=(actualClosedRay hd c A q∪actualClosedRay hd c B q)∪
      ((fun r:ℝ=>G.H 1 (r:ℂ)) '' Icc 0 1)
    MapsTo ((criticalIter d c)^[n]) Cut Cut := by
  dsimp only
  let q:=G.H 1 1
  have hq : (criticalIter d c)^[n] q=q := by
    rw [show q=G.H 1 1 by rfl,actual_marked_phase_return hc.1 G 1 (by omega) _ (by simp),one_pow]
  have hRay (θ:ℝ) (m:ℤ) (hm:(d:ℝ)^n*θ=θ+m) :
      MapsTo ((criticalIter d c)^[n]) (actualClosedRay hd c θ q) (actualClosedRay hd c θ q) := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with he|ht'
    · rw [←he,show completedRay hd c θ q 0=q by simp [completedRay,extendLanding],hq]
      exact ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    · rw [show completedRay hd c θ q t=physicalStrip hd c (t,θ) by simp [completedRay,extendLanding,ht'],
        physicalStrip_iterate hd hc.mem_multibrotSet ht' n,hm,physical_turn]
      have h:0<(d:ℝ)^n*t:=by positivity
      exact ⟨(d:ℝ)^n*t,h.le,by simp [completedRay,extendLanding,h]⟩
  intro z hz
  rcases hz with (h|h)|⟨r,hr,rfl⟩
  · exact Or.inl (Or.inl (hRay A a ha h))
  · exact Or.inl (Or.inr (hRay B b hb h))
  · apply Or.inr
    refine ⟨r^d,⟨pow_nonneg hr.1 _,pow_le_one₀ hr.1 hr.2⟩,?_⟩
    change G.H 1 ((r^d:ℝ):ℂ)=(criticalIter d c)^[n] (G.H 1 (r:ℂ))
    rw [actual_marked_phase_return hc.1 G 1 (by omega) _ (mem_closedBall_zero_iff.2 (by rw [Complex.norm_real,Real.norm_of_nonneg hr.1];exact hr.2)),Complex.ofReal_pow]

/-- Uniformly defined true polynomial inverse on any simply connected
domain omitting the marked critical orbit, with specified initial value. -/
theorem actual_slit_inverse {d n:ℕ} {c : ℂ} (hd:2≤d)
    {Ω:Set ℂ} (hΩo:IsOpen Ω) (hΩ:IsSimplyConnected Ω)
    (hNo:Disjoint Ω (centerMarks d c)) {x z:ℂ} (hx:x∈Ω)
    (hz:(criticalIter d c)^[n] z=x) :
    ∃ g : ℂ→ℂ, ContinuousOn g Ω ∧ DifferentiableOn ℂ g Ω ∧ g x=z ∧
      ∀ w∈Ω,(criticalIter d c)^[n] (g w)=w := by
  classical
  let F := (criticalIter d c)^[n]
  have hsub : Ω⊆(criticalValueSet d c n)ᶜ := by
    rintro w hw ⟨i,hi,rfl⟩
    exact (Set.disjoint_left.1 hNo) hw ⟨i,rfl⟩
  have hcov := ((iterate_isCoveringMapOn hd c n).mono hsub).isCoveringMap_restrictPreimage
  have : SimplyConnectedSpace Ω := hΩ
  have : LocallyPathConnectedSpace Ω := hΩo.locallyPathConnectedSpace
  have hz' : z∈F ⁻¹' Ω := by change (criticalIter d c)^[n] z∈Ω; rwa [hz]
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Ω) ⟨x,hx⟩ ⟨z,hz'⟩ (Subtype.ext hz)
  let G : ℂ→ℂ := fun w=>if h:w∈Ω then ((g ⟨w,h⟩ : F ⁻¹' Ω):ℂ) else 0
  have hGe (w:ℂ) (h:w∈Ω) : G w=(g ⟨w,h⟩ : F ⁻¹' Ω) := dite_eq_left h
  have hEq : ∀ w∈Ω,F (G w)=w := by
    intro w hw
    rw [hGe w hw]
    exact congrArg Subtype.val (congrFun hg ⟨w,hw⟩)
  have hGc : ContinuousOn G Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr (fun w=>by rw [Set.domRestrict_apply,hGe _ w.2];rfl)
  have hG0 : G x=z := by rw [hGe x hx,hg0]
  have hGd : DifferentiableOn ℂ G Ω := by
    intro w hw
    have hn : deriv F (G w)≠0 := LittleCycleDynamics.iterate_deriv_ne_zero hd c n (by
      intro h
      obtain ⟨i,hi,he⟩:=h
      exact (Set.disjoint_left.1 hNo) hw ⟨i,show orbitPoint d c 0 i=w by rw [←hEq w hw];exact he⟩)
    have hF := LittleCycleDynamics.iterate_holo d c n (G w)
    have h := HasDerivAt.of_local_left_inverse (hGc.continuousAt (hΩo.mem_nhds hw)) hF.hasDerivAt hn (by
      filter_upwards [hΩo.mem_nhds hw] with y hy using hEq y hy)
    exact h.differentiableAt.differentiableWithinAt
  exact ⟨G,hGc,hGd,hG0,hEq⟩

/-- The actual inverse branch preserves the chosen component of the slit,
not just the filled Julia set or a formal word. -/
theorem slit_inverse_mapsTo {d n : ℕ} {c : ℂ} {Cut Ω:Set ℂ} {v x:ℂ}
    (hΩ:Ω=connectedComponentIn Cutᶜ v) (hx:x∈Ω)
    (hCut:MapsTo ((criticalIter d c)^[n]) Cut Cut) {g:ℂ→ℂ}
    (hGc:ContinuousOn g Ω) (hEq:∀ w∈Ω,(criticalIter d c)^[n] (g w)=w)
    (hGx:g x∈Ω) : MapsTo g Ω Ω := by
  have hPc : IsPreconnected Ω := hΩ.symm ▸ isPreconnected_connectedComponentIn
  have hNo : g '' Ω⊆Cutᶜ := by
    rintro _ ⟨w,hw,rfl⟩ h
    have he:=hCut h
    rw [hEq w hw] at he
    have hmem: w∈connectedComponentIn Cutᶜ v := hΩ ▸ hw
    exact connectedComponentIn_subset _ _ hmem he
  have hsub: g '' Ω⊆connectedComponentIn Cutᶜ (g x) :=
    (hPc.image g hGc).subset_connectedComponentIn (mem_image_of_mem g hx) hNo
  intro w hw
  have he := connectedComponentIn_eq (hΩ ▸ hGx)
  rw [←he] at hsub
  exact hΩ.symm ▸ hsub (mem_image_of_mem g hw)

/-- Genuine internal pullback along a center chart, with any named
digit j. Radius r denotes the preimage radius, not a chosen root. -/
theorem actual_slit_branch_internal {d n:ℕ} {c:ℂ} (hd:2≤d) (hn:2≤n)
    (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c)
    {Ω:Set ℂ} (hΩo:IsOpen Ω) (hΩ:IsSimplyConnected Ω)
    (hNo:Disjoint Ω (centerMarks d c))
    (hInner:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,G.H 1 ((r:ℂ)*phaseAngle t)∈Ω)
    (j:ℕ) (hj:j<d) :
    ∃ g:ℂ→ℂ, ContinuousOn g Ω ∧ DifferentiableOn ℂ g Ω ∧
      (∀ w∈Ω,(criticalIter d c)^[n] (g w)=w) ∧
      (∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
        g (G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t))=
          G.H 1 ((r:ℂ)*phaseAngle (((j:ℝ)+t)/d))) := by
  let E:=Ioc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  let B0:=fun p:ℝ×ℝ=>G.H 1 (((p.1^d:ℝ):ℂ)*phaseAngle p.2)
  let B1:=fun p:ℝ×ℝ=>G.H 1 ((p.1:ℂ)*phaseAngle (((j:ℝ)+p.2)/d))
  let p₀:ℝ×ℝ:=(1/2,1/2)
  have hp₀ : p₀∈E := by norm_num [p₀,E]
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hArg (p:ℝ×ℝ) (hp:p∈E) : ((j:ℝ)+p.2)/d∈Ioo 0 1 := by
    have hjR : (j:ℝ)+1≤d := by exact_mod_cast hj
    exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hp.2.1) hdR,(div_lt_one hdR).2 (by linarith [hp.2.2])⟩
  have hB0 : MapsTo B0 E Ω := by
    intro p hp
    exact hInner _ ⟨pow_pos hp.1.1 _,pow_le_one₀ hp.1.1.le hp.1.2⟩ _ hp.2
  have hB1 : MapsTo B1 E Ω := fun p hp=>hInner _ hp.1 _ (hArg p hp)
  have hRet : ∀ p∈E,(criticalIter d c)^[n] (B1 p)=B0 p := by
    intro p hp
    have hNorm:‖(p.1:ℂ)*phaseAngle (((j:ℝ)+p.2)/d)‖=p.1 := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.1.le,norm_phaseAngle,mul_one]
    dsimp [B1,B0]
    rw [actual_marked_phase_return hc.1 G 1 (by omega) _
      (mem_closedBall_zero_iff.2 (by rw [hNorm];exact hp.1.2)),mul_pow,←Complex.ofReal_pow,←phaseAngle_pow]
    rw [mul_div_cancel₀ _ hdR.ne',add_comm]
    congr 2
    simpa using phaseAngle_add_int p.2 (j:ℤ)
  obtain ⟨g,hGc,hGd,hGa,hEq⟩:=actual_slit_inverse hd hΩo hΩ hNo (hB0 hp₀) (hRet p₀ hp₀)
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hHc:ContinuousOn (G.H 1) (closedBall 0 1) := hC.symm ▸ C.cont
  have hB0c:ContinuousOn B0 E := hHc.comp (by unfold phaseAngle;fun_prop) (by
    intro p hp
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hp.1.1.le _),norm_phaseAngle,mul_one]
    exact pow_le_one₀ hp.1.1.le hp.1.2)
  have hB1c:ContinuousOn B1 E := hHc.comp (by unfold phaseAngle;fun_prop) (by
    intro p hp
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.1.le,norm_phaseAngle,mul_one]
    exact hp.1.2)
  have hId := lift_eq (isPreconnected_Ioc.prod isPreconnected_Ioo) (hGc.comp hB0c hB0) hB1c
    (fun p hp=>local_iterate_inj_of_avoids_marks hd c n (by change (criticalIter d c)^[n] (g (B0 p))∉centerMarks d c; rw [hEq _ (hB0 hp)];exact fun h=>Set.disjoint_left.1 hNo (hB0 hp) h))
    (fun p hp=>(hEq _ (hB0 hp)).trans (hRet p hp).symm) hp₀ hGa
  exact ⟨g,hGc,hGd,hEq,fun r hr t ht=>hId (r,t) ⟨hr,ht⟩⟩

end GeneralMultibrot.UnboundedActualSiblingSlitBranches
