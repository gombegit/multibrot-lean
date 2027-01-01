/-
SPDX-License-Identifier: Apache-2.0
The actual Fatou components of a center form a null sequence:
physical diameters at minimal preimage level contract uniformly from
true Julia-near inverse-component diameter estimates.
-/
module
public import GeneralMultibrot.CenterAllFatouCharts
public import GeneralMultibrot.PrimitivePhysicalAccess
public import GeneralMultibrot.PrimitiveMarkedContacts
public import GeneralMultibrot.PrimitiveFilledLC
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.DiamFrontier

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterAllFatouCharts GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.CenterExponentialExpansion GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.ExternalRaySegmentShrink
open GeneralMultibrot.RayGeometricDecay

namespace GeneralMultibrot.CenterFatouNull
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual closed chart carries its unit circle onto its physical frontier. -/
theorem chart_frontier {U : Set ℂ} {z : ℂ} (G : ClosedPhaseChart U z) :
    G.H '' sphere 0 1=frontier U := by
  have hc : ContinuousOn G.H (closure (ball (0:ℂ) 1)) := by rw [closure_ball _ one_ne_zero];exact G.cont
  have h := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball G.holo G.bijInner.injOn hc (fun _ _=>rfl)
  rwa [frontier_ball _ one_ne_zero,G.bijInner.image_eq] at h

/-- Parameterization of the unit circle on a real closed interval. -/
def phaseLine (t : ℝ) : ℂ := stripExp (0,t)

theorem phaseLine_cont : Continuous phaseLine := continuous_stripExp.comp (continuous_const.prodMk continuous_id)

theorem phaseLine_norm (t : ℝ) : ‖phaseLine t‖=1 := by unfold phaseLine;rw [stripExp_norm,Real.exp_zero]

theorem phaseLine_image : phaseLine '' Icc 0 1=sphere (0:ℂ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩;exact mem_sphere_zero_iff_norm.2 (phaseLine_norm t)
  · intro w hw
    obtain ⟨t,ht⟩ := circleLoop_range.symm ▸ hw
    exact ⟨(t:ℝ),t.property,ht⟩

/-- The frontier of each genuine Fatou component lies on the actual
Julia boundary. -/
theorem fatou_frontier_in_julia {d : ℕ} (hd : 2≤d) {c : ℂ} {V : Set ℂ}
    (hV : Comp (filledJuliaSet d c) V) : frontier V⊆frontier (filledJuliaSet d c) := by
  have hCl : closure V⊆filledJuliaSet d c := closure_minimal hV.sub (isClosed_filledJuliaSet hd c)
  intro w hw
  rw [hV.isOpen.frontier_eq] at hw
  exact ⟨subset_closure (hCl hw.1),fun h=>hw.2 (hV.mem_of_int hw.1 h)⟩

/-- Uniform diameter of an actual Fatou preimage chart whose boundary
maps onto a specified physical chart. The constant depends on the
specified target curve but not on the preimage or its level. -/
theorem closed_chart_preimage_diam {d : ℕ} (hd : 2≤d) {c : ℂ}
    {W : Set ℂ} (hW : Comp (filledJuliaSet d c) W) {v : ℂ} (G : ClosedPhaseChart W v)
    {s : Finset ℂ} {R : ℂ→ℝ} {N : ℕ} {D : ℝ} (hD : 0<D)
    (hcover : frontier (filledJuliaSet d c)⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d))
    (hshrink : ∀ n : ℕ,∀ a∈s,∀ x,orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
        dist x y≤D*(1/2:ℝ)^(n/N)) :
    ∃ A>0,∀ {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) {z : ℂ}
      (H : ClosedPhaseChart V z) (m : ℕ),
      (∀ u∈closedBall (0:ℂ) 1,(criticalIter d c)^[m] (H.H u)=G.H u) →
      diam V≤A*(1/2:ℝ)^(m/N) := by
  let U := fun a : ℂ=>ball a (R a*(1/2:ℝ)^d)
  let F := G.H ∘ phaseLine
  let B := Icc (0:ℝ) 1
  have hArg : MapsTo phaseLine B (closedBall 0 1) := fun t _=>sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (phaseLine_norm t))
  have hF : ContinuousOn F B := G.cont.comp phaseLine_cont.continuousOn hArg
  let K := F '' B
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hF
  have hFK : K=frontier W := by rw [show K=G.H '' (phaseLine '' B) by rw [image_image];rfl,phaseLine_image,chart_frontier]
  have hsub : K⊆⋃ i : s,U i := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.1 (hcover (fatou_frontier_in_julia hd hW (hFK ▸ hz)))
    exact mem_iUnion.2 ⟨⟨a,ha⟩,hza⟩
  obtain ⟨ε,hε,hεprop⟩ := lebesgue_number_lemma_of_metric hK (fun i : s=>isOpen_ball) hsub
  obtain ⟨δ,hδ,hδP⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε hε
  obtain ⟨J,hJ,hchain⟩ := uniform_interval_chaining (a:=(0:ℝ)) (b:=1) zero_le_one hδ
  refine ⟨(J:ℝ)*D,mul_pos (by exact_mod_cast hJ) hD,?_⟩
  intro V hV z H m he
  let P := H.H ∘ phaseLine
  have hP : ContinuousOn P B := H.cont.comp phaseLine_cont.continuousOn hArg
  have hStep : ∀ a∈B,∀ b∈B,a≤b→b-a<δ→dist (P a) (P b)≤D*(1/2:ℝ)^(m/N) := by
    intro a ha b hb hab habδ
    obtain ⟨i,hi⟩ := hεprop (F a) (mem_image_of_mem F ha)
    have hArc : ∀ t∈Icc a b,orbitPoint d c (P t) m∈U i := by
      intro t ht
      have htb : t∈B := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
      have hdist : dist t a<δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)];linarith [ht.2]
      have hnear := hi (mem_ball.2 (hδP _ htb _ ha hdist))
      have hEq : orbitPoint d c (P t) m=F t := he _ (hArg htb)
      exact hEq.symm ▸ hnear
    have hPC : IsPreconnected (P '' Icc a b) := isPreconnected_Icc.image _
      (hP.mono (fun t ht=>⟨ha.1.trans ht.1,ht.2.trans hb.2⟩))
    have hsubP : P '' Icc a b⊆(fun w=>orbitPoint d c w m)⁻¹' U i := by
      rintro _ ⟨t,ht,rfl⟩;exact hArc t ht
    exact hshrink m i i.property (P a) (hArc a ⟨le_rfl,hab⟩) (P b)
      (hPC.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl,hab⟩) hsubP (mem_image_of_mem _ ⟨hab,le_rfl⟩))
  have hBdiam : ∀ a∈B,∀ b∈B,dist (P a) (P b)≤(J:ℝ)*D*(1/2:ℝ)^(m/N) := by
    intro a ha b hb
    have h := hchain (F:=P) (by positivity : 0≤D*(1/2:ℝ)^(m/N)) hStep a ha b hb
    simpa [mul_assoc] using h
  have hPV : P '' B=frontier V := by rw [show P '' B=H.H '' (phaseLine '' B) by rw [image_image];rfl,phaseLine_image,chart_frontier]
  have hbV : Bornology.IsBounded V := (isCompact_filledJuliaSet hd c).isBounded.subset hV.sub
  rw [←TauCeti.diam_frontier hbV]
  apply diam_le_of_forall_dist_le (by positivity)
  rw [←hPV]
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact hBdiam a ha b hb

/-- For a fixed finite iterate, only finitely many Fatou components
can map onto any prescribed nonempty target component. -/
theorem finite_component_preimages {d : ℕ} (hd : 2≤d) (c : ℂ) (m : ℕ) {W : Set ℂ}
    (hW : W.Nonempty) : {V | Comp (filledJuliaSet d c) V ∧ (criticalIter d c)^[m] '' V=W}.Finite := by
  obtain ⟨w,hw⟩ := hW
  have hFinite := GeneralMultibrot.PrimitiveMarkedContacts.actual_iterate_finite_fiber hd c m w
  apply (hFinite.image (fatouComponent d c)).subset
  intro V hV
  obtain ⟨z,hz,hze⟩ : w∈(criticalIter d c)^[m] '' V := hV.2.symm ▸ hw
  exact ⟨z,by simpa using hze,(hV.1.eq_comp hz).symm⟩

/-- All true Fatou components at a superattracting center have
vanishing diameters uniformly outside finitely many components.
There is no finite-level cutoff in the result. -/
theorem actual_center_fatou_null {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∀ ε>0,{V | Comp (filledJuliaSet d c) V ∧ ε<diam V}.Finite := by
  classical
  let F := criticalIter d c
  have hHave : ∀ j:Fin p,Nonempty (ClosedPhaseChart (fatouComponent d c (F^[j.val] 0)) (F^[j.val] 0)) :=
    fun j=>actual_center_all_phase_charts hd hc j.val j.isLt
  let P : ∀ j:Fin p,ClosedPhaseChart (fatouComponent d c (F^[j.val] 0)) (F^[j.val] 0) := fun j=>Classical.choice (hHave j)
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  obtain ⟨s,hs,R,hR,hcover,N,hN,D,hD,hshrink⟩ :=
    center_exponential_disk_components hd c hFin (fun j _=>hPO j)
  have hComp : ∀ j:Fin p,Comp (filledJuliaSet d c) (fatouComponent d c (F^[j.val] 0)) :=
    fun j=>⟨F^[j.val] 0,hPO j.val,rfl⟩
  choose A hA hBound using fun j:Fin p=>closed_chart_preimage_diam hd (hComp j) (P j) hD hcover hshrink
  obtain ⟨r,hr,hr1,hrpow⟩ := geometric_block_bound hN
  intro ε hε
  have hLarge : ∀ j:Fin p,∃ T : ℕ,∀ m≥T,A j*(1/2:ℝ)^(m/N)≤ε := by
    intro j
    have hlim : Tendsto (fun m : ℕ=>(2*A j)*r^m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (2*A j)
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨T,fun m hm=>?_⟩
    calc
      A j*(1/2:ℝ)^(m/N)≤A j*(2*r^m) := mul_le_mul_of_nonneg_left (hrpow m) (hA j).le
      _=(2*A j)*r^m := by ring
      _≤ε := (hT m hm).le
  choose T hT using hLarge
  let S := ⋃ j:Fin p,⋃ m∈Finset.range (T j),{V | Comp (filledJuliaSet d c) V∧F^[m] '' V=fatouComponent d c (F^[j.val] 0)}
  have hS : S.Finite := Set.finite_iUnion fun j=>(Finset.range (T j)).finite_toSet.biUnion fun m _=>
    finite_component_preimages hd c m (hComp j).nonempty
  apply hS.subset
  intro V hV
  obtain ⟨m,j,w,H,hEq,hMin,hmap⟩ := actual_first_entry_chart hd hc P hV.1
  have hB := hBound j hV.1 H m hmap
  have hm : m<T j := by
    by_contra! hn
    exact not_lt_of_ge (hB.trans (hT j m hn)) hV.2
  exact mem_iUnion.2 ⟨j,mem_iUnion₂.2 ⟨m,Finset.mem_range.2 hm,hV.1,hEq⟩⟩


end
end GeneralMultibrot.CenterFatouNull
