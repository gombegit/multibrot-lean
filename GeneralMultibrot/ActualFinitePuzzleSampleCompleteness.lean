/-
Every actual puzzle component containing a filled-set point off the
finite landed ray graph has an external sample phase in an angular
gap. No MLC or dynamical local connectivity assumption: a bounded
open planar component cannot have finite frontier, while the true
ray graph meets the filled Julia set only in finitely many endpoints.
-/
module
public import GeneralMultibrot.ActualFiniteCutCriticalItinerary
public import GeneralMultibrot.RepellingAccessLifts
public import GeneralMultibrot.ExternalRaySegmentShrink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RepellingRayGraph GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
set_option maxHeartbeats 2700000

/-- A nonempty bounded open planar set cannot have a finite frontier.
The complement of a finite set is connected, while the set would
be clopen inside that complement. -/
theorem nonempty_bounded_open_frontier_not_finite {U:Set ℂ}
    (hU:IsOpen U) (hB:Bornology.IsBounded U) (hN:U.Nonempty):¬(frontier U).Finite:=by
  intro hF
  have hC:IsConnected (frontier U)ᶜ:=hF.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex];exact Cardinal.one_lt_two)
  have hCov:(frontier U)ᶜ⊆U∪(closure U)ᶜ:=by
    intro z hz
    by_cases hzU:z∈U
    · exact Or.inl hzU
    · right
      intro hzCl
      apply hz
      rw [hU.frontier_eq]
      exact ⟨hzCl,hzU⟩
  have hDis:(frontier U)ᶜ∩(U∩(closure U)ᶜ)=∅:=by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨_,hz,hz'⟩
    exact hz' (subset_closure hz)
  obtain ⟨a,ha⟩:=hN
  have haF:a∉frontier U:=by rw [hU.frontier_eq];exact fun h=>h.2 ha
  rcases (isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected) U (closure U)ᶜ
      hU isClosed_closure.isOpen_compl hCov hDis with h|h
  · obtain ⟨R,hR⟩:=isBounded_iff_forall_norm_le.mp hB.closure
    let b:ℂ:=((max R 0+1:ℝ):ℂ)
    have hbn:R<‖b‖:=by
      dsimp [b]
      rw [norm_real,Real.norm_of_nonneg (by linarith [le_max_right R (0:ℝ)])]
      linarith [le_max_left R (0:ℝ)]
    have hb:b∉closure U:=fun h=>hbn.not_ge (hR _ h)
    have hbF:b∉frontier U:=fun h=>hb (frontier_subset_closure h)
    exact hb (subset_closure (h hbF))
  · exact (h haF) (subset_closure ha)

/-- An actual exterior point of positive Green height has its true
unit external direction and corresponding physical ray coordinate. -/
theorem exists_actual_ray_of_positive_green {d:ℕ} (hd:2≤d) {c w:ℂ}
    (hc:c∈multibrotSet d) (hG:0<greenPotential d c w):
    ∃s:ℂ,‖s‖=1∧rayPt (fun p=>globalChi d hd p.1 p.2) c s (greenPotential d c w)=w:=by
  obtain ⟨s,hs,he⟩:=exists_log_ray_of_green_pos hd (globalChart d hd) hc hG
  rw [logRay_real,Real.exp_log hG] at he
  exact ⟨s,hs,he⟩

/-- An actual filled Julia point off the canonical finite graph
belongs to a component represented by a true exterior sample at
fixed height one-half and a phase outside the selected rays. -/
theorem actual_canonical_puzzle_component_has_sample {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈RepellingInfinite d) {u:Fin k→ℂ}
    (hu:∀i,u i∈eventualPhaseSet d m n) {z:ℂ}
    (hzK:z∈filledJuliaSet d c)
    (hzOff:z∉canonicalGraph (fun p=>globalChi d hd p.1 p.2) u c):
    ∃s:ℂ,‖s‖=1∧(∀i,s≠u i)∧
      z∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s c:=by
  let C:=globalChart d hd
  let χ:=fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let N: Set ℂ:={c}
  have hN:N⊆RepellingInfinite d:=by simpa [N] using hc
  let a:N:=⟨c,rfl⟩
  obtain ⟨Y,hmove,hland,_,_⟩:=exists_actual_graph_motion hd C
    (isPreconnected_singleton (x:=c)) hN (fun i=>(hu i).1)
    (m:=fun _=>m) (n:=fun _=>n) (fun _=>hn) (fun i=>(hu i).2)
  let G:=range (fun x=>graphPoint χ u Y (a,x))
  have hGCanon:canonicalGraph χ u c=G:=canonicalGraph_eq hland a
  have hGc:IsClosed G:=(isCompact_range (hmove.comp (continuous_const.prodMk continuous_id))).isClosed
  have hOff:z∉G:=fun h=>hzOff (hGCanon.symm ▸ h)
  let V:=connectedComponentIn Gᶜ z
  have hzV:z∈V:=mem_connectedComponentIn hOff
  have hVp:IsPreconnected V:=isPreconnected_connectedComponentIn
  have hVo:IsOpen V:=hGc.isOpen_compl.connectedComponentIn
  have hVOff:V⊆Gᶜ:=connectedComponentIn_subset _ _
  have hGCont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hGLevel(w:ℂ)(hw:greenPotential d c w=1):w∈G:=by
    have hp:0<greenPotential d c w:=by rw [hw];norm_num
    obtain ⟨s,hs,he⟩:=exists_actual_ray_of_positive_green hd hc.1 hp
    rw [hw] at he
    exact ⟨Sum.inl ⟨s,by simpa [Metric.mem_sphere,dist_eq_norm] using hs⟩,he⟩
  have hz0:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hzK
  have hVLev(w:ℂ)(hw:w∈V):greenPotential d c w<1:=by
    by_contra! h
    obtain ⟨q,hq,hqG⟩:=hVp.intermediate_value hzV hw (f:=greenPotential d c) hGCont.continuousOn
      ⟨by rw [hz0];norm_num,h⟩
    exact (hVOff hq) (hGLevel q hqG)
  have hVb:Bornology.IsBounded V:=(ExternalRaySegmentShrink.compact_dynamical_green_sublevel hd c 1).isBounded.subset
    (fun w hw=>(hVLev w hw).le)
  have hGK:(G∩filledJuliaSet d c).Finite:=(finite_range (fun i:Fin k=>Y i a)).subset (by
    rintro w ⟨⟨x,rfl⟩,hw⟩
    have he:=graphPoint_green hd C hN (fun i=>(hu i).1) hland a x
    rw [greenPotential_zero_of_mem_filled hd hw] at he
    cases x with
    | inl v=>norm_num [labelHeight] at he
    | inr i'=>
      have ht:(i'.2:ℝ)=0:=he.symm
      exact ⟨i'.1,by simp [graphPoint,rayWithEnd,ht]⟩)
  obtain ⟨w,hwV,hwK⟩:∃w∈V,w∉filledJuliaSet d c:=by
    by_contra! h
    have hFrontG:frontier V⊆G:=by
      intro v hv
      rcases closure_comp hGc z (frontier_subset_closure hv) with hvV|hvG
      · rw [hVo.frontier_eq] at hv
        exact False.elim (hv.2 hvV)
      · exact hvG
    have hFrontK:frontier V⊆filledJuliaSet d c:=frontier_subset_closure.trans
      (closure_minimal h (isClosed_filledJuliaSet hd c))
    have hF:(frontier V).Finite:=hGK.subset (subset_inter hFrontG hFrontK)
    exact nonempty_bounded_open_frontier_not_finite hVo hVb ⟨z,hzV⟩ hF
  let t:=greenPotential d c w
  have ht:0<t:=greenPotential_pos_of_not_mem_filled hd hwK
  have ht1:t<1:=hVLev w hwV
  obtain ⟨s,hs,he⟩:=exists_actual_ray_of_positive_green hd hc.1 ht
  have hSu(i:Fin k):s≠u i:=by
    intro h
    have hwG:w∈G:=by
      refine ⟨Sum.inr (i,⟨t,⟨ht.le,ht1.le⟩⟩),?_⟩
      change rayWithEnd χ (u i) (Y i) (a,⟨t,⟨ht.le,ht1.le⟩⟩)=w
      rw [rayWithEnd,if_neg ht.ne',←h]
      exact he
    exact (hVOff hwV) hwG
  let J:=Icc (min t (1/2)) (max t (1/2))
  have hI0(v:ℝ)(hv:v∈J):0<v:=(lt_min ht (by norm_num)).trans_le hv.1
  have hI1(v:ℝ)(hv:v∈J):v<1:=hv.2.trans_lt (max_lt ht1 (by norm_num))
  have hRayCont:ContinuousOn (rayPt χ c s) J:=(continuousOn_ray hd C hc.1 hs).mono (fun v hv=>hI0 v hv)
  have hImg:IsPreconnected (rayPt χ c s '' J):=(convex_Icc _ _).isPreconnected.image _ hRayCont
  have hImgOff:rayPt χ c s '' J⊆Gᶜ:=by
    rintro q ⟨v,hv,rfl⟩ ⟨x,hx⟩
    change graphPoint χ u Y (a,x)=rayPt χ c s v at hx
    have hHt:=graphPoint_green hd C hN (fun i=>(hu i).1) hland a x
    change greenPotential d c (graphPoint χ u Y (a,x))=labelHeight x at hHt
    rw [hx,ray_green hd C hc.1 hs (hI0 v hv)] at hHt
    have hPos:0<labelHeight x:=hHt ▸ hI0 v hv
    have hX:=graphPoint_of_positive χ u Y a hPos
    rw [hX] at hx
    have hPh:=congrArg (fun y=>globalPhi d hd c y) hx
    have h1:globalPhi d hd c (rayPt χ c (labelPhase u x) (labelHeight x))=
        (Real.exp (labelHeight x):ℂ)*labelPhase u x:=
      ray_phi hd C hc.1 (norm_labelPhase (fun i=>(hu i).1) x) hPos
    have h2:globalPhi d hd c (rayPt χ c s v)=(Real.exp v:ℂ)*s:=ray_phi hd C hc.1 hs (hI0 v hv)
    rw [h1,h2,←hHt] at hPh
    have hh:=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hPh
    cases x with
    | inl x=>change v=1 at hHt;exact (hI1 v hv).ne hHt
    | inr x=>exact hSu x.1 hh.symm
  have hwImg:w∈rayPt χ c s '' J:=⟨t,⟨min_le_left _ _,le_max_left _ _⟩,he⟩
  have hsImg:rayPt χ c s (1/2)∈rayPt χ c s '' J:=⟨1/2,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩
  have hS:rayPt χ c s (1/2)∈connectedComponentIn Gᶜ w:=
    hImg.subset_connectedComponentIn hwImg hImgOff hsImg
  rw [←connectedComponentIn_eq hwV] at hS
  have hz: z∈connectedComponentIn Gᶜ (rayPt χ c s (1/2)):=by
    rw [←connectedComponentIn_eq hS]
    exact hzV
  refine ⟨s,hs,hSu,?_⟩
  unfold canonicalPiece
  rw [hGCanon]
  exact hz

end GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
