/-
Private general-degree Multibrot. A physical Jordan old-star cell
must have a genuine outer gate: its boundary cannot be trapped in a
finite union of disjoint full old stars. This uses only true landed
rays and Jordan topology, not a local-connectivity assumption.
-/
module
public import GeneralMultibrot.ActualGlobalGateExhaustion
public import GeneralMultibrot.ActualJordanCrosscutCells

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualJordanCrosscutCells GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualGlobalGateExhaustion GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualShiftedRayModel
noncomputable section
namespace GeneralMultibrot.ActualOldCellGateNonempty
set_option maxHeartbeats 2000000

/-- A preconnected set covered by two closed pieces that are disjoint
on that set lies in the piece meeting its marked witness. -/
theorem preconnected_choose_closed_piece {S U V:Set ℂ} (hS:IsPreconnected S)
    (hU:IsClosed U) (hV:IsClosed V) (hCov:S⊆U∪V)
    (hDis:∀z∈S,z∈U→z∉V) (hMeet:(S∩U).Nonempty) : S⊆U := by
  intro z hz
  by_contra hn
  obtain ⟨w,hwS,hwU⟩:=hMeet
  have hCov':S⊆Vᶜ∪Uᶜ:=by
    intro x hx
    by_cases h:x∈U
    · exact Or.inl (hDis x hx h)
    · exact Or.inr h
  obtain ⟨y,hyS,hyV,hyU⟩:=hS Vᶜ Uᶜ hV.isOpen_compl hU.isOpen_compl hCov' ⟨w,hwS,hDis w hwS hwU⟩ ⟨z,hz,hn⟩
  exact (hCov hyS).elim hyU hyV

/-- A Jordan curve cannot support a continuous injective real-valued
function: both opposite boundary arcs attain a common intermediate
value distinct from their two shared endpoints. -/
theorem jordan_no_real_injection {C:Set ℂ} (hC:TauCeti.IsJordanCurve C)
    {g:ℂ→ℝ} (hg:Continuous g) (hi:InjOn g C) : False := by
  obtain ⟨p,hp,q,hq,hpq⟩:=not_subsingleton_iff.mp hC.not_subsingleton
  obtain ⟨α,β,hα,hβ,hCov,hInt⟩:=jordan_boundary_two_arcs hC hp hq hpq
  have hNe:g p≠g q:=fun h=>hpq (hi hp hq h)
  let s:ℝ:=(g p+g q)/2
  have hS:s∈uIcc (g p) (g q):=by
    rcases le_total (g p) (g q) with h|h
    · rw [uIcc_of_le h];constructor <;> dsimp [s] <;> linarith
    · rw [uIcc_of_ge h];constructor <;> dsimp [s] <;> linarith
  have hsa:s∈range (g∘α):=(isPreconnected_range (hg.comp α.continuous)).ordConnected.uIcc_subset
    ⟨0,congrArg g α.source⟩ ⟨1,congrArg g α.target⟩ hS
  have hsb:s∈range (g∘β):=(isPreconnected_range (hg.comp β.continuous)).ordConnected.uIcc_subset
    ⟨1,congrArg g β.target⟩ ⟨0,congrArg g β.source⟩ hS
  obtain ⟨u,hu⟩:=hsa
  obtain ⟨v,hv⟩:=hsb
  have huC:α u∈C:=by rw [←hCov];exact Or.inl (mem_range_self _)
  have hvC:β v∈C:=by rw [←hCov];exact Or.inr (mem_range_self _)
  have he:α u=β v:=hi huC hvC (hu.trans hv.symm)
  have hX:α u∈range α∩range β:=⟨mem_range_self _,⟨v,he.symm⟩⟩
  rw [hInt,mem_insert_iff,mem_singleton_iff] at hX
  change g (α u)=s at hu
  rcases hX with e|e
  · rw [e] at hu;exact hNe (by dsimp [s] at hu;linarith)
  · rw [e] at hu;exact hNe (by dsimp [s] at hu;linarith)

/-- Distinct actual ray arms with one common landing have no other
point in their intersection. -/
theorem rays_at_same_vertex_only_meet_at_mark {d:ℕ} (hd:2≤d) {c b u v:ℂ}
    (hc:c∈multibrotSet d) (hu:u∈phases d hd c b) (hv:v∈phases d hd c b)
    (hNe:u≠v) : closedRay (chi d hd) c u b∩closedRay (chi d hd) c v b⊆{b} := by
  rintro z ⟨hz,hw⟩
  rcases hz with hz|⟨s,hs,rfl⟩
  · exact hz
  rcases hw with hw|⟨t,ht,he⟩
  · exact hw
  have hG:=congrArg (greenPotential d c) he
  rw [ray_green hd (globalChart d hd) hc hv.1 ht,ray_green hd (globalChart d hd) hc hu.1 hs] at hG
  subst t
  have hΦ:=congrArg (globalPhi d hd c) he
  rw [ray_phi hd (globalChart d hd) hc hv.1 hs,ray_phi hd (globalChart d hd) hc hu.1 hs] at hΦ
  exact (hNe (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos s).ne') hΦ).symm).elim

/-- The Green height is genuinely one-to-one on a single completed
physical ray, including its actual landing mark. -/
theorem green_injOn_completed_ray {d:ℕ} (hd:2≤d) {c b u:ℂ}
    (hc:c∈multibrotSet d) (hu:u∈phases d hd c b) :
    InjOn (greenPotential d c) (closedRay (chi d hd) c u b) := by
  have hb:greenPotential d c b=0:=greenPotential_zero_of_mem_filled hd
    ((isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2))
  intro x hx y hy he
  rcases hx with hx|⟨s,hs,rfl⟩ <;> rcases hy with hy|⟨t,ht,rfl⟩
  · exact hx.trans hy.symm
  · rw [hx,hb,ray_green hd (globalChart d hd) hc hu.1 ht] at he
    exact (ht.ne' he.symm).elim
  · rw [hy,hb,ray_green hd (globalChart d hd) hc hu.1 hs] at he
    exact (hs.ne' he).elim
  · rw [ray_green hd (globalChart d hd) hc hu.1 hs,ray_green hd (globalChart d hd) hc hu.1 ht] at he
    rw [he]

/-- No true Jordan curve is contained in an actual finite old star. -/
theorem jordan_not_subset_single_old_star {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hFin:(phases d hd c b).Finite)
    {C:Set ℂ} (hC:TauCeti.IsJordanCurve C) (hSub:C⊆star d hd c b) : False := by
  let D:=C\{b}
  have hD:IsPreconnected D:=(hC.isPathConnected_sdiff_singleton b).isConnected.isPreconnected
  obtain ⟨p,hp,q,hq,hpq⟩:=not_subsingleton_iff.mp hC.not_subsingleton
  have hDn:D.Nonempty:=by
    by_cases h:p=b
    · exact ⟨q,hq,fun e=>hpq (h.trans e.symm)⟩
    · exact ⟨p,hp,h⟩
  obtain ⟨z,hz⟩:=hDn
  obtain ⟨u,hu,hzR⟩:=mem_iUnion₂.1 (hSub hz.1)
  let U:=closedRay (chi d hd) c u b
  let V:=⋃ v∈(phases d hd c b)\{u},closedRay (chi d hd) c v b
  have hU:IsClosed U:=isClosed_closedRay hd (globalChart d hd) hc hu.1 hu.2
  have hV:IsClosed V:=(hFin.subset sdiff_subset).isClosed_biUnion fun v hv=>
    isClosed_closedRay hd (globalChart d hd) hc hv.1.1 hv.1.2
  have hCov:D⊆U∪V:=by
    intro w hw
    obtain ⟨v,hv,hR⟩:=mem_iUnion₂.1 (hSub hw.1)
    by_cases e:v=u
    · left;change w∈closedRay (chi d hd) c u b;rw [←e];exact hR
    · exact Or.inr (mem_iUnion₂.2 ⟨v,⟨hv,e⟩,hR⟩)
  have hDis:∀w∈D,w∈U→w∉V:=by
    intro w hw hwU hwV
    obtain ⟨v,hv,hR⟩:=mem_iUnion₂.1 hwV
    exact hw.2 (rays_at_same_vertex_only_meet_at_mark hd hc hu hv.1 (fun e=>hv.2 e.symm) ⟨hwU,hR⟩)
  have hDsub:D⊆U:=preconnected_choose_closed_piece hD hU hV hCov hDis ⟨z,hz,hzR⟩
  have hCsub:C⊆U:=by
    intro w hw
    by_cases e:w=b
    · exact Or.inl e
    · exact hDsub ⟨hw,e⟩
  exact jordan_no_real_injection hC ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
    ((green_injOn_completed_ray hd hc hu).mono hCsub)

/-- A Jordan boundary cannot lie in the actual finite disjoint old
star system. It would have to be in a single one of the stars. -/
theorem jordan_not_subset_old_cuts {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:X.Finite) (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {C:Set ℂ} (hC:TauCeti.IsJordanCurve C) (hSub:C⊆oldCuts d hd c X) : False := by
  obtain ⟨z,hz⟩:=hC.nonempty
  obtain ⟨b,hb,hbz⟩:=mem_iUnion₂.1 (hSub hz)
  let U:=star d hd c b
  let V:=oldCuts d hd c (X\{b})
  obtain ⟨p,hp,hμ⟩:=hOld b hb
  have hFin: (phases d hd c b).Finite:=(full_phases_finite_nonempty hd hc hp hμ).1
  have hU:IsClosed U:=star_isClosed hd hc hFin
  have hV:IsClosed V:=oldCuts_isClosed hd hc (hX.subset sdiff_subset) (fun x hx=>hOld x hx.1)
  have hCov:C⊆U∪V:=by
    intro w hw
    obtain ⟨x,hx,hR⟩:=mem_iUnion₂.1 (hSub hw)
    by_cases e:x=b
    · left;change w∈star d hd c b;rw [←e];exact hR
    · exact Or.inr (mem_iUnion₂.2 ⟨x,⟨hx,e⟩,hR⟩)
  have hDis:∀w∈C,w∈U→w∉V:=by
    intro w hw hwU hwV
    obtain ⟨x,hx,hR⟩:=mem_iUnion₂.1 hwV
    exact disjoint_left.1 (star_disjoint hd hc (show b≠x from fun e=>hx.2 e.symm)) hwU hR
  exact jordan_not_subset_single_old_star hd hc hFin hC
    (preconnected_choose_closed_piece hC.isConnected.isPreconnected hU hV hCov hDis ⟨z,hz,hbz⟩)

/-- Every actual physical Jordan old-star cell contains an exterior
point of positive Green height. Otherwise its whole Jordan frontier
would have Green height zero and therefore lie entirely in old cuts. -/
theorem actual_jordan_old_cell_has_exterior {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (hJ:TauCeti.IsJordanDomain (cell d hd c X H a)) :
    ∃z∈cell d hd c X H a,0<greenPotential d c z := by
  let Ω:=cell d hd c X H a
  by_contra! h
  have hGc:Continuous (fun z=>greenPotential d c z):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hZero:Ω⊆{z|greenPotential d c z≤0}:=h
  have hCl:closure Ω⊆{z|greenPotential d c z≤0}:=closure_minimal hZero (isClosed_le hGc continuous_const)
  have hCuts:frontier Ω⊆truncatedCuts d hd c X H:=by
    intro z hz
    have hC:=(truncatedCuts_closed_connected hd hc hX hOld hH).1
    exact (CutTopology.closure_comp hC a hz.1).resolve_left
      (fun e=>hz.2 (hJ.isOpen.interior_eq.symm ▸ e))
  have hStar:frontier Ω⊆oldCuts d hd c X:=by
    intro z hz
    exact (hCuts hz).resolve_right (fun e=>not_le_of_gt hH ((show H≤greenPotential d c z from e).trans (hCl hz.1)))
  exact jordan_not_subset_old_cuts hd hc hX hOld hJ.isJordanCurve_frontier hStar

/-- In the nontrivial old-portrait situation, the canonical gate family
of each genuine Jordan old cell is nonempty. No hidden component lacks
its external gate. -/
theorem actual_jordan_old_cell_has_gate {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hTwo:∃ x y:ℝ,x∈oldAngles hd c X∧y∈oldAngles hd c X∧phaseAngle x≠phaseAngle y)
    {H:ℝ} (hH:0<H) (hJ:TauCeti.IsJordanDomain (cell d hd c X H a)) :
    (gatePairs hd c X (cell d hd c X H a) H).Nonempty := by
  obtain ⟨z,hz,hPos⟩:=actual_jordan_old_cell_has_exterior hd hc hX hOld hH hJ
  obtain ⟨g,hg⟩:=actual_exterior_point_in_global_gate hd hc hX hOld hTwo hH hz hPos
  exact ⟨g.1,g.2⟩

end GeneralMultibrot.ActualOldCellGateNonempty
