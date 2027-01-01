/-
Actual shifted ray chart over an arbitrary (including escaping)
parameter, with every height strictly above the critical potential.
The model uses only the genuine global Böttcher homeomorphism.
-/
module
public import GeneralMultibrot.ActualShiftedRayModel

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ActualShiftedRayModel

namespace GeneralMultibrot.ActualEscapingShiftedRayModel
set_option maxHeartbeats 1500000

theorem strip_round_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {q : ℝ×ℝ} (hq : greenPotential d c 0<q.1) :
    (c,stripExp q)∈dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖stripExp q‖
  rw [stripExp_norm,Real.exp_lt_exp]
  exact hq

theorem physicalStrip_domain_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {q : ℝ×ℝ} (hq : greenPotential d c 0<q.1) :
    (c,physicalStrip hd c q)∈dynamicalDomain d := by
  change (c,globalChi d hd c (stripExp q))∈dynamicalDomain d
  exact (globalChart d hd).chi_maps (c,stripExp q) (strip_round_any hd c hq)

theorem physicalStrip_phi_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {q : ℝ×ℝ} (hq : greenPotential d c 0<q.1) :
    globalPhi d hd c (physicalStrip hd c q)=stripExp q := by
  change globalPhi d hd c (globalChi d hd c (stripExp q))=stripExp q
  exact (globalChart d hd).phi_chi (c,stripExp q) (strip_round_any hd c hq)

theorem physicalStrip_green_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {q : ℝ×ℝ} (hq : greenPotential d c 0<q.1) :
    greenPotential d c (physicalStrip hd c q)=q.1 := by
  have h := (globalChart d hd).phi_norm (c,physicalStrip hd c q) (physicalStrip_domain_any hd c hq)
  change ‖globalPhi d hd c (physicalStrip hd c q)‖=Real.exp (greenPotential d c (physicalStrip hd c q)) at h
  rw [physicalStrip_phi_any hd c hq,stripExp_norm,Real.exp_eq_exp] at h
  exact h.symm

theorem physicalStrip_fibers_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {q q' : ℝ×ℝ} (hq : greenPotential d c 0<q.1) (hq' : greenPotential d c 0<q'.1) :
    physicalStrip hd c q=physicalStrip hd c q' ↔ q.1=q'.1 ∧ ∃ j : ℤ,q'.2=q.2+j := by
  constructor
  · intro h
    have e := congrArg (globalPhi d hd c) h
    rw [physicalStrip_phi_any hd c hq,physicalStrip_phi_any hd c hq'] at e
    exact (stripExp_fibers q.2 q'.2 q.1 q'.1).mp e
  · intro h
    exact congrArg (globalChi d hd c) ((stripExp_fibers q.2 q'.2 q.1 q'.1).mpr h)

theorem continuousOn_physicalStrip_any {d : ℕ} (hd : 2≤d) (c : ℂ) :
    ContinuousOn (physicalStrip hd c) {q : ℝ×ℝ | greenPotential d c 0<q.1} :=
  (globalChart d hd).chi_cont.comp (continuous_const.prodMk continuous_stripExp).continuousOn
    (fun q hq=>strip_round_any hd c hq)

theorem stripExp_open_image {O : Set (ℝ×ℝ)} (hO : IsOpen O)
    (hPos : O⊆{q : ℝ×ℝ | 0<q.1}) : IsOpen (stripExp '' O) := by
  let V : Set {q : ℝ×ℝ // 0<q.1} := Subtype.val ⁻¹' O
  have hV : IsOpen V := hO.preimage continuous_subtype_val
  have hOut : IsOpen roundExterior := isOpen_lt continuous_const continuous_norm
  have h := hOut.isOpenMap_subtype_val _ (positive_strip_round_cover.isOpenMap V hV)
  convert h using 1
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,⟨⟨q,hPos hq⟩,hq,rfl⟩,rfl⟩
  · rintro ⟨w,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q.val,hq,rfl⟩

theorem physicalStrip_open_image_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {O : Set (ℝ×ℝ)} (hO : IsOpen O)
    (hPos : O⊆{q : ℝ×ℝ | greenPotential d c 0<q.1}) :
    IsOpen (physicalStrip hd c '' O) := by
  let D := {w : ℂ | Real.exp (greenPotential d c 0)<‖w‖}
  let U : Set D := Subtype.val ⁻¹' (stripExp '' O)
  have hP : O⊆{q : ℝ×ℝ | 0<q.1} := fun q hq=>
    (greenPotential_nonneg d hd c 0).trans_lt (hPos hq)
  have hU : IsOpen U := (stripExp_open_image hO hP).preimage continuous_subtype_val
  let e := (globalDynamicalHomeomorph d hd c).symm
  have hE := e.isOpenMap _ hU
  have hg : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hO' : IsOpen {z : ℂ | greenPotential d c 0<greenPotential d c z} :=
    isOpen_lt continuous_const hg
  have hI := hO'.isOpenMap_subtype_val _ hE
  convert hI using 1
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    let w : D := ⟨stripExp q,strip_round_any hd c (hPos hq)⟩
    exact ⟨e w,⟨w,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨q,hq,he⟩ := hw
    refine ⟨q,hq,?_⟩
    change globalChi d hd c (stripExp q)=globalChi d hd c w.val
    rw [he]

/-- Every genuine positive slice strictly above the critical potential is a
full exterior angular ray model, whether c lies inside M or not. -/
theorem actual_shifted_rayModel_any {d : ℕ} (hd : 2≤d) (c : ℂ)
    {δ : ℝ} (hδ : greenPotential d c 0<δ) :
    RayModel (shiftedRay hd c δ) (greenSublevel d c δ) := by
  let r := shiftedRay hd c δ
  have hδPos (t : ℝ) (ht : 0≤t) : greenPotential d c 0<δ+t := by linarith
  let e : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) :=
    ((Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.addLeft δ).prodCongr (Homeomorph.refl ℝ)))
  have hE (q : ℝ×ℝ) : e q=(δ+q.2,q.1) := rfl
  refine ⟨(continuousOn_physicalStrip_any hd c).comp e.continuous.continuousOn (fun q hq => ?_),
    ?_,?_,?_,?_,?_⟩
  · change greenPotential d c 0<(e q).1
    rw [hE]; exact hδPos _ hq.2
  · intro O hO hOp
    have hEO : e '' O ⊆ {q : ℝ×ℝ | greenPotential d c 0<q.1} := by
      rintro _ ⟨q,hq,rfl⟩
      change greenPotential d c 0<(e q).1
      rw [hE]; exact hδPos _ (hO hq).2.le
    have hOpen := physicalStrip_open_image_any hd c (e.isOpenMap _ hOp) hEO
    rw [image_image] at hOpen
    exact hOpen
  · intro θ θ' t t' ht ht'
    have h := physicalStrip_fibers_any hd c (q:=(δ+t,θ)) (q':=(δ+t',θ'))
      (hδPos _ ht.le) (hδPos _ ht'.le)
    change r θ t=r θ' t' ↔ t=t' ∧ ∃ n : ℤ,θ'=θ+n
    rw [show (r θ t=r θ' t')=(physicalStrip hd c (δ+t,θ)=physicalStrip hd c (δ+t',θ')) from rfl,h]
    simp only [add_right_inj]
  · intro R
    have hg : Continuous (fun z : ℂ => greenPotential d c z) :=
      (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (max 0 R)).image hg).isBounded.exists_norm_le
    refine ⟨max 0 B,fun θ t ht => ?_⟩
    by_contra! hle
    have ht0 : 0<t := (le_max_left 0 B).trans_lt ht
    have hz : r θ t∈closedBall (0:ℂ) (max 0 R) := mem_closedBall_zero_iff.mpr (hle.trans (le_max_right _ _))
    have h := hB _ ⟨r θ t,hz,rfl⟩
    change ‖greenPotential d c (physicalStrip hd c (δ+t,θ))‖ ≤ B at h
    rw [physicalStrip_green_any hd c (hδPos _ ht0.le),Real.norm_eq_abs,abs_of_pos
      ((greenPotential_nonneg d hd c 0).trans_lt (hδPos _ ht0.le))] at h
    linarith [le_max_right (0:ℝ) B,greenPotential_nonneg d hd c 0]
  · intro θ t ht hmem
    change greenPotential d c (physicalStrip hd c (δ+t,θ))≤δ at hmem
    rw [physicalStrip_green_any hd c (hδPos _ ht.le)] at hmem
    linarith
  · intro θ
    change greenPotential d c (physicalStrip hd c (δ+0,θ))≤δ
    rw [physicalStrip_green_any hd c (hδPos 0 le_rfl)]
    simp

end GeneralMultibrot.ActualEscapingShiftedRayModel
