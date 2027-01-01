/-
A genuine angular ray model for an arbitrary positive Green equipotential
in the actual Multibrot dynamics. Shifting by positive potential makes
all boundary angles honest exterior points, avoiding any assumption of
global Julia boundary landing or local connectivity.
-/
module
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.PlanarTopologyFacts

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation

namespace GeneralMultibrot.ActualShiftedRayModel
set_option maxHeartbeats 1500000

noncomputable def actualExteriorHomeo {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d) :
    ↥roundExterior ≃ₜ {z : ℂ // 0<greenPotential d c z} where
  toFun w := ⟨globalChi d hd c w,by
    have h : (c,(w:ℂ))∈dynamicalRound d := by
      change Real.exp (greenPotential d c 0)<‖(w:ℂ)‖
      rw [greenPotential_zero_of_mem hd hc,Real.exp_zero]; exact w.2
    have hh := (globalChart d hd).chi_maps (c,(w:ℂ)) h
    change greenPotential d c 0 < greenPotential d c (globalChi d hd c w) at hh
    rw [greenPotential_zero_of_mem hd hc] at hh; exact hh⟩
  invFun z := ⟨globalPhi d hd c z,by
    have h : (c,(z:ℂ))∈dynamicalDomain d := by
      change greenPotential d c 0 < greenPotential d c z
      rw [greenPotential_zero_of_mem hd hc]; exact z.2
    have hz : ‖globalPhi d hd c z‖=Real.exp (greenPotential d c z) :=
      (globalChart d hd).phi_norm (c,(z:ℂ)) h
    change 1<‖globalPhi d hd c z‖
    rw [hz]; exact Real.one_lt_exp_iff.mpr z.2⟩
  left_inv w := Subtype.ext (by
    apply (globalChart d hd).phi_chi (c,(w:ℂ))
    change Real.exp (greenPotential d c 0)<‖(w:ℂ)‖
    rw [greenPotential_zero_of_mem hd hc,Real.exp_zero]; exact w.2)
  right_inv z := Subtype.ext (by
    apply (globalChart d hd).chi_phi (c,(z:ℂ))
    change greenPotential d c 0 < greenPotential d c z
    rw [greenPotential_zero_of_mem hd hc]; exact z.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (globalChart d hd).chi_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun w => by change Real.exp (greenPotential d c 0)<‖(w:ℂ)‖
                   rw [greenPotential_zero_of_mem hd hc,Real.exp_zero]; exact w.2)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (globalChart d hd).phi_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun z => by change greenPotential d c 0 < greenPotential d c z
                   rw [greenPotential_zero_of_mem hd hc]; exact z.2)

theorem actual_physicalStrip_cover {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d) :
    IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨physicalStrip hd c q.val,by rw [physicalStrip_green hd hc q.2]; exact q.2⟩ :
        {z : ℂ // 0<greenPotential d c z})) :=
  by
    convert positive_strip_round_cover.homeomorph_comp (actualExteriorHomeo hd hc) using 1
    funext q; apply Subtype.ext; rfl

theorem physicalStrip_open_image {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {O : Set (ℝ×ℝ)} (hO : IsOpen O) (hPos : O⊆{q : ℝ×ℝ | 0<q.1}) :
    IsOpen (physicalStrip hd c '' O) := by
  let U : Set {q : ℝ×ℝ // 0<q.1} := Subtype.val ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_subtype_val
  have hCov := actual_physicalStrip_cover hd hc
  have hg : Continuous (fun z : ℂ => greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hS : IsOpen {z : ℂ | 0<greenPotential d c z} := isOpen_lt continuous_const hg
  have hImg := hS.isOpenMap_subtype_val _ (hCov.isOpenMap _ hU)
  convert hImg using 1
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨physicalStrip hd c q,by
      change 0<greenPotential d c (physicalStrip hd c q)
      rw [physicalStrip_green hd hc (hPos hq)]; exact hPos hq⟩,
      ⟨⟨q,hPos hq⟩,hq,rfl⟩,rfl⟩
  · rintro ⟨w,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q.val,hq,rfl⟩

noncomputable def shiftedRay {d : ℕ} (hd : 2≤d) (c : ℂ) (δ θ t : ℝ) : ℂ :=
  physicalStrip hd c (δ+t,θ)

def greenSublevel (d : ℕ) (c : ℂ) (δ : ℝ) : Set ℂ :=
  {z | greenPotential d c z ≤ δ}

/-- Genuine positive-height shifted ray model realizing the full boundary
    angle family on an actual equipotential, not on the Julia set itself. -/
theorem actual_shifted_rayModel {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {δ : ℝ} (hδ : 0<δ) : RayModel (shiftedRay hd c δ) (greenSublevel d c δ) := by
  let r := shiftedRay hd c δ
  have hδPos (t : ℝ) (ht : 0≤t) : 0<δ+t := by linarith
  let e : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) :=
    ((Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.addLeft δ).prodCongr (Homeomorph.refl ℝ)))
  have hE (q : ℝ×ℝ) : e q=(δ+q.2,q.1) := rfl
  refine ⟨(continuousOn_physicalStrip hd hc).comp e.continuous.continuousOn (fun q hq => ?_),
    ?_,?_,?_,?_,?_⟩
  · change 0<(e q).1
    rw [hE]; exact hδPos _ hq.2
  · intro O hO hOp
    have hEO : e '' O ⊆ {q : ℝ×ℝ | 0<q.1} := by
      rintro _ ⟨q,hq,rfl⟩
      change 0<(e q).1
      rw [hE]; exact hδPos _ (hO hq).2.le
    have hOpen := physicalStrip_open_image hd hc (e.isOpenMap _ hOp) hEO
    rw [image_image] at hOpen
    exact hOpen
  · intro θ θ' t t' ht ht'
    have h := physicalStrip_fibers hd hc (q:=(δ+t,θ)) (q':=(δ+t',θ'))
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
    rw [physicalStrip_green hd hc (hδPos _ ht0.le),Real.norm_eq_abs,abs_of_pos (hδPos _ ht0.le)] at h
    linarith [le_max_right (0:ℝ) B]
  · intro θ t ht hmem
    change greenPotential d c (physicalStrip hd c (δ+t,θ))≤δ at hmem
    rw [physicalStrip_green hd hc (hδPos _ ht.le)] at hmem
    linarith
  · intro θ
    change greenPotential d c (physicalStrip hd c (δ+0,θ))≤δ
    rw [physicalStrip_green hd hc (hδPos 0 le_rfl)]
    simp

end GeneralMultibrot.ActualShiftedRayModel
