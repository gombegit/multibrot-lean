module

public import GeneralMultibrot.ActualShiftedRayModel
public import GeneralMultibrot.ParameterRaysCore

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.ParameterRaysCore

namespace GeneralMultibrot.ActualParameterShiftedModel

set_option maxHeartbeats 1500000

noncomputable def scaledPotential (d : ℕ) (c : ℂ) : ℝ := (d:ℝ)*greenPotential d c 0

theorem continuous_scaledPotential {d : ℕ} (hd : 2≤d) : Continuous (scaledPotential d) :=
  continuous_const.mul (continuous_parameterPotential d hd)

noncomputable def parameterStrip {d : ℕ} (E : ExteriorData d) (q : ℝ×ℝ) : ℂ :=
  E.chart.symm (stripExp q)

theorem parameterStrip_target {d : ℕ} (E : ExteriorData d) {q : ℝ×ℝ} (hq : 0<q.1) :
    stripExp q∈E.chart.target := by
  rw [E.target_eq]
  change 1<‖stripExp q‖
  rw [stripExp_norm]
  exact Real.one_lt_exp_iff.2 hq

theorem parameterStrip_phi {d : ℕ} (E : ExteriorData d) {q : ℝ×ℝ} (hq : 0<q.1) :
    E.chart (parameterStrip E q)=stripExp q :=
  E.chart.right_inv (parameterStrip_target E hq)

theorem parameterStrip_potential {d : ℕ} (E : ExteriorData d) {q : ℝ×ℝ} (hq : 0<q.1) :
    scaledPotential d (parameterStrip E q)=q.1 := by
  have hsrc := E.chart.map_target (parameterStrip_target E hq)
  rw [E.source_eq] at hsrc
  have h := E.modulus_eq _ hsrc
  change ‖E.chart (parameterStrip E q)‖ = Real.exp (scaledPotential d (parameterStrip E q)) at h
  rw [parameterStrip_phi E hq,stripExp_norm,Real.exp_eq_exp] at h
  exact h.symm

theorem continuousOn_parameterStrip {d : ℕ} (E : ExteriorData d) :
    ContinuousOn (parameterStrip E) {q : ℝ×ℝ | 0<q.1} :=
  E.chart.symm.continuousOn.comp continuous_stripExp.continuousOn (fun q hq=>parameterStrip_target E hq)

theorem parameterStrip_fibers {d : ℕ} (E : ExteriorData d) {q q' : ℝ×ℝ}
    (hq : 0<q.1) (hq' : 0<q'.1) :
    parameterStrip E q=parameterStrip E q' ↔ q.1=q'.1 ∧ ∃ j : ℤ,q'.2=q.2+j := by
  constructor
  · intro h
    have he := congrArg E.chart h
    rw [parameterStrip_phi E hq,parameterStrip_phi E hq'] at he
    exact (stripExp_fibers q.2 q'.2 q.1 q'.1).1 he
  · intro h
    exact congrArg E.chart.symm ((stripExp_fibers q.2 q'.2 q.1 q'.1).2 h)

theorem scaled_positive_eq_exterior {d : ℕ} (hd : 2≤d) (E : ExteriorData d) :
    {z : ℂ | 0<scaledPotential d z}=(multibrotSet d)ᶜ := by
  ext c; constructor
  · intro h hc
    change 0<(d:ℝ)*greenPotential d c 0 at h
    rw [greenPotential_zero_of_mem hd hc,mul_zero] at h
    exact (lt_irrefl _ h)
  · intro h
    have hc : c∈E.chart.source := by rwa [E.source_eq]
    have ht := E.chart.map_source hc
    rw [E.target_eq] at ht
    change 1<‖E.chart c‖ at ht
    rw [E.modulus_eq c h] at ht
    exact Real.one_lt_exp_iff.1 ht

noncomputable def parameterExteriorHomeo {d : ℕ} (hd : 2≤d) (E : ExteriorData d) :
    ↥roundExterior ≃ₜ {z : ℂ // 0<scaledPotential d z} :=
  (Homeomorph.setCongr (show roundExterior=E.chart.target from E.target_eq.symm)).trans
    (E.chart.toHomeomorphSourceTarget.symm.trans
     (Homeomorph.setCongr (E.source_eq.trans (scaled_positive_eq_exterior hd E).symm)))

theorem actual_parameterStrip_cover {d : ℕ} (hd : 2≤d) (E : ExteriorData d) :
    IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨parameterStrip E q.val,by rw [parameterStrip_potential E q.2]; exact q.2⟩ :
        {z : ℂ // 0<scaledPotential d z})) := by
  convert positive_strip_round_cover.homeomorph_comp (parameterExteriorHomeo hd E) using 1
  funext q; apply Subtype.ext; rfl

theorem parameterStrip_open_image {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {O : Set (ℝ×ℝ)} (hO : IsOpen O) (hPos : O⊆{q : ℝ×ℝ | 0<q.1}) :
    IsOpen (parameterStrip E '' O) := by
  let U : Set {q : ℝ×ℝ // 0<q.1} := Subtype.val ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_subtype_val
  have hCov := actual_parameterStrip_cover hd E
  have hS : IsOpen {z : ℂ | 0<scaledPotential d z} := isOpen_lt continuous_const (continuous_scaledPotential hd)
  have hImg := hS.isOpenMap_subtype_val _ (hCov.isOpenMap _ hU)
  convert hImg using 1
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨parameterStrip E q,by
      change 0<scaledPotential d (parameterStrip E q)
      rw [parameterStrip_potential E (hPos hq)]; exact hPos hq⟩,
      ⟨⟨q,hPos hq⟩,hq,rfl⟩,rfl⟩
  · rintro ⟨w,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q.val,hq,rfl⟩

noncomputable def shiftedParameterRay {d : ℕ} (E : ExteriorData d) (δ θ t : ℝ) : ℂ :=
  parameterStrip E (δ+t,θ)

def parameterSublevel (d : ℕ) (δ : ℝ) : Set ℂ := {z | scaledPotential d z≤δ}

/-- Actual parameter-plane positive-height shifted ray model. The
underlying chart is the genuine degree-d normalized Böttcher chart;
no global MLC or boundary extension is used. -/
theorem actual_shifted_parameter_model {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {δ : ℝ} (hδ : 0<δ) :
    RayModel (shiftedParameterRay E δ) (parameterSublevel d δ) := by
  let r := shiftedParameterRay E δ
  have hδPos (t : ℝ) (ht : 0≤t) : 0<δ+t := by linarith
  let e : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) :=
    ((Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.addLeft δ).prodCongr (Homeomorph.refl ℝ)))
  have hE (q : ℝ×ℝ) : e q=(δ+q.2,q.1) := rfl
  refine ⟨(continuousOn_parameterStrip E).comp e.continuous.continuousOn (fun q hq => ?_),
    ?_,?_,?_,?_,?_⟩
  · change 0<(e q).1
    rw [hE]; exact hδPos _ hq.2
  · intro O hO hOp
    have hEO : e '' O⊆{q : ℝ×ℝ | 0<q.1} := by
      rintro _ ⟨q,hq,rfl⟩
      change 0<(e q).1
      rw [hE]; exact hδPos _ (hO hq).2.le
    have hOpen := parameterStrip_open_image hd E (e.isOpenMap _ hOp) hEO
    rw [image_image] at hOpen
    exact hOpen
  · intro θ θ' t t' ht ht'
    have h := parameterStrip_fibers E (q:=(δ+t,θ)) (q':=(δ+t',θ'))
      (hδPos _ ht.le) (hδPos _ ht'.le)
    change r θ t=r θ' t' ↔ t=t' ∧ ∃ n : ℤ,θ'=θ+n
    rw [show (r θ t=r θ' t')=(parameterStrip E (δ+t,θ)=parameterStrip E (δ+t',θ')) from rfl,h]
    simp only [add_right_inj]
  · intro R
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (max 0 R)).image (continuous_scaledPotential hd)).isBounded.exists_norm_le
    refine ⟨max 0 B,fun θ t ht => ?_⟩
    by_contra! hle
    have ht0 : 0<t := (le_max_left 0 B).trans_lt ht
    have hz : r θ t∈closedBall (0:ℂ) (max 0 R) := mem_closedBall_zero_iff.mpr (hle.trans (le_max_right _ _))
    have h := hB _ ⟨r θ t,hz,rfl⟩
    change ‖scaledPotential d (parameterStrip E (δ+t,θ))‖≤B at h
    rw [parameterStrip_potential E (hδPos _ ht0.le),Real.norm_eq_abs,abs_of_pos (hδPos _ ht0.le)] at h
    linarith [le_max_right (0:ℝ) B]
  · intro θ t ht hmem
    change scaledPotential d (parameterStrip E (δ+t,θ))≤δ at hmem
    rw [parameterStrip_potential E (hδPos _ ht.le)] at hmem
    linarith
  · intro θ
    change scaledPotential d (parameterStrip E (δ+0,θ))≤δ
    rw [parameterStrip_potential E (hδPos 0 le_rfl)]
    simp

end GeneralMultibrot.ActualParameterShiftedModel
