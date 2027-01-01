/- Genuine coherent inverse step for the original center polynomial
and the corrected physical map. From one actual adjacent marked
homotopy, lift the very same homotopy through the d-fold covering
and obtain a new homeomorphism with the old square. No existence of
the initial linked marking is postulated by this lemma. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph
namespace GeneralMultibrot.ActualPrimitiveCoherentRootStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000

def extend {U V:Set ℂ}(H:↥U≃ₜ↥V)(z:ℂ):ℂ:=if hz:z∈U then (H ⟨z,hz⟩:ℂ) else 0
theorem extend_at {U V:Set ℂ}(H:↥U≃ₜ↥V){z:ℂ}(hz:z∈U):extend H z=(H ⟨z,hz⟩:ℂ):=dif_pos hz
theorem extend_cont {U V:Set ℂ}(H:↥U≃ₜ↥V):ContinuousOn (extend H) U:=by
  apply continuousOn_iff_continuous_restrict.2
  exact (continuous_subtype_val.comp H.continuous).congr (fun z=>(extend_at H z.2).symm)

theorem actual_coherent_root_step {d:ℕ}(hd:0<d){a c:ℂ}(φ:ℂ≃ₜℂ)
    (hEquiv:∀z ζ:ℂ,ζ^d=1→φ (ζ*z)=ζ*φ z)
    {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)(ha:a∉U)(hc:c∉V)
    (hUN:(criticalIter d a)⁻¹'U⊆U)(hVN:(criticalIter d c∘φ)⁻¹'V⊆V)
    (H:↥U≃ₜ↥V)
    (J:↥((criticalIter d a)⁻¹'U)≃ₜ↥((criticalIter d c∘φ)⁻¹'V))
    (hSquare:∀z∈(criticalIter d a)⁻¹'U,(criticalIter d c∘φ) (extend J z)=extend H (criticalIter d a z))
    (hDeck:DeckMap d ((criticalIter d a)⁻¹'U) (extend J))
    (hHtp:Htp ((criticalIter d a)⁻¹'U) V (extend H) (extend J)):
    let P:=criticalIter d a
    let G:=criticalIter d c∘φ
    ∃J':↥(P⁻¹'(P⁻¹'U))≃ₜ↥(G⁻¹'(G⁻¹'V)),
      (∀z∈P⁻¹'(P⁻¹'U),G (extend J' z)=extend J (P z))∧
      DeckMap d (P⁻¹'(P⁻¹'U)) (extend J')∧
      Htp (P⁻¹'(P⁻¹'U)) (G⁻¹'V) (extend J) (extend J'):=by
  let P:=criticalIter d a
  let Q:=criticalIter d c
  let G:=Q∘φ
  let U₁:=P⁻¹'U
  let V₁:=G⁻¹'V
  let W:=P⁻¹'U₁
  have hP:Continuous P:=by unfold P criticalIter;fun_prop
  have hQ:Continuous Q:=by unfold Q criticalIter;fun_prop
  have hG:Continuous G:=hQ.comp φ.continuous
  have hU₁:IsOpen U₁:=hU.preimage hP
  have hV₁:IsOpen V₁:=hV.preimage hG
  have hW:W⊆U₁:=preimage_mono hUN
  have hc₁:c∉V₁:=fun hz=>hc (hVN hz)
  have ha₁:a∉U₁:=fun hz=>ha (hUN hz)
  obtain ⟨T,hT,hT0,hT1,hTV⟩:=hHtp
  let g:ℝ × ℂ→ℂ:=fun t=>T (t.1,P t.2)
  let init:ℂ→ℂ:=fun z=>φ (extend J z)
  have hg:ContinuousOn g (Icc (0:ℝ) 1×ˢW):=hT.comp (by fun_prop) (fun p hp=>⟨hp.1,hp.2⟩)
  have hgV:MapsTo g (Icc (0:ℝ) 1×ˢW) V:=fun p hp=>hTV ⟨hp.1,hp.2⟩
  have hAvoid:∀p∈Icc (0:ℝ) 1×ˢW,g p≠c:=fun p hp h=>hc (h▸hgV hp)
  have hInit:ContinuousOn init W:=φ.continuous.comp_continuousOn ((extend_cont J).mono hW)
  have hStart:∀z∈W,Q (init z)=g (0,z):=by
    intro z hz
    change G (extend J z)=T (0,P z)
    exact (hSquare z (hW hz)).trans (hT0 (P z) hz).symm
  obtain ⟨r,hr,hR,hR0⟩:=lift_moving_parameter hd
      (c:=fun _ : ℝ × ℂ=>c) continuousOn_const hg hAvoid hInit hStart
  have hRot:∀z∈W,∀ζ:ℂ,ζ^d=1→ζ*z∈W:=by
    intro z hz ζ hζ
    change P (ζ*z)∈U₁
    rw[show P (ζ*z)=P z from criticalIter_rotation d a z ζ hζ]
    exact hz
  have hDeckR(t:ℝ)(ht:t∈Icc (0:ℝ) 1):DeckMap d W (fun z=>r (t,z)):=by
    intro z hz ζ hζ
    let R:ℝ × ℂ→ℂ:=fun p=>r (p.1,ζ*p.2)
    let R':ℝ × ℂ→ℂ:=fun p=>ζ*r p
    have hMap:MapsTo (fun p:ℝ × ℂ=>(p.1,ζ*p.2)) (Icc (0:ℝ) 1×ˢW) (Icc (0:ℝ) 1×ˢW):=fun p hp=>⟨hp.1,hRot _ hp.2 ζ hζ⟩
    have hRc:ContinuousOn R (Icc (0:ℝ) 1×ˢW):=hr.comp (by fun_prop) hMap
    have hRc':ContinuousOn R' (Icc (0:ℝ) 1×ˢW):=continuousOn_const.mul hr
    have hR₁:∀p∈Icc (0:ℝ) 1×ˢW,Q (R p)=g p:=by
      intro p hp
      have he:=hR (p.1,ζ*p.2) (hMap hp)
      change Q (R p)=T (p.1,P (ζ*p.2)) at he
      rwa[show P (ζ*p.2)=P p.2 from criticalIter_rotation d a p.2 ζ hζ] at he
    have hR₂:∀p∈Icc (0:ℝ) 1×ˢW,Q (R' p)=g p:=by
      intro p hp
      change criticalIter d c (ζ*r p)=g p
      rw[criticalIter_rotation d c (r p) ζ hζ]
      exact hR p hp
    have hR₀:∀z∈W,R (0,z)=R' (0,z):=by
      intro z hz
      change r (0,ζ*z)=ζ*r (0,z)
      rw[hR0 _ (hRot _ hz ζ hζ),hR0 _ hz]
      change φ (extend J (ζ*z))=ζ*φ (extend J z)
      rw[hDeck z (hW hz) ζ hζ,hEquiv _ _ hζ]
    exact lift_moving_parameter_unique hd hRc hRc' hR₁ hR₂ hAvoid hR₀
      (show (t,z)∈Icc (0:ℝ) 1×ˢW from ⟨ht,hz⟩)
  have hR1:∀z∈W,Q (r (1,z))=extend J (P z):=by
    intro z hz
    have h:=hR (1,z) ⟨by simp,hz⟩
    change Q (r (1,z))=T (1,P z) at h
    exact h.trans (hT1 (P z) hz)
  have hRc:ContinuousOn (fun z=>r (1,z)) W:=hr.comp (by fun_prop) (fun z hz=>⟨by simp,hz⟩)
  obtain ⟨L,hL⟩:=actual_marked_root_homeomorph hd hU₁ hV₁ ha₁ hc₁ J
    (fun z hz=>extend_at J hz) hRc hR1 (hDeckR 1 (by simp))
  let E:↥(Q⁻¹'V₁)≃ₜ↥(G⁻¹'V₁):=
    {toFun:=fun w=>⟨φ.symm w,by change Q (φ (φ.symm w))∈V₁;rw[φ.apply_symm_apply];exact w.2⟩
     invFun:=fun w=>⟨φ w,w.2⟩
     left_inv:=fun w=>Subtype.ext (φ.apply_symm_apply w)
     right_inv:=fun w=>Subtype.ext (φ.symm_apply_apply w)
     continuous_toFun:=(φ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun w=>by change Q (φ (φ.symm w))∈V₁;rw[φ.apply_symm_apply];exact w.2)
     continuous_invFun:=(φ.continuous.comp continuous_subtype_val).subtype_mk (fun w=>w.2)}
  let J':↥W≃ₜ↥(G⁻¹'V₁):=L.trans E
  have hJ(z:ℂ)(hz:z∈W):extend J' z=φ.symm (r (1,z)):=by
    rw[extend_at J' hz]
    change φ.symm (L ⟨z,hz⟩)=φ.symm (r (1,z))
    rw[hL]
  refine ⟨J',?_,?_,?_⟩
  · intro z hz
    change Q (φ (extend J' z))=extend J (P z)
    rw[hJ z hz,φ.apply_symm_apply];exact hR1 z hz
  · intro z hz ζ hζ
    have hδ:r (1,ζ*z)=ζ*r (1,z):=hDeckR 1 (by simp) z hz ζ hζ
    rw[hJ _ (hRot _ hz ζ hζ),hJ _ hz,hδ]
    apply φ.injective
    rw[φ.apply_symm_apply,hEquiv _ _ hζ,φ.apply_symm_apply]
  · refine ⟨fun p=>φ.symm (r p),φ.symm.continuous.comp_continuousOn hr,?_,?_,?_⟩
    · intro z hz
      change φ.symm (r (0,z))=extend J z
      rw[hR0 z hz];exact φ.symm_apply_apply _
    · intro z hz
      exact (hJ z hz).symm
    · intro p hp
      change Q (φ (φ.symm (r p)))∈V
      rw[φ.apply_symm_apply,show Q (r p)=g p from hR p hp]
      exact hgV hp
end GeneralMultibrot.ActualPrimitiveCoherentRootStep
