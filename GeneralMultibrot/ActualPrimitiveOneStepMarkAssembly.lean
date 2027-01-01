/- Final exact complement homotopy and actual corrected polynomial
lift of the base center marking. This theorem CONSUMES the genuine
marked root-stage homotopies; it does not assert linked-class initial
marking existence before those stages have been constructed. -/
module
public import GeneralMultibrot.ActualPrimitiveRelativeCollapseInverse
public import GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph
public import GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open Function hiding extend
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
open GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
namespace GeneralMultibrot.ActualPrimitiveOneStepMarkAssembly
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3900000

theorem actual_one_step_mark_assembly {d p:ℕ}(hd:0<d){a c:ℂ}{U K:Fin p→Set ℂ}
    (F:Family U K)(φ:ℂ≃ₜℂ)(hφ:∀ζ z:ℂ,ζ^d=1→φ (ζ*z)=ζ*φ z)
    {X:Set ℂ}(hX:IsOpen X)(hY:IsOpen F.coreᶜ)(ha:a∉X)(hc:c∉F.coreᶜ)
    (H:↥X≃ₜ↥(F.coreᶜ))
    (hXInv:(criticalIter d a)⁻¹'X⊆X)
    (hYInv:(criticalIter d c∘φ)⁻¹'F.coreᶜ⊆F.coreᶜ)
    {r:ℂ→ℂ}(hr:ContinuousOn r ((criticalIter d a)⁻¹'X))
    (hEq:∀z∈(criticalIter d a)⁻¹'X,criticalIter d c (r z)=extend H (criticalIter d a z))
    (hDeck:DeckMap d ((criticalIter d a)⁻¹'X) r)
    (hPunct:Htp ((criticalIter d a)⁻¹'X) F.punct r (extend H))
    (hφSymm:Htp F.punct F.punct id φ.symm):
    let P:=criticalIter d a
    let G:=criticalIter d c∘φ
    ∃J:↥(P⁻¹'X)≃ₜ↥(G⁻¹'F.coreᶜ),
      (∀z∈P⁻¹'X,G (extend J z)=extend H (P z))∧
      DeckMap d (P⁻¹'X) (extend J)∧
      Htp (P⁻¹'X) (F.coreᶜ) (extend J) (extend H):=by
  let P:=criticalIter d a
  let Q:=criticalIter d c
  let G:=Q∘φ
  let Ω:=P⁻¹'X
  let Y:=F.coreᶜ
  obtain ⟨J₀,hJ₀⟩:=actual_marked_root_homeomorph hd hX hY ha hc H
    (fun z hz=>extend_at _ hz) hr hEq hDeck
  let E:↥(Q⁻¹'Y)≃ₜ↥(G⁻¹'Y):=
    {toFun:=fun w=>⟨φ.symm w,by change Q (φ (φ.symm w))∈Y;rw[φ.apply_symm_apply];exact w.2⟩
     invFun:=fun w=>⟨φ w,w.2⟩
     left_inv:=fun w=>Subtype.ext (φ.apply_symm_apply w)
     right_inv:=fun w=>Subtype.ext (φ.symm_apply_apply w)
     continuous_toFun:=(φ.symm.continuous.comp continuous_subtype_val).subtype_mk (fun w=>by
       change Q (φ (φ.symm w))∈Y;rw[φ.apply_symm_apply];exact w.2)
     continuous_invFun:=(φ.continuous.comp continuous_subtype_val).subtype_mk (fun w=>w.2)}
  let J:=J₀.trans E
  have hJ(z:ℂ)(hz:z∈Ω):extend J z=φ.symm (r z):=by
    rw[extend_at J hz]
    change φ.symm (J₀ ⟨z,hz⟩)=φ.symm (r z)
    rw[hJ₀]
  have hJR:MapsTo (extend J) Ω Y:=fun z hz=>hYInv (show (extend J z)∈G⁻¹'Y from by
    rw[extend_at J hz];exact (J ⟨z,hz⟩).2)
  have hHR:MapsTo (extend H) Ω Y:=fun z hz=>by rw[extend_at H (hXInv hz)];exact (H ⟨z,hXInv hz⟩).2
  have hp1:=htp_comp_right (htp_symm hφSymm) hr (htp_map_left hPunct)
  have hp2:Htp Ω F.punct (extend J) (extend H):=
    htp_trans (htp_congr hp1 (fun z hz=>hJ z hz) (fun _ _=>rfl)) hPunct
  have hp3:=htp_comp_left hp2 F.sigma_cont F.sigma_maps
  -- Transfer the inverse-collapse homotopy to the actual compact
  -- complement at both endpoints; the middle homotopy now stays
  -- in the actual compact complement everywhere.
  have hIdSigma:Htp Y Y id F.sigma:=by
    have h:=htp_comp_right F.actual_inverse_collapse_homotopy F.map_continuous.continuousOn
      (fun z hz=>(F.E ⟨z,hz⟩).2)
    have h':Htp Y Y (F.sigma∘F.map) (F.sigma∘F.sigma∘F.map):=by
      exact htp_comp_left h F.sigma_cont F.sigma_maps
    exact htp_congr h' (fun z hz=>(F.sigma_map hz).symm)
      (fun z hz=>by change F.sigma z=F.sigma (F.sigma (F.map z));rw[F.sigma_map hz])
  have hA:=htp_comp_right hIdSigma (extend_cont J) hJR
  have hB:=htp_comp_right hIdSigma ((extend_cont H).mono hXInv) hHR
  have hHtp:Htp Ω Y (extend J) (extend H):=
    htp_trans (htp_trans (htp_congr hA (fun _ _=>rfl) (fun _ _=>rfl)) hp3)
      (htp_symm (htp_congr hB (fun _ _=>rfl) (fun _ _=>rfl)))
  refine ⟨J,?_,?_,hHtp⟩
  · intro z hz
    change Q (φ (extend J z))=extend H (P z)
    rw[hJ z hz,φ.apply_symm_apply];exact hEq z hz
  · intro z hz ζ hζ
    have hz':ζ*z∈Ω:=by
      change criticalIter d a (ζ*z)∈X
      rw[criticalIter_rotation d a z ζ hζ];exact hz
    rw[hJ _ hz',hJ _ hz,hDeck z hz ζ hζ]
    apply φ.injective
    rw[φ.apply_symm_apply,hφ _ _ hζ,φ.apply_symm_apply]

end GeneralMultibrot.ActualPrimitiveOneStepMarkAssembly
