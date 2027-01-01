/- The actual normalized INSIDE reference arms transfer through
the verified local hybrid conjugacy. Both true open selected
sectors are retained literally, in addition to compact material
localization and exact physical return. -/
module
public import GeneralMultibrot.ActualDLReferenceInteriorSimpleStart

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDLMaximalPruning
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2000000

/-- Same true interior reference pair in the original physical
old phase, with arbitrarily small prescribed neighborhoods of
the true compact filled material. -/
theorem actual_localized_inside_reference_simple_start {d:ℕ}{hd:2 ≤ d}{a:ℂ}(ha:a∈multibrotSet d)
    (Rs Rt:RaySector hd a){K U Ws Wt:Set ℂ}(H:ℂ≃ₜℂ)(hHK:H '' K=filledJuliaSet d a)
    (hU:IsOpen U)(hWs:IsOpen Ws)(hWt:IsOpen Wt)
    (hSU:H.symm '' (closure Rs.reg∩filledJuliaSet d a)⊆U∩Ws)
    (hTU:H.symm '' (closure Rt.reg∩filledJuliaSet d a)⊆Wt)
    {F:ℂ → ℂ}(s:ℕ)(hCon:∀z∈U,H (F z)=(criticalIter d a)^[s] (H z))
    {A B A' B':ℝ}{j:ℤ}(hA':A'=(d:ℝ)^s*A+j)(hB':B'=(d:ℝ)^s*B+j)
    (hAs:A∈Icc Rs.A Rs.B)(hBs:B∈Ioo Rs.A Rs.B)(hAt:A'∈Icc Rt.A Rt.B)(hBt:B'∈Ioo Rt.A Rt.B)
    {p q p' q':ℂ}(hp:(criticalIter d a)^[s] p=p')(hq:(criticalIter d a)^[s] q=q')
    (hqS:q∈Rs.reg)(hqT:q'∈Rt.reg)
    (hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 q)):
    ∃Γ:Path (H.symm p) (H.symm q),∃Λ:Path (H.symm p') (H.symm q'),
      (∀t:I,Γ t∈U∩Ws ∧ Λ t∈Wt ∧ F (Γ t)=Λ t)∧
      (∀t:I,0<t → H (Γ t)∈Rs.reg ∧ H (Λ t)∈Rt.reg)∧
      (∀t∈Ioo (0:I) 1,Γ t∈Kᶜ ∧ Λ t∈Kᶜ)∧
      InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
  let Os:=H.symm⁻¹'(U∩Ws)
  let Ot:=H.symm⁻¹'Wt
  obtain ⟨δ,hδ,hδs⟩:=actual_sector_small_height_in_open Rs ((hU.inter hWs).preimage H.symm.continuous)
    (show closure Rs.reg∩filledJuliaSet d a⊆Os from fun z hz=>hSU (mem_image_of_mem _ hz))
  obtain ⟨η,hη,hηt⟩:=actual_sector_small_height_in_open Rt (hWt.preimage H.symm.continuous)
    (show closure Rt.reg∩filledJuliaSet d a⊆Ot from fun z hz=>hTU (mem_image_of_mem _ hz))
  have hD:0<(d:ℝ)^s:=by positivity
  let ε:=min δ (η/(d:ℝ)^s)/2
  have hε:0<ε:=half_pos (lt_min hδ (div_pos hη hD))
  have hδε:ε ≤ δ:=(half_le_self (le_of_lt (lt_min hδ (div_pos hη hD)))).trans (min_le_left _ _)
  have hηε:(d:ℝ)^s*ε ≤ η:=by
    have h:ε ≤ η/(d:ℝ)^s:=(half_le_self (le_of_lt (lt_min hδ (div_pos hη hD)))).trans (min_le_right _ _)
    simpa [mul_comm] using (le_div_iff₀ hD).mp h
  obtain ⟨Γ₀,Λ₀,hMatch,hCL,hInside,hPos,hGStart⟩:=actual_inside_reference_arm_simple_start ha Rs Rt s hε hA' hB' hAs hBs hAt hBt hp hq hqS hqT hA hB
  let Γ:=Γ₀.map H.symm.continuous
  let Λ:=Λ₀.map H.symm.continuous
  refine ⟨Γ,Λ,?_,?_,?_,?_,?_⟩
  · intro t
    have hG:Γ₀ t∈Os:=hδs _ (hCL t).1 ((hCL t).2.2.1.trans hδε)
    have hL:Λ₀ t∈Ot:=hηt _ (hCL t).2.1 ((hCL t).2.2.2.trans hηε)
    refine ⟨hG,hL,?_⟩
    apply H.injective
    change H (F (H.symm (Γ₀ t)))=H (H.symm (Λ₀ t))
    rw [hCon _ hG.1,H.apply_symm_apply,H.apply_symm_apply]
    exact hMatch t
  · intro t ht
    change H (H.symm (Γ₀ t))∈Rs.reg ∧ H (H.symm (Λ₀ t))∈Rt.reg
    simpa only [H.apply_symm_apply] using hInside t ht
  · intro t ht
    have hg:0<greenPotential d a (Γ₀ t):=(hPos t ht).1
    have hl:0<greenPotential d a (Λ₀ t):=(hPos t ht).2
    constructor
    · intro h;have he:Γ₀ t∈filledJuliaSet d a:=by rw [←hHK];exact ⟨Γ t,h,H.apply_symm_apply _⟩
      rw [greenPotential_zero_of_mem_filled hd he] at hg;exact (lt_irrefl _) hg
    · intro h;have he:Λ₀ t∈filledJuliaSet d a:=by rw [←hHK];exact ⟨Λ t,h,H.apply_symm_apply _⟩
      rw [greenPotential_zero_of_mem_filled hd he] at hl;exact (lt_irrefl _) hl

  · intro t ht u hu he
    have hEq:Γ₀ t=Γ₀ u:=H.symm.injective he
    have he':greenPotential d a (Γ₀ t)=greenPotential d a (Γ₀ u):=congrArg (greenPotential d a) hEq
    rw [(hGStart t ht.2).1,(hGStart u hu.2).1] at he'
    exact Subtype.ext (mul_left_cancel₀ (show 4*ε≠0 by positivity) he')
  · intro t ht u hu he
    have hEq:Λ₀ t=Λ₀ u:=H.symm.injective he
    have he':greenPotential d a (Λ₀ t)=greenPotential d a (Λ₀ u):=congrArg (greenPotential d a) hEq
    rw [(hGStart t ht.2).2,(hGStart u hu.2).2] at he'
    have h':4*ε*(t:ℝ)=4*ε*(u:ℝ):=mul_left_cancel₀ hD.ne' he'
    exact Subtype.ext (mul_left_cancel₀ (show 4*ε≠0 by positivity) h')
end GeneralMultibrot.ActualDLReferenceRayArm
