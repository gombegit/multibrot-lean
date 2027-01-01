/- Localize the true model exterior reference arm to any open
neighborhood of the ACTUAL filled material of its chosen ray
sector, not of the entire filled Julia. Transfer two source/target
arms through the genuine local hybrid topological conjugacy;
all physical paths use the same literal return and avoid the old
phase filled set except at their endpoints. -/
module
public import GeneralMultibrot.ActualDLReferenceRayArm
public import GeneralMultibrot.ActualDLMaximalPruning
public import GeneralMultibrot.ExternalRaySegmentShrink

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ExternalRaySegmentShrink
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualInverseSectorExact
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2100000

/-- Every closed angular side point of an actual model ray sector
at positive Green height lies in its genuine physical closure. -/
theorem actual_closed_sector_external_point {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R:RaySector hd c){H a:ℝ}(hH:0<H)(ha:a∈Icc R.A R.B):
    physicalStrip hd c (H,a)∈closure R.reg:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Bl
  let ψ:ℝ→ℂ:=fun a=>physicalStrip hd c (H,a)
  have ψc:Continuous ψ:=(continuousOn_physicalStrip hd hc).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>hH)
  have hIn:ψ '' Ioo R.A R.B⊆R.reg:=by
    rintro _ ⟨u,hu,rfl⟩
    have hG:0<greenPotential d c (physicalStrip hd c (H,u)):=by rw [physicalStrip_green hd hc hH];exact hH
    exact (exterior_mem_sector_iff hd hc R.AB R.B1 hAL hBL hG).2 ⟨(H,u),⟨hH,hu⟩,rfl⟩
  have hCl:a∈closure (Ioo R.A R.B):=by rwa [closure_Ioo R.AB.ne]
  exact closure_mono hIn (image_closure_subset_closure_image ψc ⟨a,hCl,rfl⟩)

/-- The literal reference arm with phases in the closed actual
sector stays in that sector's TRUE physical closure. -/
theorem actual_reference_arm_closed_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R:RaySector hd c){A B H:ℝ}{p q:ℂ}(hH:0<H)(hAI:A∈Icc R.A R.B)(hBI:B∈Icc R.A R.B)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q)):
    ∀t:I,referenceArm hc hH hA hB t∈closure R.reg:=by
  have hRay(a:ℝ)(ha:a∈Icc R.A R.B)(z:ℂ)(hl:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 z))(t:I):
      heightRayPath hc hH hl t∈closure R.reg:=by
    change completedRay hd c a z (H*(t:ℝ))∈closure R.reg
    by_cases ht:(0:ℝ)<t
    · rw [completedRay,extendLanding,if_pos (mul_pos hH ht)]
      exact actual_closed_sector_external_point hc R (mul_pos hH ht) ha
    · have ht0:(t:ℝ)=0:=le_antisymm (not_lt.mp ht) t.2.1
      rw [ht0,mul_zero,completedRay,extendLanding,if_neg (not_lt_of_ge le_rfl)]
      exact isClosed_closure.mem_of_tendsto hl ((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).mono
        (fun _ ht=>actual_closed_sector_external_point hc R ht ha))
  have hEquip(t:I):equipotentialPath (hd:=hd) hc hH A B t∈closure R.reg:=by
    apply actual_closed_sector_external_point hc R hH
    change A+(t:ℝ)*(B-A)∈Icc R.A R.B
    constructor <;> nlinarith [hAI.1,hAI.2,hBI.1,hBI.2,t.2.1,t.2.2,
      mul_nonneg t.2.1 (sub_nonneg.mpr hBI.1),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hAI.1),
      mul_nonneg t.2.1 (sub_nonneg.mpr hBI.2),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hAI.2)]
  intro t;unfold referenceArm;rw [Path.trans_apply];split_ifs
  · rw [Path.trans_apply];split_ifs
    · exact hRay A hAI p hA _
    · exact hEquip _
  · exact hRay B hBI q hB _

/-- Small positive height of an actual closed physical sector
lies in any open neighborhood of its literal filled material.
Compactness of the true Green sublevel proves the uniformity. -/
theorem actual_sector_small_height_in_open {d:ℕ}{hd:2≤d}{c:ℂ}
    (R:RaySector hd c){W:Set ℂ}(hW:IsOpen W)(hKW:closure R.reg∩filledJuliaSet d c⊆W):
    ∃ε>0,∀z∈closure R.reg,greenPotential d c z≤ε→z∈W:=by
  let C:=({z:ℂ|greenPotential d c z≤1}∩closure R.reg)\W
  have hC:IsCompact C:=((compact_dynamical_green_sublevel hd c 1).inter_right isClosed_closure).diff hW
  have hGc : Continuous (fun z : ℂ => greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  by_cases hn:C.Nonempty
  · obtain ⟨z,hz,hMin⟩:=hC.exists_isMinOn hn hGc.continuousOn
    have hOut:z∉filledJuliaSet d c:=fun h=>hz.2 (hKW ⟨hz.1.2,h⟩)
    have hPos:=greenPotential_pos_of_not_mem_filled hd hOut
    let ε:=min 1 (greenPotential d c z)/2
    refine ⟨ε,half_pos (lt_min one_pos hPos),fun w hw hG=>?_⟩
    by_contra h
    have hCw:w∈C:=⟨⟨hG.trans (by dsimp [ε];linarith [min_le_left (1:ℝ) (greenPotential d c z)]),hw⟩,h⟩
    have hh:greenPotential d c z≤greenPotential d c w:=hMin hCw
    dsimp [ε] at hG
    linarith [min_le_right (1:ℝ) (greenPotential d c z)]
  · refine ⟨1,one_pos,fun z hz hG=>?_⟩
    by_contra h
    exact hn ⟨z,⟨⟨hG,hz⟩,h⟩⟩

/-- Two literal normalized model reference arms on one common
inverse angular branch can be arbitrarily localized near their
own compact sector material, then mapped through actual H⁻¹.
Their full physical return is exact by the genuine local
conjugacy of the finite iterate on the selected neighborhood. -/
theorem actual_localized_reference_arm_transport {d:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)
    (Rs Rt:RaySector hd a){K U Ws Wt:Set ℂ}(H:ℂ≃ₜℂ)(hHK:H '' K=filledJuliaSet d a)
    (hU:IsOpen U)(hWs:IsOpen Ws)(hWt:IsOpen Wt)
    (hSU:H.symm '' (closure Rs.reg∩filledJuliaSet d a)⊆U∩Ws)
    (hTU:H.symm '' (closure Rt.reg∩filledJuliaSet d a)⊆Wt)
    {F:ℂ→ℂ}(s:ℕ)(hCon:∀z∈U,H (F z)=(criticalIter d a)^[s] (H z))
    {A B A' B':ℝ}{j:ℤ}(hA':A'=(d:ℝ)^s*A+j)(hB':B'=(d:ℝ)^s*B+j)
    (hAs:A∈Icc Rs.A Rs.B)(hBs:B∈Icc Rs.A Rs.B)(hAt:A'∈Icc Rt.A Rt.B)(hBt:B'∈Icc Rt.A Rt.B)
    {p q p' q':ℂ}(hp:(criticalIter d a)^[s] p=p')(hq:(criticalIter d a)^[s] q=q')
    (hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 q))
    (hAp:Tendsto (fun t=>physicalStrip hd a (t,A')) (𝓝[>] 0) (𝓝 p'))
    (hBp:Tendsto (fun t=>physicalStrip hd a (t,B')) (𝓝[>] 0) (𝓝 q')):
    ∃(ε:ℝ)(hε:0<ε),∃Γ:Path (H.symm p) (H.symm q),∃Λ:Path (H.symm p') (H.symm q'),
      Γ=(referenceArm ha hε hA hB).map H.symm.continuous∧
      (∀t:I,Γ t∈U∩Ws∧Λ t∈Wt∧F (Γ t)=Λ t)∧
      (∀t∈Ioo (0:I) 1,Γ t∈Kᶜ∧Λ t∈Kᶜ):=by
  let Os:=H.symm⁻¹'(U∩Ws)
  let Ot:=H.symm⁻¹'Wt
  obtain ⟨δ,hδ,hδs⟩:=actual_sector_small_height_in_open Rs ((hU.inter hWs).preimage H.symm.continuous)
    (show closure Rs.reg∩filledJuliaSet d a⊆Os from fun z hz=>hSU (mem_image_of_mem _ hz))
  obtain ⟨η,hη,hηt⟩:=actual_sector_small_height_in_open Rt (hWt.preimage H.symm.continuous)
    (show closure Rt.reg∩filledJuliaSet d a⊆Ot from fun z hz=>hTU (mem_image_of_mem _ hz))
  have hD:0<(d:ℝ)^s:=by positivity
  let ε:=min δ (η/(d:ℝ)^s)/2
  have hε:0<ε:=half_pos (lt_min hδ (div_pos hη hD))
  have hδε:ε≤δ:=(half_le_self (le_of_lt (lt_min hδ (div_pos hη hD)))).trans (min_le_left _ _)
  have hηε:(d:ℝ)^s*ε≤η:=by
    have h:ε≤η/(d:ℝ)^s:=(half_le_self (le_of_lt (lt_min hδ (div_pos hη hD)))).trans (min_le_right _ _)
    simpa [mul_comm] using (le_div_iff₀ hD).mp h
  let Γ₀:=referenceArm ha hε hA hB
  let Λ₀:=referenceArm ha (show 0<(d:ℝ)^s*ε by positivity) hAp hBp
  let Γ:=Γ₀.map H.symm.continuous
  let Λ:=Λ₀.map H.symm.continuous
  refine ⟨ε,hε,Γ,Λ,rfl,?_ ,?_⟩
  · intro t
    have hG:Γ₀ t∈Os:=hδs _ (actual_reference_arm_closed_sector ha Rs hε hAs hBs hA hB t)
      ((actual_reference_arm_green ha hε hA hB).1 t |>.trans hδε)
    have hL:Λ₀ t∈Ot:=hηt _ (actual_reference_arm_closed_sector ha Rt (show 0<(d:ℝ)^s*ε by positivity) hAt hBt hAp hBp t)
      ((actual_reference_arm_green ha (show 0<(d:ℝ)^s*ε by positivity) hAp hBp).1 t |>.trans hηε)
    refine ⟨hG,hL,?_⟩
    apply H.injective
    change H (F (H.symm (Γ₀ t)))=H (H.symm (Λ₀ t))
    rw [hCon _ hG.1,H.apply_symm_apply,H.apply_symm_apply]
    exact actual_reference_arm_return ha s hε hA' hB' hp hq hA hB hAp hBp t
  · intro t ht
    have hg:= (actual_reference_arm_green ha hε hA hB).2 t ht
    have hl:= (actual_reference_arm_green ha (show 0<(d:ℝ)^s*ε by positivity) hAp hBp).2 t ht
    constructor
    · intro h;have he:Γ₀ t∈filledJuliaSet d a:=by rw [←hHK];exact ⟨Γ t,h,H.apply_symm_apply _⟩
      rw [greenPotential_zero_of_mem_filled hd he] at hg;exact (lt_irrefl _) hg
    · intro h;have he:Λ₀ t∈filledJuliaSet d a:=by rw [←hHK];exact ⟨Λ t,h,H.apply_symm_apply _⟩
      rw [greenPotential_zero_of_mem_filled hd he] at hl;exact (lt_irrefl _) hl

end GeneralMultibrot.ActualDLReferenceRayArm
