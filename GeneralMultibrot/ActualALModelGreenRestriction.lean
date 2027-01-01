/-
Private general-degree Multibrot AL3.0. Actual small planar
polynomial-like topological restriction of the original
analytic return, inside any true open neighborhood of its
little fill free of other old bushes. Use the genuine global
hybrid model homeomorphism and Green equipotentials, not
arbitrary source/target embeddings. Both physical disks are
bounded simply connected and the actual return is proper of
regular degree d with genuine critical value as in the model.
-/
module
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.ExternalRaySegmentShrink
public import GeneralMultibrot.ActualStripFilledProper

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.ExternalRaySegmentShrink
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualStripFilledProper
open GeneralMultibrot.ActualMarkedPreimageIsolation
noncomputable section
namespace GeneralMultibrot.ActualALModelGreenRestriction
set_option maxHeartbeats 2200000

/-- Actual degree-d model restriction pulled back under one
genuine global dynamic homeomorphism. The prescribed O may
be any actual neighborhood of the little fill, in particular
one excluding the other old periodic bushes and satisfying
both original Green caps. -/
theorem actual_AL_small_model_restriction {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d){F:ℂ→ℂ}(hFc:Continuous F)
    (J:ℂ≃ₜℂ){K V₀ O:Set ℂ}(hImg:J '' K=filledJuliaSet d a)
    (hVo:IsOpen V₀)(hKV:K⊆V₀)(hOo:IsOpen O)(hKO:K⊆O)
    (hConj:∀z∈V₀,J (F z)=criticalIter d a (J z)):
    ∃H>0,∃X Y:Set ℂ,
      X=J ⁻¹'{z:ℂ|greenPotential d a z<H/(d:ℝ)}∧
      Y=J ⁻¹'{z:ℂ|greenPotential d a z<H}∧
      K⊆X∧closure X⊆V₀∩Y∧closure Y⊆V₀∩O∧
      IsOpen X∧IsOpen Y∧IsSimplyConnected X∧IsSimplyConnected Y∧IsBounded X∧IsBounded Y∧
      ∃M:MapsTo F X Y,IsProperMap M.restrict∧SurjOn F X Y∧
      ∀w∈Y,J w≠a→{z:ℂ|z∈X∧F z=w}.ncard=d:=by
  classical
  let U:=J '' (V₀∩O)
  have hU:IsOpen U:=J.isOpenMap _ (hVo.inter hOo)
  have hFill:filledJuliaSet d a⊆U:=by rw [←hImg];exact image_mono (fun z hz=>⟨hKV hz,hKO hz⟩)
  obtain ⟨ε,hε,hεU⟩:=low_green_inside hd a hU hFill
  let H:=ε/2
  have hH:0<H:=half_pos hε
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd₁:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hHd:0<H/d:=div_pos hH hdR
  have hHdH:H/d<H:=(div_lt_iff₀ hdR).mpr (by nlinarith)
  let V (t:ℝ):Set ℂ:={z|greenPotential d a z<t}
  let Y:=J ⁻¹' V H
  let X:=J ⁻¹' V (H/d)
  have hG:Continuous (greenPotential d a):=(continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)
  have hClosedY:closure Y⊆J ⁻¹'{z:ℂ|greenPotential d a z≤H}:=
    closure_minimal (fun z hz=>by
      change greenPotential d a (J z)≤_
      exact (show greenPotential d a (J z)<_ from hz).le) ((isClosed_le hG continuous_const).preimage J.continuous)
  have hClosedX:closure X⊆J ⁻¹'{z:ℂ|greenPotential d a z≤H/d}:=
    closure_minimal (fun z hz=>by
      change greenPotential d a (J z)≤_
      exact (show greenPotential d a (J z)<_ from hz).le) ((isClosed_le hG continuous_const).preimage J.continuous)
  have hCY:closure Y⊆V₀∩O:=by
    intro z hz
    have hGz:greenPotential d a (J z)≤H:=hClosedY hz
    obtain ⟨w,hw,he⟩:=hεU (show greenPotential d a (J z)≤ε from hGz.trans (half_le_self hε.le))
    rw [J.injective he] at hw
    exact hw
  have hCX:closure X⊆V₀∩Y:=by
    intro z hz
    have hzY:z∈Y:=(hClosedX hz).trans_lt hHdH
    exact ⟨(hCY (subset_closure hzY)).1,hzY⟩
  have hKX:K⊆X:=fun z hz=>by
    change greenPotential d a (J z)<H/d
    have hJz:J z∈filledJuliaSet d a:=hImg ▸ mem_image_of_mem J hz
    rw [greenPotential_zero_of_mem_filled hd hJz];exact hHd
  obtain ⟨hYo,hYs,hYb⟩:=actual_green_sublevel_properties hd ha hH
  obtain ⟨hXo,hXs,hXb⟩:=actual_green_sublevel_properties hd ha hHd
  have hXOp:IsOpen X:=hXo.preimage J.continuous
  have hYOp:IsOpen Y:=hYo.preimage J.continuous
  have hXSC:IsSimplyConnected X:=J.isSimplyConnected_preimage.mpr hXs
  have hYSC:IsSimplyConnected Y:=J.isSimplyConnected_preimage.mpr hYs
  have hBnd(t:ℝ):IsBounded (J ⁻¹' V t):=by
    have hC:=compact_dynamical_green_sublevel hd a t
    exact (hC.image J.symm.continuous).isBounded.subset (fun z hz=>⟨J z,by change greenPotential d a (J z)≤t;exact (show greenPotential d a (J z)<t from hz).le,J.symm_apply_apply z⟩)
  have hXV:X⊆V₀:=fun z hz=>(hCX (subset_closure hz)).1
  have hF:MapsTo F X Y:=by
    intro z hz
    change greenPotential d a (J (F z))<H
    rw [hConj _ (hXV hz),greenPotential_step d hd]
    simpa [mul_comm] using (lt_div_iff₀ hdR).mp hz
  have hFiberCompact(C:Set ℂ)(hC:IsCompact C)(hCY':C⊆Y):
      X∩F ⁻¹'C=J ⁻¹'((criticalIter d a) ⁻¹'(J '' C)):=by
    ext z;constructor
    · rintro ⟨hz,hFz⟩
      change criticalIter d a (J z)∈J '' C
      exact ⟨F z,hFz,hConj _ (hXV hz)⟩
    · intro hz
      have hModel:criticalIter d a (J z)∈J '' C:=hz
      obtain ⟨w,hw,he⟩:=hModel
      have hzGreen:greenPotential d a (J z)<H/d:=by
        have h:=hCY' hw
        change greenPotential d a (J w)<H at h
        rw [he,greenPotential_step d hd] at h
        exact (lt_div_iff₀ hdR).mpr (by rwa [mul_comm])
      have hzX:z∈X:=hzGreen
      have he':F z=w:=J.injective ((hConj _ (hXV hzX)).trans he.symm)
      exact ⟨hzX,by change F z∈C;rw [he'];exact hw⟩
  have hComp(C:Set ℂ)(hC:IsCompact C)(hCY':C⊆Y):IsCompact (X∩F ⁻¹'C):=by
    rw [hFiberCompact C hC hCY']
    let D:=(criticalIter d a) ⁻¹'(J '' C)
    have hD:IsCompact D:=by
      have hCont:Continuous (criticalIter d a):=by unfold criticalIter;fun_prop
      have hBd:IsBounded D:=by simpa using iterate_preimage_bounded hd a 1 (hC.image J.continuous).isBounded
      exact isCompact_of_isClosed_isBounded ((hC.image J.continuous).isClosed.preimage hCont) hBd
    change IsCompact (J ⁻¹'D)
    rw [←Homeomorph.image_symm J]
    exact hD.image J.symm.continuous
  have hProp:IsProperMap hF.restrict:=actual_proper_filled_subtype hFc.continuousOn hF hComp
  have hSurj:SurjOn F X Y:=by
    intro w hw
    obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq (J w-a) (show 0<d by omega)
    let z:=J.symm v
    have hEq:criticalIter d a (J z)=J w:=by
      change (J (J.symm v))^d+a=J w
      rw [J.apply_symm_apply,hv];ring
    have hS:Set.singleton w⊆Y:=singleton_subset_iff.mpr hw
    have hz:J z∈(criticalIter d a) ⁻¹'(J '' {w}):=⟨w,mem_singleton _,hEq.symm⟩
    have hZZ:z∈X∩F ⁻¹'{w}:=(hFiberCompact {w} isCompact_singleton hS).symm ▸ hz
    exact ⟨z,hZZ.1,mem_singleton_iff.mp hZZ.2⟩
  refine ⟨H,hH,X,Y,rfl,rfl,hKX,hCX,hCY,hXOp,hYOp,hXSC,hYSC,hBnd _,hBnd _,hF,hProp,hSurj,?_⟩
  intro w hw hwa
  have hE:X∩F ⁻¹'{w}=J ⁻¹'((criticalIter d a) ⁻¹'(J '' {w})):=
    hFiberCompact {w} isCompact_singleton (singleton_subset_iff.mpr hw)
  have hZ:{z:ℂ|z∈X∧F z=w}=J.symm '' {z:ℂ|criticalIter d a z=J w}:=by
    rw [Homeomorph.image_symm J]
    ext z
    have hz: z∈X∩F ⁻¹'{w}↔z∈J ⁻¹'((criticalIter d a) ⁻¹'(J '' {w})):=by rw [hE]
    simpa only [mem_inter_iff,mem_preimage,mem_singleton_iff,image_singleton,mem_setOf_eq] using hz
  rw [hZ,Set.ncard_image_of_injective _ J.symm.injective]
  exact criticalIter_fiber_natCard d (by omega) a (J w) hwa

end GeneralMultibrot.ActualALModelGreenRestriction
