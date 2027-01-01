/- Actual common physical Green collars around the base normalized
return g. The fixed global hybrid H sends them to literal positive
Green bands of the polynomial f_a, not proxy round disks.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticPhysicalInterpolationFull
public import GeneralMultibrot.ActualPrimitiveExternalTransportProperDisk
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.CanonicalActualOuterGreenFilter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
set_option autoImplicit false
set_option maxHeartbeats 4000000

def physicalGreen (d:ℕ)(a:ℂ)(H:ℂ≃ₜℂ)(z:ℂ):ℝ:=greenPotential d a (H z)

theorem physicalGreen_continuous {d:ℕ}(hd:2≤d)(a:ℂ)(H:ℂ≃ₜℂ):
    Continuous (physicalGreen d a H):=
  matedGreen_continuous hd a H.symm

theorem physicalGreen_compact {d:ℕ}(hd:2≤d)(a:ℂ)(H:ℂ≃ₜℂ)
    {I:Set ℝ}(hI:IsCompact I):IsCompact {z:ℂ|physicalGreen d a H z∈I}:=
  isCompact_matedGreenSet hd a H.symm hI

theorem physicalGreen_frontier {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    (H:ℂ≃ₜℂ){r:ℝ}(hr:0<r):
    frontier {z:ℂ|physicalGreen d a H z<r}={z:ℂ|physicalGreen d a H z=r}:=by
  have he:{z:ℂ|physicalGreen d a H z<r}=H.symm '' {w:ℂ|greenPotential d a w<r}:=by
    ext z;constructor
    · intro hz;exact ⟨H z,hz,H.symm_apply_apply z⟩
    · rintro ⟨w,hw,rfl⟩;simpa[physicalGreen] using hw
  rw[he,←H.symm.image_frontier,actual_green_frontier_level hd ha hr]
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩;simpa[physicalGreen] using hw
  · intro hz;exact ⟨H z,hz,H.symm_apply_apply z⟩

/-- Every base Green point at positive height in the actual
holomorphic-return domain is a regular point: local injectivity
is transferred from the true polynomial via H, not inferred
from bare derivative estimates of a general degree map. -/
theorem physicalGreen_regular {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    (H:ℂ≃ₜℂ){O:Set ℂ}(hO:IsOpen O){g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {z:ℂ}(hz:z∈O)(hPos:0<physicalGreen d a H z):
    deriv g z≠0:=by
  have hHnz:H z≠0:=by
    intro he
    rw[physicalGreen,he,greenPotential_zero_of_mem hd ha] at hPos
    exact lt_irrefl _ hPos
  have hD:deriv (criticalIter d a) (H z)≠0:=by
    rw[(hasDerivAt_criticalIter d a (H z)).deriv]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hHnz)
  have hf:Differentiable ℂ (criticalIter d a):=by unfold criticalIter;fun_prop
  -- Analyticity follows from global differentiability on an open neighborhood.
  have hAn':AnalyticAt ℂ (criticalIter d a) (H z):=
    (hf.differentiableOn (s:=(univ:Set ℂ))).analyticAt (by simp)
  let s:=hAn'.hasStrictDerivAt
  let L:=s.localInverse (criticalIter d a) _ _ hD
  obtain ⟨N,hN,hNo,hzN⟩:=_root_.mem_nhds_iff.mp (s.eventually_left_inverse hD)
  let V:=O∩H⁻¹'N
  have hV:IsOpen V:=hO.inter (hNo.preimage H.continuous)
  have hzV:z∈V:=⟨hz,hzN⟩
  have hInj:InjOn g V:=by
    intro w hw v hv he
    have hE:criticalIter d a (H w)=criticalIter d a (H v):=by rw[←hConj w hw.1,←hConj v hv.1,he]
    exact H.injective (by rw[←hN hw.2,←hN hv.2,hE])
  exact ProperExterior.deriv_ne_zero_of_injOn hV (hg.mono inter_subset_left) hInj hzV

/-- One fixed set of actual physical band heights, chosen before all
nearby parameters. h is the source cap, dh the target cap, [b,c]
the active upper seed band, [a,b] the cutoff plateau, and (ℓ,u)
the common external overlap containing both true contours. -/
theorem actual_physical_green_heights {d:ℕ}(hd:2≤d){ξ:ℝ}(hξ:0<ξ):
    ∃a' a ℓ h b c u:ℝ,
      0<a'∧a'<a∧a<ℓ∧ℓ<h∧h<b∧b<c∧c<(d:ℝ)*ℓ∧
      (d:ℝ)*h<u∧u<ξ:=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
  have hd0:0<(d:ℝ):=by linarith
  let h:=ξ/(4*(d:ℝ))
  have hh:0<h:=by dsimp[h];positivity
  have hdh:(d:ℝ)*h=ξ/4:=by dsimp[h];field_simp <;> ring
  have hlt:h<(d:ℝ)*h:=by nlinarith
  let b:ℝ:=(h+(d:ℝ)*h)/2
  let c:ℝ:=(b+(d:ℝ)*h)/2
  have hhb:h<b:=by dsimp[b];linarith
  have hbd:b<(d:ℝ)*h:=by dsimp[b];linarith
  have hbc:b<c:=by dsimp[c];linarith
  have hcd:c<(d:ℝ)*h:=by dsimp[c];linarith
  have hch:c/(d:ℝ)<h:=(div_lt_iff₀ hd0).2 (by linarith)
  let ℓ:ℝ:=(c/(d:ℝ)+h)/2
  have hc0:0<c:=hh.trans (hhb.trans hbc)
  have hl:0<ℓ:=by dsimp[ℓ];positivity
  have hlh:ℓ<h:=by dsimp[ℓ];linarith
  have hcl:c<(d:ℝ)*ℓ:=by
    have h1:c/(d:ℝ)<ℓ:=by dsimp[ℓ];linarith
    linarith[(div_lt_iff₀ hd0).1 h1]
  let u:ℝ:=ξ/2
  refine ⟨ℓ/4,ℓ/2,ℓ,h,b,c,u,?_,?_,?_,hlh,hhb,hbc,hcl,?_,?_⟩ <;>
    (try dsimp[u]) <;> linarith

/-- Fixed physical regular compact containing plateau, cutoff and
upper band (hence all Banach interpolation domains). The matching
inner collar contains the actual full source frontier, and g maps
it into the SAME outer overlap with heights above cutoff. -/
theorem actual_physical_green_band_geometry {d:ℕ}(hd:2≤d){a₀:ℂ}(ha₀:a₀∈multibrotSet d)
    (H:ℂ≃ₜℂ){O:Set ℂ}(hO:IsOpen O){g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a₀ (H z))
    {ξ:ℝ}(hCap:{z:ℂ|greenPotential d a₀ z<ξ}⊆H '' O)
    {a' a ℓ h b c u:ℝ}
    (ha':0<a')(haa:a'<a)(hal:a<ℓ)(hlh:ℓ<h)(hhb:h<b)
    (hbc:b<c)(hcl:c<(d:ℝ)*ℓ)(hdu:(d:ℝ)*h<u)(huξ:u<ξ):
    let τ:=physicalGreen d a₀ H
    let S:={z:ℂ|τ z∈Icc a' u}
    let K:={z:ℂ|τ z∈Icc a b}
    let V:={z:ℂ|τ z∈Ioo a' c}
    let B:={z:ℂ|τ z∈Icc b c}
    let W:={z:ℂ|τ z∈Ioo ℓ (min b (u/(d:ℝ)))}
    IsCompact S∧S⊆O∧(∀z∈S,deriv g z≠0)∧
      IsCompact K∧IsOpen V∧K⊆V∧IsCompact (closure V)∧closure V⊆S∧
      IsCompact B∧B⊆closure V∧
      IsOpen W∧frontier {z:ℂ|τ z<h}⊆W∧W⊆K∧
      (∀z∈W, c<τ (g z)∧τ (g z)<u):=by
  dsimp only
  let τ:=physicalGreen d a₀ H
  let S:={z:ℂ|τ z∈Icc a' u}
  let K:={z:ℂ|τ z∈Icc a b}
  let V:={z:ℂ|τ z∈Ioo a' c}
  let B:={z:ℂ|τ z∈Icc b c}
  let W:={z:ℂ|τ z∈Ioo ℓ (min b (u/(d:ℝ)))}
  have hdR:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
  have hd0:0<(d:ℝ):=by linarith
  have hcU:c<u:=by
    have he: (d:ℝ)*ℓ<(d:ℝ)*h:=mul_lt_mul_of_pos_left hlh hd0
    linarith
  have hτ:=physicalGreen_continuous hd a₀ H
  have hS:IsCompact S:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hSO:S⊆O:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hCap (show greenPotential d a₀ (H z)<ξ from hz.2.trans_lt huξ)
    exact H.injective he ▸ hw
  have hReg:∀z∈S,deriv g z≠0:=fun z hz=>
    physicalGreen_regular hd ha₀ H hO hg hConj (hSO hz) (ha'.trans_le hz.1)
  have hK:IsCompact K:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hV:IsOpen V:=isOpen_Ioo.preimage hτ
  have hKV:K⊆V:=fun z hz=>⟨haa.trans_le hz.1,hz.2.trans_lt hbc⟩
  have hVC:closure V⊆S:=closure_minimal
    (fun z hz=>⟨hz.1.le,hz.2.le.trans hcU.le⟩) (isClosed_Icc.preimage hτ)
  have hVc:IsCompact (closure V):=hS.of_isClosed_subset isClosed_closure hVC
  have hB:IsCompact B:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hBCl:B⊆closure V:=by
    intro z hz
    have hbz:a'<τ z:=haa.trans (hal.trans (hlh.trans (hhb.trans_le hz.1)))
    rcases lt_or_eq_of_le hz.2 with hlt|he
    · exact subset_closure (show z∈V from ⟨hbz,hlt⟩)
    · have hc0:0<c:=ha'.trans (haa.trans (hal.trans (hlh.trans (hhb.trans hbc))))
      have hFr:=physicalGreen_frontier hd ha₀ H hc0
      have hzFr:z∈frontier {w:ℂ|τ w<c}:=by rw[show {w:ℂ|τ w<c}={w|physicalGreen d a₀ H w<c} from rfl,hFr];exact he
      apply _root_.mem_closure_iff.2
      intro N hN hzN
      obtain ⟨w,hwN,hwC⟩:=_root_.mem_closure_iff.1 hzFr.1
        (N∩{w:ℂ|a'<τ w}) (hN.inter (isOpen_lt continuous_const hτ)) ⟨hzN,hbz⟩
      exact ⟨w,hwN.1,⟨hwN.2,hwC⟩⟩
  have hW:IsOpen W:=isOpen_Ioo.preimage hτ
  have hWFr:frontier {z:ℂ|τ z<h}⊆W:=by
    have hh0:0<h:=ha'.trans (haa.trans (hal.trans hlh))
    rw[physicalGreen_frontier hd ha₀ H hh0]
    intro z hz
    refine ⟨by change ℓ<τ z;rw[show τ z=h from hz];exact hlh,?_⟩
    change τ z<min b (u/(d:ℝ))
    rw[show τ z=h from hz,lt_min_iff]
    exact ⟨hhb,(lt_div_iff₀ hd0).2 (by linarith)⟩
  have hWK:W⊆K:=fun z hz=>⟨hal.le.trans hz.1.le,hz.2.le.trans (min_le_left _ _)⟩
  refine ⟨hS,hSO,hReg,hK,hV,hKV,hVc,hVC,hB,hBCl,hW,hWFr,hWK,?_⟩
  intro z hz
  have hzS:z∈S:=hVC (subset_closure (hKV (hWK hz)))
  have he:τ (g z)=(d:ℝ)*τ z:=by
    dsimp[τ,physicalGreen]
    rw[hConj z (hSO hzS),greenPotential_step d hd]
  change c<τ (g z) ∧ τ (g z)<u
  rw[he]
  exact ⟨hcl.trans (mul_lt_mul_of_pos_left hz.1 hd0),
    by
      have h1:τ z<u/(d:ℝ):=hz.2.trans_le (min_le_right _ _)
      linarith[(lt_div_iff₀ hd0).1 h1]⟩

end GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
