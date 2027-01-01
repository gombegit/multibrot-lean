/- Fixed Banach domain chosen from the literal normalized base
mated Green chart, before any parameter shrink. All strict room
levels are sampled inside the one verified support-free gap.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open TauCeti GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
set_option autoImplicit false
set_option maxHeartbeats 5000000

def normalizeReference (R:ℂ≃ₜℂ)(u₀:ℂ)(hu₀:u₀≠0):ℂ≃ₜℂ:=
  (Homeomorph.addRight (-R 0)).trans (Homeomorph.mulLeft₀ u₀ hu₀)

theorem normalizeReference_apply (R:ℂ≃ₜℂ)(u₀:ℂ)(hu₀:u₀≠0)(z:ℂ):
    normalizeReference R u₀ hu₀ z=u₀*(z-R 0):=by simp[normalizeReference,sub_eq_add_neg]

theorem normalizeReference_symm (R:ℂ≃ₜℂ)(u₀:ℂ)(hu₀:u₀≠0)(z:ℂ):
    (normalizeReference R u₀ hu₀).symm z=R 0+u₀⁻¹*z:=by
  let N:=normalizeReference R u₀ hu₀
  apply N.injective
  rw[N.apply_symm_apply,normalizeReference_apply,add_sub_cancel_left,
    ←mul_assoc,mul_inv_cancel₀ hu₀,one_mul]

theorem actual_mated_open_cap {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    (R:ℂ≃ₜℂ){r:ℝ}(hr:0<r):
    let V:={z:ℂ|matedGreen d a R z<r}
    IsOpen V∧IsSimplyConnected V∧Bornology.IsBounded V∧
      IsCompact (closure V)∧closure V⊆{z|matedGreen d a R z≤r}∧R 0∈V:=by
  dsimp only
  let t:=matedGreen d a R
  let V:={z:ℂ|t z<r}
  have ht:Continuous t:=matedGreen_continuous hd a R
  have hV:IsOpen V:=isOpen_lt ht continuous_const
  have hVs:IsSimplyConnected V:=R.symm.isSimplyConnected_preimage.mpr
    (actual_green_sublevel_properties hd ha hr).2.1
  have hCl:closure V⊆{z|t z≤r}:=closure_minimal (fun z hz=>(show t z<r from hz).le)
    (isClosed_le ht continuous_const)
  have hK:IsCompact {z|t z≤r}:=by
    have he:{z|t z≤r}={z|t z∈Icc 0 r}:=by
      ext z;exact ⟨fun hz=>⟨matedGreen_nonneg hd a R z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_matedGreenSet hd a R isCompact_Icc
  have hVb:Bornology.IsBounded V:=hK.isBounded.subset (subset_closure.trans hCl)
  refine ⟨hV,hVs,hVb,hVb.isCompact_closure,hCl,?_⟩
  change t (R 0)<r
  simpa[t,matedGreen,greenPotential_zero_of_mem hd ha] using hr

/-- Explicit common source/target room from one actual reference.
The normalized domain W is literally the image of the fixed
reference Green e-cap by its actual affine normalization. -/
theorem actual_fixed_mated_cap_choice
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)(R:ℂ≃ₜℂ)
    {u₀:ℂ}(hu₀:u₀≠0)
    {b c h:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hch:c<(d:ℝ)*h):
    let t:=matedGreen d a R
    let N:=normalizeReference R u₀ hu₀
    ∃l e u v w:ℝ,
      c/(d:ℝ)<l∧l<e∧e<u∧u<v∧v<w∧w<h∧0<l∧u<(d:ℝ)*l∧
      let W:=N '' {z:ℂ|t z<e}
      let Wplus:=N '' {z:ℂ|t z<v}
      let U:={z:ℂ|t z<w}
      IsOpen W∧IsSimplyConnected W∧Bornology.IsBounded W∧(0:ℂ)∈W∧
      IsOpen Wplus∧IsCompact (closure Wplus)∧closure W⊆Wplus∧
      IsOpen U∧IsCompact (closure U)∧R 0∈U∧closure U⊆{z|t z≤w}∧
      (∀z∈closure Wplus,R 0+u₀⁻¹*z∈U)∧
      N '' {z|t z≤l}⊆W∧closure W⊆N '' {z|t z<u}:=by
  dsimp only
  let t:=matedGreen d a R
  let N:=normalizeReference R u₀ hu₀
  let q:=c/(d:ℝ)
  have hdR:0<(d:ℝ):=by positivity
  have hq:0<q:=div_pos (hh.trans (hhb.trans_le hbc)) hdR
  have hqh:q<h:=(div_lt_iff₀ hdR).2 (by rwa [mul_comm h])
  let l:=(5*q+h)/6
  let e:=(4*q+2*h)/6
  let u:=(3*q+3*h)/6
  let v:=(2*q+4*h)/6
  let w:=(q+5*h)/6
  have hql:q<l:=by dsimp[l];linarith
  have hle:l<e:=by dsimp[l,e];linarith
  have heu:e<u:=by dsimp[e,u];linarith
  have huv:u<v:=by dsimp[u,v];linarith
  have hvw:v<w:=by dsimp[v,w];linarith
  have hwh:w<h:=by dsimp[w];linarith
  have hl:0<l:=hq.trans hql
  have hel:0<e:=hl.trans hle
  have hv:0<v:=hel.trans (heu.trans huv)
  have hw:0<w:=hv.trans hvw
  have hud:u<(d:ℝ)*l:=by
    have hcl:c<(d:ℝ)*l:=by rw [mul_comm]; exact (div_lt_iff₀ hdR).1 hql
    exact (huv.trans (hvw.trans hwh)).trans (hhb.trans (hbc.trans_lt hcl))
  let W:=N '' {z:ℂ|t z<e}
  let Wplus:=N '' {z:ℂ|t z<v}
  let U:={z:ℂ|t z<w}
  obtain ⟨hEo,hEs,hEb,hEK,hEC,hE0⟩:=actual_mated_open_cap hd ha R hel
  obtain ⟨hVo,hVs,hVb,hVK,hVC,hV0⟩:=actual_mated_open_cap hd ha R hv
  obtain ⟨hUo,hUs,hUb,hUK,hUC,hU0⟩:=actual_mated_open_cap hd ha R hw
  have hWo:IsOpen W:=N.isOpenMap _ hEo
  have hWs:IsSimplyConnected W:=N.isSimplyConnected_image.2 hEs
  have hWC:closure W=N '' closure {z:ℂ|t z<e}:=(N.image_closure _).symm
  have hWPC:closure Wplus=N '' closure {z:ℂ|t z<v}:=(N.image_closure _).symm
  have hWK:IsCompact (closure W):=by rw[hWC];exact hEK.image N.continuous
  have hWPK:IsCompact (closure Wplus):=by rw[hWPC];exact hVK.image N.continuous
  have hN0:N (R 0)=0:=by rw[normalizeReference_apply,sub_self,mul_zero]
  have hW0:(0:ℂ)∈W:=⟨_,hE0,hN0⟩
  have hWW:closure W⊆Wplus:=by
    rw[hWC]
    exact image_mono (fun z hz=>(hEC hz).trans_lt (heu.trans huv))
  have hRoom:∀z∈closure Wplus,R 0+u₀⁻¹*z∈U:=by
    intro z hz
    rw[hWPC] at hz
    obtain ⟨x,hx,rfl⟩:=hz
    rw[←normalizeReference_symm R u₀ hu₀,N.symm_apply_apply]
    exact (hVC hx).trans_lt hvw
  have hIn:N '' {z:ℂ|t z≤l}⊆W:=image_mono (fun z hz=>hz.trans_lt hle)
  have hOut:closure W⊆N '' {z:ℂ|t z<u}:=by
    rw[hWC];exact image_mono (fun z hz=>(hEC hz).trans_lt heu)
  exact ⟨l,e,u,v,w,hql,hle,heu,huv,hvw,hwh,hl,hud,hWo,hWs,
    hWK.isBounded.subset subset_closure,hW0,N.isOpenMap _ hVo,hWPK,hWW,
    hUo,hUK,hU0,hUC,hRoom,hIn,hOut⟩
end GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
