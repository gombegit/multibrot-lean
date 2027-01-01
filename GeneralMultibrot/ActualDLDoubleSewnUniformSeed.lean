/-
Uniform true low seed for all original selected transverse
labels. The only input is the actual canonical rectangle's
uniform compact-end approach (not local connectivity, boundary
extension, or an independent chosen branch).
Source recovery, awaiting kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
namespace GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem actual_double_sewn_uniform_seed {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (C:FilledEnd Z (R.H ''B))(A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C)
    (hLow:∀O∈𝓝ˢ (T.H ''B₀),∃ε>0,∀z∈Bx r,z.im<ε→q z∈O):
    ∀x∈Ioo (0:ℝ) r,∃ε>0,∃t∈Ioo (0:ℝ) 1,
      ∀x'∈ball x ε,∀u∈Ioc 0 t,linePt x' u∈A.L.L:=by
  let O:=(I.G∘C.Q) '' A.O
  have hOo:IsOpen O:=TauCeti.isOpen_image_of_differentiableOn_of_injOn A.openO (A.L.fdiff.mono A.subO) A.injO
  have hCap:T.H ''B₀⊆O:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨C.H (R.H p),A.capO (mem_image_of_mem _ (mem_image_of_mem _ hp)),A.cap p hp⟩
  obtain ⟨η,hη,hL⟩:=hLow O (hOo.mem_nhdsSet.mpr hCap)
  intro x hx
  let ε:=min x (r-x)/2
  let t:=min η 1/2
  have hε:0<ε:=div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have ht:0<t:=div_pos (lt_min hη one_pos) (by norm_num)
  have ht1:t<1:=by dsimp[t];have :=min_le_right η (1:ℝ);linarith
  have htη:t<η:=by dsimp[t];have :=min_le_left η (1:ℝ);linarith
  refine ⟨ε,hε,t,⟨ht,ht1⟩,?_⟩
  intro x' hx' u hu
  have hDist:|x'-x|<ε:=by rwa [mem_ball,Real.dist_eq] at hx'
  have hx':x'∈Ioo (0:ℝ) r:=by
    have h1:=min_le_left x (r-x)
    have h2:=min_le_right x (r-x)
    have h:=abs_lt.mp hDist
    dsimp [ε] at h
    constructor <;> linarith
  have hu':u∈Ioo (0:ℝ) 1:=⟨hu.1,hu.2.trans_lt ht1⟩
  have hz:linePt x' u∈Bx r:=GeneralMultibrot.CanonicalQuadCore.bx_pt hx' hu'
  rw [A.lowEq]
  exact ⟨hz,hL _ hz (by rw [linePt_im];exact hu.2.trans_lt htη)⟩

end GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
