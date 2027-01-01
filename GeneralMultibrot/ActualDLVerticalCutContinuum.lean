/-
DL5. Actual strip cut separates ANY compact connected added obstacle,
not merely path-connected obstacles. A compact positive thickening
avoiding the cut provides a path after a small vertical translation.
We use the genuine strip vertical crosscut theorem on that path.
-/
module
public import GeneralMultibrot.CanonicalActualStripMarkBlock
public import GeneralMultibrot.CanonicalProperAvoidanceSplice

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- A genuine simple vertical cut blocks a compact preconnected
continuum in the lower-closed strip whose lower marks straddle it. -/
theorem actual_vertical_cut_blocks_attached_continuum {h:ℝ}(hh:0<h)
    {J K:Set ℝ}(α:ProperIdealPath h 0 h J K)(hα:Injective α.path)
    {C:Set ℂ}(hc:IsCompact C)(hpre:IsPreconnected C)
    (hC:∀z∈C,0≤z.im∧z.im<h){x y:ℝ}
    (hx:(x:ℂ)∈C)(hy:(y:ℂ)∈C)
    (hxy:x<(α.path 0).re∧(α.path 0).re<y):
    (C∩range α.path).Nonempty:=by
  by_contra hn
  let V:Set ℂ:={z:ℂ|z.im<h}\(range α.path)
  have hVo:IsOpen V:= (isOpen_lt continuous_im continuous_const).sdiff (isCompact_range α.path.continuous).isClosed
  have hCV:C⊆V:=fun z hz=>⟨(hC z hz).2,fun hA=>hn ⟨z,hz,hA⟩⟩
  obtain ⟨δ,hδ,hδV⟩:=hc.exists_thickening_subset_open hVo hCV
  let ε:ℝ:=δ/2
  have hε:0<ε:=by dsimp [ε];positivity
  have hεδ:ε<δ:=by dsimp [ε];linarith
  let T:ℂ→ℂ:=fun z=>z+(ε:ℂ)*Complex.I
  have hTc:Continuous T:=by dsimp [T];fun_prop
  have hshift:∀z∈C,∀t∈Icc (0:ℝ) ε,z+(t:ℂ)*Complex.I∈V:=by
    intro z hz t ht
    apply hδV
    refine Metric.mem_thickening_iff.mpr ⟨z,hz,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hεδ
  let W:=S h∩(range α.path)ᶜ
  have hWo:IsOpen W:=(isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const) |>.inter (isCompact_range α.path.continuous).isClosed.isOpen_compl
  have hTW:T '' C⊆W:=by
    rintro _ ⟨z,hz,rfl⟩
    have hv:=hshift z hz ε ⟨hε.le,le_rfl⟩
    refine ⟨⟨?_,hv.1⟩,hv.2⟩
    change 0<(z+(ε:ℂ)*Complex.I).im
    simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
    linarith [(hC z hz).1]
  have hTx:T (x:ℂ)∈T '' C:=mem_image_of_mem T hx
  have hTy:T (y:ℂ)∈T '' C:=mem_image_of_mem T hy
  have hComp:= (hpre.image T hTc.continuousOn).subset_connectedComponentIn hTx hTW
  have hUo:IsOpen (connectedComponentIn W (T (x:ℂ))):=hWo.connectedComponentIn
  have hUc:IsConnected (connectedComponentIn W (T (x:ℂ))):=isConnected_connectedComponentIn_iff.mpr (hTW hTx)
  obtain ⟨γ,hγ⟩:=(hUo.isConnected_iff_isPathConnected.mp hUc).joinedIn (T (x:ℂ)) (hComp hTx) (T (y:ℂ)) (hComp hTy)
  have hγW:∀t,γ t∈W:=fun t=>connectedComponentIn_subset _ _ (hγ t)
  let z:S h:=⟨T (x:ℂ),(hTW hTx).1⟩
  let w:S h:=⟨T (y:ℂ),(hTW hTy).1⟩
  let μ:Path z w:=⟨⟨fun t=>⟨γ t,(hγW t).1⟩,γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source,Subtype.ext γ.target⟩
  let A:Path (x:ℂ) (z:ℂ):=⟨⟨fun t=>(x:ℂ)+((t:ℝ)*ε:ℝ)*Complex.I,by fun_prop⟩,by simp,by simp [z,T]⟩
  let B:Path (y:ℂ) (w:ℂ):=⟨⟨fun t=>(y:ℂ)+((t:ℝ)*ε:ℝ)*Complex.I,by fun_prop⟩,by simp,by simp [w,T]⟩
  let D:=(range α.path)ᶜ
  have hVertical:∀u:ℝ,(u:ℂ)∈C→∀t:I,0<t→∃ht:(u:ℂ)+((t:ℝ)*ε:ℝ)*Complex.I∈S h,
      ((↑(⟨(u:ℂ)+((t:ℝ)*ε:ℝ)*Complex.I,ht⟩:S h)):ℂ)∈D:=by
    intro u hu t ht
    have hv:=hshift (u:ℂ) hu ((t:ℝ)*ε) ⟨mul_nonneg t.2.1 hε.le,
      mul_le_of_le_one_left hε.le t.2.2⟩
    refine ⟨⟨?_,hv.1⟩,hv.2⟩
    simpa using (mul_pos (show (0:ℝ)<(t:ℝ) from ht) hε)
  have hA:∀t:I,0<t→∃ht:A t∈S h,((↑(⟨A t,ht⟩:S h)):ℂ)∈D:=hVertical x hx
  have hB:∀t:I,t<1→∃ht:B.symm t∈S h,((↑(⟨B.symm t,ht⟩:S h)):ℂ)∈D:=by
    intro t ht
    exact hVertical y hy (unitInterval.symm t) (by change 0<1-(t:ℝ);exact sub_pos.mpr ht)
  have hx0:((x:ℂ).re∈(univ:Set ℝ))∧(x:ℂ).im=0:=by simp
  have hy0:((y:ℂ).re∈(univ:Set ℝ))∧(y:ℂ).im=0:=by simp
  obtain ⟨β,hβ0,hβ1,hβD⟩ := actual_proper_avoiding_splice (p := Subtype.val) (D := D) hx0 hy0 A μ B.symm hA (fun t=>(hγW t).2) hB
  have hord:(β.path 0).re<(α.path 0).re∧(α.path 0).re<(β.path 1).re:=by
    rw [hβ0,hβ1];simpa using hxy
  obtain ⟨s,hs,t,ht,he⟩:=actual_vertical_cut_blocks_lower_path hh α β hα hord
  exact hβD t ht ⟨s,he⟩

end GeneralMultibrot.ActualDLRealAttachment
