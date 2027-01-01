/- Reversal of the exact genuine annular coordinate at its upper
end: the same physical ring becomes an AF at the outer boundary,
with actual compact exhaustion. No pointwise boundary extension. -/
module
public import GeneralMultibrot.ActualAnnularHeightCoordinate
public import GeneralMultibrot.CanonicalPhysicalEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightCoordinate
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_ring_outer_reversal {K U:Set ℂ}(hU:IsOpen U)(hUb:IsBounded U)
    (hK:IsCompact K)(hKU:K⊆U)(A:RingCoordinates U K):
    let flip:ℂ→ℂ:=fun z=>-z+(A.h:ℂ)*I
    let R:=A.P∘flip
    AF (U\K) (outerF U) R A.h∧
      (∀t>0,∃O∈outerF U,O∩(U\K)⊆R '' S (min t A.h)):=by
  intro flip R
  have hh:=A.chart.af.h_pos
  have hFlip(z:ℂ):flip (flip z)=z:=by dsimp[flip];ring
  have hFlipIm(z:ℂ):(flip z).im=A.h-z.im:=by simp[flip,mul_im];ring
  have hF:MapsTo flip (S A.h) (S A.h):=by
    intro z hz
    change 0<(flip z).im∧(flip z).im<A.h
    rw[hFlipIm];exact ⟨sub_pos.2 hz.2,sub_lt_self _ hz.1⟩
  have hFlipD:DifferentiableOn ℂ flip (S A.h):=by dsimp[flip];fun_prop
  have hRD:DifferentiableOn ℂ R (S A.h):=A.chart.af.diff.comp hFlipD hF
  have hRm:MapsTo R (S A.h) (U\K):=A.chart.af.maps.comp hF
  have hRd:∀z∈S A.h,deriv R z≠0:=by
    intro z hz
    have hf:=((hasDerivAt_id z).neg.add_const ((A.h:ℂ)*I))
    have hDer:=((A.chart.af.diff.differentiableAt ((isOpen_S _).mem_nhds (hF hz))).hasDerivAt).comp z hf
    change deriv R z≠0
    rw[hDer.deriv]
    exact mul_ne_zero (A.chart.af.deriv_ne _ (hF hz)) (by simp)
  have hRp:∀z∈S A.h,R (z+1)=R z:=by
    intro z hz
    change A.P (flip (z+1))=A.P (flip z)
    rw[show flip (z+1)=flip z+(-1:ℤ) by dsimp[flip];push_cast;ring,A.chart.af.per (hF hz) (-1)]
  have hRs:∀w∈U\K,∃z∈S A.h,R z=w:=by
    intro w hw
    obtain ⟨z,hz,he⟩:=A.chart.af.surj _ hw
    refine ⟨flip z,hF hz,?_⟩
    change A.P (flip (flip z))=w
    rw[hFlip,he]
  have hRl:∀C:Set ℂ,IsOpen C→Convex ℝ C→∀g:ℂ→ℂ,DifferentiableOn ℂ g C→MapsTo g C (U\K)→
      ∀z₀∈C,∀a∈S A.h,R a=g z₀→∃G:ℂ→ℂ,DifferentiableOn ℂ G C∧MapsTo G C (S A.h)∧
        (∀z∈C,R (G z)=g z)∧G z₀=a:=by
    intro C hCo hCc g hgd hgm z₀ hz₀ a ha he
    obtain ⟨G,hGd,hGm,hGe,hG0⟩:=A.chart.af.lift C hCo hCc g hgd hgm z₀ hz₀ (flip a) (hF ha) he
    refine ⟨flip∘G,hFlipD.comp hGd hGm,hF.comp hGm,?_,?_⟩
    · intro z hz
      change A.P (flip (flip (G z)))=g z
      rw[hFlip,hGe _ hz]
    · change flip (G z₀)=a
      rw[hG0,hFlip]
  obtain ⟨u,huc,huK,huOut,huY,huP,_⟩:=actual_canonical_ring_height_function hU hK hKU A
  have huR:∀z∈S A.h,u (R z)=1-z.im/A.h:=by
    intro z hz
    change u (A.P (flip z))=_
    rw[huP _ (hF hz),hFlipIm,sub_div,div_self hh.ne']
  have hLow:∀O∈outerF U,∃ε>0,∀z∈S A.h,z.im<ε→R z∈O:=by
    rintro O ⟨C,hCU,hCc,hCO⟩
    by_cases hCn:C.Nonempty
    · obtain ⟨w,hw,hMax⟩:=hCc.exists_isMaxOn hCn huc.continuousOn
      have hM:u w<1:=by
        by_cases h:w∈K
        · rw[huK _ h];norm_num
        · exact (huY _ ⟨hCU hw,h⟩).2
      let δ:=A.h*(1-u w)/2
      have hδ:0<δ:=by dsimp[δ];positivity
      refine ⟨δ,hδ,fun z hz hzδ=>hCO ?_⟩
      intro hzC
      have H:u (R z)≤u w:=hMax (show R z∈C from hzC)
      rw[huR _ hz] at H
      have hL: z.im<A.h*(1-u w):=hzδ.trans (by dsimp[δ];linarith [mul_pos hh (sub_pos.2 hM)])
      have hR:(1-u w)*A.h≤z.im:=by
        have h:= (le_div_iff₀ hh).1 (show 1-u w≤z.im/A.h by linarith)
        exact h
      linarith [mul_comm (1-u w) A.h]
    · exact ⟨1,one_pos,fun z hz _=>hCO (fun H=>hCn ⟨_,H⟩)⟩
  have hInj:∃ε>0,∀z∈S A.h,∀w∈S A.h,z.im<ε→w.im<ε→R z=R w→∃n:ℤ,w=z+n:=by
    refine ⟨A.h,hh,?_⟩
    intro z hz w hw _ _ he
    obtain ⟨n,hn⟩:=A.fibers _ (hF hz) _ (hF hw) he
    refine ⟨-n,?_⟩
    push_cast
    dsimp[flip] at hn
    linear_combination -hn
  refine ⟨⟨hh,hRD,hRm,hRd,hRp,hRs,hRl,hLow,hInj⟩,?_⟩
  intro t ht
  let δ:=min t A.h
  have hδ:0<δ:=lt_min ht hh
  let C:=closure U∩{w:ℂ|u w≤1-δ/A.h}
  have hCc:IsCompact C:=hUb.isCompact_closure.inter_right (isClosed_le huc continuous_const)
  have hCU:C⊆U:=by
    intro w hw
    by_contra h
    have he:=hw.2
    change u w≤1-δ/A.h at he
    rw[huOut _ h] at he
    linarith [div_pos hδ hh]
  refine ⟨Cᶜ,⟨C,hCU,hCc,subset_rfl⟩,?_⟩
  intro w hw
  obtain ⟨z,hz,he⟩:=hRs _ hw.2
  refine ⟨z,⟨hz.1,?_⟩,he⟩
  have hU':w∈U:=hw.2.1
  have hGt:1-δ/A.h<u w:=lt_of_not_ge (fun h=>hw.1 ⟨subset_closure hU',h⟩)
  rw[←he,huR _ hz] at hGt
  have hDiv:z.im/A.h<δ/A.h:=by linarith
  exact (div_lt_div_iff_of_pos_right hh).1 hDiv

end GeneralMultibrot.ActualNormalizedFilledEnd
