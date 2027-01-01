/- A genuine physical rectangle admits a consistent filled
normalization from its prescribed landed side. A low actual
peripheral lift pins the image to the true physical chart at that
side. Uniqueness is local in the holomorphic filled projection,
not false global injectivity outside the filled cap. -/
module
public import GeneralMultibrot.ActualCrossOuterRayGerm
public import GeneralMultibrot.ActualFilledReturnCommutation
public import GeneralMultibrot.ActualFilledNormalizedRingLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_filled_physical_sector_lift {Y K:Set ℂ}(B:FilledEnd Y K)(hY:IsOpen Y)
    {b:ℂ}(D:DiskCoordinates B.D b)
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {S₀:Set E}(hS₀:Convex ℝ S₀){g:E→ℂ}(hgd:ContinuousOn g S₀)(hgm:MapsTo g S₀ Y)
    {a:ℂ}(ha:a∈K){γ:ℝ→E}{ray:ℝ→ℂ}{ε:ℝ}(hε:0<ε)
    (hγc:ContinuousOn γ (Ioo 0 ε))(hγm:MapsTo γ (Ioo 0 ε) S₀)
    (hrayc:ContinuousOn ray (Ioo 0 ε))(hRay:∀s∈Ioo 0 ε,g (γ s)=ray s)
    (hRay0:Tendsto ray (𝓝[>] 0) (𝓝 a)):
    ∃L:E→ℂ,ContinuousOn L S₀∧MapsTo L S₀ (ball (0:ℂ) 1\D.ψ '' B.C)∧
      (∀z∈S₀,B.Q (D.φ (L z))=g z)∧
      (∀ᶠ s:ℝ in 𝓝[>] 0,L (γ s)=D.ψ (B.H (ray s)))∧
      Tendsto (fun s=>L (γ s)) (𝓝[>] 0) (𝓝 (D.ψ (B.H a))):=by
  let O:=B.H '' B.V
  have hOo:IsOpen O:=B.H.isOpenMap _ B.Vjordan.isOpen
  have hCO:B.C⊆O:=B.HC ▸ image_mono B.KV
  obtain ⟨τ,hτ,hLow⟩:=B.low O (hOo.mem_nhdsSet.2 hCO)
  obtain ⟨W,hW,hWO⟩:=B.U.onto τ hτ
  have hRayW:∀ᶠ s:ℝ in 𝓝[>] 0,ray s∈W:=hRay0 (mem_nhdsSet_iff_forall.1 hW a ha)
  obtain ⟨δ₀,hδ₀,hδV⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hRay0 (B.Vjordan.isOpen.mem_nhds (B.KV ha)))
  let δ:=min ε δ₀
  have hδ:0<δ:=lt_min hε hδ₀
  have hδE:Ioo (0:ℝ) δ⊆Ioo 0 ε:=Ioo_subset_Ioo_right (min_le_left _ _)
  have hδ₀':Ioo (0:ℝ) δ⊆Ioo 0 δ₀:=Ioo_subset_Ioo_right (min_le_right _ _)
  obtain ⟨s₀,hs₀,hsW⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and hRayW).exists
  have hsE:=hδE hs₀
  have hsy:ray s₀∈Y:=hRay _ hsE ▸ hgm (hγm hsE)
  obtain ⟨z₀,hz₀,hzP⟩:=hWO ⟨hsW,hsy⟩
  have hzS:z₀∈S B.h:=S_mono (min_le_right _ _) hz₀
  let P:=B.P ∘ ds B.h
  have hP:Univ Y P:=actual_end_disk_cover B.U.af
  have hzC:cs B.h z₀∈ball 0 1:=cs_mem B.U.af.h_pos hzS
  obtain ⟨T,Tc,Tm,Te,T0⟩:=actual_lift_convex hP hY hS₀ hgd hgm (hγm hsE) hzC
    (by change B.P (ds B.h (cs B.h z₀))=g (γ s₀);rw[ds_cs B.U.af.h_pos hzS,hzP,hRay _ hsE])
  let U:=ds B.h ∘ T
  have hUc:ContinuousOn U S₀:=(ds_diff B.h).continuousOn.comp Tc Tm
  have hUm:MapsTo U S₀ (S B.h):=fun z hz=>ds_mem B.U.af.h_pos (Tm hz)
  have hUe:∀z∈S₀,B.P (U z)=g z:=Te
  have hU0:U (γ s₀)=z₀:=by change ds B.h (T (γ s₀))=z₀;rw[T0,ds_cs B.U.af.h_pos hzS]
  let J:=fun z=>B.J (annularExp (-I*U z))
  have hArg:MapsTo (fun z=>annularExp (-I*U z)) S₀ (roundAnnulus B.h):=
    fun z hz=>annularExp_maps (rotate_to_vertical (hUm hz))
  have hJc:ContinuousOn J S₀:=B.Jdiff.continuousOn.comp
    ((show Continuous annularExp by unfold annularExp; fun_prop).comp_continuousOn (continuousOn_const.mul hUc)) hArg
  have hJm:MapsTo J S₀ (B.D\B.C):=B.Jbij.mapsTo.comp hArg
  have hJe:∀z∈S₀,B.Q (J z)=g z:=by
    intro z hz
    change B.Q (B.J (annularExp (-I*U z)))=g z
    rw[B.Jproj _ (rotate_to_vertical (hUm hz)),show I*(-I*U z)=U z by rw[←mul_assoc,mul_neg,←pow_two,I_sq];ring,hUe _ hz]
  let L:=D.ψ ∘ J
  have hLc:ContinuousOn L S₀:=D.ψd.continuousOn.comp hJc (fun z hz=>(hJm hz).1)
  have hLm:MapsTo L S₀ (ball (0:ℂ) 1\D.ψ '' B.C):=by
    intro z hz
    refine ⟨D.ψb.mapsTo (hJm hz).1,?_⟩
    rintro ⟨v,hv,he⟩
    exact (hJm hz).2 ((D.ψb.injOn (B.CD hv) (hJm hz).1 he) ▸ hv)
  have hLe:∀z∈S₀,B.Q (D.φ (L z))=g z:=by
    intro z hz
    change B.Q (D.φ (D.ψ (J z)))=g z
    rw[D.left _ (hJm hz).1,hJe _ hz]
  have hJpin:J (γ s₀)∈O:=by
    change B.J (annularExp (-I*U (γ s₀)))∈O
    rw[hU0]
    exact hLow _ (rotate_to_vertical hzS) (by simpa[mul_re] using hz₀.2.trans_le (min_le_left _ _))
  have hpin:J (γ s₀)=B.H (ray s₀):=by
    obtain ⟨v,hv,hve⟩:=hJpin
    have he:B.Q (J (γ s₀))=ray s₀:= (hJe _ (hγm hsE)).trans (hRay _ hsE)
    rw[←hve] at he
    have hvr:v=ray s₀:=(B.QH hv).symm.trans he
    rw[←hve,hvr]
  have hBoth : EqOn (J ∘ γ) (B.H ∘ ray) (Ioo 0 δ) := local_lift_eq (q := B.Q) isPreconnected_Ioo
    (hJc.comp (hγc.mono hδE) (hγm.mono_left hδE))
    (B.H.continuous.continuousOn.comp (hrayc.mono hδE) (mapsTo_univ _ _))
    (fun s hs=>by
      have hz := (hJm (hγm (hδE hs))).1
      have hStrict : HasStrictDerivAt B.Q (deriv B.Q (J (γ s))) (J (γ s)) :=
        (B.Qdiff.analyticAt (B.Dopen.mem_nhds hz)).hasStrictDerivAt
      have hInv := hStrict.hasStrictFDerivAt_equiv (B.Qregular _ hz)
      exact ⟨_,(hInv.toOpenPartialHomeomorph B.Q).open_source,hInv.mem_toOpenPartialHomeomorph_source,
        (hInv.toOpenPartialHomeomorph B.Q).injOn⟩)
    (fun s hs=>by
      change B.Q (J (γ s))=B.Q (B.H (ray s))
      rw[hJe _ (hγm (hδE hs)),hRay _ (hδE hs)]
      exact (B.QH (hδV (hδ₀' hs))).symm) hs₀ hpin
  have hGerm:∀ᶠ s:ℝ in 𝓝[>] 0,L (γ s)=D.ψ (B.H (ray s)):=by
    filter_upwards[Ioo_mem_nhdsGT hδ] with s hs
    change D.ψ (J (γ s))=D.ψ (B.H (ray s))
    exact congrArg D.ψ (hBoth hs)
  have hLimit:Tendsto (fun s=>D.ψ (B.H (ray s))) (𝓝[>] 0) (𝓝 (D.ψ (B.H a))):=
    ((D.ψd.differentiableAt (B.Dopen.mem_nhds (B.CD (B.HC ▸ mem_image_of_mem _ ha)))).continuousAt.tendsto.comp
      (B.H.continuous.continuousAt.tendsto.comp hRay0))
  exact ⟨L,hLc,hLm,hLe,hGerm,hLimit.congr' (hGerm.mono fun _ h => h.symm)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
