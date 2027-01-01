/-  Proper slide of a literal raw gap on the AL analytic sheet
already fixed by its exact joint route. The slide is in the actual
full fine domain, not just a path with the same compact endpoints. -/
module
public import GeneralMultibrot.ActualALPrescribedMetricStarRegistry
public import GeneralMultibrot.ActualALWideSheetAtlas
public import GeneralMultibrot.ActualPrimitiveSegmentClassCoreRecovery
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALMixedProperRectangleSlide
open GeneralMultibrot.ActualALFullRectangleProperSlide
open GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery (phom_trans)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_H4_same_sheet_proper_slide
    {p m e:ℕ}{Y X:Set ℂ}{N:Option (Fin p)→Filter ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    {H:Sys Y N P h}(a:Fin m→Arc P h)(M:∀i,FullMarkedFlower H (a i))
    (Wset:Finset (Fin m)){F:ℂ→ℂ}(B:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)
    (Fm:MapsTo F X Y)(Fc:Continuous Fm.restrict)
    (k:Wset)(j:Fin e)(hw:5<(M k.val).M.R.W)
    (hAvoidEnds:∀C:Set ℂ,IsCompact C→C⊆Y→Cᶜ∈N (a k.val).e∧Cᶜ∈N (a k.val).f)
    {u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u (Ioo 0 1))
    (um:MapsTo u (Ioo 0 1) (Bx (M k.val).M.R.W))
    {x y:ℝ}(hx:x∈Icc 2 ((M k.val).M.R.W-2))(hy:y∈Ioo 0 (M k.val).M.R.W)
    (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I)))
    (hPath:∀r∈Ioo (0:ℝ) 1,g r=B.L k j (u r)):
    ∃D₁:I×J→X,IsProperMap D₁∧(∀t:J,(D₁ (0,t):ℂ)=g t)∧
      ∀t:J,(D₁ (1,t):ℂ)=B.Q k j ((((M k.val).M.R.W/2:ℝ):ℂ)+(t.1:ℂ)*Complex.I):=by
  let M0:=M k.val
  let W:=M0.M.R.W
  let Z:=Ioo (1:ℝ) (W-1) ×ℂ Ioo 0 1
  obtain ⟨U,hU0,hU1,hU⟩:=actual_complete_strip_path (h:=1) (e:=0) (f:=1) ud.continuousOn
    (fun t ht=>(um ht).2) h0 h1 (by simp) (by simp)
  let c₀:C(I,ℂ):=⟨fun t=>(W/2:ℝ)+(t.1:ℂ)*Complex.I,by fun_prop⟩
  have hHalf:W/2∈Ioo 1 (W-1):=⟨by dsimp[W,M0];linarith,by dsimp[W,M0];linarith⟩
  have hZ(t:J):c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩∈Z:=by
    change (c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩).re∈Ioo 1 (W-1)∧
      (c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩).im∈Ioo (0:ℝ) 1
    simpa [c₀] using (And.intro hHalf t.2)
  have hZA:Z⊆Bx W:=fun w hw=>⟨⟨by linarith[hw.1.1],by linarith[hw.1.2]⟩,hw.2⟩
  have hUa:∀t∈Ioo (0:I) 1,U.path t∈Bx W:=fun t ht=>(hU t ht).symm ▸ um ht
  have hC₀:∀t∈Ioo (0:I) 1,c₀ t∈Bx W:=fun t ht=>hZA (hZ ⟨t.1,ht⟩)
  have hx':x∈Ioo 0 W:=⟨by linarith[hx.1],by dsimp[W,M0];linarith[hx.2]⟩
  have hHalf':W/2∈Ioo 0 W:=⟨by linarith[hHalf.1],by linarith[hHalf.2]⟩
  obtain ⟨D,hD,hDrel⟩:=actual_AL_mixed_rectangle_proper_slide_literal M0 hAvoidEnds U.path c₀ hUa hC₀
    (by rw[hU0];simpa using hx') (by simpa[c₀,W] using hHalf')
    (by rw[hU1];simpa using hy) (by simpa[c₀,W] using hHalf')
  let C:I×J→ℂ:=fun z=>(1-(z.1:ℝ)) • U.path ⟨z.2.1,z.2.2.1.le,z.2.2.2.le⟩+
      (z.1:ℝ) • c₀ ⟨z.2.1,z.2.2.1.le,z.2.2.2.le⟩
  have hCa(z:I×J):C z∈Bx W:=
    (((convex_Ioo 0 W).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm))
      (hUa _ z.2.2) (hC₀ _ z.2.2) (one_sub_nonneg z.1) (nonneg z.1) (sub_add_cancel _ _)
  have hCc:Continuous C:=by unfold C;fun_prop
  let D₁:I×J→X:=fun z=>⟨B.L k j (C z),(B.fullLift k j).2.1 (hCa z)⟩
  have hD₁c:Continuous D₁:=(((B.fullLift k j).1.continuousOn.comp_continuous hCc hCa).subtype_mk _)
  have hSq(z:I×J):MapsTo.restrict F X Y Fm (D₁ z)=D z:=by
    apply Subtype.ext
    exact ((B.fullLift k j).2.2.1 _ (hCa z)).trans (hDrel z.1 z.2).symm
  have hProp:IsProperMap D₁:=isProperMap_of_comp_of_t2 hD₁c Fc (by
    have he:Fm.restrict∘D₁=D:=funext hSq
    rw[he];exact hD)
  refine ⟨D₁,hProp,?_,?_⟩
  · intro t
    have he:C (0,t)=u t:=by simp [C];exact hU ⟨t.1,t.2.1.le,t.2.2.le⟩ t.2
    change B.L k j (C (0,t))=g t
    rw[he,←hPath _ t.2]
  · intro t
    have he:C (1,t)=c₀ ⟨t.1,t.2.1.le,t.2.2.le⟩:=by simp [C]
    change B.L k j (C (1,t))=_
    rw[he,(B.fullLift k j).2.2.2 (hZ t)]
    rfl

/-- Glue the literal square from the raw path to the fixed trim
vertical, and its proven fixed-class anchor square. Both proper
maps share exactly that real trim coordinate at the seam. -/
theorem actual_H4_join_same_sheet_anchor
    {X:Set ℂ}{γ β:C(I,ℂ)}{q:J→ℂ}
    (L M:I×J→X)(hL:IsProperMap L)(hM:IsProperMap M)
    (h0:∀t:J,(L (0,t):ℂ)=γ ⟨t.1,t.2.1.le,t.2.2.le⟩)
    (hL1:∀t:J,(L (1,t):ℂ)=q t)(hM0:∀t:J,(M (0,t):ℂ)=q t)
    (h1:∀t:J,(M (1,t):ℂ)=β ⟨t.1,t.2.1.le,t.2.2.le⟩):
    ∃H:I×J→X,IsProperMap H∧
      (∀t:J,(H (0,t):ℂ)=γ ⟨t.1,t.2.1.le,t.2.2.le⟩)∧
       ∀t:J,(H (1,t):ℂ)=β ⟨t.1,t.2.1.le,t.2.2.le⟩:=by
  let a:J→X:=fun t=>L (0,t)
  let b:J→X:=fun t=>L (1,t)
  let c:J→X:=fun t=>M (1,t)
  have hm:∀t:J,M (0,t)=b t:=fun t=>Subtype.ext ((hM0 t).trans (hL1 t).symm)
  obtain ⟨D,hD,hD0,hD1⟩:=GeneralMultibrot.ActualPrimitivePHomJoinRecovery.phom_trans
    (show PHom a b from ⟨L,hL,fun _=>rfl,fun _=>rfl⟩)
    (show PHom b c from ⟨M,hM,hm,fun _=>rfl⟩)
  exact ⟨D,hD,fun t=>(congrArg Subtype.val (hD0 t)).trans (h0 t),
    fun t=>(congrArg Subtype.val (hD1 t)).trans (h1 t)⟩
end GeneralMultibrot.ActualNormalizedFilledEnd
