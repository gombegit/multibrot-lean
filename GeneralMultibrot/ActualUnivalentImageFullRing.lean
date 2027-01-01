/- Fullness of the true compact image of a whole one-hole
continuum under a univalent map on its bounded simply connected
neighborhood. Use the actual connected punctured ring and one
point on the outer frontier; no assumed global extension of
the local inclusion or equality of different compact marks. -/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import Mathlib.Topology.Connected.Clopen
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_univalent_image_full_ring {U K:Set ℂ}(A:RingCoordinates U K)
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hKU:K⊆U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)
    {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f U)(hfi:InjOn f U)
    (hfb:IsBounded (f '' U)):
    IsCompact (f '' K)∧IsPreconnected (f '' K)∧IsPreconnected (f '' K)ᶜ∧(f '' K).Nontrivial:=by
  let W:=f '' U
  let C:=f '' K
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hfd hfi
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hU hUs hfd hfi
  have hCW:C⊆W:=image_mono hKU
  have hCc:IsCompact C:=hK.image_of_continuousOn (hfd.continuousOn.mono hKU)
  have hCcon:IsPreconnected C:=hKc.image _ (hfd.continuousOn.mono hKU)
  have hCn:C.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hKn
    exact ⟨f x,mem_image_of_mem _ hx,f y,mem_image_of_mem _ hy,fun he=>hne (hfi (hKU hx) (hKU hy) he)⟩
  have hD:W\C=f '' (U\K):=by
    ext z;constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,fun h=>hn (mem_image_of_mem _ h)⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨mem_image_of_mem _ hx.1,?_⟩
      rintro ⟨y,hy,he⟩
      exact hx.2 (hfi (hKU hy) hx.1 he ▸ hy)
  have hRing:U\K=A.P '' S A.h:=by
    apply subset_antisymm ?_ A.chart.af.maps.image_subset
    intro z hz
    obtain ⟨w,hw,he⟩:=A.chart.af.surj _ hz
    exact ⟨w,hw,he⟩
  have hUconn:IsPreconnected (U\K):=by
    rw[hRing]
    exact (convex_S _).isPreconnected.image _ A.chart.af.diff.continuousOn
  have hWconn:IsPreconnected (W\C):=hD.symm ▸ hUconn.image _ (hfd.continuousOn.mono sdiff_subset)
  have hWfull:IsPreconnected Wᶜ:=bounded_simplyConnected_full hWo hWs hfb
  have hWn:W.Nonempty:=hCn.nonempty.mono hCW
  have hWu:W≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hfb)
  obtain ⟨z,hz⟩:=nonempty_frontier_iff.2 ⟨hWn,hWu⟩
  have hzW:z∈closure W:=hz.1
  have hzNot:z∉W:=by simpa [frontier,hWo.interior_eq] using hz.2
  have hzC:z∉C:=fun h=>hzNot (hCW h)
  have hzD:z∈closure (W\C):=by
    apply mem_closure_iff_nhds.2
    intro N hN
    have hN':N∩Cᶜ∈𝓝 z:=inter_mem hN (hCc.isClosed.isOpen_compl.mem_nhds hzC)
    obtain ⟨w,hwN,hwW⟩:=mem_closure_iff_nhds.1 hzW _ hN'
    exact ⟨w,hwN.1,⟨hwW,hwN.2⟩⟩
  have hIns:IsPreconnected (insert z (W\C)):=hWconn.subset_closure (subset_insert _ _)
    (by rintro w (rfl|hw);exact hzD;exact subset_closure hw)
  have hAll:Cᶜ=insert z (W\C)∪Wᶜ:=by
    ext w
    constructor
    · intro hw
      by_cases h:w∈W
      · exact Or.inl (Or.inr ⟨h,hw⟩)
      · exact Or.inr h
    · rintro ((rfl|hw)|hw)
      · exact hzC
      · exact hw.2
      · exact fun h=>hw (hCW h)
  have hCfull:IsPreconnected Cᶜ:=by
    rw[hAll]
    exact hIns.union z (mem_insert _ _) hzNot hWfull
  exact ⟨hCc,hCcon,hCfull,hCn⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
