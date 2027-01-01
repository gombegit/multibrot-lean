/- Correct local child ring at the critical petal. Its hole is the
ENTIRE critical inverse of the next child, not the generally
smaller original physical child. The original child lies inside
the enlarged hole, which remains inside the selected true
prepetal and is compact, full and connected. Noncritical holes
are unchanged. -/
module
public import GeneralMultibrot.ActualPowerPetalChildRingCover
public import GeneralMultibrot.ActualFineIslandComponentChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_power_enlarged_child_ring_cover {d:ℕ}(hd:2≤d)
    {Q B K Z X₀ Y₀:Set ℂ}(hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hZ:IsCompact Z)(hZc:IsPreconnected Z)(hZf:IsPreconnected Zᶜ)(hZn:Z.Nontrivial)
    (hKB:K⊆B)(hZQ:Z⊆Q)
    {a:ℂ}(ha:a^d∈Q\Z)
    (hBcomp:connectedComponentIn ((fun z:ℂ=>z^d)⁻¹'Q) a=B)
    (hKimage:(fun z:ℂ=>z^d) '' K=Z)
    (hFullQ:(0:ℂ)∈Q→(fun z:ℂ=>z^d)⁻¹'Q=B)
    (hCritical:(0:ℂ)∈Q→(0:ℂ)∈Z)
    (C:InverseCollar d 1 0 B Q X₀ Y₀):
    let e:=if (0:ℂ)∈Q then d else 1
    ∃K':Set ℂ,K⊆K'∧K'⊆B∧IsCompact K'∧IsPreconnected K'∧IsPreconnected K'ᶜ∧K'.Nontrivial∧(fun z:ℂ=>z^d) '' K'=Z∧
      ∃ A₀:RingCoordinates C.U K',∃ A₁:RingCoordinates C.V Z,
      Nonempty (ActualWaveReturnCover A₀ A₁ (fun z:ℂ=>z^d) e):=by
  intro e
  let g:ℂ→ℂ:=fun z=>z^d
  have hg:criticalIter d 0=g:=by funext z;simp[criticalIter,g]
  have hg1:((criticalIter d 0)^[1])=g:=by rw[iterate_one,hg]
  by_cases h0:(0:ℂ)∈Q
  · let K':=g⁻¹'Z
    have hKK:K⊆K':=fun z hz=>show g z∈Z from hKimage ▸ mem_image_of_mem g hz
    have hK'B:K'⊆B:=(preimage_mono hZQ).trans (hFullQ h0).le
    have h0Z:=hCritical h0
    have hz:g 0∈Z:=by simpa[g,zero_pow (by omega:d≠0)] using h0Z
    have hZconn:IsConnected Z:=⟨hZn.nonempty,hZc⟩
    have hShape:=actual_one_step_fine_island_shape hd (0:ℂ) hZ hZconn hZf hZn
      (show criticalIter d 0 0∈Z by rwa[hg])
    have hC':connectedComponentIn (((criticalIter d 0)^[1])⁻¹'Z) 0=K':=by
      rw[hg1]
      simpa only [hg] using hShape.1 h0Z
    have hProp:=actual_inverse_component_compact_full (t:=1) hd (0:ℂ) hZ hZf
      (show ((criticalIter d 0)^[1]) 0∈Z by rwa[hg1])
    dsimp only at hProp
    rw[hC'] at hProp
    have hK'n:K'.Nontrivial:=hKn.mono hKK
    have hK'image:g '' K'=Z:=subset_antisymm (image_preimage_subset _ _) (hKimage ▸ image_mono hKK)
    obtain ⟨A₀,A₁,F⟩:=actual_power_petal_child_ring_cover hd hQ hQc hQf hQn
      hProp.1 hProp.2.1.isPreconnected hProp.2.2 hK'n hZ hZc hZf hZn hK'B hZQ ha hBcomp hK'image
      (fun _=>⟨h0Z,rfl⟩) C
    exact ⟨K',hKK,hK'B,hProp.1,hProp.2.1.isPreconnected,hProp.2.2,hK'n,hK'image,A₀,A₁,F⟩
  · obtain ⟨A₀,A₁,F⟩:=actual_power_petal_child_ring_cover hd hQ hQc hQf hQn
      hK hKc hKf hKn hZ hZc hZf hZn hKB hZQ ha hBcomp hKimage
      (fun h=>False.elim (h0 h)) C
    exact ⟨K,subset_rfl,hKB,hK,hKc,hKf,hKn,hKimage,A₀,A₁,F⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
