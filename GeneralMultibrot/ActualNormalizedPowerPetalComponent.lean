/- The true normalized source petal is precisely the connected
preimage component of the target petal. Noncritical petals use
the single genuine inverse branch of z^d; the critical petal uses
the exact full inverse identity of its unicritical return. This
is specialized to the actual normalized power, avoiding an
abstract covering monodromy assertion for the petal. -/
module
public import GeneralMultibrot.ActualDLInverseCollars
public import GeneralMultibrot.ActualFineIslandLocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualDLInverseCollars
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_power_petal_component {d:ℕ}(hd:2≤d)
    {Q B:Set ℂ}(hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hBc:IsPreconnected B)
    {a:ℂ}(ha:a∈B)
    (hImage:(fun z:ℂ=>z^d) '' B=Q)
    (hFull:(0:ℂ)∈Q→(fun z:ℂ=>z^d)⁻¹'Q=B):
    connectedComponentIn ((fun z:ℂ=>z^d)⁻¹'Q) a=B:=by
  let g:ℂ→ℂ:=fun z=>z^d
  have hg:criticalIter d 0=g:=by funext z;simp [criticalIter,g]
  have hMap:MapsTo g B Q:=hImage ▸ mapsTo_image _ _
  have hag:g a∈Q:=hMap ha
  let C:=connectedComponentIn (g⁻¹'Q) a
  have hBC:B⊆C:=hBc.subset_connectedComponentIn ha hMap
  by_cases h0:(0:ℂ)∈Q
  · apply subset_antisymm ?_ hBC
    exact (connectedComponentIn_subset _ _).trans (hFull h0).le
  · have h:=actual_one_step_fine_island_shape hd (0:ℂ) hQ hQc hQf hQn
      (show criticalIter d 0 a∈Q by rwa[hg])
    rw[hg] at h
    have hBij:BijOn g C Q:=h.2 h0
    refine subset_antisymm ?_ hBC
    intro z hz
    obtain ⟨w,hw,he⟩:g z∈g '' B:=hImage.symm ▸ hBij.mapsTo hz
    exact hBij.injOn (hBC hw) hz he ▸ hw

theorem actual_power_petal_inverse_neighborhood {d:ℕ}(hd:2≤d)
    {Q B X₀ Y₀:Set ℂ}(hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hBc:IsPreconnected B){a:ℂ}(ha:a∈B)
    (hImage:(fun z:ℂ=>z^d) '' B=Q)
    (hFull:(0:ℂ)∈Q→(fun z:ℂ=>z^d)⁻¹'Q=B)
    (hX:IsOpen X₀)(hY:IsOpen Y₀)(hBX:B⊆X₀)(hQY:Q⊆Y₀):
    Nonempty (InverseCollar d 1 0 B Q X₀ Y₀):=by
  let g:ℂ→ℂ:=fun z=>z^d
  have hg:((criticalIter d 0)^[1])=g:=by funext z;simp[criticalIter,g]
  have hC:=actual_power_petal_component hd hQ hQc hQf hQn hBc ha hImage hFull
  have haQ:((criticalIter d 0)^[1]) a∈Q:=by
    rw[hg,←hImage];exact mem_image_of_mem _ ha
  have hCB:connectedComponentIn (((criticalIter d 0)^[1])⁻¹'Q) a=B:=by rwa[hg]
  exact hCB ▸ actual_inverse_collar_exists hd 0 hQ hQc.isPreconnected hQf hQn haQ hX hY (hCB.symm ▸ hBX) hQY

end GeneralMultibrot.ActualNormalizedFilledEnd
