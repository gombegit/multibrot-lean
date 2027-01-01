/- At the critical ACTUAL petal (not the smaller child bush),
whole inverse equality follows from its true physical connected
component identity. In the normalized model the inverse of a full
continuum containing the critical value of z^d is connected; its
actual filled-cap projection therefore remains inside the entire
designated physical component. This avoids estimating any global
degree of the old polynomial iterate. -/
module
public import GeneralMultibrot.ActualNormalizedPairAllMarks
public import GeneralMultibrot.ActualFineIslandLocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualFineIslandLocalDegree
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_normalized_critical_petal_full {Y Y' K K' T T':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B){F:ℂ→ℂ}{d:ℕ}(hd:2≤d)(R:MarkedReturn A B F d)
    {p p':ℂ}(C₁:DiskCoordinates A.D p)(C₂:DiskCoordinates B.D p')
    (hPow:∀z∈ball (0:ℂ) 1,C₂.ψ (R.G (C₁.φ z))=z^d)
    (hT:T⊆K')(hT':T'⊆K')
    (hT'c:IsCompact T')(hT'conn:IsPreconnected T')(hT'f:IsPreconnected T'ᶜ)(hT'n:T'.Nontrivial)
    (hF:F '' T=T')
    {a:ℂ}(ha:a∈T)(hComp:T=connectedComponentIn (F⁻¹'T') a)
    (h0:(0:ℂ)∈C₂.ψ '' (B.H '' T')):
    (fun z:ℂ=>z^d)⁻¹'(C₂.ψ '' (B.H '' T'))=C₁.ψ '' (A.H '' T):=by
  let g:ℂ→ℂ:=fun z=>z^d
  let Z:=C₂.ψ '' (B.H '' T')
  let X:=C₁.ψ '' (A.H '' T)
  let S:=g⁻¹'Z
  have h0Z:(0:ℂ)∈Z:=h0
  have hZprop:=actual_normalized_filled_child_topology B C₂ hT' hT'c hT'conn hT'f hT'n
  have hZconn:IsConnected Z:=⟨(hZprop.2.2.2.1).nonempty,hZprop.2.1⟩
  have hZD:Z⊆ball (0:ℂ) 1:=hZprop.2.2.2.2
  have hGmap:g '' X=Z:= (actual_normalized_pair_all_marks A B hK J (by omega:0<d) R C₁ C₂ hPow).2.2.2.2.2.2 T T' hT hT' hF |>.1
  have hXS:X⊆S:=fun z hz=>show g z∈Z from hGmap ▸ mem_image_of_mem g hz
  have hSdisk:S⊆ball (0:ℂ) 1:=by
    intro z hz
    apply mem_ball_zero_iff.2
    by_contra! H
    have HH:=one_le_pow₀ H (n:=d)
    have hN:‖g z‖<1:=mem_ball_zero_iff.1 (hZD hz)
    dsimp[g] at hN
    rw[norm_pow] at hN
    exact (not_lt_of_ge HH) hN
  have hg:criticalIter d 0=g:=by funext z;simp[criticalIter,g]
  have hShape:=actual_one_step_fine_island_shape hd (0:ℂ) hZprop.1 hZconn hZprop.2.2.1 hZprop.2.2.2.1
    (show criticalIter d 0 0∈Z by rw[hg,show g 0=0 by simp[g,zero_pow (by omega:d≠0)]];exact h0Z)
  have hScomp:connectedComponentIn S 0=S:=by
    simpa only [hg] using hShape.1 h0Z
  have hSc:IsPreconnected S:=hScomp ▸ isPreconnected_connectedComponentIn
  have hA0:A.H '' T⊆A.D:=((image_mono (hT.trans hK)).trans A.HC.le).trans A.CD
  have hB0:B.H '' T'⊆B.D:=((image_mono hT').trans B.HC.le).trans B.CD
  have hCap:∀z∈S,C₁.φ z∈A.C:=by
    intro z hz
    have hzD:=hSdisk hz
    obtain ⟨v,hv,he⟩:=hz
    have hEq:R.G (C₁.φ z)=v:=C₂.ψb.injOn (R.maps (C₁.φb.mapsTo hzD)) (hB0 hv)
      ((hPow _ hzD).trans he.symm)
    have hGC:R.G (C₁.φ z)∈B.C:=hEq.symm ▸ ((image_mono hT').trans B.HC.le hv)
    exact (actual_filled_return_full_cap_preimage A B R) ▸
      (show C₁.φ z∈A.D∩R.G⁻¹'B.C from ⟨C₁.φb.mapsTo hzD,hGC⟩)
  let M:ℂ→ℂ:=A.Q∘C₁.φ
  have hMc:ContinuousOn M S:=A.Qdiff.continuousOn.comp (C₁.φd.continuousOn.mono hSdisk)
    (fun z hz=>A.CD (hCap z hz))
  have hMF:MapsTo M S (F⁻¹'T'):=by
    intro z hz
    have hzD:=hSdisk hz
    obtain ⟨v,hv,he⟩:=hz
    obtain ⟨u,hu,rfl⟩:=hv
    have hEq:R.G (C₁.φ z)=B.H u:=C₂.ψb.injOn (R.maps (C₁.φb.mapsTo hzD))
      (hB0 (mem_image_of_mem _ hu)) ((hPow _ hzD).trans he.symm)
    change F (A.Q (C₁.φ z))∈T'
    rw[←R.rel _ (C₁.φb.mapsTo hzD),hEq,show B.Q (B.H u)=u from B.QH (B.KV (hT' hu))]
    exact hu
  have hA:a∈M '' S:=by
    let z:=C₁.ψ (A.H a)
    have hzX:z∈X:=mem_image_of_mem _ (mem_image_of_mem _ ha)
    refine ⟨z,hXS hzX,?_⟩
    change A.Q (C₁.φ (C₁.ψ (A.H a)))=a
    rw[C₁.left _ (hA0 (mem_image_of_mem _ ha))]
    exact A.QH (A.KV (hK (hT ha)))
  have hMT:M '' S⊆T:=by
    rw[hComp]
    exact (hSc.image _ hMc).subset_connectedComponentIn hA hMF.image_subset
  apply subset_antisymm ?_ hXS
  intro z hz
  have hAcap:=hCap z hz
  have hM:=hMT (mem_image_of_mem _ hz)
  have hMark:A.H (M z)∈A.C:=A.HC ▸ mem_image_of_mem _ (hK (hT hM))
  have he:A.H (M z)=C₁.φ z:=A.Qcap.injOn hMark hAcap (A.QH (A.KV (hK (hT hM))))
  exact ⟨A.H (M z),mem_image_of_mem _ hM,(congrArg C₁.ψ he).trans (C₁.right _ (hSdisk hz))⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
