/- Actual normalized parent-only ring geometry. The holomorphic
earlier inclusion has a genuinely unique simple preimage of its
critical-source mark, and sends every inverse-power exterior point
into the same physical parent exterior. -/
module
public import GeneralMultibrot.ActualNormalizedPairAllMarks
public import GeneralMultibrot.ActualNormalizedFilledEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_normalized_parent_outer_geometry {d:ℕ}(hd:0<d){Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B){F:ℂ→ℂ}(R:MarkedReturn A B F d)
    {b:ℂ}(hb:b∈K')(hFb:F b∈K')
    (D₁:DiskCoordinates A.D (A.H b))(D₂:DiskCoordinates B.D (B.H (F b)))
    (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d):
    let T:=D₂.ψ '' (B.H '' K')
    let f:=D₂.ψ∘J.G∘D₁.φ
    (0:ℂ)∈T∧DifferentiableOn ℂ f (ball 0 1)∧f 0∈T∧deriv f 0≠0∧
      (∀z∈ball (0:ℂ) 1,f z=f 0→z=0)∧
      (∀w∈ball (0:ℂ) 1,w^d∈ball (0:ℂ) 1\T→f w∈ball (0:ℂ) 1\T):=by
  intro T f
  let U:=D₁.ψ '' (A.H '' J.O)
  let Bn:=D₁.ψ '' (A.H '' K')
  obtain ⟨hUo,hUD,hfd,hfm,hfi,hAll,hG⟩:=actual_normalized_pair_all_marks A B hK J hd R D₁ D₂ hPow
  have h0Bn:(0:ℂ)∈Bn:=⟨A.H b,mem_image_of_mem _ hb,D₁.ψ0⟩
  have hBU:Bn⊆U:=(hAll _ subset_rfl).1
  have h0U:0∈U:=hBU h0Bn
  have h0T:(0:ℂ)∈T:=⟨B.H (F b),mem_image_of_mem _ hFb,D₂.ψ0⟩
  have hImg:f '' Bn=T:=(hAll _ subset_rfl).2.1
  have hPre:ball (0:ℂ) 1∩f⁻¹'T=Bn:=(hAll _ subset_rfl).2.2
  have hf0:f 0∈T:=hImg ▸ mem_image_of_mem _ h0Bn
  have hSimple:deriv f 0≠0:=ProperExterior.deriv_ne_zero_of_injOn hUo (hfd.mono hUD) hfi h0U
  have hUnique:∀z∈ball (0:ℂ) 1,f z=f 0→z=0:=by
    intro z hz he
    have hzB:z∈Bn:=hPre ▸ ⟨hz,show f z∈T from he.symm ▸ hf0⟩
    exact hfi (hBU hzB) h0U he
  have hPower:∀z∈Bn,z^d∈T:=by
    intro z hz
    obtain ⟨v,⟨w,hw,rfl⟩,rfl⟩:=hz
    have hwD:A.H w∈A.D:=A.CD (A.HC ▸ mem_image_of_mem _ (hK hw))
    have hP:=hPow (D₁.ψ (A.H w)) (D₁.ψb.mapsTo hwD)
    rw[D₁.left _ hwD] at hP
    have hFw:F w∈K':=by
      have hFcap:=R.cap (A.HC ▸ mem_image_of_mem _ (hK hw))
      have hProj:=R.rel (A.H w) hwD
      have hEq:A.Q (A.H w)=w:=A.QH (A.KV (hK hw))
      rw[hEq] at hProj
      obtain ⟨v,hv,he⟩:(R.G (A.H w))∈B.H '' K':=B.HC.symm ▸ hFcap
      have hE:B.Q (B.H v)=v:=B.QH (B.KV hv)
      rw[←he,hE] at hProj
      exact hProj ▸ hv
    rw[actual_marked_return_cap_point A B R (hK hw) hFw] at hP
    rw[←hP]
    exact mem_image_of_mem _ (mem_image_of_mem _ hFw)
  refine ⟨h0T,hfd,hf0,hSimple,hUnique,?_⟩
  intro w hw hwPow
  refine ⟨hfm hw,?_⟩
  intro hf
  have hwB:w∈Bn:=hPre ▸ ⟨hw,hf⟩
  exact hwPow.2 (hPower w hwB)

end GeneralMultibrot.ActualNormalizedFilledEnd
