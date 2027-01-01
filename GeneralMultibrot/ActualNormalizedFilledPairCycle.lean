/- Literal normalized filled parent pair with the same child family
in both true cap charts. The proper map is exactly z^d after a
unit re-marking; the nonproper map is an actual holomorphic disk map
with exact earlier-child preimages, and the full physical successor
image equation transfers without artificial extra sheets. -/
module
public import GeneralMultibrot.ActualDiskCoordinatesUnitRotate
public import GeneralMultibrot.ActualFilledPairChildCycle
public import GeneralMultibrot.ActualFilledReturnPowerNormal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNestedFilledEndInclusion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_normalized_filled_pair_cycle {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B){F:ℂ→ℂ}{d:ℕ}(R:MarkedReturn A B F d)
    {b:ℂ}(hb:b∈K)(hUnique:∀z∈K,F z=F b→z=b)
    {q:ℕ}(T:Fin q→Set ℂ)(hTK:∀i,T i⊆K')
    (next:Fin q→Fin q)(hF:∀i,F '' T i=T (next i)):
    ∃ C₁:DiskCoordinates A.D (A.H b),∃ C₂:DiskCoordinates B.D (R.G (A.H b)),
      let g:ℂ→ℂ:=fun z=>z^d
      let f:ℂ→ℂ:=C₂.ψ∘J.G∘C₁.φ
      let X:=fun i=>C₁.ψ '' (A.H '' T i)
      let Z:=fun i=>C₂.ψ '' (B.H '' T i)
      let D:=ball (0:ℂ) 1
      (∀z∈D,C₂.ψ (R.G (C₁.φ z))=g z)∧
      DifferentiableOn ℂ f D∧MapsTo f D D∧
      (∀i,X i⊆D∧Z i⊆D)∧
      (∀i,D∩f⁻¹'Z i=X i)∧(∀i,g '' X i=Z (next i)):=by
  have hbC:A.H b∈A.C:=A.HC ▸ mem_image_of_mem _ hb
  obtain ⟨C₁⟩:=actual_disk_coordinates A.Dopen A.Dsimply A.Dbounded (A.CD hbC)
  obtain ⟨C₂₀⟩:=actual_disk_coordinates B.Dopen B.Dsimply B.Dbounded (R.maps (A.CD hbC))
  obtain ⟨ω,hω,hPow⟩:=actual_filled_return_power_normal A B R hb hUnique C₁ C₂₀
  obtain ⟨C₂,hψ,hφ⟩:=actual_disk_coordinates_unit_rotate C₂₀ hω
  have hω0:ω≠0:=norm_pos_iff.1 (by rw [hω];exact one_pos)
  have hPow':∀z∈ball (0:ℂ) 1,C₂.ψ (R.G (C₁.φ z))=z^d:=by
    intro z hz
    rw [hψ,hPow z hz,←mul_assoc,inv_mul_cancel₀ hω0,one_mul]
  refine ⟨C₁,C₂,hPow',?_⟩
  dsimp only
  let g:ℂ→ℂ:=fun z=>z^d
  let f:ℂ→ℂ:=C₂.ψ∘J.G∘C₁.φ
  let X:=fun i=>C₁.ψ '' (A.H '' T i)
  let Z:=fun i=>C₂.ψ '' (B.H '' T i)
  let D:=ball (0:ℂ) 1
  have hXA(i:Fin q):A.H '' T i⊆A.D:=
    ((image_mono ((hTK i).trans hK)).trans A.HC.le).trans A.CD
  have hZB(i:Fin q):B.H '' T i⊆B.D:=
    ((image_mono (hTK i)).trans B.HC.le).trans B.CD
  have hXD(i:Fin q):X i⊆D:=(image_mono (hXA i)).trans C₁.ψb.mapsTo.image_subset
  have hZD(i:Fin q):Z i⊆D:=(image_mono (hZB i)).trans C₂.ψb.mapsTo.image_subset
  refine ⟨C₂.ψd.comp (J.diff.comp C₁.φd C₁.φb.mapsTo) (J.maps.comp C₁.φb.mapsTo),
    C₂.ψb.mapsTo.comp (J.maps.comp C₁.φb.mapsTo),fun i=>⟨hXD i,hZD i⟩,?_,?_⟩
  · intro i
    ext z;constructor
    · rintro ⟨hz,hfz⟩
      obtain ⟨w,hw,he⟩:=hfz
      have hEq:J.G (C₁.φ z)=w:=C₂.ψb.injOn (J.maps (C₁.φb.mapsTo hz)) (hZB i hw) he.symm
      have hh:J.G (C₁.φ z)∈B.H '' T i:=hEq.symm ▸ hw
      have hMem:C₁.φ z∈A.D∩J.G⁻¹'(B.H '' T i):=⟨C₁.φb.mapsTo hz,hh⟩
      exact ⟨C₁.φ z,J.earlier _ (hTK i) ▸ hMem,C₁.right _ hz⟩
    · rintro ⟨w,hw,rfl⟩
      have hwA:w∈A.D:=hXA i hw
      have hwJ:J.G w∈B.H '' T i:=(show w∈A.D∩J.G⁻¹'(B.H '' T i) from (J.earlier _ (hTK i)).symm ▸ hw).2
      refine ⟨C₁.ψb.mapsTo hwA,?_⟩
      change C₂.ψ (J.G (C₁.φ (C₁.ψ w)))∈Z i
      rw [C₁.left _ hwA]
      exact mem_image_of_mem _ hwJ
  · intro i
    have hG:=actual_filled_pair_child_image A B hK J R (hTK i) (hTK (next i)) (hF i)
    rw [J.earlier _ (hTK i)] at hG
    change g '' (C₁.ψ '' (A.H '' T i))=C₂.ψ '' (B.H '' T (next i))
    rw [←hG]
    simp only [image_image]
    apply image_congr
    intro z hz
    have hzA:=hXA i (mem_image_of_mem A.H hz)
    have H:=hPow' (C₁.ψ (A.H z)) (C₁.ψb.mapsTo hzA)
    rw [C₁.left _ hzA] at H
    exact H.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
