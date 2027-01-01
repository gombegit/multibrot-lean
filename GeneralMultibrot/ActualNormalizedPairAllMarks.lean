/- One chosen genuine normalized filled pair supplies the same
coordinate transport for EVERY physical compact petal and child,
retaining actual image, exact earlier preimage, and the full
critical inverse equality. The locally injective source region is
the true common physical chart of the nested inclusion, not a
postulated injectivity of its whole covering disk. -/
module
public import GeneralMultibrot.ActualNormalizedFilledPairCycle
public import GeneralMultibrot.ActualNormalizedFilledChildTopology
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNestedFilledEndInclusion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_normalized_pair_all_marks {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B){F:ℂ→ℂ}{d:ℕ}(hd:0<d)(R:MarkedReturn A B F d)
    {p p':ℂ}(C₁:DiskCoordinates A.D p)(C₂:DiskCoordinates B.D p')
    (hPow:∀z∈ball (0:ℂ) 1,C₂.ψ (R.G (C₁.φ z))=z^d):
    let D:=ball (0:ℂ) 1
    let g:ℂ→ℂ:=fun z=>z^d
    let f:ℂ→ℂ:=C₂.ψ∘J.G∘C₁.φ
    let X:=fun T:Set ℂ=>C₁.ψ '' (A.H '' T)
    let Z:=fun T:Set ℂ=>C₂.ψ '' (B.H '' T)
    let U:=X J.O
    IsOpen U∧U⊆D∧DifferentiableOn ℂ f D∧MapsTo f D D∧InjOn f U∧
    (∀T⊆K',X T⊆U∧f '' X T=Z T∧D∩f⁻¹'Z T=X T)∧
    ∀ (T T' : Set ℂ), T ⊆ K' → T' ⊆ K' → (F '' T = T') →
      g '' X T = Z T' ∧ (K ∩ F ⁻¹' T' = T → g ⁻¹' Z T' = X T):=by
  intro D g f X Z U
  have hXU:X J.O⊆D:=(image_mono J.AO).trans C₁.ψb.mapsTo.image_subset
  have hXo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (A.H.isOpenMap _ J.openO) (C₁.ψd.mono J.AO) (C₁.ψb.injOn.mono J.AO)
  have hfd:DifferentiableOn ℂ f D:=C₂.ψd.comp (J.diff.comp C₁.φd C₁.φb.mapsTo) (J.maps.comp C₁.φb.mapsTo)
  have hfm:MapsTo f D D:=C₂.ψb.mapsTo.comp (J.maps.comp C₁.φb.mapsTo)
  have hPhys:∀z∈J.O,f (C₁.ψ (A.H z))=C₂.ψ (B.H z):=by
    intro z hz
    change C₂.ψ (J.G (C₁.φ (C₁.ψ (A.H z))))=C₂.ψ (B.H z)
    rw[C₁.left _ (J.AO (mem_image_of_mem _ hz)),J.phys z hz]
  have hfi:InjOn f U:=by
    rintro _ ⟨u,⟨x,hx,rfl⟩,rfl⟩ _ ⟨v,⟨y,hy,rfl⟩,rfl⟩ he
    rw[hPhys _ hx,hPhys _ hy] at he
    have hEq:=C₂.ψb.injOn (J.BO (mem_image_of_mem _ hx)) (J.BO (mem_image_of_mem _ hy)) he
    rw[B.H.injective hEq]
  have hA(T:Set ℂ)(hT:T⊆K'):A.H '' T⊆A.D:=((image_mono (hT.trans hK)).trans A.HC.le).trans A.CD
  have hB(T:Set ℂ)(hT:T⊆K'):B.H '' T⊆B.D:=((image_mono hT).trans B.HC.le).trans B.CD
  have hZD(T:Set ℂ)(hT:T⊆K'):Z T⊆D:=(image_mono (hB T hT)).trans C₂.ψb.mapsTo.image_subset
  have hMap(T:Set ℂ)(hT:T⊆K'):f '' X T=Z T:=by
    dsimp[X,Z];rw[image_image,image_image,image_image]
    exact image_congr (fun z hz=>hPhys z (J.KO (hT hz)))
  have hPre(T:Set ℂ)(hT:T⊆K'):D∩f⁻¹'Z T=X T:=by
    ext z;constructor
    · rintro ⟨hz,hfz⟩
      obtain ⟨w,hw,he⟩:=hfz
      have hEq:J.G (C₁.φ z)=w:=C₂.ψb.injOn (J.maps (C₁.φb.mapsTo hz)) (hB T hT hw) he.symm
      have hh:J.G (C₁.φ z)∈B.H '' T:=hEq.symm ▸ hw
      have hMem:C₁.φ z∈A.D∩J.G⁻¹'(B.H '' T):=⟨C₁.φb.mapsTo hz,hh⟩
      exact ⟨C₁.φ z,J.earlier _ hT ▸ hMem,C₁.right _ hz⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨C₁.ψb.mapsTo (hA T hT hw),?_⟩
      rw[←hMap T hT]
      exact mem_image_of_mem f (mem_image_of_mem C₁.ψ hw)
  refine ⟨hXo,hXU,hfd,hfm,hfi,fun T hT=>⟨image_mono (image_mono (hT.trans J.KO)),hMap T hT,hPre T hT⟩,?_⟩
  intro T T' hT hT' hF
  have hG:=actual_filled_pair_child_image A B hK J R hT hT' hF
  rw[J.earlier _ hT] at hG
  have hGmap:g '' X T=Z T':=by
    change g '' (C₁.ψ '' (A.H '' T))=C₂.ψ '' (B.H '' T')
    rw[←hG];simp only[image_image]
    apply image_congr
    intro z hz
    have hzA:=hA T hT (mem_image_of_mem A.H hz)
    have H:=hPow (C₁.ψ (A.H z)) (C₁.ψb.mapsTo hzA)
    rw[C₁.left _ hzA] at H
    exact H.symm
  refine ⟨hGmap,?_⟩
  intro hFull
  have hGpre:=actual_filled_pair_full_critical_petal A B hK J R hT hT' hFull
  rw[J.earlier T hT] at hGpre
  ext z;constructor
  · intro hz
    have hzD:z∈D:=by
      have hz':g z∈D:=hZD T' hT' hz
      have hpz:‖z‖^d<1:=by rw[←norm_pow];exact mem_ball_zero_iff.1 hz'
      exact mem_ball_zero_iff.2 (lt_of_not_ge (fun h=>not_lt_of_ge (one_le_pow₀ h) hpz))
    obtain ⟨v,hv,he⟩:=hz
    have hH:=hPow z hzD
    change C₂.ψ v=g z at he
    have hEq:R.G (C₁.φ z)=v:=C₂.ψb.injOn (R.maps (C₁.φb.mapsTo hzD)) (hB T' hT' hv) (hH.trans he.symm)
    have hMem:C₁.φ z∈A.D∩R.G⁻¹'(B.H '' T'):=⟨C₁.φb.mapsTo hzD,by change R.G (C₁.φ z)∈B.H '' T';rwa[hEq]⟩
    exact ⟨C₁.φ z,hGpre ▸ hMem,C₁.right _ hzD⟩
  · intro hz
    exact hGmap ▸ mem_image_of_mem g hz

end GeneralMultibrot.ActualNormalizedFilledEnd
