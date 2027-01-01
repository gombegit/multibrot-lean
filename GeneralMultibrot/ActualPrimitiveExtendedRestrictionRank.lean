/- Only the actual extendable directions require rank control. The
closed restriction image is sufficient; no density in the entire smaller
Tan is asserted. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveNestedProjectorRankLimit
namespace GeneralMultibrot.ActualPrimitiveExtendedRestrictionRank
set_option autoImplicit false

theorem actual_extended_restriction_rank_chord
    {d:ℕ}{X U W:Set ℂ}(ρ:Tan d X→L[ℂ]Tan d U)
    {D:Tan d U→L[ℂ]Tan d W}
    (hRank:∃m:Tan d X→L[ℂ]ℂ,∃w:Tan d W,D.comp ρ=m.smulRight w)
    {a:Tan d U}(ha:a∈closure (range ρ))(hDa:D a≠0):
    ∃ℓ:Tan d W→L[ℂ]ℂ,ℓ (D a)≠0∧
      ∀b∈closure (range ρ),ℓ (D b)=0→D b=0:=by
  obtain ⟨m,w,he⟩:=hRank
  have hr:∀x y:Tan d X,∀z t:closure W,
      ev z (D (ρ x))*ev t (D (ρ y))-ev t (D (ρ x))*ev z (D (ρ y))=0:=by
    intro x y z t
    have hx:D (ρ x)=m x•w:=congrFun (congrArg DFunLike.coe he) x
    have hy:D (ρ y)=m y•w:=congrFun (congrArg DFunLike.coe he) y
    rw[hx,hy,map_smul,map_smul,map_smul,map_smul]
    simp only[smul_eq_mul];ring
  have hMinor:∀b∈closure (range ρ),∀z t:closure W,
      ev z (D a)*ev t (D b)-ev t (D a)*ev z (D b)=0:=by
    intro b hb z t
    have hFirst (y:Tan d X):∀x∈closure (range ρ),
        ev z (D x)*ev t (D (ρ y))-ev t (D x)*ev z (D (ρ y))=0:=by
      change closure (range ρ)⊆{x:Tan d U|
        ev z (D x)*ev t (D (ρ y))-ev t (D x)*ev z (D (ρ y))=0}
      apply closure_minimal
      · rintro _ ⟨x,rfl⟩
        exact hr x y z t
      · apply isClosed_eq _ continuous_const
        exact ((((ev z).comp D).continuous.mul continuous_const).sub
          (((ev t).comp D).continuous.mul continuous_const))
    have hSecond:closure (range ρ)⊆{x |
        ev z (D a)*ev t (D x)-ev t (D a)*ev z (D x)=0}:=by
      apply closure_minimal
      · rintro _ ⟨y,rfl⟩
        exact hFirst y a ha
      · apply isClosed_eq _ continuous_const
        exact ((continuous_const.mul ((ev t).comp D).continuous).sub
          (continuous_const.mul ((ev z).comp D).continuous))
    exact hSecond hb
  have hz:∃z:closure W,ev z (D a)≠0:=by
    by_contra h
    push_neg at h
    apply hDa
    apply Subtype.ext
    ext z
    exact h z
  obtain ⟨z,hz⟩:=hz
  refine ⟨ev z,hz,?_⟩
  intro b hb hzb
  apply Subtype.ext
  ext t
  have ht:=hMinor b hb z t
  rw[hzb,mul_zero,sub_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left hz

end GeneralMultibrot.ActualPrimitiveExtendedRestrictionRank
