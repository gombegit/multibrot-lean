/-
Final filled-chart physical wave adapter. The common embedded
cap, exact earlier inverse, upper escape, actual finite return
cover and two distinct sheet residues are derived from the
existing filled inclusion and genuine ordered free slots.
-/
module
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualDLCalibratedSlots
public import GeneralMultibrot.ActualDLNestedImmersionEnd

@[expose] public section
open Set Filter Topology Function Complex Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- The actual filled inclusion supplies the true inverse collar
and exact earlier-image equality on any compact subset of the
common cap. -/
theorem actual_filled_wave_inverse_collar {Y Y' K K' T:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(M:NestedInclusion A B)(hT:T⊆K'):
    ∃O:Set ℂ,IsOpen O∧O⊆A.D∧InjOn M.G O∧A.H '' T⊆O∧
      M.G '' (A.H '' T)=B.H '' T∧A.D∩M.G⁻¹'(B.H '' T)⊆A.H '' T:=by
  let O:=A.H '' M.O
  have hO:IsOpen O:=A.H.isOpenMap _ M.openO
  have hSub:T⊆M.O:=hT.trans M.KO
  refine ⟨O,hO,M.AO,?_ ,image_mono hSub,?_ ,(M.earlier T hT).subset⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [M.phys _ hx,M.phys _ hy] at he
    exact congrArg A.H (B.H.injective he)
  · ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [M.phys x (hSub hx)]
      exact mem_image_of_mem _ hx
    · rintro ⟨x,hx,rfl⟩
      exact ⟨A.H x,mem_image_of_mem _ hx,M.phys _ (hSub hx)⟩

/-- Actual wave inequality in the literal filled AL/DL chart; only
genuine actual tree return cover/attachment and exact local marks
are needed. No independent collar or distinct-deck assumption. -/
theorem actual_filled_physical_wave_width {Y Y' K K' T Tstar:Set ℂ}
    (A₀:FilledEnd Y K)(B₀:FilledEnd Y' K')(M:NestedInclusion A₀ B₀)
    (hT:IsCompact T)(hTK:T⊆K')(hStar:IsCompact Tstar)
    (hSub:A₀.H '' T⊆Tstar)(hStarD:Tstar⊆A₀.D)
    (A:RingCoordinates A₀.D (A₀.H '' T))(B:RingCoordinates A₀.D Tstar)
    (C:RingCoordinates B₀.D (B₀.H '' T))
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (E:EndTransport A.P C.P M.G A.h C.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (Jp:∀z∈S B.h,J (z+1)=J z+1)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'Tstar)ᶜ)
    (hRegions:∀z∈Tstar\(A₀.H '' T),∃D:PhysicalAttachment Tstar (A₀.H '' T) (A₀.D\(A₀.H '' T)),z∈D.B)
    {f:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {u v W:ℝ}{j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E R.ν u v j)
    (S₂:CalibratedFreeSlot A B C RA J E R.ν u v k)(hOrd:S₁.c≤S₂.a)
    {qMap qInv:ℂ→ℂ}{X Y₁:ℝ→ℝ}(H:FullWaveRect C.h u v W qMap qInv X Y₁):
    W≤2*(D:ℝ)*C.h⁻¹+24*(m:ℝ)+52:=by
  obtain ⟨O,hO,hOD,hInj,hKO,hIQ,hInv⟩:=actual_filled_wave_inverse_collar A₀ B₀ M hTK
  have hKc:IsCompact (A₀.H '' T):=hT.image A₀.H.continuous
  have hTop:∀ r ∈ Ioo 0 A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im:=
    fun r hr=>actual_nested_ring_upper_escape A₀.Dopen hKc hStar (hKO.trans hOD) hStarD A B Jm Je hr.1 hr.2
  have hjk:=actual_calibrated_same_side_residues A B C RA E Jp R.νm R.νp H.base.order H.base.span S₁ S₂ hOrd
  exact actual_physical_wave_width A₀.Dopen A₀.Dbounded.isCompact_closure hKc hStar hSub hStarD
    A B C RA RB E M.diff M.regular hO hOD hInj hKO hIQ hInv
    Jd Jm Ji Je JImage hTop hRegions hD hDm R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp R.νm R.νL hjk S₁ S₂ H

end GeneralMultibrot.ActualDLRealAttachment
