/-
Actual TargetSideWave builder, both for true original-plane
included return domains and for the genuine filled-chart nested
inclusion. The positive target rectangle is chosen from the actual
canonical four marks and the estimate proved using the two true
ordered local same-side slots.
-/
module
public import GeneralMultibrot.ActualDLObstacleRegistry
public import GeneralMultibrot.ActualDLFilledWaveBound
public import GeneralMultibrot.ActualDLWavePhysicalGain

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- Actual original-plane target side bound, with literal inclusion
of the smaller return domain into the original physical V. -/
theorem actual_target_side_wave_from_original_slots {U K T V:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hK:IsCompact K)(hT:IsCompact T)
    (hKT:K⊆T)(hTU:T⊆U)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V K)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (E:EndTransport A.P C.P id A.h C.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (Jp:∀z∈S B.h,J (z+1)=J z+1)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {f:ℂ→ℂ}{D Dmax m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)(hDmax:D≤Dmax)
    (R:ActualWaveReturnCover B C f D)
    {u v M:ℝ}(huv:u<v)(hvu:v<u+1){j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E R.ν u v j)
    (S₂:CalibratedFreeSlot A B C RA J E R.ν u v k)(hOrd:S₁.c≤S₂.a)
    (hM:0≤M)(hC:C.h⁻¹≤M):
    TargetSideWave C.h u v M Dmax m:=by
  obtain ⟨W,qMap,qInv,X,Y,H⟩:=exists_actual_full_wave_rect C.chart.af.h_pos huv hvu
  have hKU:=hKT.trans hTU
  have hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im:=
    fun r hr=>actual_nested_ring_upper_escape hU hK hT hKU hTU A B Jm Je hr.1 hr.2
  have hjk:=actual_calibrated_same_side_residues A B C RA E Jp R.νm R.νp huv hvu S₁ S₂ hOrd
  have hReg:∀z∈U,deriv (id:ℂ→ℂ) z≠0:=by simp
  have hW:=actual_physical_wave_width hU hUc hK hT hKT hTU A B C RA RB E
    differentiableOn_id hReg hU subset_rfl (injOn_id U) hKU (by simp) inter_subset_right
    Jd Jm Ji Je JImage hTop hRegions hD hDm R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp R.νm R.νL
    hjk S₁ S₂ H
  have hD':(D:ℝ)≤Dmax:=by exact_mod_cast hDmax
  have hNum:2*(D:ℝ)*C.h⁻¹≤2*(Dmax:ℝ)*M:=
    mul_le_mul (by linarith) hC (inv_nonneg.mpr C.chart.af.h_pos.le) (by positivity)
  exact TargetSideWave.proper H.base (hW.trans (by linarith))

/-- Actual filled-chart target side bound, automatically choosing
the same true marked rectangle used in the wave proof. -/
theorem actual_target_side_wave_from_filled_slots {Y Y' K K' T Tstar:Set ℂ}
    (A₀:FilledEnd Y K)(B₀:FilledEnd Y' K')(M₀:NestedInclusion A₀ B₀)
    (hT:IsCompact T)(hTK:T⊆K')(hStar:IsCompact Tstar)
    (hSub:A₀.H '' T⊆Tstar)(hStarD:Tstar⊆A₀.D)
    (A:RingCoordinates A₀.D (A₀.H '' T))(B:RingCoordinates A₀.D Tstar)
    (C:RingCoordinates B₀.D (B₀.H '' T))
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (E:EndTransport A.P C.P M₀.G A.h C.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (Jp:∀z∈S B.h,J (z+1)=J z+1)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'Tstar)ᶜ)
    (hRegions:∀z∈Tstar\(A₀.H '' T),∃D:PhysicalAttachment Tstar (A₀.H '' T) (A₀.D\(A₀.H '' T)),z∈D.B)
    {f:ℂ→ℂ}{D Dmax m:ℕ}(hD:0<D)(hDm:(D:ℝ)≤2^m)(hDmax:D≤Dmax)
    (R:ActualWaveReturnCover B C f D)
    {u v M:ℝ}(huv:u<v)(hvu:v<u+1){j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E R.ν u v j)
    (S₂:CalibratedFreeSlot A B C RA J E R.ν u v k)(hOrd:S₁.c≤S₂.a)
    (hM:0≤M)(hC:C.h⁻¹≤M):
    TargetSideWave C.h u v M Dmax m:=by
  obtain ⟨W,qMap,qInv,X,Y,H⟩:=exists_actual_full_wave_rect C.chart.af.h_pos huv hvu
  have hW:=actual_filled_physical_wave_width A₀ B₀ M₀ hT hTK hStar hSub hStarD A B C RA RB E
    Jd Jm Ji Je Jp JImage hRegions hD hDm R S₁ S₂ hOrd H
  have hD':(D:ℝ)≤Dmax:=by exact_mod_cast hDmax
  have hNum:2*(D:ℝ)*C.h⁻¹≤2*(Dmax:ℝ)*M:=
    mul_le_mul (by linarith) hC (inv_nonneg.mpr C.chart.af.h_pos.le) (by positivity)
  exact TargetSideWave.proper H.base (hW.trans (by linarith))

end GeneralMultibrot.ActualDLRealAttachment
