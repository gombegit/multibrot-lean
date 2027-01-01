/-
Actual standard side classification in a finite target-side list.
A selected source side may be an arbitrary lift and its transition
chosen independently. The true return calibration sends its
entire open interval over one target side; finite deck residue
reduction gives the same fixed physical families for all paths.
-/
module
public import GeneralMultibrot.ActualDLAffinePrefixSlice
public import GeneralMultibrot.ActualDLFiniteDeckSideFamily
public import GeneralMultibrot.ActualDLStandardSideReturn
public import GeneralMultibrot.ActualDLCommonFreeSide
public import GeneralMultibrot.ActualDLFilledWaveBound

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The marked source transition is unique on a genuine free open
side, irrespective of which analytic continuation constructed it. -/
theorem actual_free_side_backward_mark_unique {h k:ℝ}{J:ℂ→ℂ}
    (hh:0<h)(hk:0<k)(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    {x b b':ℝ}
    (hInv:Tendsto (invFunOn J (S k)) (𝓝[S h] (x:ℂ)) (𝓝 (b:ℂ)))
    (hBack:Tendsto J (𝓝[S k] (b':ℂ)) (𝓝 (x:ℂ))):b=b':=by
  have hB:Tendsto J (𝓝[S k] (b':ℂ)) (𝓝[S h] (x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨hBack,eventually_mem_nhdsWithin.mono Jm⟩
  have hR:=hInv.comp (hB.comp (actual_lower_strip_radial_tendsto hk b'))
  have hL:Tendsto (vert b') (𝓝[>] (0:ℝ)) (𝓝 (b':ℂ)):=
    (actual_lower_strip_radial_tendsto hk b').mono_right nhdsWithin_le_nhds
  have hEq:((invFunOn J (S k))∘J∘vert b')=ᶠ[𝓝[>] (0:ℝ)] vert b':=by
    filter_upwards [Ioo_mem_nhdsGT hk] with t ht
    exact Ji.leftInvOn_invFunOn (vert_mem ht)
  exact Complex.ofReal_injective (tendsto_nhds_unique (hR.congr' hEq) hL)

/-- Exact physical finite registry for one target side, indexed by
the actual local return deck residues, without radius/width loss. -/
def fixedSideRegistry {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (u v:ℝ)(m D:ℕ)(i:Fin D):Set (Curve Ipar ℂ):=
  {γ|Nonempty (ArcLift (shiftProj_diff Pd (i.val:ℤ)) u v m γ)}

/-- A selected standard side returns over one of the finite target
side list, with arbitrary deck shift reduced to its true residue. -/
theorem actual_standard_selected_side_registry {U K T V Q:Set ℂ}
    {A:RingCoordinates U K}{B:RingCoordinates U T}{C:RingCoordinates V Q}
    {RA:ReflectedOrdinaryEnd A.theta A.P A.h}{J:ℂ→ℂ}
    {n:ℕ}{r:ℕ→ℝ}{γ:Curve Ipar ℂ}(W:StandardSideWitness A B RA J (m:=n) r γ)
    {f:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {N:ℕ}(u v:Fin N→ℝ)(hOrder:∀i,u i<v i)
    (hCal:∃i:Fin N,∃j:ℤ,∀z∈Ioo (u i) (v i),
      ∃w∈Ioo (r W.i+W.n) (r (W.i+1)+W.n),R.ν (W.b w)=z+(j:ℝ)):
    ∃ℓ:Fin N,∃i:Fin D,∃δ∈fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) (u ℓ) (v ℓ) m D i,
      Subcurve γ δ:=by
  obtain ⟨ℓ,j,hj⟩:=hCal
  obtain ⟨δ,hSub,⟨L⟩⟩:=actual_standard_side_return_arc W hD hDs R (hOrder ℓ) hj
  obtain ⟨Pdiff,Preg,Pdeck,_⟩:=actual_return_projection_deck B hD R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp
  obtain ⟨i,hi⟩:=actual_arc_lift_deck_residue Pdiff hD Pdeck L
  exact ⟨ℓ,i,δ,hi,hSub⟩

/-- Each fixed residue registry has its true physical wave budget
once the actual target rectangle bound has been proved. -/
theorem actual_fixed_side_registry_budget {h u v W M:ℝ}{P Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v W Q q X Y)(hM:0≤M){D Dmax m:ℕ}
    (hWave:W≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(i:Fin D):
    width volume (fixedSideRegistry Pd u v m D i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=
  actual_arc_lift_side_budget H hM hWave (shiftProj_diff Pd (i.val:ℤ))
    (shiftProj_ne Pd Pn (i.val:ℤ)) _ (fun _ h=>h)

/-- The actual same-side marked geometry, filled inclusion and
proper return directly supply the registry width. The whole
physical wave inequality is derived for the exact target H. -/
theorem actual_filled_fixed_side_registry_budget {Y Y' K K' T Tstar:Set ℂ}
    (A₀:GeneralMultibrot.ActualFilledEndData.FilledEnd Y K)
    (B₀:GeneralMultibrot.ActualFilledEndData.FilledEnd Y' K')
    (M₀:GeneralMultibrot.ActualNestedFilledEndInclusion.NestedInclusion A₀ B₀)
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
    {u v W M:ℝ}{j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E R.ν u v j)
    (S₂:CalibratedFreeSlot A B C RA J E R.ν u v k)(hOrd:S₁.c≤S₂.a)
    {qMap qInv:ℂ→ℂ}{X Y₁:ℝ→ℝ}(H:FullWaveRect C.h u v W qMap qInv X Y₁)
    (hM:0≤M)(hC:C.h⁻¹≤M)(i:Fin D):
    width volume (fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) u v m D i)≤
      ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  have hW:=actual_filled_physical_wave_width A₀ B₀ M₀ hT hTK hStar hSub hStarD A B C RA RB E
    Jd Jm Ji Je Jp JImage hRegions hD hDm R S₁ S₂ hOrd H
  have hD':(D:ℝ)≤Dmax:=by exact_mod_cast hDmax
  have hNum:2*(D:ℝ)*C.h⁻¹≤2*(Dmax:ℝ)*M:=by
    exact mul_le_mul (by linarith) hC (inv_nonneg.mpr C.chart.af.h_pos.le) (by positivity)
  obtain ⟨Pdiff,Preg,_,_⟩:=actual_return_projection_deck B hD R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp
  exact actual_fixed_side_registry_budget H.base hM (hW.trans (by linarith)) Pdiff Preg i

end GeneralMultibrot.ActualDLRealAttachment
