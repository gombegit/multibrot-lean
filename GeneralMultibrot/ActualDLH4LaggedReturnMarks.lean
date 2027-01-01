/-
Physical return mark equation between two distinct prior and
lagged sewn charts for the SAME polynomial return. The true
local return ordinary germ is supplied by the prior MarkedReturn
on the earlier original filled charts; the other side is the
actual aligned MarkedCoverIso for the selected lagged system.
Both true physical outputs are the same polynomial image;
one integer offset suffices for ALL real marks.
Source recovery, unchecked.
-/
module
public import GeneralMultibrot.ActualDLH4LaggedSmallPhysicalCollar
public import GeneralMultibrot.ActualDLH4ProjectedReturnBandLow
public import GeneralMultibrot.ActualFilledEndData
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem actual_H4_lagged_return_real_marks_low
    {Y K Y' K' Z B Z' B' W E Bbase V V':Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')
    (A:FilledEnd Z B)(A':FilledEnd Z' B')
    {f:ℂ→ℂ}{e e':ℕ}(G:MarkedReturn R T f e)(G':MarkedReturn A A' f e')
    (hWR:W⊆R.V)(hWA:W⊆A.V)
    (X:RingCoordinates W E)(D:RingCoordinates A.D (A.H ''E))
    (Do:RingCoordinates V E)(Ao:RingCoordinates V' Bbase)(D':RingCoordinates A'.D (A'.H ''Bbase))
    {P Q:ℂ→ℂ}{h k:ℝ}
    (Esg:EndTransport X.P P R.H X.h h)(Esl:EndTransport X.P D.P A.H X.h D.h)
    (Ep:EndTransport P Do.P R.Q h Do.h)(Et:EndTransport D.P Do.P A.Q D.h Do.h)
    (Eq:EndTransport Q Ao.P T.Q k Ao.h)(Es:EndTransport D'.P Ao.P A'.Q D'.h Ao.h)
    (C:MarkedCoverIso P Q G.G h k)(ν:ℝ→ℝ)(Lret:ℂ→ℂ)
    (hνc:Continuous ν)(hR:∀x:ℝ,Tendsto Lret (𝓝[S D.h] (x:ℂ)) (𝓝[S D'.h] (ν x:ℂ)))
    (hLow:∀x:ℝ,∀ᶠ z in 𝓝[S D.h] (x:ℂ),D'.P (Lret z)=G'.G (D.P z))
    (hAlign:∀x:ℝ,Ep.k (Esg.k x)=Et.k (Esl.k x)):
    ∃j:ℤ,∀x:ℝ,Eq.k (C.b (Esg.k x))=Es.k (ν (Esl.k x))+j:=by
  apply actual_H4_projected_physical_return_real_marks_low X D Do Ao Esg Esl Ep Et Eq D' Es C ν Lret hνc hR hAlign
  intro x
  have hE:Tendsto Esl.T (𝓝[S X.h] (x:ℂ)) (𝓝[S D.h] (Esl.k x:ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩
  have hLowR:∀ᶠ t:ℝ in 𝓝[>] 0,D'.P (Lret (Esl.T (vert x t)))=G'.G (D.P (Esl.T (vert x t))):=
    (hE.comp (actual_lower_strip_radial_tendsto X.chart.af.h_pos x)).eventually (hLow _)
  filter_upwards [Ioo_mem_nhdsGT X.chart.af.h_pos,hLowR] with t ht he
  have hz:=vert_mem (a:=x) ht
  have hW:X.P (vert x t)∈W:=(X.chart.af.maps hz).1
  have hzR:R.H (X.P (vert x t))∈R.D:=R.HV (mem_image_of_mem _ (hWR hW))
  have hzA:A.H (X.P (vert x t))∈A.D:=A.HV (mem_image_of_mem _ (hWA hW))
  rw [G.rel _ hzR,show R.Q (R.H (X.P (vert x t)))=X.P (vert x t) from R.QH (hWR hW),
    he,Esl.c _ hz,G'.rel _ hzA,show A.Q (A.H (X.P (vert x t)))=X.P (vert x t) from A.QH (hWA hW)]

end GeneralMultibrot.ActualDLRealAttachment
