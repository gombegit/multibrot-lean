/- Genuine all-leaf comparison of the actual canonical return
and the native old-ring LOW return. The common source collar
is physically the same E; the canonical target cap and the
earlier original cap may be different sewn surfaces. No global
return on the earlier inflated one-hole ring is asserted. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedReturnBandLow
public import GeneralMultibrot.ActualDLH4LaggedSmallPhysicalCollar
public import GeneralMultibrot.ActualDLH4SameSourceReturnGerm
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 3200000

theorem actual_H4_native_canonical_real_comparison
    {d t e e':ℕ}{c:ℂ}{YR KR YT KT YA KA E B W V V':Set ℂ}
    (R:FilledEnd YR KR)(T:FilledEnd YT KT)(A:FilledEnd YA KA)
    (Ret:MarkedReturn R T ((criticalIter d c)^[t]) e')
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B))
    (Nat:NativeReturnData (d:=d) (t:=t) (e:=e) (c:=c) A D C)
    (Do:RingCoordinates V E)(Ao:RingCoordinates V' B)
    {P Q θ:ℂ→ℂ}{YS:Set ℂ}{h k:ℝ}
    (U:UniversalEnd YS (𝓝ˢ (R.H ''E)) θ P h)
    (Iso:MarkedCoverIso P Q Ret.G h k)
    (Ep:EndTransport P Do.P R.Q h Do.h)(Et:EndTransport D.P Do.P A.Q D.h Do.h)
    (Eg:EndTransport Q Ao.P T.Q k Ao.h)(Es:EndTransport C.P Ao.P A.Q C.h Ao.h)
    (hW:IsOpen W)(hEW:E⊆W)(hWR:W⊆R.V)(hWA:W⊆A.V)
    (X:RingCoordinates W E)(hGY:MapsTo R.H (W\E) YS):
    ∃j:ℤ,∀v η:ℝ,Ep.k v=Et.k η→Eg.k (Iso.b v)=Es.k (Nat.ν η)+j:=by
  obtain ⟨Esg,Esl,hAlign⟩:=actual_H4_lagged_small_physical_aligned_collar R A
    hW hEW hWR hWA X D Do U hGY Et Ep
  have hComm:∀x:ℝ,∀ᶠ t':ℝ in 𝓝[>] (0:ℝ),
      T.Q (Ret.G (R.H (X.P (vert x t'))))=
        A.Q (C.P (Nat.Lret (Esl.T (vert x t')))):=by
    intro x
    have hLim:Tendsto (fun y:ℝ=>Esl.T (vert x y)) (𝓝[>] (0:ℝ))
      (𝓝[S D.h] (Esl.k x:ℂ)):=
      (tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩).comp
        (actual_lower_strip_radial_tendsto X.chart.af.h_pos x)
    filter_upwards [Ioo_mem_nhdsGT X.chart.af.h_pos,hLim.eventually (Nat.native (Esl.k x))] with y hy hRet
    have hz:=vert_mem (a:=x) hy
    have hw:X.P (vert x y)∈W:=(X.chart.af.maps hz).1
    have hR:R.H (X.P (vert x y))∈R.D:=R.HV (mem_image_of_mem _ (hWR hw))
    rw [Ret.rel _ hR,show R.Q (R.H (X.P (vert x y)))=X.P (vert x y) from R.QH (hWR hw)]
    rw [hRet.2,Esl.c _ hz,show A.Q (A.H (X.P (vert x y)))=X.P (vert x y) from A.QH (hWA hw)]
  obtain ⟨j,hj⟩:=actual_H4_projected_physical_return_real_marks_low X D Do Ao Esg Esl
    Ep Et Eg C Es Iso Nat.ν Nat.Lret Nat.νcont Nat.low hAlign hComm
  refine ⟨j,?_⟩
  intro v η hEq
  obtain ⟨x,hx⟩:=Esl.ks η
  have hv:Esg.k x=v:=Ep.km.injective (by rw [hAlign,hx,←hEq])
  simpa only [hx,hv] using hj x

end GeneralMultibrot.ActualDLRealAttachment
