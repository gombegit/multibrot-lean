/-
The true physical two-hole return (source returned obstacle,
target original obstacle) lifts between the ALREADY CHOSEN global
one-hole ring charts. Its analytic isomorphism and positive deck
degree are recovered from the actual finite physical fibers.
This avoids independent re-selection of ordinary charts.
-/
module
public import GeneralMultibrot.ActualDLGlobalReturnCalibration
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.CanonicalReflectedPeripheralCover
public import GeneralMultibrot.ActualAnnularHeightDegree

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightDegree
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

structure ActualWaveReturnCover {U K V T:Set ℂ}(A:RingCoordinates U K)(B:RingCoordinates V T)
    (f:ℂ→ℂ)(D:ℕ) where
  F:ℂ→ℂ
  R:ℂ→ℂ
  ν:ℝ→ℝ
  Fd:DifferentiableOn ℂ F (S A.h)
  Rd:DifferentiableOn ℂ R (S B.h)
  Fm:MapsTo F (S A.h) (S B.h)
  Rm:MapsTo R (S B.h) (S A.h)
  Fe:∀z∈S A.h,B.P (F z)=f (A.P z)
  Re:∀z∈S B.h,f (A.P (R z))=B.P z
  RF:∀z∈S A.h,R (F z)=z
  FR:∀z∈S B.h,F (R z)=z
  Fp:∀z∈S A.h,F (z+1)=F z+(D:ℂ)
  νc:Continuous ν
  νm:StrictMono ν
  νp:∀x:ℝ,ν (x+1)=ν x+(D:ℝ)
  νL:∀x:ℝ,Tendsto F (𝓝[S A.h] (x:ℂ)) (𝓝 (ν x:ℂ))

/-- Genuine return on the actual chosen global charts, including
analytic inverse, exact D-deck, all real lower limits, and physical
projection commutation. -/
theorem actual_global_return_ring_cover {U K V T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)
    (A:RingCoordinates U K)(B:RingCoordinates V T)
    {f:ℂ→ℂ}(fc:ContinuousOn f U)(hKT:MapsTo f K T)
    (fd:DifferentiableOn ℂ f (U\K))(fn:∀z∈U\K,deriv f z≠0)
    (M:MapsTo f (U\K) (V\T))(hCov:IsCoveringMap M.restrict)
    {D:ℕ}(hD:0<D)(hFib:∀w∈V\T,{z:ℂ|z∈U\K∧f z=w}.ncard=D):
    Nonempty (ActualWaveReturnCover A B f D):=by
  have hEnd:∀O∈𝓝ˢ T,∃δ>0,∀z∈S A.h,z.im<δ→f (A.P z)∈O:=by
    intro O hO
    let G:=U∩f⁻¹'interior O
    have hGo:IsOpen G:=fc.isOpen_inter_preimage hU isOpen_interior
    have hKG:K⊆G:=fun x hx=>⟨hKU hx,mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp hO (f x) (hKT hx))⟩
    obtain ⟨δ,hδ,hLow⟩:=A.chart.af.low G (hGo.mem_nhdsSet.mpr hKG)
    exact ⟨δ,hδ,fun z hz hzi=>interior_subset (hLow z hz hzi).2⟩
  obtain ⟨F,R,e,he,Fd,Rd,Fm,Rm,Fe,Re,RF,FR,Fp,hLow⟩:=
    actual_cover_low_peripheral_equiv A.chart.af B.chart (hU.sdiff hK.isClosed) fd fn M hCov hEnd
  let w:ℂ:=(B.h/2:ℝ)*I
  have hw:w∈S B.h:=by simp [w,S,B.chart.af.h_pos]
  have hEq:=actual_full_peripheral_deck_eq_physical_fiber he A.chart.af B.chart.af A.fibers B.fibers
    Fm Rm RF FR Fe Re Fp hw
  rw [hFib _ (B.chart.af.maps hw)] at hEq
  have hE:e=(D:ℤ):=by omega
  have Fi:InjOn F (S A.h):=fun z hz w hw h=>by rw [←RF _ hz,←RF _ hw,h]
  obtain ⟨Z,ν,_,_,_,_,_,νc,νm,νp,_,νL⟩:=actual_reflected_peripheral_boundary A.chart.af.h_pos he
    Fd Fm Fi Fp hLow
  refine ⟨⟨F,R,ν,Fd,Rd,Fm,Rm,Fe,Re,RF,FR,?_ ,νc,νm,?_ ,νL⟩⟩
  · intro z hz;simpa only [hE,Int.cast_natCast] using Fp z hz
  · intro x;simpa only [hE,Int.cast_natCast] using νp x

end GeneralMultibrot.ActualDLRealAttachment
