/- Source recovery: actual lagged projected version, revalidation pending.
 Actual H4 common-ring real return band from the selected low
ordinary germ alone, valid when other inverse bushes occur in
the same sewn cap. The common physical return comparison is
made only on the genuine small source collar. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalReturnBand
public import GeneralMultibrot.ActualDLH4PhysicalMarkerReturnLow
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

theorem actual_H4_projected_physical_return_real_marks_low {U K V T W L X B:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates V T)(Do:RingCoordinates W L)(Ao:RingCoordinates X B)
    {P Q ρ f F g tau pi₀ pi₁:ℂ → ℂ}{h k:ℝ}
    (Esg:EndTransport A.P P tau A.h h)(Esl:EndTransport A.P D.P f A.h D.h)
    (Ep:EndTransport P Do.P pi₁ h Do.h)(Et:EndTransport D.P Do.P ρ D.h Do.h)
    (Eq:EndTransport Q Ao.P pi₀ k Ao.h)
    {U' K':Set ℂ}(A':RingCoordinates U' K')
    (Es:EndTransport A'.P Ao.P g A'.h Ao.h)
    (C:MarkedCoverIso P Q F h k)(ν:ℝ→ℝ)(Lret:ℂ→ℂ)
    (hνc:Continuous ν)(hR:∀x:ℝ,Tendsto Lret (𝓝[S D.h] (x:ℂ)) (𝓝[S A'.h] (ν x:ℂ)))
    (hAlign:∀x:ℝ,Ep.k (Esg.k x)=Et.k (Esl.k x))
    (hComm:∀x:ℝ,∀ᶠ t:ℝ in 𝓝[>] 0,
      pi₀ (F (tau (A.P (vert x t))))=g (A'.P (Lret (Esl.T (vert x t))))):
    ∃r:ℤ,∀x:ℝ,Eq.k (C.b (Esg.k x))=Es.k (ν (Esl.k x))+r:=by
  let α:ℝ → ℝ → ℂ:=fun x t=>Eq.T (C.T (Esg.T (vert x t)))
  let β:ℝ → ℝ → ℂ:=fun x t=>Es.T (Lret (Esl.T (vert x t)))
  have hEsg:∀x:ℝ,Tendsto Esg.T (𝓝[S A.h] (x:ℂ)) (𝓝[S h] (Esg.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Esg.low x,eventually_mem_nhdsWithin.mono Esg.m⟩
  have hEsl:∀x:ℝ,Tendsto Esl.T (𝓝[S A.h] (x:ℂ)) (𝓝[S D.h] (Esl.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩
  have hC:∀x:ℝ,Tendsto C.T (𝓝[S h] (x:ℂ)) (𝓝[S k] (C.b x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨C.blo x,eventually_mem_nhdsWithin.mono C.Tm⟩
  have hα:∀x,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (Eq.k (C.b (Esg.k x)):ℂ)):=fun x=>
    (Eq.low _).comp ((hC _).comp ((hEsg x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x)))
  have hβ:∀x,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (Es.k (ν (Esl.k x)):ℂ)):=fun x=>
    (Es.low _).comp ((hR _).comp ((hEsl x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x)))
  have hPhys:∀x:ℝ,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S Ao.h ∧ β x t∈S Ao.h ∧ Ao.P (α x t)=Ao.P (β x t):=by
    intro x
    have hRet:∀ᶠ t:ℝ in 𝓝[>] 0,Lret (Esl.T (vert x t))∈S A'.h:=
      ((hR _).comp ((hEsl x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))).eventually eventually_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsGT A.chart.af.h_pos,hComm x,hRet] with t ht hc hmem
    have hz:=vert_mem (a:=x) ht
    refine ⟨Eq.m (C.Tm (Esg.m hz)),Es.m hmem,?_⟩
    dsimp [α,β]
    rw [Eq.c _ (C.Tm (Esg.m hz)),C.phys _ (Esg.m hz),Esg.c _ hz,
      Es.c _ hmem]
    exact hc
  have hCb:Continuous C.b:=C.bm.monotone.continuous_of_surjective (fun z=>⟨C.a z,C.ba z⟩)
  exact actual_low_AF_real_deck Ao.chart.af (Eq.kc.comp (hCb.comp Esg.kc))
    (Es.kc.comp (hνc.comp Esl.kc)) hα hβ hPhys


end GeneralMultibrot.ActualDLRealAttachment
