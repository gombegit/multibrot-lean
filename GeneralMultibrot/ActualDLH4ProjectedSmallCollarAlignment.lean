/- Source recovery: actual lagged projected version, revalidation pending.
 H4 real return bands through common PHYSICAL one-hole
rings, with a genuine small source collar. The whole sewn
ring does not map to the original multi-hole canonical
domain. Instead the small physical collar has both
degree-one transports; compare actual low physical return
germs only there, and use the onto real ordinary marks. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualDLH4LocalGlobalMarks

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- Normalize the two actual transports out of the small
source collar to have exactly the same REAL mark in the
common original fine physical annulus. -/
theorem actual_H4_projected_small_collar_real_alignment {U K V T W L:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates V T)(Do:RingCoordinates W L)
    {P f rho tau sigma:ℂ → ℂ}{h:ℝ}{Y:Set ℂ}{N:Filter ℂ}(HF:AF Y N P h)
    (Esg:EndTransport A.P P tau A.h h)(Esl:EndTransport A.P D.P f A.h D.h)
    (Et:EndTransport D.P Do.P rho D.h Do.h)(Ep:EndTransport P Do.P sigma h Do.h)
    (hComm:∀z∈S A.h,sigma (tau (A.P z))=rho (f (A.P z))):
    ∃Esg':EndTransport A.P P tau A.h h,∀x:ℝ,Ep.k (Esg'.k x)=Et.k (Esl.k x):=by
  have hα:∀x,Tendsto (fun t:ℝ=>Ep.T (Esg.T (vert x t))) (𝓝[>] (0:ℝ))
      (𝓝 (Ep.k (Esg.k x):ℂ)):=fun x=> (Ep.low _).comp
    ((tendsto_nhdsWithin_iff.mpr ⟨Esg.low x,eventually_mem_nhdsWithin.mono Esg.m⟩).comp
      (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
  have hβ:∀x,Tendsto (fun t:ℝ=>Et.T (Esl.T (vert x t))) (𝓝[>] (0:ℝ))
      (𝓝 (Et.k (Esl.k x):ℂ)):=fun x=> (Et.low _).comp
    ((tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩).comp
      (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
  have hPhys:∀x:ℝ,∀ᶠ t:ℝ in 𝓝[>] 0,Ep.T (Esg.T (vert x t))∈S Do.h∧
      Et.T (Esl.T (vert x t))∈S Do.h ∧ Do.P (Ep.T (Esg.T (vert x t)))=Do.P (Et.T (Esl.T (vert x t))):=by
    intro x;filter_upwards [Ioo_mem_nhdsGT A.chart.af.h_pos] with t ht
    have hz:=vert_mem (a:=x) ht
    refine ⟨Ep.m (Esg.m hz),Et.m (Esl.m hz),?_⟩
    simp only [Ep.c _ (Esg.m hz),Esg.c _ hz,Et.c _ (Esl.m hz),Esl.c _ hz,hComm _ hz]
  obtain ⟨n,hn⟩:=actual_low_AF_real_deck Do.chart.af (Ep.kc.comp Esg.kc) (Et.kc.comp Esl.kc) hα hβ hPhys
  let Esg':=shiftedH4EndTransport HF Esg (-n)
  refine ⟨Esg',fun x=>?_⟩
  change Ep.k (Esg.k x+(-n:ℤ))=Et.k (Esl.k x)
  have hper:∀y:ℝ,∀m:ℤ,Ep.k (y+m)=Ep.k y+m:=fun y m=>by
    simpa using actual_real_return_integer_period (D:=1) (ν:=Ep.k) (by simpa using Ep.kp) y m
  have hx:=hn x
  change Ep.k (Esg.k x)=Et.k (Esl.k x)+n at hx
  rw [hper,hx]
  push_cast
  ring


end GeneralMultibrot.ActualDLRealAttachment
