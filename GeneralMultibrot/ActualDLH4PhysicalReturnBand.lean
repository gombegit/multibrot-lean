/- H4 real return bands through common PHYSICAL one-hole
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
theorem actual_H4_small_collar_real_alignment {U K V T W L:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates V T)(Do:RingCoordinates W L)
    {P f rho:ℂ → ℂ}{h:ℝ}{Y:Set ℂ}{N:Filter ℂ}(HF:AF Y N P h)
    (Esg:EndTransport A.P P id A.h h)(Esl:EndTransport A.P D.P f A.h D.h)
    (Et:EndTransport D.P Do.P rho D.h Do.h)(Ep:EndTransport P Do.P id h Do.h)
    (hComm:∀z∈S A.h,rho (f (A.P z))=A.P z):
    ∃Esg':EndTransport A.P P id A.h h,∀x:ℝ,Ep.k (Esg'.k x)=Et.k (Esl.k x):=by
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
    simp only [Ep.c _ (Esg.m hz),Esg.c _ hz,Et.c _ (Esl.m hz),Esl.c _ hz,id_eq,hComm _ hz]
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

/-- Compare the actual whole canonical return with the actual
sewn one-hole return using the very same small physical low
collar. The real source marks already have exact common-ring
calibration, and the target comparison has a single integer
offset which cancels in centered bands. -/
theorem actual_H4_physical_return_real_marks {U K V T W L X B:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates V T)(Do:RingCoordinates W L)(Ao:RingCoordinates X B)
    {P Q ρ f F g G:ℂ → ℂ}{h k:ℝ}
    (Esg:EndTransport A.P P id A.h h)(Esl:EndTransport A.P D.P f A.h D.h)
    (Ep:EndTransport P Do.P id h Do.h)(Et:EndTransport D.P Do.P ρ D.h Do.h)
    (Eq:EndTransport Q Ao.P id k Ao.h)
    {U' K':Set ℂ}(A':RingCoordinates U' K')
    (Es:EndTransport A'.P Ao.P g A'.h Ao.h)
    (C:MarkedCoverIso P Q F h k){n:ℕ}(R:ActualWaveReturnCover D A' G n)
    (hAlign:∀x:ℝ,Ep.k (Esg.k x)=Et.k (Esl.k x))
    (hComm:∀x:ℝ,∀ᶠ t:ℝ in 𝓝[>] 0,
      F (A.P (vert x t))=g (A'.P (R.F (Esl.T (vert x t))))):
    ∃r:ℤ,∀x:ℝ,Eq.k (C.b (Esg.k x))=Es.k (R.ν (Esl.k x))+r:=by
  let α:ℝ → ℝ → ℂ:=fun x t=>Eq.T (C.T (Esg.T (vert x t)))
  let β:ℝ → ℝ → ℂ:=fun x t=>Es.T (R.F (Esl.T (vert x t)))
  have hEsg:∀x:ℝ,Tendsto Esg.T (𝓝[S A.h] (x:ℂ)) (𝓝[S h] (Esg.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Esg.low x,eventually_mem_nhdsWithin.mono Esg.m⟩
  have hEsl:∀x:ℝ,Tendsto Esl.T (𝓝[S A.h] (x:ℂ)) (𝓝[S D.h] (Esl.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩
  have hC:∀x:ℝ,Tendsto C.T (𝓝[S h] (x:ℂ)) (𝓝[S k] (C.b x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨C.blo x,eventually_mem_nhdsWithin.mono C.Tm⟩
  have hR:∀x:ℝ,Tendsto R.F (𝓝[S D.h] (x:ℂ)) (𝓝[S A'.h] (R.ν x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨R.νL x,eventually_mem_nhdsWithin.mono R.Fm⟩
  have hα:∀x,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (Eq.k (C.b (Esg.k x)):ℂ)):=fun x=>
    (Eq.low _).comp ((hC _).comp ((hEsg x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x)))
  have hβ:∀x,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (Es.k (R.ν (Esl.k x)):ℂ)):=fun x=>
    (Es.low _).comp ((hR _).comp ((hEsl x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x)))
  have hPhys:∀x:ℝ,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S Ao.h ∧ β x t∈S Ao.h ∧ Ao.P (α x t)=Ao.P (β x t):=by
    intro x;filter_upwards [Ioo_mem_nhdsGT A.chart.af.h_pos,hComm x] with t ht hc
    have hz:=vert_mem (a:=x) ht
    refine ⟨Eq.m (C.Tm (Esg.m hz)),Es.m (R.Fm (Esl.m hz)),?_⟩
    dsimp [α,β]
    rw [Eq.c _ (C.Tm (Esg.m hz)),id_eq,C.phys _ (Esg.m hz),Esg.c _ hz,id_eq,
      Es.c _ (R.Fm (Esl.m hz))]
    exact hc
  have hCb:Continuous C.b:=C.bm.monotone.continuous_of_surjective (fun z=>⟨C.a z,C.ba z⟩)
  exact actual_low_AF_real_deck Ao.chart.af (Eq.kc.comp (hCb.comp Esg.kc))
    (Es.kc.comp (R.νc.comp Esl.kc)) hα hβ hPhys

/-- Any two actual local real marks calibrated through the
physical source annulus have their global canonical band
transported to an exact local return band. -/
theorem actual_H4_common_physical_centered_band {a b s t f g:ℝ → ℝ}
    (ha:StrictMono a)(hb:Surjective b)(hs:StrictMono s)(hsp:∀x,s (x+1)=s x+1)
    (hAlign:∀x:ℝ,a (f x)=t (b x))
    {j:ℤ}
    {u v x y:ℝ}(hu:a u=t x)(hv:a v=t y)
    {r:ℝ → ℝ}(hm:∀z:ℝ,r (f z)=s (g (b z))+j)
    (M:ℕ)(h:|r u-r v| ≤ M):
    |g x-g y| ≤ (M:ℝ):=by
  obtain ⟨z,hz⟩:=hb x
  obtain ⟨w,hw⟩:=hb y
  have he:f z=u:=ha.injective (by rw [hAlign,hz,hu])
  have hw':f w=v:=ha.injective (by rw [hAlign,hw,hv])
  have h1:r u=s (g x)+j:=by rw [←he,hm,hz]
  have h2:r v=s (g y)+j:=by rw [←hw',hm,hw]
  exact actual_H4_centered_local_return_band hs hsp (j:=j) (μ:=fun a=>s (g a)+j) (ν:=g) (fun _=>rfl) x y M (by
    rw [←h1,←h2];exact h)

end GeneralMultibrot.ActualDLRealAttachment
