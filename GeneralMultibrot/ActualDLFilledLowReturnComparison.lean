/- The actual full sewn-cap return need not factor globally as a
self-return followed by inclusion. Nevertheless near an invariant
physical petal the exact local identity follows from the filled
projection and the actual local cap homeomorphisms. This is the
precise lower-germ comparison needed for all true wave slots. -/
module
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualDLFilledLowReturnComparison
set_option maxHeartbeats 1600000

/-- Near the invariant physical petal Q, actual filled return G is
literally the local physical conjugate H_B∘F²∘H_A⁻¹, and the true
nested inclusion transports H_A on that same physical petal.
The open neighborhood is proved from continuity and cap marking. -/
theorem actual_filled_two_return_local_comparison {Y Y' K L Q:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' L)(I:NestedInclusion A B)
    {F:ℂ→ℂ}(hF:Continuous F){e:ℕ}(R:MarkedReturn A B (F^[2]) e)
    (hQK:Q⊆K)(hQL:Q⊆L)(hQF:MapsTo F Q Q):
    let Fcap:ℂ→ℂ:=A.H∘F∘A.H.symm
    ∃X:Set ℂ,IsOpen X∧Q⊆X∧X⊆A.V∧
      (∀z∈X,R.G (A.H z)=B.H ((F^[2]) z))∧
      ∀z∈X,R.G (A.H z)=(I.G∘(Fcap^[2])) (A.H z):=by
  let Fcap:ℂ→ℂ:=A.H∘F∘A.H.symm
  let X₀:=A.V∩(F^[2])⁻¹'(B.V∩I.O)
  let X:=X₀∩(R.G∘A.H)⁻¹'(B.H ''B.V)
  have hX₀o:IsOpen X₀:=A.Vjordan.isOpen.inter ((B.Vjordan.isOpen.inter I.openO).preimage (hF.iterate 2))
  have hGcont:ContinuousOn (R.G∘A.H) X₀:=R.diff.continuousOn.comp A.H.continuous.continuousOn
    (fun z hz=>A.HV (mem_image_of_mem _ hz.1))
  have hXo:IsOpen X:=hGcont.isOpen_inter_preimage hX₀o (B.H.isOpenMap _ B.Vjordan.isOpen)
  have hQFx:∀z∈Q,(F^[2]) z∈Q:=hQF.iterate 2
  have hQG:∀z∈Q,R.G (A.H z)=B.H ((F^[2]) z):=by
    intro z hz
    have hzA:A.H z∈A.C:=A.HC ▸ mem_image_of_mem _ (hQK hz)
    have hzB:B.H ((F^[2]) z)∈B.C:=B.HC ▸ mem_image_of_mem _ (hQL (hQFx z hz))
    apply B.Qcap.injOn (R.cap hzA) hzB
    rw[R.rel _ (A.CD hzA),show A.Q (A.H z)=z from A.QH (A.KV (hQK hz)),show B.Q (B.H ((F^[2]) z))=(F^[2]) z from B.QH (B.KV (hQL (hQFx z hz)))]
  have hQX:Q⊆X:=by
    intro z hz
    refine ⟨⟨A.KV (hQK hz),B.KV (hQL (hQFx z hz)),I.KO (hQL (hQFx z hz))⟩,?_⟩
    change R.G (A.H z)∈B.H ''B.V
    rw[hQG z hz];exact mem_image_of_mem _ (B.KV (hQL (hQFx z hz)))
  have hXG(z:ℂ)(hz:z∈X):R.G (A.H z)=B.H ((F^[2]) z):=by
    have hzV:z∈A.V:=hz.1.1
    obtain ⟨w,hw,heq⟩:=hz.2
    change B.H w=R.G (A.H z) at heq
    have hQw:B.Q (B.H w)=w:=B.QH hw
    have hQz:A.Q (A.H z)=z:=A.QH hzV
    have hRG:=R.rel (A.H z) (A.HV (mem_image_of_mem _ hzV))
    rw[←heq,hQw,hQz] at hRG
    exact heq.symm.trans (congrArg B.H hRG)
  refine ⟨X,hXo,hQX,fun _ hz=>hz.1.1,hXG,?_⟩
  intro z hz
  have hCap:(Fcap^[2]) (A.H z)=A.H ((F^[2]) z):=by
    simp[iterate_succ_apply,Fcap,Function.comp_apply]
  rw[hXG z hz,Function.comp_apply,hCap,I.phys _ hz.1.2.2]

/-- On the already chosen GLOBAL source sewn ring near a periodic
petal, the genuine whole return has exactly the same local low
projection as the twice composed local conjugate followed by the
same nested inclusion. This holds at every real mark; not a
claim that the global functions are identical away from the cap. -/
theorem actual_filled_two_return_low_comparison {Y Y' K L Q:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' L)(I:NestedInclusion A B)
    {F:ℂ→ℂ}(hF:Continuous F){e:ℕ}(R:MarkedReturn A B (F^[2]) e)
    (hQK:Q⊆K)(hQL:Q⊆L)(hQF:MapsTo F Q Q)
    (C:RingCoordinates A.D (A.H ''Q)):
    ∀x:ℝ,∀ᶠ z in 𝓝[S C.h] (x:ℂ),
      R.G (C.P z)=(I.G∘((A.H∘F∘A.H.symm)^[2])) (C.P z):=by
  obtain ⟨X,hX,hQX,_,_,hComp⟩:=actual_filled_two_return_local_comparison A B I hF R hQK hQL hQF
  have hImg:IsOpen (A.H ''X):=A.H.isOpenMap _ hX
  have hHole:A.H ''Q⊆A.H ''X:=image_mono hQX
  obtain ⟨ε,hε,hLow⟩:=C.chart.af.low (A.H ''X) (hImg.mem_nhdsSet.mpr hHole)
  intro x
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_im.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show (x:ℂ).im<ε by simpa using hε))] with z hz hzε
  obtain ⟨v,hv,he⟩:=hLow z hz hzε
  rw[←he];exact hComp v hv

end GeneralMultibrot.ActualDLFilledLowReturnComparison
