/- Transfer true physical local return in original petal coordinates
to actual global sewn-cap ordinary low germ. Nonidentity cap H_s,
H_t are used via genuine embedded local collar lifts and one
literal local conjugacy; the global projection may have arbitrary
multiple sheets away from the compact cap. -/
module
public import GeneralMultibrot.ActualDLEmbeddedEndTransport
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLEmbeddedEndTransport
namespace GeneralMultibrot.ActualDLEmbeddedLowGlobalGerm
set_option maxHeartbeats 2000000

/-- Low global return between arbitrary actual embedded local
collars. The real return is the exact transported lift, and its
projection agrees with the actual sewn physical germ. -/
theorem actual_embedded_low_global_germ {X U Y V K T K' T':Set ℂ}
    (hKX:K⊆X)(A₀:RingCoordinates X K)(A:RingCoordinates U K')
    (B₀:RingCoordinates Y T)(B:RingCoordinates V T')
    {Hs Ht:ℂ→ℂ}(Es:EndTransport A₀.P A.P Hs A₀.h A.h)(Et:EndTransport B₀.P B.P Ht B₀.h B.h)
    (hHsi:InjOn Hs X)(hHsK:Hs ''K=K')(hHsX:IsOpen (Hs ''X))
    {F f g:ℂ→ℂ}
    (hConj:∀z∈X\K,Ht (f z)=g (Hs z))
    {b:ℝ→ℝ}{e:ℕ}(he:0<e)(bc:Continuous b)(bm:StrictMono b)
    (bp:∀x,b (x+1)=b x+(e:ℝ))
    (bL:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝[S B₀.h] (b x:ℂ)))
    (Fe:∀x:ℝ,∀ᶠ z in 𝓝[S A₀.h] (x:ℂ),B₀.P (F z)=f (A₀.P z)):
    ∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧
      (∀x,μ (x+1)=μ x+(e:ℝ))∧(∀x,μ (Es.k x)=Et.k (b x))∧
      ∃L:ℂ→ℂ,∀x:ℝ,
        Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ))∧
        (∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.P (L z)=g (A.P z)):=by
  obtain ⟨Esi,EsImage,EsInv⟩:=actual_embedded_end_transport_inverse A₀ A Es hHsi hHsK hKX
  let H:=invFunOn Es.T (S A₀.h)
  let L:=Et.T∘F∘H
  have hLow:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (Es.k x:ℂ),z∈Es.T '' S A₀.h:=by
    intro x
    have hK':K'⊆Hs ''X:=hHsK ▸ image_mono hKX
    obtain ⟨ε,hε,hLX⟩:=A.chart.af.low (Hs ''X) (hHsX.mem_nhdsSet.mpr hK')
    filter_upwards [self_mem_nhdsWithin,
      ((continuous_im.tendsto (Es.k x:ℂ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show (Es.k x:ℂ).im<ε by simpa using hε))] with z hz hzε
    rw[EsImage];exact ⟨hz,hLX _ hz hzε⟩
  have hH:∀x:ℝ,Tendsto H (𝓝[S A.h] (Es.k x:ℂ)) (𝓝[S A₀.h] (x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨EsInv x,(hLow x).mono fun z hz=>invFunOn_mem hz⟩
  have hF:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝[S B₀.h] (b x:ℂ)):=bL
  have hEt:∀x:ℝ,Tendsto Et.T (𝓝[S B₀.h] (x:ℂ)) (𝓝[S B.h] (Et.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Et.low x,eventually_mem_nhdsWithin.mono Et.m⟩
  have hG:∀x:ℝ,Tendsto L (𝓝[S A.h] (Es.k x:ℂ)) (𝓝[S B.h] (Et.k (b x):ℂ))∧
      (∀ᶠ z in 𝓝[S A.h] (Es.k x:ℂ),B.P (L z)=g (A.P z)):=by
    intro x;refine ⟨(hEt (b x)).comp ((hF x).comp (hH x)),?_⟩
    filter_upwards [hLow x,(hH x).eventually (Fe x),((hF x).comp (hH x)).eventually self_mem_nhdsWithin] with z hz hFe hFm
    have hHz:H z∈S A₀.h:=invFunOn_mem hz
    have he:Es.T (H z)=z:=invFunOn_eq hz
    change B.P (Et.T (F (H z)))=g (A.P z)
    change F (H z)∈S B₀.h at hFm
    rw[Et.c _ hFm,hFe,hConj _ (A₀.chart.af.maps hHz)]
    have hE:=Es.c _ hHz
    rw[he] at hE
    exact congrArg g hE.symm
  let J:=invFun Es.k
  have hLeft:LeftInverse J Es.k:=leftInverse_invFun Es.km.injective
  have hRight:RightInverse J Es.k:=rightInverse_invFun Es.ks
  have hJm:StrictMono J:=by intro x y hxy;apply Es.km.lt_iff_lt.mp;rw[hRight,hRight];exact hxy
  have hJs:Surjective J:=hLeft.surjective
  have hJc:Continuous J:=hJm.monotone.continuous_of_surjective hJs
  have hJp:∀x,J (x+1)=J x+1:=by intro x;apply Es.km.injective;rw[hRight,Es.kp,hRight]
  have hbs:Surjective b:=actual_periodic_real_cover_surjective (e:=(e:ℤ)) (by omega) bc (by simpa using bp)
  let μ:=Et.k∘b∘J
  have hμc:Continuous μ:=Et.kc.comp (bc.comp hJc)
  have hμm:StrictMono μ:=Et.km.comp (bm.comp hJm)
  have hμs:Surjective μ:=Et.ks.comp (hbs.comp hJs)
  have hμp:∀x,μ (x+1)=μ x+(e:ℝ):=by
    intro x
    change Et.k (b (J (x+1)))=Et.k (b (J x))+(e:ℝ)
    rw[hJp,bp]
    simpa using actual_real_return_integer_period (D:=1) (ν:=Et.k) (by simpa using Et.kp) (b (J x)) (e:ℤ)
  have hμEs:∀x,μ (Es.k x)=Et.k (b x):=by intro x;dsimp[μ];rw[hLeft]
  refine ⟨μ,hμc,hμm,hμs,hμp,hμEs,L,?_⟩
  intro x
  obtain ⟨v,rfl⟩:=Es.ks x
  rw[hμEs]
  exact hG v

end GeneralMultibrot.ActualDLEmbeddedLowGlobalGerm
