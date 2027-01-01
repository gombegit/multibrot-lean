/- Exact physical-embedded end transport through one actual
sewn small-disk coordinate. Its first lift is a true holomorphic
whole-strip isomorphism, while the second can be a proper subset
injection into the large sewn covering. Both real marks are
composed on the actual unwrapped real line, preserving +1 turn. -/
module
public import GeneralMultibrot.ActualALEndTransportInverseGerm
public import GeneralMultibrot.ActualFilledBaseInnerMarks
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALEndTransportInverseGerm
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalEmbeddedEnd
set_option maxHeartbeats 1800000

theorem actual_physical_embedded_end_transport {P Q R f g j:ℂ→ℂ}{h k l:ℝ}
    (hh:0<h)
    (A:EndTransport P Q f h k)(B:EndTransport P R g h l)
    {A':ℂ→ℂ}(L:Lift (f∘P) Q h k A.T A')
    (hBi:InjOn B.T (S h))
    (hRel:∀z∈S h,g (P z)=j (f (P z))):
    ∃T:EndTransport Q R j k l,
      InjOn T.T (S k)∧(∀z∈S k,T.T z=B.T (A' z))∧
      ∀x:ℝ,T.k (A.k x)=B.k x:=by
  let o:ℝ ≃o ℝ:=OrderIso.ofBijective A.k ⟨A.km.injective,A.ks⟩ (fun _ _=>A.km.le_iff_le)
  have ho:∀x:ℝ,o x=A.k x:=fun _=>rfl
  have hi(x:ℝ):A.k (o.symm x)=x:=by rw[←ho,o.apply_symm_apply]
  have hAi:InjOn A.T (S h):=fun z hz w hw he=>by
    calc
      z=A' (A.T z):=(L.l z hz).symm
      _=A' (A.T w):=congrArg A' he
      _=w:=L.l w hw
  have hInv(x:ℝ):Tendsto A' (𝓝[S k] (x:ℂ)) (𝓝[S h] (o.symm x:ℂ)):=by
    have hL:=actual_end_transport_inverse_germ hh A hAi (o.symm x)
    rw[hi] at hL
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply hL.2.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have he:=hAi.leftInvOn_invFunOn (L.m' hz)
      rw[L.r z hz] at he
      exact he
    · exact (show ∀ᶠ z in 𝓝[S k] (x:ℂ),z∈S k from self_mem_nhdsWithin).mono
        fun z hz=>L.m' hz
  have hA'per(z:ℂ)(hz:z∈S k):A' (z+1)=A' z+1:=by
    have hz1:z+1∈S k:=by simpa using CanonicalIdeal.add_mem hz (1:ℤ)
    have hA'z:A' z∈S h:=L.m' hz
    have hA'z1:A' z+1∈S h:=by simpa using CanonicalIdeal.add_mem hA'z (1:ℤ)
    apply hAi (L.m' hz1) hA'z1
    rw[L.r _ hz1,A.per _ hA'z,L.r _ hz]
  have hOper(x:ℝ):o.symm (x+1)=o.symm x+1:=A.km.injective (by rw[hi,A.kp,hi])
  let T:ℂ→ℂ:=B.T∘A'
  let b:ℝ→ℝ:=B.k∘o.symm
  have hTd:DifferentiableOn ℂ T (S k):=B.d.comp L.d' L.m'
  have hTm:MapsTo T (S k) (S l):=B.m.comp L.m'
  have hTe:∀z∈S k,R (T z)=j (Q z):=by
    intro z hz
    change R (B.T (A' z))=j (Q z)
    rw[B.c _ (L.m' hz),hRel _ (L.m' hz)]
    have he:=L.c (A' z) (L.m' hz)
    change Q (A.T (A' z))=f (P (A' z)) at he
    rw[L.r _ hz] at he
    rw[←he]
  have hTp:∀z∈S k,T (z+1)=T z+1:=by
    intro z hz
    change B.T (A' (z+1))=B.T (A' z)+1
    rw[hA'per z hz,B.per _ (L.m' hz)]
  have hbc:Continuous b:=B.kc.comp o.symm.continuous
  have hbm:StrictMono b:=B.km.comp o.symm.strictMono
  have hbs:Surjective b:=B.ks.comp o.symm.surjective
  have hbp:∀x:ℝ,b (x+1)=b x+1:=by intro x;change B.k (o.symm (x+1))=B.k (o.symm x)+1;rw[hOper,B.kp]
  have hLow:∀x:ℝ,Tendsto T (𝓝[S k] (x:ℂ)) (𝓝 (b x:ℂ)):=fun x=>(B.low (o.symm x)).comp (hInv x)
  refine ⟨⟨T,b,hTd,hTm,hTe,hTp,hbc,hbm,hbs,hbp,hLow⟩,?_,fun _ _=>rfl,?_⟩
  · intro z hz w hw he
    have h:=hBi (L.m' hz) (L.m' hw) he
    rw[←L.r _ hz,←L.r _ hw,h]
  · intro x
    change B.k (o.symm (A.k x))=B.k x
    rw[←ho,o.symm_apply_apply]

end GeneralMultibrot.ActualALPhysicalEmbeddedEnd
