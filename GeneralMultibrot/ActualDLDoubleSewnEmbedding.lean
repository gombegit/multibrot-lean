/-
Double-sewn earlier source cap. The inner hole B is physical
and remains the SAME compact mark; Q of either filled end need
not be globally injective. First obtain the true univalent
universal end lift in the refined original complement. Descend
its exact +1 deck action and sew it across the smaller physical
cap. The resulting entire filled map is injective, maps its
exterior into the target exterior and has the prescribed
physical projection and cap identity.
Source recovery: kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLSewnInjectiveEndTransport
public import GeneralMultibrot.ActualNestedEndUniformLow
public import GeneralMultibrot.ActualStripFilledMap
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualDLSewnInjectiveEndTransport
open GeneralMultibrot.ActualStripFilledMap
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false
set_option maxHeartbeats 4200000

structure DoubleEmbedding {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (R:FilledEnd (V\⋃j,K j) (K i))
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A:FilledEnd (V\L) B) where
  E:EndTransport C.P A.P R.Q C.h A.h
  Ei:InjOn E.T (S C.h)
  G:ℂ→ℂ
  Gd:DifferentiableOn ℂ G C.D
  Gm:MapsTo G C.D A.D
  Gi:InjOn G C.D
  Gout:MapsTo G (C.D\C.C) (A.D\A.C)
  Gcap:MapsTo G C.C A.C
  proj:∀w∈C.D,A.Q (G w)=R.Q (C.Q w)
  cap:∀x∈B,G (C.H (R.H x))=A.H x
  strip:∀z∈verticalStrip C.h,
    G (C.J (annularExp z))=A.J (annularExp (-Complex.I*E.T (Complex.I*z)))

/-- Sewing the actual univalent end between the already
chosen charts. In particular the full map G is an embedding
even when the composite physical projection is many-to-one. -/
theorem actual_double_sewn_embedding_from_lift {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hB:B⊆K i∩L)
    (R:FilledEnd (V\⋃j,K j) (K i))
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A:FilledEnd (V\L) B)
    (E:EndTransport C.P A.P R.Q C.h A.h)(hEi:InjOn E.T (S C.h)):
    Nonempty (DoubleEmbedding i R C A):=by
  have hBK:B⊆K i:=hB.trans inter_subset_left
  have hBV:B⊆R.V:=hBK.trans R.KV
  have hBCD:R.H ''B⊆R.D:=(image_mono hBV).trans R.HV
  have hVB:R.H ''B⊆C.V∩R.D:=fun z hz=>⟨C.KV hz,hBCD hz⟩
  have hQK:MapsTo R.Q (R.H ''B) B:=by
    rintro _ ⟨x,hx,rfl⟩
    rw [show R.Q (R.H x)=x from R.QH (hBV hx)]
    exact hx
  let T:ℂ→ℂ:=fun z=>-Complex.I*E.T (Complex.I*z)
  have hTd:DifferentiableOn ℂ T (verticalStrip C.h):=
    (E.d.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have hTm:MapsTo T (verticalStrip C.h) (verticalStrip A.h):=
    fun z hz=>rotate_to_vertical (E.m (rotate_to_horizontal hz))
  have hp:∀z∈verticalStrip C.h,T (z+Complex.I)=T z+(1:ℤ)*Complex.I:=by
    intro z hz
    have hSub:Complex.I*z-1∈S C.h:=by
      simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ)
    have he:=E.per (Complex.I*z-1) hSub
    rw [sub_add_cancel] at he
    have he':E.T (Complex.I*z-1)=E.T (Complex.I*z)-1:=by linear_combination -he
    dsimp [T]
    rw [show Complex.I*(z+Complex.I)=Complex.I*z-1 by linear_combination I_sq,he']
    push_cast
    ring
  have hRel:∀z∈verticalStrip C.h,A.Q (A.J (annularExp (T z)))=R.Q (C.Q (C.J (annularExp z))):=by
    intro z hz
    rw [A.Jproj _ (hTm hz),C.Jproj _ hz]
    rw [show Complex.I*T z=E.T (Complex.I*z) by dsimp[T];linear_combination (-E.T (Complex.I*z))*I_sq]
    exact E.c _ (rotate_to_horizontal hz)
  have hLow:∀η>0,∃ε>0,∀z∈verticalStrip C.h,z.re<ε→(T z).re<η:=by
    intro η hη
    obtain ⟨ε,hε,hL⟩:=actual_end_transport_uniform_low E η hη
    exact ⟨ε,hε,fun z hz hzε=>by simpa [T,mul_re] using hL (Complex.I*z) (rotate_to_horizontal hz) (by simpa [mul_im] using hzε)⟩
  obtain ⟨G,hGd,hGm,hGc,hProj,hStrip⟩:=actual_strip_filled_map C.Dopen A.Dopen C.Ccompact.isClosed
    C.HC A.HC hVB A.KV (C.Vjordan.isOpen.inter R.Dopen) A.Vjordan.isOpen
    ((image_mono inter_subset_left).trans C.HV) A.HV A.Hdiff C.Qdiff
    (C.QH.mono inter_subset_left) A.QH (R.Qdiff.mono inter_subset_right) hQK
    C.Jdiff C.Jbij A.Jdiff A.Jbij hTd hTm hp hRel hLow C.onto A.low
  have hGout:MapsTo G (C.D\C.C) (A.D\A.C):=by
    intro w hw
    obtain ⟨u,hu,rfl⟩:=C.Jbij.surjOn hw
    obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip C.h:=by rwa [annularExp_image]
    rw [hStrip _ hz]
    exact A.Jbij.mapsTo (annularExp_maps (hTm hz))
  have hCap:∀x∈B,G (C.H (R.H x))=A.H x:=by
    intro x hx
    have hxK:R.H x∈R.H ''B:=mem_image_of_mem _ hx
    have hxC:C.H (R.H x)∈C.C:=C.HC ▸ mem_image_of_mem _ hxK
    have hxD:C.H (R.H x)∈C.D:=C.CD hxC
    have hxA:A.H x∈A.C:=A.HC ▸ mem_image_of_mem _ hx
    apply A.Qcap.injOn (hGc hxC) hxA
    rw [hProj _ hxD,show C.Q (C.H (R.H x))=R.H x from C.QH (C.KV hxK),
      show R.Q (R.H x)=x from R.QH (hBV hx),show A.Q (A.H x)=x from A.QH (A.KV hx)]
  have hExtInj:InjOn G (C.D\C.C):=by
    intro a ha b hb he
    obtain ⟨u,hu,rfl⟩:=C.Jbij.surjOn ha
    obtain ⟨v,hv,rfl⟩:=C.Jbij.surjOn hb
    obtain ⟨z,hz,rfl⟩:u∈annularExp ''verticalStrip C.h:=by rwa [annularExp_image]
    obtain ⟨w,hw,rfl⟩:v∈annularExp ''verticalStrip C.h:=by rwa [annularExp_image]
    rw [hStrip _ hz,hStrip _ hw] at he
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck (A.Jbij.injOn (annularExp_maps (hTm hz)) (annularExp_maps (hTm hw)) he)
    have hDeck:E.T (Complex.I*w)=E.T (Complex.I*z)+(-n:ℤ):=by
      change -Complex.I*E.T (Complex.I*w)=-Complex.I*E.T (Complex.I*z)+(n:ℂ)*Complex.I at hn
      push_cast
      linear_combination Complex.I*hn+(E.T (Complex.I*w)-E.T (Complex.I*z)+(n:ℂ))*I_sq
    have hT':E.T (Complex.I*w)=E.T (Complex.I*z+(-n:ℤ)):=by
      rw [E.int_period (rotate_to_horizontal hz) (-n)]
      exact hDeck
    have hEq:=hEi (rotate_to_horizontal hw) (CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-n)) hT'
    have hShift:w=z+(n:ℂ)*Complex.I:=by
      push_cast at hEq
      linear_combination -Complex.I*hEq+(w-z)*I_sq
    rw [hShift,GeneralMultibrot.ActualLogCollarCone.annular_period_int]
  have hInj:InjOn G C.D:=by
    intro x hx y hy he
    by_cases hxC:x∈C.C
    · have hyC:y∈C.C:=by
        by_contra h
        exact (hGout ⟨hy,h⟩).2 (he ▸ hGc hxC)
      obtain ⟨u,hu,rfl⟩:x∈C.H ''(R.H ''B):=C.HC.symm ▸ hxC
      obtain ⟨v,hv,rfl⟩:y∈C.H ''(R.H ''B):=C.HC.symm ▸ hyC
      obtain ⟨r,hr,rfl⟩:=hu
      obtain ⟨s,hs,rfl⟩:=hv
      rw [hCap r hr,hCap s hs] at he
      rw [A.H.injective he]
    · have hyC:y∉C.C:=fun h=>(hGout ⟨hx,hxC⟩).2 (he.symm ▸ hGc h)
      exact hExtInj ⟨hx,hxC⟩ ⟨hy,hyC⟩ he
  exact ⟨⟨E,hEi,G,hGd,hGm,hInj,hGout,hGc,hProj,hCap,hStrip⟩⟩

/-- No additional global univalence premise: the earlier original
filled disk receives the actual double-sewn cap through the
finite old-hole clamp and true peripheral universal covering. -/
theorem actual_double_sewn_embedding {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)
    (hL:IsCompact L)(hLK:L⊆⋃j,K j)(hK:∀j,IsCompact (K j))
    (hKc:∀j,IsPreconnected (K j))(hKf:∀j,IsPreconnected (K j)ᶜ)(hKn:∀j,(K j).Nontrivial)
    (hKV:∀j,K j⊆V)(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (hMeet:∀j,(K j∩L).Nonempty)(hB:B⊆K i∩L)
    (R:FilledEnd (V\⋃j,K j) (K i))
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A:FilledEnd (V\L) B):
    Nonempty (DoubleEmbedding i R C A):=by
  obtain ⟨E,hE⟩:=actual_sewn_refined_univalent_lift i hV hVs hVb hL hLK hK hKc hKf hKn hKV hDis hMeet hB R C.U A.U
  exact actual_double_sewn_embedding_from_lift i hB R C A E hE

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
