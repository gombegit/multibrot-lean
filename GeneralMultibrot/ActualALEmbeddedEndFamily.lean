/- The complete physical-to-sewn marked end family on the actual
embedded small PL restriction. Every source compact hole is the
same original physical island and every ordinary mark is the same
actual global landed ray in its genuine cap coordinate. All
analytic lifted strip inclusions are injective here, not in an
arbitrary noninjective sewn surface. -/
module
public import GeneralMultibrot.ActualALSamePhysicalSewnMarks
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
public import GeneralMultibrot.ActualFilledBaseProjection
@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALPhysicalEmbeddedEnd
open GeneralMultibrot.ActualALSamePhysicalSewnMarks GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
noncomputable section
namespace GeneralMultibrot.ActualALEmbeddedEndFamily
set_option maxHeartbeats 3200000

theorem actual_embedded_physical_end_family {d p:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {V Y K:Set ℂ}(A:FilledEnd Y K)(E:FilledEnd (V\K) K)(J:NestedInclusion E A)
    (hVs:IsSimplyConnected V)(hVb:IsBounded V)(hK:IsCompact K)(hKc:IsPreconnected K)
    (hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKV:K⊆V)
    (C M:Fin p→Set ℂ)(L:PhysicalHoles V C)
    (hCK:∀i,C i⊆K)(hCc:∀i,IsPreconnected (C i))(hCf:∀i,IsPreconnected (C i)ᶜ)
    (hCn:∀i,(C i).Nontrivial)(hCF:∀i,C i⊆filledJuliaSet d c)(hMC:∀i,M i⊆C i)
    (F:MarkedSystem V C)(B:MarkedSystem A.D (fun i=>A.H '' C i))
    {j:ℂ→ℂ}(hInv:∀z∈J.G '' E.D,j (A.Q z)=z):
    ∃T:∀i,EndTransport (F.P (some i)) (B.P (some i)) j (F.h (some i)) (B.h (some i)),
      (∀i,InjOn (T i).T (S (F.h (some i))))∧
      ∀i x,x∈actualRealRayMarks hd c (M i) (F.refl i)↔
        (T i).k x∈actualSewnRealRayMarks hd c (M i) A.H (B.refl i):=by
  classical
  let D:=fun i=>E.H '' C i
  have hD:PhysicalHoles E.D D:=by
    refine ⟨L.two,E.Dopen,fun i=>(L.compact i).image E.H.continuous,
      fun i=>(image_mono (hCK i)).trans (E.HC.symm▸E.CD),?_⟩
    intro i j hne
    rw[disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.1 (L.disj i j hne) hx (E.H.injective he▸hy)
  have hDc:∀i,IsPreconnected (D i):=fun i=>(hCc i).image E.H E.H.continuous.continuousOn
  have hDf:∀i,IsPreconnected (D i)ᶜ:=fun i=>by
    rw[show (D i)ᶜ=E.H '' (C i)ᶜ from (E.H.image_compl _).symm]
    exact (hCf i).image E.H E.H.continuous.continuousOn
  have hDn:∀i,(D i).Nontrivial:=fun i=>(hCn i).image E.H.injective
  obtain ⟨N⟩:=actual_AL_physical_marked_end_system hD E.Dbounded E.Dsimply hDc hDf hDn
  let Z:=⋃i,C i
  have hZK:Z⊆K:=iUnion_subset hCK
  have hZc:IsCompact Z:=isCompact_iUnion L.compact
  have hZF:Z⊆filledJuliaSet d c:=iUnion_subset hCF
  have hXs:physicalDomain E.D D=E.D\E.H '' Z:=by simp[D,Z,physicalDomain,image_iUnion]
  have hYs:physicalDomain A.D (fun i=>A.H '' C i)=A.D\A.H '' Z:=by simp[Z,physicalDomain,image_iUnion]
  have hVxs:physicalDomain V C=V\Z:=rfl
  have hN:Sys (E.D\E.H '' Z) (physicalF E.D D) N.P N.h:=hXs▸N.S
  have hB:Sys (A.D\A.H '' Z) (physicalF A.D (fun i=>A.H '' C i)) B.P B.h:=hYs▸B.S
  have hNU(i:Fin p):UniversalEnd (E.D\E.H '' Z) (𝓝ˢ (E.H '' C i)) (N.θ i) (N.P (some i)) (N.h (some i)):=hXs▸N.Uend i
  have hBU(i:Fin p):UniversalEnd (A.D\A.H '' Z) (𝓝ˢ (A.H '' C i)) (B.θ i) (B.P (some i)) (B.h (some i)):=hYs▸B.Uend i
  have hFU(i:Fin p):UniversalEnd (V\Z) (𝓝ˢ (C i)) (F.θ i) (F.P (some i)) (F.h (some i)):=F.Uend i
  obtain ⟨G,hFib⟩:=actual_nested_inclusion_inner_transports E A J hK hKc hKf hKn C hCK L.compact hN hB hNU hBU
  let T₁(i:Fin p):EndTransport (N.P (some i)) (B.P (some i)) J.G (N.h (some i)) (B.h (some i)):=G (some i) ⟨i,rfl⟩
  have hE:=actual_filled_base_projection_bijective L.openU hVs hVb hK hKn.nonempty hKV E
  have hJi:InjOn J.G E.D:=by
    intro z hz w hw he
    apply hE.injOn hz hw
    rw[←J.rel _ hz,←J.rel _ hw,he]
  have hT₁(i:Fin p):InjOn (T₁ i).T (S (N.h (some i))):=by
    intro z hz w hw he
    have hzE:N.P (some i) z∈E.D:=((hNU i).af.maps hz).1
    have hwE:N.P (some i) w∈E.D:=((hNU i).af.maps hw).1
    have hp:N.P (some i) z=N.P (some i) w:=hJi hzE hwE
      (by rw[←(T₁ i).c _ hz,←(T₁ i).c _ hw,he])
    exact hFib (some i) ⟨i,rfl⟩ z hz w hw hp he
  have first(i:Fin p):∃T₀:EndTransport (N.P (some i)) (F.P (some i)) E.Q (N.h (some i)) (F.h (some i)),
      ∃T':ℂ→ℂ,Lift (E.Q∘N.P (some i)) (F.P (some i)) (N.h (some i)) (F.h (some i)) T₀.T T':=by
    obtain ⟨T₀,T',hL,_⟩:=actual_filled_base_inner_mark_conjugation L.openU hVs hVb hK hKn.nonempty hKV
      E hZc hZK (subset_iUnion C i) (hNU i) (hFU i) (F.refl i)
    exact ⟨T₀,T',hL⟩
  choose T₀ T' hL using first
  have second(i:Fin p):∃T:EndTransport (F.P (some i)) (B.P (some i)) j (F.h (some i)) (B.h (some i)),
      InjOn T.T (S (F.h (some i)))∧∀x:ℝ,T.k ((T₀ i).k x)=(T₁ i).k x:=by
    obtain ⟨T,hT,_,hMark⟩:=actual_physical_embedded_end_transport (N.S.pos (some i))
      (T₀ i) (T₁ i) (hL i) (hT₁ i) (by
        intro z hz
        have hzE:N.P (some i) z∈E.D:=((hNU i).af.maps hz).1
        rw[←J.rel _ hzE]
        exact (hInv _ (mem_image_of_mem _ hzE)).symm)
    exact ⟨T,hT,hMark⟩
  choose T hT hMark using second
  refine ⟨T,hT,?_⟩
  intro i
  have hNo:(E.D\E.H '' Z)⊆(E.H '' C i)ᶜ:=fun z hz he=>hz.2 (image_mono (subset_iUnion C i) he)
  have h0:=actual_sewn_real_marks_transport (Y:=V\Z) hd hc E.H (L.compact i) (hCF i) (hMC i)
    (N.ext i) (F.ext i) (hNU i)
    hNo
    (N.refl i) (F.refl i) (T₀ i) (by
      intro u z hu hz hLand
      exact actual_fine_sewn_ray_tail hd hc E ((hMC i).trans (hCK i)) hZF hu hz hLand)
  have h1:=actual_same_physical_sewn_marks hd hc E A J (L.compact i) (hCK i) (hCK i) (hCF i) (hMC i)
    (subset_iUnion C i) hZF (N.ext i) (B.ext i) (hNU i) (N.refl i) (B.refl i) (T₁ i)
  exact actual_physical_embedded_marks_iff hd c (N.refl i) (F.refl i) (B.refl i) (T₀ i) (T₁ i) (T i) (hMark i) h0 h1

end GeneralMultibrot.ActualALEmbeddedEndFamily
