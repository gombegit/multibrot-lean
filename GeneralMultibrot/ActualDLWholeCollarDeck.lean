/-
Private general-degree Multibrot H4′. The physical auxiliary
one-hole collar can enclose the ENTIRE enlarged compact island E,
rather than being restricted to an arbitrarily thin neighborhood
of the old removed compact bush C. Its true cyclic covering and
actual lower-end lift fix the correct roof deck.
-/
module
public import GeneralMultibrot.ActualDLRoofDeckUniqueness
public import GeneralMultibrot.ActualLowEndLiftDeck
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
noncomputable section
namespace GeneralMultibrot.ActualDLRoofDeckUniqueness
set_option maxHeartbeats 1800000

/-- The chosen actual lift of a genuine one-hole physical collar
covers exactly its connected component in the original universal
strip. No assumption that the whole collar is very low in a given
canonical AF chart is needed. -/
theorem actual_whole_collar_component {ι:Type*}{Y W:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){e:ι}
    {Q L:ℂ→ℂ}{a:ℝ}{M:Filter ℂ}(F:AF W M Q a)
    (hWo:IsOpen W)(hWY:W⊆Y)(hLd:ContinuousOn L (S a))(hLm:MapsTo L (S a) (S (h e)))
    (hRel:∀z∈S a,P e (L z)=Q z):
    ∀w∈S a,connectedComponentIn (S (h e)∩(P e)⁻¹' W) (L w)=L '' S a:=by
  intro w hw
  let D:=S (h e)∩(P e)⁻¹' W
  have hDo:IsOpen D:=(H.af e).diff.continuousOn.isOpen_inter_preimage (isOpen_S _) hWo
  have hLD:L '' S a⊆D:=by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨hLm hv,by change P e (L v)∈W;rw [hRel _ hv];exact F.maps hv⟩
  have hconn:IsPreconnected (L '' S a):=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S a).isPreconnected.image _ hLd
  let C:=connectedComponentIn D (L w)
  have hwD:L w∈D:=hLD (mem_image_of_mem _ hw)
  have hwC:L w∈C:=mem_connectedComponentIn hwD
  have hCo:IsOpen C:=hDo.connectedComponentIn
  have hCc:IsConnected C:=isConnected_connectedComponentIn_iff.mpr hwD
  refine subset_antisymm ?_ (hconn.subset_connectedComponentIn (mem_image_of_mem _ hw) hLD)
  intro z hz
  obtain ⟨γ,hγ⟩:=(hCo.isConnected_iff_isPathConnected.mp hCc).joinedIn (L w) hwC z hz
  have hγD:∀t:I,γ t∈D:=fun t=>connectedComponentIn_subset _ _ (hγ t)
  let β:C(I,W):=⟨fun t=>⟨P e (γ t),(hγD t).2⟩,
    ((H.af e).diff.continuousOn.comp_continuous γ.continuous (fun t=>(hγD t).1)).subtype_mk _⟩
  let q:(S a)→W:=F.maps.restrict
  have hq:IsCoveringMap q:=F.actual_cover hWo
  let w₀:S a:=⟨w,hw⟩
  have hβ0:β 0=q w₀:=Subtype.ext (by change P e (γ 0)=Q w;rw [γ.source,hRel _ hw])
  let ll:=hq.liftPath β w₀ hβ0
  have hl0:ll 0=w₀:=hq.liftPath_zero β w₀ hβ0
  have hLl:Continuous (fun t:I=>L (ll t)):=
    hLd.comp_continuous (continuous_subtype_val.comp ll.continuous) (fun t=>(ll t).2)
  have he:∀t∈(univ:Set I),P e (L (ll t))=P e (γ t):=by
    intro t _
    rw [hRel _ (ll t).2]
    exact congrArg Subtype.val (congrFun (hq.liftPath_lifts β w₀ hβ0) t)
  have hSame:∀t∈(univ:Set I),L (ll t)=γ t:=(H.af e).uniq isPreconnected_univ
    hLl.continuousOn γ.continuous.continuousOn (fun t _=>hLm (ll t).2) he
    (show (0:I)∈univ from mem_univ _) (by rw [hl0,γ.source])
  exact ⟨ll 1,(ll 1).2,by simpa only [γ.target] using hSame 1 (mem_univ _)⟩

/-- Exact H4′ deck proof for a whole physical one-hole collar.
If a base translate stays in the same actual attached collar,
cyclic fibers of the true one-hole cover identify the two marks
by an integer in that cover. Actual lift uniqueness identifies
their shift at EVERY source point. Choosing a genuinely low
source point then fixes the deck by the distinct selected roof.
-/
theorem actual_whole_collar_translate_zero {ι:Type*}{Y W:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(A:Arc P h)
    {Q T:ℂ→ℂ}{a:ℝ}{M:Filter ℂ}(F:AF W M Q a)
    (hWo:IsOpen W)(hWY:W⊆Y)
    (hTd:DifferentiableOn ℂ T (S a))(hTm:MapsTo T (S a) (S (h A.f)))
    (hRel:∀z∈S a,P A.f (T z)=Q z)
    (hFib:∀u∈S a,∀v∈S a,Q u=Q v→∃m:ℤ,v=u+m)
    (hLow:∃ε>0,∀z∈S a,z.im<ε→T z∈S (h A.f/2)):
    ∀w∈S a,∀ j:ℤ,
      A.T' (T w)+(j:ℂ)∈connectedComponentIn
        (S (h A.e)∩(P A.e)⁻¹'W) (A.T' (T w))→j=0:=by
  let L:=A.T'∘T
  have hLd:ContinuousOn L (S a):=A.L.d'.continuousOn.comp hTd.continuousOn hTm
  have hLm:MapsTo L (S a) (S (h A.e)):=A.L.m'.comp hTm
  have hLRel:∀z∈S a,P A.e (L z)=Q z:=by
    intro z hz
    change P A.e (A.T' (T z))=Q z
    rw [A.L.symm.c _ (hTm hz),hRel _ hz]
  intro w hw j hj
  change L w+(j:ℂ)∈connectedComponentIn (S (h A.e)∩(P A.e)⁻¹'W) (L w) at hj
  rw [actual_whole_collar_component H F hWo hWY hLd hLm hLRel w hw] at hj
  obtain ⟨v,hv,hvEq⟩:=hj
  have hQ:Q w=Q v:=by rw [←hLRel _ hw,←hLRel _ hv,hvEq,(H.af A.e).per (hLm hw)]
  obtain ⟨m,hm⟩:=hFib w hw v hv hQ
  have hShift:∀z∈S a,L (z+(m:ℂ))=L z+(j:ℂ):=by
    refine (H.af A.e).uniq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S a).isPreconnected
      (hLd.comp (by fun_prop) (fun z hz=>add_mem hz m))
      (hLd.add continuousOn_const) (fun z hz=>hLm (add_mem hz m)) ?_ hw ?_
    · intro z hz
      rw [hLRel _ (add_mem hz m),(H.af A.e).per (hLm hz),hLRel _ hz,F.per hz m]
    · rw [←hm];exact hvEq
  obtain ⟨ε,hε,hLow⟩:=hLow
  let r:=min ε a/2
  have hr:0<r:=half_pos (lt_min hε F.h_pos)
  have hra:r<a:=by dsimp [r];linarith [min_le_right ε a,F.h_pos]
  have hrε:r<ε:=by dsimp [r];linarith [min_le_left ε a,hε]
  let z:ℂ:=(r:ℂ)*Complex.I
  have hz:z∈S a:=by simp [z,S,hr,hra]
  have hzm:z+(m:ℂ)∈S a:=add_mem hz m
  have hLowz:T z∈S (h A.f/2):=hLow z hz (by simpa [z] using hrε)
  have hLowzm:T (z+(m:ℂ))∈S (h A.f/2):=hLow _ hzm (by simpa [z] using hrε)
  have hTranslate:A.T' (T (z+(m:ℂ)))=A.T' (T z)+(j:ℂ):=hShift z hz
  exact actual_base_deck_preserving_roof_zero H A hLowz (by
    rw [←hTranslate,A.L.r _ (hTm hzm)];exact hLowzm)

/-- True lower-end lift of the auxiliary actual one-hole collar
into the designated old roof AF chart. The inclusion is literal;
both compact-end filters are the same old bush C. Uniform low
behavior is derived from the checked actual low-end lift theorem.
-/
theorem actual_whole_collar_lower_lift {ι:Type*}{Y W C:Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {Q θ:ℂ→ℂ}{a:ℝ}{N:ι→Filter ℂ}(H:Sys Y N P h)(A:Arc P h)
    (B:UniversalEnd Y (𝓝ˢ C) θ (P A.f) (h A.f))
    (F:UniversalEnd W (𝓝ˢ C) θ Q a)(hWY:W⊆Y):
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (S a)∧MapsTo T (S a) (S (h A.f))∧
      (∀z∈S a,P A.f (T z)=Q z)∧
      (∃ε>0,∀z∈S a,z.im<ε→T z∈S (h A.f/2)):=by
  obtain ⟨e,T,Td,Tm,Te,Tp,Tlow⟩:=
    GeneralMultibrot.ActualLowEndLiftDeck.actual_low_end_lift_with_deck F B
      (differentiable_id.differentiableOn) hWY (fun O hO=>F.af.low O hO)
  obtain ⟨ε,hε,hLow⟩:=Tlow (h A.f/2) (half_pos (H.pos A.f))
  exact ⟨T,Td,Tm,Te,ε,hε,fun z hz hzi=>⟨(Tm hz).1,hLow z hz hzi⟩⟩

end GeneralMultibrot.ActualDLRoofDeckUniqueness
