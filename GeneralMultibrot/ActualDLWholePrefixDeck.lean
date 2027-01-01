/-
Private general-degree Multibrot H4′ final whole-collar prefix.
This uses a genuine one-hole collar O\C enclosing the actual
enlarged island E even when E contains the removed old bush C.
All physical flower-trivial gaps fix the attached component;
actual cyclic collar and distinct roof end force exact deck.
-/
module
public import GeneralMultibrot.ActualDLWholeCollarDeck
public import GeneralMultibrot.ActualDLPhysicalLowerGapAF
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum (ExteriorPair actual_one_hole_universal_end)
open GeneralMultibrot.ActualDLAttachedPrefixLabels
noncomputable section
namespace GeneralMultibrot.ActualDLRoofDeckUniqueness
set_option maxHeartbeats 1900000

/-- A connected component in an actual subtype covering
embeds into its literal physical ambient component. -/
theorem actual_collar_subtype_into_ambient {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {V:Set X}{p:V→Y}{O:Set Y}{x y:V}
    (hy:y∈connectedComponentIn (p⁻¹'O) x):
    (y:X)∈connectedComponentIn ((Subtype.val:V→X) '' (p⁻¹'O)) (x:X):=by
  let C:=connectedComponentIn (p⁻¹' O) x
  have hx:x∈C:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩)
  have hC:IsPreconnected ((Subtype.val:V→X) '' C):=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  exact hC.subset_connectedComponentIn (mem_image_of_mem _ hx)
    (image_mono (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hy)

/-- Final physical H4′ prefix-to-deck theorem for any true
auxiliary one-hole collar W. Full real label is retained through
all actual compact/ideal flower-trivial gaps, including infinitely
many contacts. The proposed integer translate of the selected
periodic middle is consequently zero. -/
theorem actual_whole_roof_deck_from_physical_prefix {ι:Type*}{Y W:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(A:Arc P h)(hY:IsOpen Y)
    {Q T:ℂ→ℂ}{a:ℝ}{M:Filter ℂ}(F:AF W M Q a)
    (hWo:IsOpen W)(hWY:W⊆Y)
    (hTd:DifferentiableOn ℂ T (S a))(hTm:MapsTo T (S a) (S (h A.f)))
    (hRel:∀z∈S a,P A.f (T z)=Q z)
    (hFib:∀u∈S a,∀v∈S a,Q u=Q v→∃m:ℤ,v=u+m)
    (hLow:∃ε>0,∀z∈S a,z.im<ε→T z∈S (h A.f/2))
    {w:ℂ}(hw:w∈S a):
      let V:=S (h A.e)
      let p:V→Y:=(H.af A.e).maps.restrict
      let O:Set Y:=Subtype.val⁻¹' W
      ∀ (x:V),(x:ℂ)=A.T' (T w)→
      ∀ Z:Set V,IsClosed Z→Z⊆p⁻¹'O→
      ∀ b:ℝ,0<b→∀ g:ℝ→V,ContinuousOn g (Ioc 0 b)→ p x∈O→ g b∈Z→
      (∃ε>0,∀t∈Ioo (0:ℝ) ε,g t∈connectedComponentIn (p⁻¹'O) x)→
      (∀s t:ℝ,s∈Ioc 0 b→t∈Ioc 0 b→ g s∈Z→ g t∈Z→s<t→
        (∀r∈Ioo s t,g r∉Z)→Nonempty (PhysicalLowerGap p O
          (fun u:I=>g (s+(t-s)*(u:ℝ)))))→
      (∀t∈Ioc (0:ℝ) b,g t∈Z→(∀r∈Ioo (0:ℝ) t,g r∉Z)→
        Nonempty (PhysicalLowerGap p O (fun u:I=>g (t*(u:ℝ)))))→
      ∀j:ℤ,A.T' (T w)+(j:ℂ)∈connectedComponentIn
        (S (h A.e)∩(P A.e)⁻¹'W) (g b:ℂ)→ j=0:=by
  dsimp only
  intro x hx Z hZ hZO b hb g hg hxO hFinal hStart hGap hFirst j hj
  haveI:LocallyPathConnectedSpace (S (h A.e)):=(isOpen_S _).locallyPathConnectedSpace
  let p: (S (h A.e))→Y :=(H.af A.e).maps.restrict
  let O:Set Y:=Subtype.val⁻¹' W
  have hp:IsCoveringMap p:=(H.af A.e).actual_cover hY
  have hO:IsOpen O:=hWo.preimage continuous_subtype_val
  have hAttached:=actual_ideal_prefix_from_physical_gaps hp hO hZ hZO hb hg hxO hFinal hStart hGap hFirst
  have hAmbient:=actual_collar_subtype_into_ambient hAttached
  have hImage:(Subtype.val:S (h A.e)→ℂ) '' (p⁻¹'O)=S (h A.e)∩(P A.e)⁻¹' W:=by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨hz,hw⟩
      exact ⟨⟨z,hz⟩,hw,rfl⟩
  rw [hImage,hx] at hAmbient
  rw [←connectedComponentIn_eq hAmbient] at hj
  exact actual_whole_collar_translate_zero H A F hWo hWY hTd hTm hRel hFib hLow w hw j hj

/-- Actual Jordan-disk auxiliary collar around the original compact
old bush. Its genuine one-hole covering, cyclic fibers and true
lower-end lift into the selected roof are all constructed by the
previously verified physical theorems, not postulated. -/
theorem actual_whole_one_hole_roof_chart {ι:Type*}{Y O C:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(A:Arc P h)
    {φ θ:ℂ→ℂ}(E:ExteriorPair C φ θ)(hC:IsCompact C)(hCn:C.Nonempty)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:Bornology.IsBounded O)(hCO:C⊆O)
    (hWY:O\C⊆Y)(B:UniversalEnd Y (𝓝ˢ C) θ (P A.f) (h A.f)):
    ∃ Q a,∃ F:UniversalEnd (O\C) (𝓝ˢ C) θ Q a,
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (S a)∧MapsTo T (S a) (S (h A.f))∧
      (∀z∈S a,P A.f (T z)=Q z)∧
      (∀u∈S a,∀v∈S a,Q u=Q v→∃m:ℤ,v=u+m)∧
      (∃ε>0,∀z∈S a,z.im<ε→T z∈S (h A.f/2)):=by
  obtain ⟨Q,a,F,hFib,_⟩:=actual_one_hole_universal_end E hC hCn hO hOs hOb hCO
  obtain ⟨T,Td,Tm,Te,Tlow⟩:=actual_whole_collar_lower_lift H A B F hWY
  exact ⟨Q,a,F,T,Td,Tm,Te,hFib,Tlow⟩

end GeneralMultibrot.ActualDLRoofDeckUniqueness
