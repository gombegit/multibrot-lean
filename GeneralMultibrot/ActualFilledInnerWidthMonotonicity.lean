/-
Private all-degree Multibrot AL5.1.3. The actual sewn NONPROPER
analytic inclusion of two filled disks with local physical cap
identity compares the WHOLE widths of every genuine horizontal
canonical nontrivial class. The inner end transport is derived from
physical local injectivity and actual compact-hole filters (distinct
physical coordinate copies are allowed). The only conjugation by the
ambient cap homeomorphisms is the topological π1 reflection; no
assumption of global conformality or outer-end marking.
-/
module
public import GeneralMultibrot.ActualFilledInclusionPiReflection
public import GeneralMultibrot.ActualLocalInnerEndTransport
public import GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
public import GeneralMultibrot.ActualFineReturnPeripheralDegree

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledInclusionPiReflection
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.ActualFilledInnerWidthMonotonicity
set_option maxHeartbeats 2000000

/-- Actual common marked inner-end transitions for two sewn filled
surfaces. Physical cap injectivity gives degree one and the genuine
common physical K gives topological reflection. -/
theorem actual_filled_inner_end_transports {p:ℕ}{Y₀ Y₀' K₀ K₀' K O:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hO:IsOpen O)(hKO:K⊆O)(hAO:A.H '' O⊆A.D)(hBO:B.H '' O⊆B.D)
    (C:Fin p→Set ℂ)(hCK:∀i,C i⊆K)(hCc:∀i,IsCompact (C i))
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J A.D)
    (Jm:MapsTo J (A.D\A.H '' (⋃i,C i)) (B.D\B.H '' (⋃i,C i)))
    (Jid:∀z∈O,J (A.H z)=B.H z)
    {P Q:Option (Fin p)→ℂ→ℂ}{h k:Option (Fin p)→ℝ}{N N':Option (Fin p)→Filter ℂ}
    {θ θ':Fin p→ℂ→ℂ}
    (H:Sys (A.D\A.H '' (⋃i,C i)) N P h)(T:Sys (B.D\B.H '' (⋃i,C i)) N' Q k)
    (U:∀i,UniversalEnd (A.D\A.H '' (⋃j,C j)) (𝓝ˢ (A.H '' C i)) (θ i) (P (some i)) (h (some i)))
    (V:∀i,UniversalEnd (B.D\B.H '' (⋃j,C j)) (𝓝ˢ (B.H '' C i)) (θ' i) (Q (some i)) (k (some i))):
    ∃ E:∀i∈range (some:Fin p→Option (Fin p)),EndTransport (P i) (Q i) J (h i) (k i),
      ∀ (i:Option (Fin p)) (hi:i∈range (some:Fin p→Option (Fin p))) z,z∈S (h i)→
        ∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w:=by
  classical
  let C₀:=⋃i,C i
  let X:=A.D\A.H '' C₀;let Y:=B.D\B.H '' C₀
  have hC₀K:C₀⊆K:=iUnion_subset hCK
  have hC₀c:IsCompact C₀:=isCompact_iUnion hCc
  have hXo:IsOpen X:=A.Dopen.sdiff (hC₀c.image A.H.continuous).isClosed
  have hYo:IsOpen Y:=B.Dopen.sdiff (hC₀c.image B.H.continuous).isClosed
  have JdX:DifferentiableOn ℂ J X:=Jd.mono sdiff_subset
  have hJphys:∀i,MapsTo J (A.H '' C i) (B.H '' C i):=by
    rintro i _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,(Jid z (hKO (hCK i hz))).symm⟩
  have hJinj:InjOn J (A.H '' O):=by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [Jid z hz,Jid w hw] at he
    exact congrArg A.H (B.H.injective he)
  have hInner(i:Fin p):Nonempty (EndTransport (P (some i)) (Q (some i)) J (h (some i)) (k (some i))):=by
    have hEnd:=actual_local_physical_cover_end_approach A.Dopen (show X⊆A.D from sdiff_subset)
      ((image_mono ((hCK i).trans hKO)).trans hAO) Jd.continuousOn (hJphys i) (U i).af
    have hNear:A.H '' O∈𝓝ˢ (A.H '' C i):=
      (A.H.isOpenMap _ hO).mem_nhdsSet.mpr (image_mono ((hCK i).trans hKO))
    obtain ⟨τ,hτ,hLow⟩:=(U i).af.low (A.H '' O) hNear
    have hτ':0<min τ (h (some i)):=lt_min hτ (U i).af.h_pos
    have hJlow:InjOn J (P (some i) '' S (min τ (h (some i)))):=hJinj.mono (by
      rintro z ⟨w,hw,rfl⟩;exact hLow w ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩ (hw.2.trans_le (min_le_left _ _)))
    exact actual_inner_end_transport_from_local_injectivity (U i) (V i) JdX Jm hEnd ⟨_,hτ',hJlow⟩
  let I₀:Set (Option (Fin p)):=range some
  have hE(i:Option (Fin p))(hi:i∈I₀):Nonempty (EndTransport (P i) (Q i) J (h i) (k i)):=by
    obtain ⟨j,rfl⟩:=hi;exact hInner j
  let E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i):=fun i hi=>Classical.choice (hE i hi)
  have hReflect:=actual_filled_inclusion_pi_one_reflection A B hK hKc hKf hKn hC₀K hO hKO hAO hBO
    Jm JdX.continuousOn Jid
  have hfib:∀(i:Option (Fin p))(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w:=by
    intro i hi z hz w hw hp ht
    exact actual_end_transport_fiber_injective (H.pos i) (T.pos i) (E i hi)
      (H.af i).maps ((H.af i).actual_cover hXo) (T.af i).maps (T.af i).diff.continuousOn Jm JdX.continuousOn hReflect
      hz hw hp ht
  exact ⟨E,hfib⟩

/-- Whole horizontal width monotonicity of the actually constructed
analytic filled inclusion, from its genuine local physical cap
identity, exact no-extra-hole deletion, and the actual marked source
and target canonical end systems. Both source and return-to-same
flower classes are covered. -/
theorem actual_filled_inner_whole_width_monotone {p:ℕ}{Y₀ Y₀' K₀ K₀' K O:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hO:IsOpen O)(hKO:K⊆O)(hAO:A.H '' O⊆A.D)(hBO:B.H '' O⊆B.D)
    (C:Fin p→Set ℂ)(hCK:∀i,C i⊆K)(hCc:∀i,IsCompact (C i))
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J A.D)
    (Jm:MapsTo J (A.D\A.H '' (⋃i,C i)) (B.D\B.H '' (⋃i,C i)))
    (Jid:∀z∈O,J (A.H z)=B.H z)
    {P Q:Option (Fin p)→ℂ→ℂ}{h k:Option (Fin p)→ℝ}{N N':Option (Fin p)→Filter ℂ}
    {θ θ':Fin p→ℂ→ℂ}
    (H:Sys (A.D\A.H '' (⋃i,C i)) N P h)(T:Sys (B.D\B.H '' (⋃i,C i)) N' Q k)
    (U:∀i,UniversalEnd (A.D\A.H '' (⋃j,C j)) (𝓝ˢ (A.H '' C i)) (θ i) (P (some i)) (h (some i)))
    (V:∀i,UniversalEnd (B.D\B.H '' (⋃j,C j)) (𝓝ˢ (B.H '' C i)) (θ' i) (Q (some i)) (k (some i)))
    (a:Arc P h)(hae:a.e∈range (some:Fin p→Option (Fin p)))(haf:a.f∈range (some:Fin p→Option (Fin p)))(R:Rec a):
    ∃b:Arc Q k,b.e=a.e∧b.f=a.f∧a.wid≤b.wid:=by
  obtain ⟨E,hfib⟩:=actual_filled_inner_end_transports A B hK hKc hKf hKn hO hKO hAO hBO C hCK hCc Jd Jm Jid H T U V
  exact actual_inner_flower_whole_width_monotone H T _ E hfib a hae haf R

/-- Exact side width comparison through actual degree-one marked
inner end transports, preserving source and terminal side marks. -/
theorem actual_filled_inner_side_width_monotone {p:ℕ}{Y₀ Y₀' K₀ K₀' K O:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hO:IsOpen O)(hKO:K⊆O)(hAO:A.H '' O⊆A.D)(hBO:B.H '' O⊆B.D)
    (C:Fin p→Set ℂ)(hCK:∀i,C i⊆K)(hCc:∀i,IsCompact (C i))
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J A.D)
    (Jm:MapsTo J (A.D\A.H '' (⋃i,C i)) (B.D\B.H '' (⋃i,C i)))
    (Jid:∀z∈O,J (A.H z)=B.H z)
    {P Q:Option (Fin p)→ℂ→ℂ}{h k:Option (Fin p)→ℝ}{N N':Option (Fin p)→Filter ℂ}
    {θ θ':Fin p→ℂ→ℂ}
    (H:Sys (A.D\A.H '' (⋃i,C i)) N P h)(T:Sys (B.D\B.H '' (⋃i,C i)) N' Q k)
    (U:∀i,UniversalEnd (A.D\A.H '' (⋃j,C j)) (𝓝ˢ (A.H '' C i)) (θ i) (P (some i)) (h (some i)))
    (V:∀i,UniversalEnd (B.D\B.H '' (⋃j,C j)) (𝓝ˢ (B.H '' C i)) (θ' i) (Q (some i)) (k (some i)))
    (a:Arc P h)(hae:a.e∈range (some:Fin p→Option (Fin p)))(haf:a.f∈range (some:Fin p→Option (Fin p)))
    {l u c d:ℝ}(hlu:l<u)(hcd:c<d):
    ∃ E:∀i∈range (some:Fin p→Option (Fin p)),EndTransport (P i) (Q i) J (h i) (k i),
      ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧
      ∃ r r':ℝ→ℝ,
        (∀ x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))∧
        (∀ x:ℝ,Tendsto b.T' (𝓝[S (k a.f)] (x:ℂ)) (𝓝[S (k a.e)] ((r' x:ℂ)+k a.e*I)))∧
        ∃ W V₀ F G F' G',
          FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G ∧
          FullMarkedHPRectangle V₀ ((lowerMark (k a.e)∘(E a.e hae).k) '' Ioo l u)
            ((farMark (k a.e) r'∘(E a.f haf).k) '' Ioo c d) F' G' ∧ W≤V₀:=by
  obtain ⟨E,hfib⟩:=actual_filled_inner_end_transports A B hK hKc hKf hKn hO hKO hAO hBO C hCK hCc Jd Jm Jid H T U V
  exact ⟨E,actual_inner_flower_side_monotone_partial H T _ E hfib a hae haf hlu hcd⟩

end GeneralMultibrot.ActualFilledInnerWidthMonotonicity
