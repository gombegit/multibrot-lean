/- Private general-degree AL6.3. Complete actual internal gap
replacement in the invariant class proof. There are precisely
the physically isolated or critical-fan geometries, and the
actual source-class alternatives trivial/hop and essential.
The two genuine contact endpoints avoid the periodic material.
The lower/far phases and whole inverse marked family—not
independent guessed replacements—provide fixed-end homotopy. -/
module
public import GeneralMultibrot.ActualALInvariantEssentialClassDispatch
public import GeneralMultibrot.ActualALMaterialContactGeometry

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.ActualALInvariantEssentialClassDispatch GeneralMultibrot.ActualALMaterialContactGeometry
open GeneralMultibrot.ActualALInternalHopAllCases GeneralMultibrot.ActualALRelativeFanPresetMark
noncomputable section
namespace GeneralMultibrot.ActualALInvariantInternalAllCases
set_option maxHeartbeats 4200000

/-- The actual whole fine-island contact geometry, independently of
the chosen curve. In the critical branch the true periodic petal
is contained in the removed coarse periodic material. -/
def ActualIslandContactGeometry {d:ℕ}(hd:2≤d)(c:ℂ)(E M W D C:Set ℂ)(η:ℝ→ℂ)
    {φ θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h):Prop:=
  E⊆D∨∃K:Set ℂ,∃F:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
    Nonempty (RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=φ) R)∧
    (W\K)\(η '' Icc 0 1)⊆D∧K⊆C

theorem actual_island_material_contact {d:ℕ}(hd:2≤d){c:ℂ}{E M W D C:Set ℂ}{η:ℝ→ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    (hCase:ActualIslandContactGeometry hd c E M W D C η (φ:=φ) R)
    {z:ℂ}(hz:z∈E)(hzC:z∉C):
    ActualEssentialContactNeighborhood hd c E M D (φ:=φ) R z:=by
  refine actual_material_contact_neighborhood hd (W:=W) (η:=η) R hz ?_
  rcases hCase with h|⟨K,F,tip,hG,hDW,hKC⟩
  · exact Or.inl h
  · exact Or.inr ⟨K,F,tip,hG,hDW,hz,fun h=>hzC (hKC h)⟩

theorem actual_island_two_contacts {d:ℕ}(hd:2≤d){c:ℂ}{E M W D C:Set ℂ}{η:ℝ→ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    (hCase:ActualIslandContactGeometry hd c E M W D C η (φ:=φ) R)
    {z w:ℂ}(hz:z∈E)(hw:w∈E)(hzC:z∉C)(hwC:w∉C):
    ActualInternalContactCase hd c E M W D η (ψ:=φ) R z w:=by
  rcases hCase with h|⟨K,F,tip,hG,hDW,hKC⟩
  · exact Or.inl h
  · exact Or.inr ⟨K,F,tip,hG,hDW,⟨hz,fun h=>hzC (hKC h)⟩,⟨hw,fun h=>hwC (hKC h)⟩⟩

/-- True internal gap case dispatch with actual physical fine
geometry and true target surviving classes. Every allowed class
representative is connected through the covering to the original
contact pair, preserving physical endpoint locations. -/
theorem actual_AL_internal_gap_all_cases {d:ℕ}(hd:2≤d){c:ℂ}
    {ι κ:Type*}{Y Y' Z Periodic:Set ℂ}{K M W:ι→Set ℂ}{K' M':κ→Set ℂ}
    (hK:∀i,IsCompact (K i))(hK':∀j,IsCompact (K' j))(hDis:Pairwise (Disjoint on K'))
    (hKF:∀i,K i⊆filledJuliaSet d c)(hYK:∀i,Y⊆(K i)ᶜ)
    {φ θ:ι→ℂ→ℂ}{θ':κ→ℂ→ℂ}{η:ι→ℝ→ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)(HT:Sys Y' (fun j=>𝓝ˢ (K' j)) Q k)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (R':∀j,ReflectedOrdinaryEnd (θ' j) (Q j) (k j))
    {F:ℂ→ℂ}(phaseMap:ι→κ)(hF:∀i,MapsTo F (K i) (K' (phaseMap i)))
    (C:∀i,MarkedCoverIso (P i) (Q (phaseMap i)) F (h i) (k (phaseMap i)))
    (hC:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔
      (C i).b x∈actualRealRayMarks hd c (M' (phaseMap i)) (R' (phaseMap i)))
    {bs bt:ℕ}(m:ι→ℕ)(r:ι→ℕ→ℝ)(m':κ→ℕ)(r':κ→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j < m i → r i j < r i (j+1))(hp:∀i,r i (m i)=r i 0+1)
    (hr':∀(i:κ)(j:ℕ),j < m' i → r' i j < r' i (j+1))(hp':∀i,r' i (m' i)=r' i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (m i),∃n:ℤ,x=r i j+n)
    (hMarks':∀i x,x∈actualRealRayMarks hd c (M' i) (R' i)↔∃j:Fin (m' i),∃n:ℤ,x=r' i j+n)
    (hZ:IsOpen Z)(hYZ:Y⊆Z){N₀:Filter ℂ}{P₀:ℂ→ℂ}{k₀:ℝ}(B:AF Z N₀ P₀ k₀)
    {s t:S k₀}(γ:Path s t)(g g':C(I,ℂ))
    (hg:∀v:I,g v=P₀ (γ v))(hg':∀v:I,g' v=F (g v))
    (hs:g 0∉Periodic)(ht:g 1∉Periodic)
    {BadPre Bad:Set ℂ}(hBadPre:IsClosed BadPre)(hSafe:MapsTo F (Y∩BadPre) Bad)
    (hGeo:∀i,ActualIslandContactGeometry hd c (K i) (M i) (W i) (Z\BadPre) Periodic (η i) (φ:=φ i) (R i))
    (hRep:(actualTrivialOrHopRep (P:=P) (h:=h) (b:=bs) (paddedLo m r) (paddedHi m r) g)∨
      ∃a:IntrinsicClass P h bs,∃b:IntrinsicClass Q k bt,
        actualIntrinsicPathRep (paddedLo m r) (paddedHi m r) a g∧
        actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b g'∧
        ∃δ:C(I,ℂ),actualIntrinsicPathRep (paddedLo m' r') (paddedHi m' r') b δ∧
          (∀v∈Ioo (0:I) 1,δ v∉Bad)):
    ∃δ:Path ((B.maps.restrict:S k₀→Z) s) ((B.maps.restrict:S k₀→Z) t),
      (∀v,(δ v:ℂ)∈Z\BadPre)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  rcases hRep with hHop|⟨a,b,ha,hb,δ,hδ,hAvoid⟩
  · obtain ⟨i,j,j',n,n',β,hx,hy,hPhys,hRel⟩:=hHop
    have h0:=actual_literal_gap_start_mem (hK i) (HS.af i) β g hPhys
    have h1:=actual_literal_peripheral_gap_finish_mem (hK i) (HS.af i) β g hPhys
    have hc0: g 0=P₀ s:=(hg 0).trans (congrArg (fun z:S k₀=>P₀ z) γ.source)
    have hc1: g 1=P₀ t:=(hg 1).trans (congrArg (fun z:S k₀=>P₀ z) γ.target)
    have hCase:=actual_island_two_contacts hd (R i) (hGeo i) h0 h1 hs ht
    rw [hc0,hc1] at hCase
    rw [hc0] at h0
    rw [hc1] at h1
    have hA:=actual_padded_interval_consecutive m r hr hp hMarks hx
    have hB:=actual_padded_interval_consecutive m r hr hp hMarks hy
    exact actual_AL_trivial_hop_internal_all_cases hd (R i) (hZ.sdiff hBadPre)
      (hK i) (hKF i) hYZ hZ (hYK i) (HS.af i) B (E i) γ h0 h1 hCase β
      (fun v hv=>(hPhys v hv).trans (hg v)) hx hy hA.2.2.symm hB.2.2.symm hRel
  · exact actual_AL_essential_internal_class_dispatch hd hK hK' hDis hKF hYK HS HT E R R' phaseMap hF C hC m r m' r'
      hr hp hr' hp' hMarks hMarks' hZ hYZ B γ g g' hg hg' a b ha hb hBadPre hSafe
      (fun i hi=>by have e:g 0=P₀ s:=(hg 0).trans (congrArg (fun z:S k₀=>P₀ z) γ.source)
                    rw [←e];exact actual_island_material_contact hd (R i) (hGeo i) hi hs)
      (fun i hi=>by have e:g 1=P₀ t:=(hg 1).trans (congrArg (fun z:S k₀=>P₀ z) γ.target)
                    rw [←e];exact actual_island_material_contact hd (R i) (hGeo i) hi ht)
      δ hδ hAvoid

end GeneralMultibrot.ActualALInvariantInternalAllCases
