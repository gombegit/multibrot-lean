/- Private general-degree AL6.3. The genuine d-way prescribed
marked fan configuration gives BOTH exact essential endpoint
certificates and the entire fixed-end replacement of every
trivial/hop internal gap between nonperiodic contacts. This
consumes the actual physical point in the enlarged inverse bush
minus old periodic material; no separate fan index is given. -/
module
public import GeneralMultibrot.ActualALRelativeFanPresetMark
public import GeneralMultibrot.CanonicalActualALEssentialInternalGeometry
public import GeneralMultibrot.CanonicalActualALFanHopFixedEnd

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.ActualALRelativeFanPresetMark GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALFanHopFixedEnd
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALFanContactAssembly
set_option maxHeartbeats 1700000

/-- Every actual nonperiodic material contact has one specified
fan, its non-tip physical sector and the actual avoiding domain.
This is a literal compact-set statement. -/
theorem actual_fan_contact_index {d m:ℕ}{hd:2≤d}{c:ℂ}{K E M W:Set ℂ}
    {F:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}{ψ ξ P:ℂ→ℂ}{h:ℝ}{R:ReflectedOrdinaryEnd ξ P h}
    (G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)
    {z:ℂ}(hz:z∈E\K):
    ∃i:Fin m,z∈F i\{tip i}∧z∈inside hd c (tip i) (G.l i) (G.r i)∧z∈G.D i:=by
  have hz':z∈K∪⋃i,F i:=G.full ▸ hz.1
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hz'.resolve_left hz.2)
  have hp:z≠tip i:=fun he=>hz.2 (he.symm ▸ G.tipPeriodic i)
  have hf:z∈F i\{tip i}:=⟨hi,by simpa using hp⟩
  exact ⟨i,hf,G.fanSector i hf,(G.avoiding i).2.2.1 hf⟩

/-- Actual essential endpoint certificate in the common open
coarse avoiding domain. It is valid for every nonperiodic
contact of the entire critical inverse bush. -/
theorem actual_fan_essential_contact {d m:ℕ}{hd:2≤d}{c:ℂ}{K E M W D:Set ℂ}
    {F:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}{ψ ξ P:ℂ→ℂ}{h:ℝ}{R:ReflectedOrdinaryEnd ξ P h}
    (G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)
    (hD:(W\K)\(η '' Icc 0 1)⊆D){z:ℂ}(hz:z∈E\K):
    ActualEssentialContactNeighborhood hd c E M D (φ:=ψ) R z:=by
  obtain ⟨i,hF,hU,hDi⟩:=actual_fan_contact_index G hz
  have hSub:G.D i⊆D:=((G.avoiding i).2.2.2.1).trans hD
  obtain ⟨ε,hε,hLow⟩:=(G.avoiding i).2.2.2.2
  exact ⟨hz.1,hSub hDi,Or.inr ⟨tip i,inside hd c (tip i) (G.l i) (G.r i),G.intervals i,hU,
    by simpa using hF.2,ε,2,hε,by norm_num,fun w hw hwR hwU hwG=>hSub (hLow w hw hwR hwU hwG)⟩⟩

/-- All actual lower-lower trivial/hop internal gaps between
nonperiodic contacts of the critical inverse bush have a true
coarse avoiding fixed-end representative. The fan of each
contact and their same deck block are derived, not prescribed. -/
theorem actual_AL_critical_fan_trivial_hop_gap {d m:ℕ}{hd:2≤d}{c:ℂ}{K E M W D Y Z:Set ℂ}
    {F:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}{ψ ξ P Q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}{R:ReflectedOrdinaryEnd ξ P h}
    (G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)
    (hD:IsOpen D)(hDW:(W\K)\(η '' Icc 0 1)⊆D)
    (hE:IsCompact E)(hEF:E⊆filledJuliaSet d c)(hYZ:Y⊆Z)(hZ:IsOpen Z)(hYE:Y⊆Eᶜ)
    (A:AF Y (𝓝ˢ E) P h)(B:AF Z N Q k)(E':ExteriorPair E ψ ξ)
    {s t:S k}(γ:Path s t)(hs:Q s∈E\K)(ht:Q t∈E\K)
    {J L:Set ℝ}(β:ProperIdealPath h 0 0 J L)
    (hγ:∀v∈Ioo (0:I) 1,P (β.path v)=Q (γ v))
    {a b a' b':ℝ}(hx:(β.path 0).re∈Ioo a b)(hy:(β.path 1).re∈Ioo a' b')
    (hA:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hB:Disjoint (actualRealRayMarks hd c M R) (Ioo a' b'))
    (hHop:(a=a'∧b=b')∨b=a'∨b'=a):
    ∃δ:Path ((B.maps.restrict:S k→Z) s) ((B.maps.restrict:S k→Z) t),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  obtain ⟨i,hi,hUi,hDi⟩:=actual_fan_contact_index G hs
  obtain ⟨j,hj,hUj,hDj⟩:=actual_fan_contact_index G ht
  have hSub(i:Fin m):G.D i⊆D:=((G.avoiding i).2.2.2.1).trans hDW
  have hLow(i:Fin m):∃ε>0,∀w∈exterior,‖w‖<Real.exp ε → ψ w∈inside hd c (tip i) (G.l i) (G.r i) → greenPotential d c (ψ w)<2 → ψ w∈D:=by
    obtain ⟨ε,hε,hV⟩:=(G.avoiding i).2.2.2.2
    exact ⟨ε,hε,fun w hw hwr hwu hwg=>hSub i (hV w hw hwr hwu hwg)⟩
  exact (actual_nonperiodic_fan_hop_fixed_end hd E' hE hEF hZ hYZ hYE A R B tip G.tipInj
    (fun i=>inside hd c (tip i) (G.l i) (G.r i)) G.sectorsDisjoint G.intervals
    (by norm_num:0<(2:ℝ)) hD hLow γ hUi hUj (by simpa using hi.2) (by simpa using hj.2)
    (hSub i hDi) (hSub j hDj) β hγ hx hy hA hB hHop).2

end GeneralMultibrot.ActualALFanContactAssembly
