/- AL6.3 actual first gap trivial/hop case, with the certified
physical whole inverse fan configuration and complete original
old ray census. Select the actual contact fan and exact shared
translated bounding mark automatically; no local arc/phase
replacement data remain. -/
module
public import GeneralMultibrot.ActualALRelativeFanCertifiedMark
public import GeneralMultibrot.ActualALCompleteFanHopPrefix
public import GeneralMultibrot.ActualALFanHopOrientation
public import GeneralMultibrot.ActualALOldFineMarkSeparation
public import GeneralMultibrot.ActualALFanContactAssembly

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualALRelativeFanCertifiedMark GeneralMultibrot.ActualALCompleteFanHopPrefix
open GeneralMultibrot.ActualALFanContactAssembly GeneralMultibrot.ActualALFanHopOrientation
open GeneralMultibrot.ActualALClosedRayFamily GeneralMultibrot.ActualALOldFineMarkSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALCertifiedFanHopPrefix
set_option maxHeartbeats 2600000

theorem actual_AL_certified_fan_hop_prefix {d m:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A M M' W O Y Z:Set ℂ}{F₀:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:Bornology.IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (G:CertifiedRelativeFan hd c K A M' W F₀ tip η (ψ:=ψ) RF)
    (hMK:M⊆K)(hMM:M⊆M')(hTipM:∀i,tip i∉M)
    (hFin:(actualRayLandingPairs hd c M).Finite)(hN:(actualRayLandingPairs hd c M).Nonempty)
    (hTwo:∀p∈M,∀a b:ℝ,a<b → b<a+1 →
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p)→
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p)→
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
    (hη:Continuous η)(hη0:η 0∈K)(hηOut:∀t∈Ioc (0:ℝ) 1,η t∉A)
    {a b x a₀ b₀ a₁ b₁:ℝ}
    (hC:a∈actualRealRayMarks hd c M RC∧b∈actualRealRayMarks hd c M RC∧Disjoint (actualRealRayMarks hd c M RC) (Ioo a b))
    (hA₀:a₀∈actualRealRayMarks hd c M' RF∧b₀∈actualRealRayMarks hd c M' RF∧Disjoint (actualRealRayMarks hd c M' RF) (Ioo a₀ b₀))
    (hA₁:a₁∈actualRealRayMarks hd c M' RF∧b₁∈actualRealRayMarks hd c M' RF∧Disjoint (actualRealRayMarks hd c M' RF) (Ioo a₁ b₁))
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {J L:Set ℝ}(α:ProperIdealPath h 0 0 J L)
    (hα₀:(α.path 0).re∈Ioo a₀ b₀)(hα₁:(α.path 1).re∈Ioo a₁ b₁)
    (hHop:(a₀=a₁∧b₀=b₁)∨b₀=a₁∨b₁=a₀)
    {p:ℂ}{cEnd:S k}(old:Path p (Q cEnd))(coarse:Path (x:ℂ) (cEnd:ℂ))
    (hp:p∈K)(hpNo:p∉M')(hEnd:Q cEnd∈A\K)
    (hCoarse':∀v:I,0 < v → coarse v∈S k)
    (hOldFine:∀v∈Ioo (0:I) 1,old v=P (α.path v))
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (coarse v)=old v):
    ∃y∈Ioo a b,∃ζ:Path (y:ℂ) (cEnd:ℂ),
      ∀t:I,0 < t → ζ t∈S k∧Q (ζ t)∈(O\K)\(η '' Icc 0 1):=by
  obtain ⟨i,hi,hUi,_⟩:=actual_fan_contact_index G.geom hEnd
  have hS:=actual_AL_old_rays_separate_in_fine hd hc G.Ecompact G.Efilled hMK G.Ksubset EF hTwo
  obtain ⟨n,γ,q,q',γc,γzero,γone,γmap,γout,γinj,hq,hq',hFine,hCoarse,hDistinct,hFineMark,hCoarseMark,hγM⟩:=
    actual_AL_closed_ray_family_marked hd hc G.Kcompact G.Ecompact G.Kfilled G.Efilled G.Ksubset hAO hO hOb hMK hMM EC EF hFin hN hS
  let MF:=physicalMarkPhases hd c M' ξ
  let MC:=physicalMarkPhases hd c M θ
  have hMF:actualRealRayMarks hd c M' RF=RF.axisPhase ⁻¹' MF:=by ext z;exact physical_mark_phase_iff hd RF z
  have hMC:actualRealRayMarks hd c M RC=RC.axisPhase ⁻¹' MC:=by ext z;exact physical_mark_phase_iff hd RC z
  have hC':a∈RC.axisPhase ⁻¹' MC∧b∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo a b):=hMC ▸ hC
  have hNo:p≠tip i:=fun he=>hpNo (he.symm ▸ G.tipMark i)
  obtain ⟨r,hr⟩:=actual_AL_periodic_fan_hop_orientation hd EF F.af hZA RF (G.geom.intervals i) (G.geom.oldSectorClosure i)
    old hp hNo hUi (by simpa using hi.2) α (fun v hv=>(hOldFine v hv).symm) hA₀ hA₁ hα₀ hα₁ hHop
  have hK:=G.Knontrivial.nonempty
  have hTipRay:∀j,tip i≠γ j 0:=fun j he=>hTipM i (he.symm ▸ hγM j)
  have hUL:inside hd c (tip i) (G.geom.l i) (G.geom.r i)=connectedComponentIn
      (actualClosedRay hd c (G.geom.l i) (tip i)∪actualClosedRay hd c (G.geom.r i) (tip i))ᶜ
      (physicalStrip hd c (1,(G.geom.l i+G.geom.r i)/2)):=rfl
  rcases hr with ⟨he,he',hBound⟩|⟨he,he',hBound⟩
  · have hL:a₀<b₀:=hα₀.1.trans hα₀.2
    have hR:b₀<b₁:=he.symm ▸ hα₁.1.trans hα₁.2
    have hLeft:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo a₀ b₀):=hMF ▸ hA₀.2.2
    have hRight:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo b₀ b₁):=he.symm ▸ (hMF ▸ hA₁.2.2)
    have hH:((α.path 0).re∈Ioo a₀ b₀∧(α.path 1).re∈Ioo b₀ b₁∧
        b₀=(G.geom.intervals i).lo+r∧b₁≤(G.geom.intervals i).hi+r)∨
        ((α.path 0).re∈Ioo b₀ b₁∧(α.path 1).re∈Ioo a₀ b₀∧
        b₀=(G.geom.intervals i).hi+r∧(G.geom.intervals i).lo+r≤a₀):=
      Or.inl ⟨hα₀,he.symm ▸ hα₁,he.trans he',hBound⟩
    obtain ⟨ρ,_,y,hy,_,ζ,hζ⟩:=actual_AL_complete_fan_hop_prefix hd hc (G.lLt i) (G.rShort i) (G.lLand i) (G.rLand i)
      G.Kcompact hK G.Kfilled G.Kfull G.Ecompact G.Efilled G.Ksubset
      (G.tipNoncut i) (G.Fcompact i) (G.Fconnected i) (G.Ffull i) (G.Fnontrivial i) (G.Fsubset i) (G.attach i)
      hO hOs hOb hAO hYK hZA hZY hOY hOZ EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse
      hDistinct MF MC hFineMark hCoarseMark hTipRay hη hη0 (G.verticalTipFree i) hηOut hL hR hLeft hRight hC' hab hb1 hx α
      old coarse hi hCoarse' hOldFine hOldCoarse hUL (G.geom.oldSectorClosure i) (G.islandClosure i) (G.geom.fanSector i)
      (G.geom.intervals i) r hH
    exact ⟨y,hy,ζ,hζ⟩
  · have hL:a₁<a₀:=he ▸ hα₁.1.trans hα₁.2
    have hR:a₀<b₀:=hα₀.1.trans hα₀.2
    have hLeft:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo a₁ a₀):=he ▸ (hMF ▸ hA₁.2.2)
    have hRight:Disjoint (RF.axisPhase ⁻¹' MF) (Ioo a₀ b₀):=hMF ▸ hA₀.2.2
    have hH:((α.path 0).re∈Ioo a₁ a₀∧(α.path 1).re∈Ioo a₀ b₀∧
        a₀=(G.geom.intervals i).lo+r∧b₀≤(G.geom.intervals i).hi+r)∨
        ((α.path 0).re∈Ioo a₀ b₀∧(α.path 1).re∈Ioo a₁ a₀∧
        a₀=(G.geom.intervals i).hi+r∧(G.geom.intervals i).lo+r≤a₁):=
      Or.inr ⟨hα₀,he ▸ hα₁,he',hBound⟩
    obtain ⟨ρ,_,y,hy,_,ζ,hζ⟩:=actual_AL_complete_fan_hop_prefix hd hc (G.lLt i) (G.rShort i) (G.lLand i) (G.rLand i)
      G.Kcompact hK G.Kfilled G.Kfull G.Ecompact G.Efilled G.Ksubset
      (G.tipNoncut i) (G.Fcompact i) (G.Fconnected i) (G.Ffull i) (G.Fnontrivial i) (G.Fsubset i) (G.attach i)
      hO hOs hOb hAO hYK hZA hZY hOY hOZ EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse
      hDistinct MF MC hFineMark hCoarseMark hTipRay hη hη0 (G.verticalTipFree i) hηOut hL hR hLeft hRight hC' hab hb1 hx α
      old coarse hi hCoarse' hOldFine hOldCoarse hUL (G.geom.oldSectorClosure i) (G.islandClosure i) (G.geom.fanSector i)
      (G.geom.intervals i) r hH
    exact ⟨y,hy,ζ,hζ⟩

end GeneralMultibrot.ActualALCertifiedFanHopPrefix
