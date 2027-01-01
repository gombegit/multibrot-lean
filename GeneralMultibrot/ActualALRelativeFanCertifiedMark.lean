/- Private general-degree Multibrot AL6.3, companion of
ActualALRelativeFanGeometry: retain a prescribed genuine reflected
ordinary end rather than choosing a fresh exterior chart and strip.
This is needed for the original complete marked fine gap registry. -/
module
public import GeneralMultibrot.ActualALRelativeFanPresetMark

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALRelativeFanCensus GeneralMultibrot.ActualALRotatedFanTipNoncut
open GeneralMultibrot.ActualALRelativeFanSector GeneralMultibrot.ActualALFiniteExtraRotations
open GeneralMultibrot.ActualALBushTopology GeneralMultibrot.ActualPeriodicFanIncidence
open GeneralMultibrot.ActualALInverseBushExhaustion GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualFanGeometryAssembly
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
open GeneralMultibrot.ActualALRelativeFanPresetMark
namespace GeneralMultibrot.ActualALRelativeFanCertifiedMark
set_option maxHeartbeats 3200000

open GeneralMultibrot.ActualALRelativeFanGeometry GeneralMultibrot.ActualFanSectorExclusion
/-- Preserve the actual physical ray pair and full fan topology
certificates that would otherwise be erased by the weaker
existential marked contact record. Needed for the true first
and last AL6.3 boundary hops. -/
structure CertifiedRelativeFan {d m:ℕ}(hd:2≤d)(c:ℂ)
    (K E M W:Set ℂ)(F:Fin m→Set ℂ)(tip:Fin m→ℂ)(η:ℝ→ℂ)
    {ψ ξ P:ℂ→ℂ}{h:ℝ}(Ref:ReflectedOrdinaryEnd ξ P h) where
  geom:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) Ref
  Kcompact:IsCompact K
  Kconnected:IsPreconnected K
  Kfull:IsPreconnected Kᶜ
  Knontrivial:K.Nontrivial
  Kfilled:K⊆filledJuliaSet d c
  Ecompact:IsCompact E
  Econnected:IsPreconnected E
  Efull:IsPreconnected Eᶜ
  Enontrivial:E.Nontrivial
  Efilled:E⊆filledJuliaSet d c
  Fcompact:∀i,IsCompact (F i)
  Fconnected:∀i,IsPreconnected (F i)
  Ffull:∀i,IsPreconnected (F i)ᶜ
  Fnontrivial:∀i,(F i).Nontrivial
  attach:∀i,K∩F i={tip i}
  disjointFans:Pairwise (Disjoint on F)
  Fsubset:∀i,F i⊆E
  Ksubset:K⊆E
  tipNoncut:∀i,IsPreconnected (K\{tip i})
  tipMark:∀i,tip i∈M
  tipImage:∀i,criticalIter d c (tip i)∈criticalIter d c '' K
  verticalTipFree:∀i,η 0≠tip i
  verticalAvoid:∀i,Disjoint (F i) (η '' Icc (0:ℝ) 1)
  lLt:∀i,geom.l i<geom.r i
  rShort:∀i,geom.r i<geom.l i+1
  lLand:∀i,Tendsto (fun t=>physicalStrip hd c (t,geom.l i)) (𝓝[>] 0) (𝓝 (tip i))
  rLand:∀i,Tendsto (fun t=>physicalStrip hd c (t,geom.r i)) (𝓝[>] 0) (𝓝 (tip i))
  islandClosure:∀i, E∩closure (inside hd c (tip i) (geom.l i) (geom.r i))⊆K∪F i

/-- True critical inverse fan marked geometry in any GIVEN actual fine
reflected ordinary strip. Ordinary phase/deck coordinates now agree
with the selected actual time-one gap system without comparison. -/
theorem actual_relative_fan_geometry_certified {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A B:ℝ}(hGap₀:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k)
    (hcS:c∈inside hd c y A B)
    {M W:Set ℂ}{η:ℝ → ℂ}(hW:IsOpen W)
    (hη:Continuous η){ψ ξ P₁:ℂ→ℂ}{h:ℝ}(Ref:ReflectedOrdinaryEnd ξ P₁ h):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
    let a:=f^[p-1] y
    let K:=bush Q
    let E:=f⁻¹' bush P
    E⊆W → (∀z∈E,f z=y → z∈M) → η 0∈K → f (η 0)≠y → 
    (∀t∈Ioc 0 1,f (η t)∉bush P) → 
    ExteriorPair E ψ ξ →
    ∃ e:Fin (d-1) ≃ ↥(extraRotations d),
      Nonempty (CertifiedRelativeFan hd c K E M W
        (fun i=>extraFan Q (⟨0,by omega⟩:Fin q) (e i).val)
        (fun i=>(e i).val*a) η (ψ:=ψ) Ref):=by
  dsimp only
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let a:=f^[p-1] y
  let K:=bush Q
  let E:=f⁻¹' bush P
  let i₀:Fin q:=⟨0,by omega⟩
  intro hEW hM hη0 hηSafe hηOut hExt'
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨ha0,hFa,hA,hY,hQ,hMap,hReg,hCrit,hTouch,hFan,hDis,hFull⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
  obtain ⟨hKc,hKconn,hKf,hKnon,hEc,hEconn,hEf,hEnon,⟨φ,θ,hExt⟩,_⟩:=
    actual_relative_bush_and_inverse_full hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
  obtain ⟨e⟩:=actual_extra_rotations_enum hd
  let F:=fun i:Fin (d-1)=>extraFan Q i₀ (e i).val
  let tip:=fun i:Fin (d-1)=>(e i).val*a
  have hE:E=K∪⋃i,F i:=by
    change f⁻¹'bush P=bush Q∪⋃i,F i
    rw [hFull]
    congr 1
    ext z;constructor
    · intro hz
      obtain ⟨ζ,hζ,hz'⟩:=mem_iUnion₂.1 hz
      let i:=e.symm ⟨ζ,hζ⟩
      have he:e i=⟨ζ,hζ⟩:=e.apply_symm_apply _
      exact mem_iUnion.2 ⟨i,by simpa[F,he] using hz'⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨(e i).val,(e i).property,hi⟩
  have hKglob:K⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact littleCycle_subset_filled hpq L (mem_littleCycle.2 ⟨i.val*p,
      by rw[Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right i.isLt hp,w,hw,rfl⟩)
  have hPglob:bush P⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hW:f^[i.val*p] w∈filledJuliaSet d c:=hKglob (mem_iUnion.2 ⟨i,w,hw,rfl⟩)
    have hW':f^[i.val*p] w∈f⁻¹'filledJuliaSet d c:=by
      change f^[i.val*p] w∈criticalIter d c⁻¹'filledJuliaSet d c
      rw [preimage_filledJuliaSet hd];exact hW
    change f (f^[i.val*p] w)∈filledJuliaSet d c at hW'
    rw [←iterate_succ_apply' f] at hW'
    exact hW'
  have hEglob:E⊆filledJuliaSet d c:=by
    change f⁻¹'bush P⊆filledJuliaSet d c
    rw [←preimage_filledJuliaSet hd]
    exact preimage_mono hPglob
  have hKE:K⊆E:=by rw[hE];exact subset_union_left
  have hFE(i:Fin (d-1)):F i⊆E:=by rw[hE];exact (subset_iUnion F i).trans subset_union_right
  have hFgeo(i:Fin (d-1)):=hFan (e i).val (e i).property.1 (e i).property.2
  have hAttach(i:Fin (d-1)):K∩F i={tip i}:=by
    rw [inter_comm];exact (hFgeo i).1
  have hTip(i:Fin (d-1)):tip i∈E:=hKE (mem_iUnion.2 ⟨i₀,(hFgeo i).2.1⟩)
  have hTipF(i:Fin (d-1)):f (tip i)=y:=(rotation_maps (e i).property.1).trans hFa
  have hTipM(i:Fin (d-1)):tip i∈M:=hM _ (hTip i) (hTipF i)
  have hKnc(i:Fin (d-1)):IsPreconnected (K\{tip i}):=
    actual_relative_rotated_fan_tip_noncuts hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
      (e i).property.1 (e i).property.2
  have hFD:Pairwise (fun i j=>Disjoint (F i) (F j)):=by
    intro i j hn
    exact hDis _ _ (e i).property.1 (e j).property.1 (fun h=>hn (e.injective (Subtype.ext h)))
  have hSector(i:Fin (d-1)):=actual_relative_extra_fan_inverse_sector hd hq hc hy Lold L O R hSub
    hyK hGap₀ hB1 hPer hMin hcS (e i).property.1 (e i).property.2
  choose l r hSpos hSshort hSl hSr hSF hOtherK hOtherS using hSector
  have hηp(i:Fin (d-1)):η 0≠tip i:=fun h=>hηSafe ((congrArg f h).trans (hTipF i))
  have hηK(t:ℝ)(ht:t∈Ioc 0 1):η t∈Kᶜ:=fun h=>hηOut t ht (hKE h)
  have hηF(i:Fin (d-1)):Disjoint (F i) (η '' Icc 0 1):=by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨t,ht,rfl⟩:=hz'
    rcases ht.1.eq_or_lt with he|he
    · subst t
      have hh:η 0∈K∩F i:=⟨hη0,hz⟩
      rw [hAttach i,mem_singleton_iff] at hh
      exact hηp i hh
    · exact hηOut t ⟨he,ht.2⟩ (hFE i hz)
  have hNewExt:ExteriorPair (K∪⋃i,F i) ψ ξ:=hE ▸ hExt'
  obtain ⟨hTipInj,hUDis,I,D,hD⟩:=actual_fan_geometry_assembly hd hc.1 hKc hKglob hKf hKnc
    (fun i=>(hFE i).trans hEglob) (fun i=>(hFgeo i).2.2.2.1)
    (fun i=>(hFgeo i).2.2.1) (fun i=>(hFgeo i).2.2.2.2.1)
    (fun i=>(hFgeo i).2.2.2.2.2) hAttach hFD hTipM l r hSpos hSshort
    (fun i=>by simp only [physicalStrip_eq_angle_ray];exact hSl i)
    (fun i=>by simp only [physicalStrip_eq_angle_ray];exact hSr i)
    (fun i=>⟨0,hOtherK i,hOtherS i⟩) hSF hW (hKE.trans hEW) (fun i=>(hFE i).trans hEW)
    hη hη0 hηp hηK hηF hExt hNewExt Ref
  have hTipK(i:Fin (d-1)):tip i∈K:=mem_iUnion.2 ⟨i₀,(hFgeo i).2.1⟩
  have hExcl(i:Fin (d-1)):closure (inside hd c (tip i) (l i) (r i))∩K⊆{tip i}:=by
    have hL:Tendsto (fun t=>physicalStrip hd c (t,l i)) (𝓝[>] 0) (𝓝 (tip i)):=by simp only [physicalStrip_eq_angle_ray];exact hSl i
    have hR:Tendsto (fun t=>physicalStrip hd c (t,r i)) (𝓝[>] 0) (𝓝 (tip i)):=by simp only [physicalStrip_eq_angle_ray];exact hSr i
    exact (actual_fan_side_excludes_other_fans hd hc.1 (hSpos i) (hSshort i) hL hR
      (i:=i) rfl hKglob (hKnc i) (fun i=>(hFE i).trans hEglob) (fun i=>(hFgeo i).2.2.2.1)
      hAttach hFD (hOtherK i) (hOtherS i)).1
  have I'(i:Fin (d-1)):PhysicalFanInterval hd c E M (inside hd c (tip i) (l i) (r i)) (φ:=ψ) Ref (tip i):=by
    rw [hE]
    simpa only [inside,cut,K,Q,f] using I i
  let G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) Ref:=
    ⟨hE,l,r,hTipInj,hTipK,hSF,hUDis,I',D,hD,hExcl⟩
  have hEcl(i:Fin (d-1)):E∩closure (inside hd c (tip i) (l i) (r i))⊆K∪F i:=by
    have hL:Tendsto (fun t=>physicalStrip hd c (t,l i)) (𝓝[>] 0) (𝓝 (tip i)):=by simp only [physicalStrip_eq_angle_ray];exact hSl i
    have hR:Tendsto (fun t=>physicalStrip hd c (t,r i)) (𝓝[>] 0) (𝓝 (tip i)):=by simp only [physicalStrip_eq_angle_ray];exact hSr i
    have h:= (actual_fan_side_excludes_other_fans hd hc.1 (hSpos i) (hSshort i) hL hR
      (i:=i) rfl hKglob (hKnc i) (fun i=>(hFE i).trans hEglob) (fun i=>(hFgeo i).2.2.2.1)
      hAttach hFD (hOtherK i) (hOtherS i)).2
    intro z hz
    exact h ⟨hz.2,hE ▸ hz.1⟩
  exact ⟨e,⟨{
    geom := G
    Kcompact := hKc
    Kconnected := hKconn
    Kfull := hKf
    Knontrivial := hKnon
    Kfilled := hKglob
    Ecompact := hEc
    Econnected := hEconn
    Efull := hEf
    Enontrivial := hEnon
    Efilled := hEglob
    Fcompact := fun i=>(hFgeo i).2.2.1
    Fconnected := fun i=>(hFgeo i).2.2.2.1
    Ffull := fun i=>(hFgeo i).2.2.2.2.1
    Fnontrivial := fun i=>(hFgeo i).2.2.2.2.2
    attach := hAttach
    disjointFans := hFD
    Fsubset := hFE
    Ksubset := hKE
    tipNoncut := hKnc
    tipMark := hTipM
    tipImage := fun i=>mem_image_of_mem _ (hTipK i)
    verticalTipFree := hηp
    verticalAvoid := hηF
    lLt := hSpos
    rShort := hSshort
    lLand := fun i=>by
      change Tendsto (fun t=>physicalStrip hd c (t,l i)) (𝓝[>] 0) (𝓝 (tip i))
      simp only [physicalStrip_eq_angle_ray]
      exact hSl i
    rLand := fun i=>by
      change Tendsto (fun t=>physicalStrip hd c (t,r i)) (𝓝[>] 0) (𝓝 (tip i))
      simp only [physicalStrip_eq_angle_ray]
      exact hSr i
    islandClosure := hEcl}⟩⟩

end GeneralMultibrot.ActualALRelativeFanCertifiedMark
