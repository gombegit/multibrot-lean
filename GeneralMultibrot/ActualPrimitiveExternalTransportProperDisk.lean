/- Actual transported source disk remains a proper return even if
the varying input filled set is disconnected. Boundary values are
the literal outer target boundary. Fiber census near the boundary
is preserved by the actual physical interpolation, not assumed.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology TauCeti
namespace GeneralMultibrot.ActualPrimitiveExternalTransportProperDisk
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- A continuous map on a compact closed source disk with open
interior image and boundary in the actual full regular target's
frontier has exactly that target as image, and compact preimages
of arbitrary compact subsets of the target. -/
theorem actual_proper_disk_from_boundary {U V:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hUn:U.Nonempty)
    (hVo:IsOpen V)(hVc:IsCompact (closure V))(hVconn:IsPreconnected V)
    (hVreg:interior (closure V)=V)(hVfull:IsPreconnected (closure V)ᶜ)
    {f:ℂ→ℂ}(hf:ContinuousOn f (closure U))(hFo:IsOpen (f '' U))
    (hFr:MapsTo f (frontier U) (frontier V)):
    f '' U=V ∧ ∀C:Set ℂ,IsCompact C→C⊆V→IsCompact (U∩f⁻¹'C):=by
  have hICl:closure (f '' U)⊆f '' closure U:=closure_minimal
    (image_mono subset_closure) (hUc.image_of_continuousOn hf).isClosed
  have hIFr:frontier (f '' U)⊆frontier V:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hICl hw.1
    have hzU:z∉U:=fun he=>hw.2 (hFo.interior_eq.symm ▸ mem_image_of_mem f he)
    exact hFr ⟨hz,by rw[hU.interior_eq];exact hzU⟩
  have hIbd:IsBounded (f '' U):=
    (hUc.image_of_continuousOn hf).isBounded.subset (image_mono subset_closure)
  have hVhu:filledHull (closure V)=closure V:=filledHull_eq_self hVfull
    (fun h=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hVc.isBounded.union h))
  have hSubC:f '' U⊆closure V:=by
    have he:=subset_filledHull_of_frontier_subset hIbd (hIFr.trans frontier_subset_closure)
    rwa[hVhu] at he
  have hSub:f '' U⊆V:=by
    rw[←hVreg,←hFo.interior_eq]
    exact interior_mono hSubC
  obtain ⟨z,hz⟩:=hUn
  have hVSub:V⊆f '' U:=by
    apply hVconn.subset_of_closure_inter_subset hFo
      ⟨f z,hSub (mem_image_of_mem _ hz),mem_image_of_mem _ hz⟩
    intro w hw
    by_contra hn
    have hW: w∈frontier (f '' U):=⟨hw.1,by rw[hFo.interior_eq];exact hn⟩
    exact (hIFr hW).2 (hVo.interior_eq.symm ▸ hw.2)
  refine ⟨subset_antisymm hSub hVSub,?_⟩
  intro C hC hCV
  letI:CompactSpace (closure U):=isCompact_iff_compactSpace.1 hUc
  let C₀: Set (closure U):={z|f z∈C}
  have hC₀:IsCompact C₀:=(hC.isClosed.preimage hf.restrict).isCompact
  have he:U∩f⁻¹'C=Subtype.val '' C₀:=by
    ext z
    constructor
    · intro hz;exact ⟨⟨z,subset_closure hz.1⟩,hz.2,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,hw⟩
      by_contra hn
      have hfr:(w:ℂ)∈frontier U:=⟨w.2,by rw[hU.interior_eq];exact hn⟩
      exact (hFr hfr).2 (hVo.interior_eq.symm ▸ hCV hw)
  rw[he]
  exact hC₀.image continuous_subtype_val

/-- The actual transported source has boundary values in the SAME
target as before, and hence a proper return independent of
connectedness of the new filled set. -/
theorem actual_transported_proper_disk {U V:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hUn:U.Nonempty)
    (hVo:IsOpen V)(hVc:IsCompact (closure V))(hVconn:IsPreconnected V)
    (hVreg:interior (closure V)=V)(hVfull:IsPreconnected (closure V)ᶜ)
    (Φ:ℂ≃ₜℂ){g f:ℂ→ℂ}
    (hf:ContinuousOn f (closure (Φ '' U)))(hFo:IsOpen (f '' (Φ '' U)))
    (hBase:MapsTo g (frontier U) (frontier V))
    (hMatch:∀z∈frontier U,f (Φ z)=g z):
    f '' (Φ '' U)=V ∧
      ∀C:Set ℂ,IsCompact C→C⊆V→IsCompact ((Φ '' U)∩f⁻¹'C):=by
  have hΦo:IsOpen (Φ '' U):=Φ.isOpenMap _ hU
  have hΦc:IsCompact (closure (Φ '' U)):=by
    rw[←Φ.image_closure];exact hUc.image Φ.continuous
  have hΦn:(Φ '' U).Nonempty:=hUn.image _
  have hΦFr:MapsTo f (frontier (Φ '' U)) (frontier V):=by
    rw[←Φ.image_frontier]
    rintro _ ⟨z,hz,rfl⟩
    rw[hMatch z hz];exact hBase hz
  exact actual_proper_disk_from_boundary hΦo hΦc hΦn hVo hVc hVconn hVreg hVfull hf hFo hΦFr

/-- Near the actual target boundary all fibers lie in the matched
source collar. Both unmatched compact interior images are omitted,
and the actual transport then gives exact fiber count. -/
theorem actual_transported_boundary_fiber_count
    {U O V:Set ℂ}(hU:IsOpen U)(hUc:IsCompact (closure U))(hO:IsOpen O)
    (hFr:frontier U⊆O)(hVo:IsOpen V)
    (Φ:ℂ≃ₜℂ){g f:ℂ→ℂ}
    (hg:ContinuousOn g (closure U))(hf:ContinuousOn f (closure (Φ '' U)))
    (hG:MapsTo g U V)(hF:MapsTo f (Φ '' U) V)
    (hMatch:∀z∈U∩O,f (Φ z)=g z):
    ∃B:Set ℂ,IsCompact B∧B⊆V∧
      ∀y∈V\B,( (Φ '' U)∩f⁻¹'({y}:Set ℂ)).ncard=
        (U∩g⁻¹'({y}:Set ℂ)).ncard:=by
  let C:=closure U\O
  have hC:IsCompact C:=hUc.diff hO
  have hCU:C⊆U:=by
    intro z hz
    by_contra hn
    exact hz.2 (hFr ⟨hz.1,by rw[hU.interior_eq];exact hn⟩)
  let B:=g '' C ∪ f '' (Φ '' C)
  have hB:IsCompact B:=(hC.image_of_continuousOn (hg.mono (hCU.trans subset_closure))).union
    ((hC.image Φ.continuous).image_of_continuousOn (hf.mono ((image_mono hCU).trans subset_closure)))
  have hBV:B⊆V:=union_subset ((image_mono hCU).trans hG.image_subset)
    ((image_mono (image_mono hCU)).trans hF.image_subset)
  refine ⟨B,hB,hBV,?_⟩
  intro y hy
  let X:=U∩g⁻¹'({y}:Set ℂ)
  let Y:=(Φ '' U)∩f⁻¹'({y}:Set ℂ)
  have hX:∀z∈X,z∈O:=by
    intro z hz
    by_contra hn
    exact hy.2 (Or.inl ⟨z,⟨subset_closure hz.1,hn⟩,hz.2⟩)
  have hY:∀z∈U,Φ z∈Y→z∈O:=by
    intro z hz hzy
    by_contra hn
    exact hy.2 (Or.inr ⟨Φ z,⟨z,⟨subset_closure hz,hn⟩,rfl⟩,hzy.2⟩)
  have he:Y=Φ '' X:=by
    ext w
    constructor
    · intro hw
      obtain ⟨z,hz,rfl⟩:=hw.1
      have ho:=hY z hz hw
      exact ⟨z,⟨hz,(hMatch z ⟨hz,ho⟩).symm.trans (show f (Φ z) = y from hw.2)⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨mem_image_of_mem _ hz.1,(hMatch z ⟨hz.1,hX z hz⟩).trans (show g z = y from hz.2)⟩
  change Y.ncard=X.ncard
  rw[he,ncard_image_of_injective _ Φ.injective]

end GeneralMultibrot.ActualPrimitiveExternalTransportProperDisk
