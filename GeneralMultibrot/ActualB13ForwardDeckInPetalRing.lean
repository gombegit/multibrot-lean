/- Absolute-phase forward deck endpoints lie in ONE selected
true lifted petal ring. The physical component is fixed by an
actual inverse collar, the normalized chart pinned by local
regularity. The conclusion is membership in the same lifted
component, not merely equality of physical projections.
Reconstructed unverified physical adapter. -/
module
public import GeneralMultibrot.ActualB13BasedPetalSmallDeckPath
public import GeneralMultibrot.ActualB13LocalProjectedInverseGerm
public import GeneralMultibrot.ActualB13AuxiliaryAccessAlongPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_forward_deck_in_same_petal_ring
    {Y₀ Q₀ K₀ Yᵢ Qᵢ Kᵢ:Set ℂ}{p₀ P₀ pᵢ Pᵢ:ℂ→ℂ}{h₀ hᵢ:ℝ}
    (M₀:BasedPetalMark Y₀ Q₀ K₀ p₀ P₀ h₀)
    (Mᵢ:BasedPetalMark Yᵢ Qᵢ Kᵢ pᵢ Pᵢ hᵢ)
    (hp₀:Univ Y₀ p₀)(hpᵢ:Univ Yᵢ pᵢ)
    (hY₀:Y₀⊆𝔻)(hYᵢ:Yᵢ⊆𝔻)
    {b₀ bᵢ J s g:ℂ→ℂ}{V W T₀ Tᵢ:Set ℂ}{aᵢ:ℂ}
    (hb₀:ContinuousOn b₀ 𝔻)(hbᵢ:DifferentiableOn ℂ bᵢ 𝔻)
    (hbᵢreg:∀z∈𝔻,deriv bᵢ z≠0)
    (hJc:ContinuousOn J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hBack:∀z∈𝔻,s (bᵢ (pᵢ (J z)))=b₀ (p₀ z))
    (hV:MapsTo b₀ (M₀.W\K₀) (V\T₀))
    (hW:W=connectedComponentIn (s ⁻¹'V) aᵢ)
    (hWT:Tᵢ⊆W)(hT:MapsTo s Tᵢ T₀)
    (hgc:ContinuousOn g W)(hgm:MapsTo g W 𝔻)(hgi:InjOn g W)
    (hgP:∀z∈W,bᵢ (g z)=z)
    (hgW:g ''W=Mᵢ.W)(hgT:g ''Tᵢ=Kᵢ)
    (haᵢ:bᵢ (pᵢ 0)=aᵢ)(hga:g aᵢ=pᵢ 0)
    (L:ActualLiftedEnd p₀ P₀ h₀){k:ℤ}
    (hLine:∀z∈S h₀,L.T' z=M₀.L.T' (z+k)):
    ∀j:ℤ,J (L.T' (L.T 0+j))∈(Mᵢ.L.T'∘Mᵢ.R.T) '' S Mᵢ.A.h:=by
  intro j
  obtain ⟨γ,hγc,hγm,hγ0,hγ1,hγP,_⟩:=actual_small_petal_deck_path M₀ L hLine j
  let I:=Icc (0:ℝ) 1
  let η:=J∘γ
  let P:=pᵢ∘η
  let u:=bᵢ∘P
  let l:=Mᵢ.L.T'∘Mᵢ.R.T
  have hηc:ContinuousOn η I:=hJc.comp hγc hγm
  have hηm:MapsTo η I 𝔻:=hJm.comp hγm
  have hPc:ContinuousOn P I:=hpᵢ.diff.continuousOn.comp hηc hηm
  have hPm:MapsTo P I 𝔻:=fun t ht=>hYᵢ (hpᵢ.maps (hηm ht))
  have huc:ContinuousOn u I:=hbᵢ.continuousOn.comp hPc hPm
  have hu0:u 0=aᵢ:=by dsimp[u,P,η];rw[hγ0,hJ0,haᵢ]
  have huV:∀t∈I,s (u t)∈V\T₀:=fun t ht=>by
    change s (bᵢ (pᵢ (J (γ t))))∈V\T₀
    rw[hBack _ (hγm ht)]
    exact hV (hγP t ht)
  have huW:MapsTo u I W:=by
    have hUconn:IsPreconnected (u ''I):=isPreconnected_Icc.image _ huc
    have huA:aᵢ∈u ''I:=⟨0,⟨le_rfl,zero_le_one⟩,hu0⟩
    have hsub:u ''I⊆s⁻¹'V:=by rintro _ ⟨t,ht,rfl⟩;exact (huV _ ht).1
    rw[hW]
    intro t ht
    exact hUconn.subset_connectedComponentIn huA hsub (mem_image_of_mem u ht)
  have huT:∀t∈I,u t∉Tᵢ:=fun t ht hz=>(huV t ht).2 (hT hz)
  have hPin:P 0=(g∘u) 0:=by dsimp[P,η];rw[hγ0,hJ0,hu0,hga]
  have hNorm:EqOn P (g∘u) I:=by
    refine local_lift_eq (q:=bᵢ) isPreconnected_Icc hPc (hgc.comp huc huW) ?_ ?_ ⟨le_rfl,zero_le_one⟩ hPin
    · intro t ht
      have hx:=hPm ht
      have hStrict:HasStrictDerivAt bᵢ (deriv bᵢ (P t)) (P t):=
        (hbᵢ.analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
      have hInv:=hStrict.hasStrictFDerivAt_equiv (hbᵢreg _ hx)
      exact ⟨_,(hInv.toOpenPartialHomeomorph _).open_source,hInv.mem_toOpenPartialHomeomorph_source,
        (hInv.toOpenPartialHomeomorph _).injOn⟩
    · intro t ht
      change u t=bᵢ (g (u t))
      exact (hgP _ (huW ht)).symm
  have hPfree:∀t∈I,P t∈Mᵢ.W\Kᵢ:=by
    intro t ht
    rw[hNorm ht]
    refine ⟨hgW ▸ mem_image_of_mem _ (huW ht),?_⟩
    intro h
    obtain ⟨x,hx,he⟩:=hgT.symm ▸ h
    exact huT t ht (hgi (hWT hx) (huW ht) he ▸ hx)
  obtain ⟨hld,hlm,hli,hlP,hl0,_⟩:=actual_based_petal_ring_lift_injective Mᵢ
  have hη0:η 0=l Mᵢ.a:=by dsimp[η];rw [hγ0,hJ0]; exact hl0.symm
  have hLift:=actual_same_outer_lift_along_path hpᵢ Mᵢ.A Mᵢ.free hld hlm hlP
    isPreconnected_Icc hηc hηm hPfree (show (0:ℝ)∈I from ⟨le_rfl,zero_le_one⟩) Mᵢ.ma hη0
  have H:=hLift (show (1:ℝ)∈I from ⟨zero_le_one,le_rfl⟩)
  change J (γ 1)∈l '' S Mᵢ.A.h at H
  simpa only[hγ1,l] using H

end GeneralMultibrot.ActualNormalizedFilledEnd
