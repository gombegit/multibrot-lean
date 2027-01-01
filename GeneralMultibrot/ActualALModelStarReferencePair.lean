/- S5 the actual selected H1 model proper path through one true
Phase A star specifies the same pair of global end lines as the
actual sector samples. Both model reference tails enter the
unique physical host sector, and the genuine cutcell lower band
pins their exact real deck. Source-only. -/
module
public import GeneralMultibrot.ActualALLinkedReferenceArcEquiv

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseARingCutCompatibility GeneralMultibrot.ActualPhaseACutCellLowerTail
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.SatelliteTwoCoords (chi)
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualPhaseANestedRefinement (CellSystem)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

/-- A completed actual proper model arc in a specified genuine
star, with both literal physical flower endpoints. NO width or
global invariant membership requirement (in particular the
rotated class can be very narrow). -/
def ActualS5ModelStarRep {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}(Lnew:LittleReturn d c (p*q))
    (St:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    (x:↥X){P:Fin p→ℂ→ℂ}{h:Fin p→ℝ}(a:Arc P h):Prop:=
  ∃α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,∃ξ:C(I,ℂ),
    ξ 0∈actualFlower Lnew a.e∧ξ 1∈actualFlower Lnew a.f∧
    (∀r∈Ioo (0:I) 1,ξ r∈actualStarDisk St B x)∧
    (∀r∈Ioo (0:I) 1,P a.e (α.path r)=ξ r)

/-- The actual model H1 reference and actual four-mark construction
share exactly the same selected pair of lifted model end lines.
The phase-specific ordinary covers are the supplied genuine marked
system, not an independent model chart. -/
theorem actual_AL_model_star_reference_pair_eqv {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H₀:ℝ}(hH:0<H₀){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H₀ Lold X)
    (N:CellSystem hd c H₀ Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H₀ (St.sample i)) (actualFlower Lnew i) H₀)
    {P θ:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (H:Sys (flowerComplement Lnew H₀) (fun i:Fin p=>𝓝ˢ (actualFlower Lnew i)) P h)
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew H₀) (𝓝ˢ (actualFlower Lnew i)) (θ i) (P i) (h i))
    (x:↥X){ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1) x.1)
    (base:Fin p)(L:ℂ→ℂ)(hLc:ContinuousOn L disk)(hLm:MapsTo L disk (S (h base)))
    (hLz:∀z∈connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1,P base (L (ψ z))=z)
    (a:Arc P h)(hef:a.e≠a.f)
    (j₀:Fin (B a.e).m)(j₁:Fin (B a.f).m)
    (hHost₀:((B a.e).b j₀:ℂ)=x.1)(hHost₁:((B a.f).b j₁:ℂ)=x.1)
    {T₀ R₀ T₁ R₁:ℂ→ℂ}(W₀:Lift (P a.e) (P base) (h a.e) (h base) T₀ R₀)
    (W₁:Lift (P a.f) (P base) (h a.f) (h base) T₁ R₁)
    (v₀ v₁ s₀ s₁:ℝ)(hs₀:s₀∈Ioo ((B a.e).r j₀) ((B a.e).r (j₀.val+1)))
    (hs₁:s₁∈Ioo ((B a.f).r j₁) ((B a.f).r (j₁.val+1)))
    {z₀ z₁:ℂ}(hJ₀:Tendsto (ψ∘(B a.e).R)
      (𝓝[cutSector (B a.e).h ((B a.e).r j₀) ((B a.e).r (j₀.val+1))] ((s₀:ℂ)*Complex.I)) (𝓝 z₀))
    (hJ₁:Tendsto (ψ∘(B a.f).R)
      (𝓝[cutSector (B a.f).h ((B a.f).r j₁) ((B a.f).r (j₁.val+1))] ((s₁:ℂ)*Complex.I)) (𝓝 z₁))
    (hMark₀:Tendsto (chi∘se (h base) ∘ L) (𝓝[disk] z₀) (𝓝 (chi (hpEndMark H W₀ v₀:ℂ))))
    (hMark₁:Tendsto (chi∘se (h base) ∘ L) (𝓝[disk] z₁) (𝓝 (chi (hpEndMark H W₁ v₁:ℂ))))
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)(ξ:C(I,ℂ))
    (h0:ξ 0∈actualFlower Lnew a.e)(h1:ξ 1∈actualFlower Lnew a.f)
    (hStar:∀r∈Ioo (0:I) 1,ξ r∈actualStarDisk St B x)
    (hTrace:∀r∈Ioo (0:I) 1,P a.e (α.path r)=ξ r):
    a.Eqv (global_pair_arc H W₀ W₁ hef):=by
  classical
  let Δ:=connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1
  obtain ⟨_,_,hDisk,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G St N hSub B
  have hΔ:actualStarDisk St B x=Δ:=(hDisk x).1
  have hξ:∀r∈Ioo (0:I) 1,ξ r∈Δ:=fun r hr=>hΔ ▸ hStar r hr
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G St N hSub
  have hKΩ(k:Fin p):actualFlower Lnew k⊆cell d hd c X H₀ (St.sample k):=(hGeo k).2.2.2.2.2.2
  have hΩo(k:Fin p):IsOpen (cell d hd c X H₀ (St.sample k)):=(St.jordan k).isOpen
  have hSec(k:Fin p)(j:Fin (B k).m)(hj:((B k).b j:ℂ)=x.1):(B k).sector j⊆Δ:=by
    rw [←hΔ]
    exact fun z hz=>Or.inr (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,hz⟩⟩⟩)
  have hUnique(k:Fin p)(j:Fin (B k).m)(hj:((B k).b j:ℂ)=x.1):
      Δ∩cell d hd c X H₀ (St.sample k)⊆(B k).sector j:=by
    intro z hz
    obtain ⟨s,hs,hz'⟩:=actual_star_point_host_sector St B (hΔ.symm ▸ hz.1) hz.2
    have he:s=j:=(B k).b.injective (Subtype.ext (hs.trans hj.symm))
    exact he ▸ hz'
  have hBand(k:Fin p):∃E:EndTransport (fun z=>(B k).R (-Complex.I*z)) (P k) id (B k).h (h k),∃r τ:ℝ,
      r<(B k).h∧0<τ∧S τ⊆E.T '' S r:=by
    obtain ⟨E,r,τ,_,hr,hτ,_,_,hB⟩:=actual_cutcell_global_lower_band (B k) (hΩo k)
      (hGeo k).1.isClosed (A k) (actual_state_ring_cut_compatibility hd hq hc hy hH Lold Lnew O G St N hSub B k).1
    exact ⟨E,r,τ,hr,hτ,hB⟩
  obtain ⟨E₀,r₀,τ₀,hr₀,hτ₀,hB₀⟩:=hBand a.e
  obtain ⟨E₁,r₁,τ₁,hr₁,hτ₁,hB₁⟩:=hBand a.f
  obtain ⟨n₀,hD₀⟩:=actual_AL_star_sample_sector_deck (B a.e) j₀ H a.e base hψ.differentiableOn.continuousOn hψ.mapsTo
    hLc hLm hLz (hSec _ _ hHost₀) W₀ v₀ E₀ hs₀ hJ₀ hMark₀
  obtain ⟨n₁,hD₁⟩:=actual_AL_star_sample_sector_deck (B a.f) j₁ H a.f base hψ.differentiableOn.continuousOn hψ.mapsTo
    hLc hLm hLz (hSec _ _ hHost₁) W₁ v₁ E₁ hs₁ hJ₁ hMark₁
  have hNear:∀ε>0,∃r∈Ioo (0:I) 1,ξ r∈(B a.e).sector j₀∧(α.path r).im<ε:=by
    intro ε hε
    have hN₀:ξ⁻¹'cell d hd c X H₀ (St.sample a.e)∈𝓝 (0:I):=
      ξ.continuous.continuousAt ((hΩo a.e).mem_nhds (hKΩ a.e h0))
    have hN₁:{r:I|(α.path r).im<ε}∈𝓝 (0:I):=
      (isOpen_lt (continuous_im.comp α.path.continuous) continuous_const).mem_nhds (by change (α.path 0).im<ε; rw [α.start.2];exact hε)
    have hCl:(0:I)∈closure (Ioo (0:I) 1):=by rw [closure_Ioo (by norm_num:(0:I)≠1)];simp
    obtain ⟨u,hu,huI⟩:=mem_closure_iff_nhds.mp hCl _ (inter_mem hN₀ hN₁)
    exact ⟨u,huI,hUnique _ _ hHost₀ ⟨hξ u huI,hu.1⟩,hu.2⟩
  let η:=a.T∘α.path
  have hEnd:∀ε>0,∃r∈Ioo (0:I) 1,ξ r∈(B a.f).sector j₁∧(η r).im<ε:=by
    intro ε hε
    let δ:Path (ξ 0) (ξ 1):=⟨ξ,rfl,rfl⟩
    have hPhysT:=δ.continuous_extend.continuousAt.tendsto (x:=(1:ℝ))
    rw [Path.extend_one] at hPhysT
    have hΩ:∀ᶠ t:ℝ in 𝓝[<] 1,δ.extend t∈cell d hd c X H₀ (St.sample a.f):=
      (hPhysT.mono_left nhdsWithin_le_nhds).eventually ((hΩo a.f).mem_nhds (hKΩ a.f h1))
    obtain ⟨s,hs⟩:=a.up H α.finish.1
    have hTop:α.path 1=((α.path 1).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [α.finish.2]
    rw [←hTop] at hs
    have hsLim:=((hs.comp (actual_AL_terminal_strip_limit α)).mono_right nhdsWithin_le_nhds)
    have hLow:∀ᶠ t:ℝ in 𝓝[<] 1,(a.T ((actualProperPath α).extend t)).im<ε:=
      ((continuous_im.tendsto _).comp hsLim).eventually (Iio_mem_nhds (by simpa using hε))
    obtain ⟨t,ht,hΩt,hLowt⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).and (hΩ.and hLow)).exists
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at hΩt hLowt
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,ht,hUnique _ _ hHost₁ ⟨hξ _ ht,hΩt⟩,hLowt⟩
  obtain ⟨n,hn⟩:=actual_AL_star_reference_from_sector_pin (B a.e) j₀ H a.e base W₀
    hψ.differentiableOn.continuousOn hψ.mapsTo hLc hLm hLz E₀ hr₀ hτ₀ hB₀ n₀ hD₀ ξ hξ
    α.path.continuous.continuousOn α.interior hTrace hNear
  obtain ⟨m,hm⟩:=actual_AL_star_reference_from_sector_pin (B a.f) j₁ H a.f base W₁
    hψ.differentiableOn.continuousOn hψ.mapsTo hLc hLm hLz E₁ hr₁ hτ₁ hB₁ n₁ hD₁ ξ hξ
    (a.L.d.continuousOn.comp α.path.continuous.continuousOn α.interior) (a.L.m.comp α.interior)
    (fun r hr=>(a.L.c _ (α.interior r hr)).trans (hTrace r hr)) hEnd
  exact actual_AL_star_pair_eqv_from_pins H a W₀ W₁ hef α n m (fun r hr=>(hn r hr).symm.trans (hm r hr))

end GeneralMultibrot.ActualALMeasuredSelection
