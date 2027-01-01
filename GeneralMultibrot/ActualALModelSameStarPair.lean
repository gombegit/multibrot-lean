/- Two actual proper model horizontal classes on the SAME old star
and SAME ordered host pair are the same whole class. No need for
four alternating sides: use one true normalized star lift and the
two unique actual attached lower sectors, both exact global decks.
Source-only. -/
module
public import GeneralMultibrot.ActualALModelStarReferencePair
public import GeneralMultibrot.ActualStarGlobalCoverMark

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.ActualPhaseAStarIdealArcs
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.SatelliteTwoCoords (chi)
open GeneralMultibrot.ActualStarFourGlobalWidths
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.ActualStarGlobalCoverMark
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

/-- Same physical star, same ordered host pair, same chosen true
model Sys: exact whole Arc.Eqv, including both integer decks.
There is no arbitrary wide/positive measured label assumption. -/
theorem actual_AL_model_same_star_pair_eqv {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H₀:ℝ}(hH:0<H₀){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H₀ Lold X)
    (N:CellSystem hd c H₀ Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H₀ (St.sample i)) (actualFlower Lnew i) H₀)
    {P θ φ:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (Hm:Sys (flowerComplement Lnew H₀) (fun i:Fin p=>𝓝ˢ (actualFlower Lnew i)) P h)
    (Ext:∀i:Fin p,ExteriorPair (actualFlower Lnew i) (φ i) (θ i))
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew H₀) (𝓝ˢ (actualFlower Lnew i)) (θ i) (P i) (h i))
    (R:∀i:Fin p,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (base:Fin p)(x:↥X)(a b:Arc P h)(hef:a.e≠a.f)(he:b.e=a.e)(hf:b.f=a.f)
    (j₀:Fin (B a.e).m)(j₁:Fin (B a.f).m)
    (h₀:((B a.e).b j₀:ℂ)=x.1)(h₁:((B a.f).b j₁:ℂ)=x.1)
    (hA:ActualS5ModelStarRep Lnew St B x a)
    (hB:ActualS5ModelStarRep Lnew St B x b):
    a.Eqv b:=by
  classical
  let Δ:=connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1
  obtain ⟨ψ,J,hψ,hJ,_⟩:=actual_state_star_ideal_arcs hd hq hc hy hH Lold Lnew O G St N hSub B x
  obtain ⟨hObs,_,_,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G St N hSub B
  have hΔo:IsOpen Δ:=hObs.isOpen_compl.connectedComponentIn
  have hΔY:Δ⊆flowerComplement Lnew H₀:=star_disk_in_flowerComplement St B x
  let o₀:{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}:=⟨⟨a.e,j₀⟩,h₀⟩
  let o₁:{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}:=⟨⟨a.f,j₁⟩,h₁⟩
  let s₀:ℝ:=((B a.e).r j₀+(B a.e).r (j₀.val+1))/2
  let s₁:ℝ:=((B a.f).r j₁+(B a.f).r (j₁.val+1))/2
  have hs₀:s₀∈Ioo ((B a.e).r j₀) ((B a.e).r (j₀.val+1)):=by
    have hh:=(B a.e).inc _ j₀.isLt
    exact ⟨by dsimp [s₀];linarith,by dsimp [s₀];linarith⟩
  have hs₁:s₁∈Ioo ((B a.f).r j₁) ((B a.f).r (j₁.val+1)):=by
    have hh:=(B a.f).inc _ j₁.isLt
    exact ⟨by dsimp [s₁];linarith,by dsimp [s₁];linarith⟩
  have hJ₀:Tendsto (ψ∘(B a.e).R)
      (𝓝[cutSector (B a.e).h ((B a.e).r j₀) ((B a.e).r (j₀.val+1))] ((s₀:ℂ)*Complex.I)) (𝓝 (J o₀ s₀)):=
    ((hJ o₀).2.2.1 s₀ hs₀).2
  have hJ₁:Tendsto (ψ∘(B a.f).R)
      (𝓝[cutSector (B a.f).h ((B a.f).r j₁) ((B a.f).r (j₁.val+1))] ((s₁:ℂ)*Complex.I)) (𝓝 (J o₁ s₁)):=
    ((hJ o₁).2.2.1 s₁ hs₁).2
  obtain ⟨M₀,hM₀⟩:=actual_state_selected_attached_side hd hq hc hy hH Lold Lnew O G St N hSub B x hψ
    o₀ (Ext a.e) (R a.e) hs₀ hJ₀
  obtain ⟨M₁,hM₁⟩:=actual_state_selected_attached_side hd hq hc hy hH Lold Lnew O G St N hSub B x hψ
    o₁ (Ext a.f) (R a.f) hs₁ hJ₁
  obtain ⟨L,hLd,hLm,hLz,_,_,_⟩:=actual_star_global_cover_embedding Hm base hΔo hΔY hψ
  obtain ⟨T₀,R₀,W₀,v₀,hLim₀⟩:=actual_star_sector_global_mark Hm base a.e hψ hLd hLm hLz
    M₀.exterior M₀.missed M₀.reflected M₀.ann M₀.low M₀.inside M₀.side M₀.germ
  obtain ⟨T₁,R₁,W₁,v₁,hLim₁⟩:=actual_star_sector_global_mark Hm base a.f hψ hLd hLm hLz
    M₁.exterior M₁.missed M₁.reflected M₁.ann M₁.low M₁.inside M₁.side M₁.germ
  have hLim₀':Tendsto (chi∘se (h base) ∘ L) (𝓝[disk] (J o₀ s₀))
      (𝓝 (chi ((hpEndMark Hm W₀ v₀:ℝ):ℂ))) :=by
    rw [←hM₀]
    exact hLim₀
  have hLim₁':Tendsto (chi∘se (h base) ∘ L) (𝓝[disk] (J o₁ s₁))
      (𝓝 (chi ((hpEndMark Hm W₁ v₁:ℝ):ℂ))) :=by
    rw [←hM₁]
    exact hLim₁
  obtain ⟨α,ξ,hξ₀,hξ₁,hξ,hTrace⟩:=hA
  have hEqA:a.Eqv (global_pair_arc Hm W₀ W₁ hef):=
    actual_AL_model_star_reference_pair_eqv hd hq hc hy hH Lold Lnew O G St N hSub B Hm A x hψ
      base L hLd.continuousOn hLm hLz a hef j₀ j₁ h₀ h₁ W₀ W₁ v₀ v₁ s₀ s₁ hs₀ hs₁
      hJ₀ hJ₁ hLim₀' hLim₁' α ξ hξ₀ hξ₁ hξ hTrace
  rcases b with ⟨be,bf,T,R',L',N'⟩
  change be=a.e at he
  change bf=a.f at hf
  subst be
  subst bf
  let b:Arc P h:=⟨a.e,a.f,T,R',L',N'⟩
  obtain ⟨β,η,hη₀,hη₁,hη,hTrace'⟩:ActualS5ModelStarRep Lnew St B x b:=hB
  have hEqB:b.Eqv (global_pair_arc Hm W₀ W₁ hef):=
    actual_AL_model_star_reference_pair_eqv hd hq hc hy hH Lold Lnew O G St N hSub B Hm A x hψ
      base L hLd.continuousOn hLm hLz b hef j₀ j₁ h₀ h₁ W₀ W₁ v₀ v₁ s₀ s₁ hs₀ hs₁
      hJ₀ hJ₁ hLim₀' hLim₁' β η hη₀ hη₁ hη hTrace'
  exact hEqA.trans hEqB.symm

end GeneralMultibrot.ActualALMeasuredSelection
