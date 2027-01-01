/- Actual old target H1 canonical references for the SAME
original rectangle have a common section on the same actual
embedded star. Both genuine complete host collars are used to
eliminate the deck integer; the section and both host rings
are retained for literal β-path assembly. -/
module
public import GeneralMultibrot.ActualDLH4CompleteSelectedBetaReference
public import GeneralMultibrot.ActualDLH4LiftSelectedBetaReference
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
public import GeneralMultibrot.ActualDLH4SelectedEmbeddedHost
public import GeneralMultibrot.ActualDLH4OneTargetStarSection
public import GeneralMultibrot.ActualDLSectorLiftComponent
public import GeneralMultibrot.ActualDLLocalWidthComparison
@[expose] public section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLLocalWidthComparison
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)

local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "B₀" => A.time.A 0
local notation "J" => A.support.J
local notation "P" => M.marked.B.S.P
local notation "h" => M.marked.B.S.h
local notation "HT" => M.marked.B.S.S

theorem actual_H4_actual_common_two_beta_refs_and_host_sections
    (C:∀k:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))
      (actualFlower (M.S (i+1)).P.L k) (lagModelHeight A))
    {k:Fin m}
    (Ref₀ Ref₁:CanonicalStarReference A M R U C₀ C₁ L₀ L₁ Z C a k)
    {u v:ℂ}
    (hu:u∈(B₀).H ''relativeCoarsePhysical A M Ref₀.near)
    (hv:v∈(B₀).H ''relativeCoarsePhysical A M Ref₀.far)
    (Γ₀ Γ₁:Path u (Z.D₀.emb ((J).symm Ref₀.x.val)))
    (Λ₀ Λ₁:Path v (Z.D₀.emb ((J).symm Ref₀.x.val)))
    (hΓ₀:∀t∈Ioo (0:I) 1,Γ₀ t∈
      (Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
        ((M.Z i).cell.sample Ref₀.near)))\((B₀).H ''relativeCoarsePhysical A M Ref₀.near))
    (hΓ₁:∀t∈Ioo (0:I) 1,Γ₁ t∈
      (Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
        ((M.Z i).cell.sample Ref₀.near)))\((B₀).H ''relativeCoarsePhysical A M Ref₀.near))
    (hΛ₀:∀t∈Ioo (0:I) 1,Λ₀ t∈
      (Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
        ((M.Z i).cell.sample Ref₀.far)))\((B₀).H ''relativeCoarsePhysical A M Ref₀.far))
    (hΛ₁:∀t∈Ioo (0:I) 1,Λ₁ t∈
      (Z.D₀.emb ''((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
        ((M.Z i).cell.sample Ref₀.far)))\((B₀).H ''relativeCoarsePhysical A M Ref₀.far)):
    let Δ:=actualStarDisk (M.Z i).cell C Ref₀.x
    let Ω:=Z.D₀.emb '' ((J).symm '' Δ)
    let O₀:=Z.D₀.emb '' ((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
      ((M.Z i).cell.sample Ref₀.near))
    let O₁:=Z.D₀.emb '' ((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
      ((M.Z i).cell.sample Ref₀.far))
    let K₀:=(B₀).H ''relativeCoarsePhysical A M Ref₀.near
    let K₁:=(B₀).H ''relativeCoarsePhysical A M Ref₀.far
    ∃L:ℂ→ℂ,ContinuousOn L Ω∧MapsTo L Ω (S (h (a k).e))∧
      (∀z∈Ω,P (a k).e (L z)=z)∧
      (∀t∈Ioo (0:I) 1,L (Ref₀.ξs t)=Ref₀.ζ.path t)∧
      (∀t∈Ioo (0:I) 1,L (Ref₁.ξs t)=Ref₁.ζ.path t)∧
      ∃B₀':RingCoordinates O₀ K₀,∃B₁':RingCoordinates O₁ K₁,
      ∃T₀:EndTransport B₀'.P (P (a k).e) id B₀'.h (h (a k).e),
      ∃T₁:EndTransport B₁'.P (P (a k).f) id B₁'.h (h (a k).f),
        (∀z∈Ω∩(O₀\K₀),L z∈T₀.T '' S B₀'.h)∧
        (∀z∈Ω∩(O₁\K₁),L z∈((a k).T'∘T₁.T) '' S B₁'.h)∧
      ∃ζ₀ ζ₁:ProperIdealPath (h (a k).e) 0 (h (a k).e) univ (a k).J,
        ζ₀.path (H4half 1)=L (Z.D₀.emb ((J).symm Ref₀.x.val))∧
        ζ₁.path (H4half 1)=L (Z.D₀.emb ((J).symm Ref₀.x.val))∧
        (∀t:I,0<t→P (a k).e (ζ₀.path (H4half t))=Γ₀ t)∧
        (∀t:I,0<t→P (a k).e (ζ₁.path (H4half t))=Γ₁ t)∧
        (∀t:I,0<t→P (a k).e (ζ₀.path (H4farHalf t))=Λ₀ t)∧
        (∀t:I,0<t→P (a k).e (ζ₁.path (H4farHalf t))=Λ₁ t):=by
  classical
  dsimp only
  let Δ:=actualStarDisk (M.Z i).cell C Ref₀.x
  let Ω:=Z.D₀.emb '' ((J).symm '' Δ)
  let Y:=physicalDomain (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k)
  have hX:Ref₁.x=Ref₀.x:=actual_AL_canonical_star_unique A M R U C₀ C₁ L₀ L₁ Z C a Ref₁ Ref₀
  have hΔ:Δ⊆lagModelDisk A 0:=(actual_AL_lag_H1_model_star_in_disk A M C Ref₀.x).2
  obtain ⟨hΩo,hΩs,_,hCenter,_,hΩY,_,_,_,_⟩:=actual_AL_lag_H1_physical_star_chart A M R U C₀ C₁ L₀ L₁ Z
    C Ref₀.x Ref₀.ξm Ref₀.ξs Ref₀.star Ref₀.embed
  have hY:physicalDomain (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k)=
      (B₀).D\(B₀).H ''relativeCoarseUnion A M:=by simp [physicalDomain,relativeCoarseUnion,image_iUnion]
  have hΩY':Ω⊆Y:=hΩY.trans hY.symm.subset
  have hYo:IsOpen Y:=(B₀).Dopen.sdiff
    (isCompact_iUnion (fun k=>(M.marked.coarse.compact k).image (B₀).H.continuous)).isClosed
  have starMem (Ref:CanonicalStarReference A M R U C₀ C₁ L₀ L₁ Z C a k)(he:Ref.x=Ref₀.x):
      ∀t∈Ioo (0:I) 1,Ref.ξs t∈Ω:=by
    intro t ht
    rw [Ref.embed t ht]
    exact mem_image_of_mem _ (mem_image_of_mem _ (by have hRef:=Ref.star t ht; rw [he] at hRef; exact hRef))
  have hStar₀:=starMem Ref₀ rfl
  have hStar₁:=starMem Ref₁ hX
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by
    change (0:ℝ)<1/2 ∧ (1:ℝ)/2<1
    norm_num
  have hAnchor₀:P (a k).e (Ref₀.ζ.path t₀)∈Ω:=(Ref₀.trace t₀ ht₀).symm ▸ hStar₀ t₀ ht₀
  have hAnchor₁:P (a k).e (Ref₁.ζ.path t₀)∈Ω:=(Ref₁.trace t₀ ht₀).symm ▸ hStar₁ t₀ ht₀
  obtain ⟨L,Lc,Lm,Lp,L₀eq,_⟩:=actual_sector_component_lift ((HT).af (a k).e) hYo hΩo hΩs hΩY'
    (Ref₀.ζ.interior t₀ ht₀) hAnchor₀
  obtain ⟨L',L'c,L'm,L'p,L'₀eq,_⟩:=actual_sector_component_lift ((HT).af (a k).e) hYo hΩo hΩs hΩY'
    (Ref₁.ζ.interior t₀ ht₀) hAnchor₁
  have hL₀:∀t∈Ioo (0:I) 1,L (Ref₀.ξs t)=Ref₀.ζ.path t:=((HT).af (a k).e).uniq
    isPreconnected_Ioo (Lc.comp Ref₀.ξs.continuous.continuousOn hStar₀)
    Ref₀.ζ.path.continuous.continuousOn (fun _ ht=>Lm (hStar₀ _ ht))
    (fun t ht=>(Lp _ (hStar₀ t ht)).trans (Ref₀.trace t ht).symm) ht₀
    (by rw [←Ref₀.trace _ ht₀,L₀eq])
  have hL₁:∀t∈Ioo (0:I) 1,L' (Ref₁.ξs t)=Ref₁.ζ.path t:=((HT).af (a k).e).uniq
    isPreconnected_Ioo (L'c.comp Ref₁.ξs.continuous.continuousOn hStar₁)
    Ref₁.ζ.path.continuous.continuousOn (fun _ ht=>L'm (hStar₁ _ ht))
    (fun t ht=>(L'p _ (hStar₁ t ht)).trans (Ref₁.trace t ht).symm) ht₀
    (by rw [←Ref₁.trace _ ht₀,L'₀eq])
  let O₀:=Z.D₀.emb '' ((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
    ((M.Z i).cell.sample Ref₀.near))
  let O₁:=Z.D₀.emb '' ((J).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A)
    ((M.Z i).cell.sample Ref₀.far))
  let K₀:=(B₀).H ''relativeCoarsePhysical A M Ref₀.near
  let K₁:=(B₀).H ''relativeCoarsePhysical A M Ref₀.far
  let W₀:=O₀\K₀
  let W₁:=O₁\K₁
  obtain ⟨hO₀o,_,_,hK₀O,hW₀Y,B₀',RB₀,⟨T₀⟩⟩:=actual_H4_selected_embedded_host A M R U C₀ C₁ L₀ L₁ Z Ref₀.near
  obtain ⟨hO₁o,_,_,hK₁O,hW₁Y,B₁',RB₁,⟨T₁⟩⟩:=actual_H4_selected_embedded_host A M R U C₀ C₁ L₀ L₁ Z Ref₀.far
  have hK₀c:IsCompact K₀:=(M.marked.coarse.compact Ref₀.near).image (B₀).H.continuous
  have hK₁c:IsCompact K₁:=(M.marked.coarse.compact Ref₀.far).image (B₀).H.continuous
  have hW₀o:IsOpen W₀:=hO₀o.sdiff hK₀c.isClosed
  have hW₁o:IsOpen W₁:=hO₁o.sdiff hK₁c.isClosed
  have hW₀Y':W₀⊆Y:=hW₀Y.trans hY.symm.subset
  have hW₁Y':W₁⊆Y:=hW₁Y.trans hY.symm.subset
  have hAvoid₀:Disjoint Ω K₀:=disjoint_left.2 fun z hz hzK=>
    (hΩY' hz).2 (mem_iUnion.2 ⟨Ref₀.near,hzK⟩)
  have hAvoid₁:Disjoint Ω K₁:=disjoint_left.2 fun z hz hzK=>
    (hΩY' hz).2 (mem_iUnion.2 ⟨Ref₀.far,hzK⟩)
  obtain ⟨r₀,hr₀⟩:=Ref₀.host0
  obtain ⟨r₁,hr₁⟩:=Ref₀.host1
  have hC₀':IsPreconnected (Ω∩W₀):=actual_H4_selected_embedded_host_star_connected A M R U C₀ C₁ L₀ L₁ Z
    C Ref₀.x Ref₀.near r₀ hr₀ hΔ hAvoid₀
  have hC₁':IsPreconnected (Ω∩W₁):=actual_H4_selected_embedded_host_star_connected A M R U C₀ C₁ L₀ L₁ Z
    C Ref₀.x Ref₀.far r₁ hr₁ hΔ hAvoid₁
  have hO₀:O₀∈physicalF (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k) (a k).e:=by
    rw [Ref₀.nearEq]
    exact hO₀o.mem_nhdsSet.mpr hK₀O
  have hO₁:O₁∈physicalF (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k) (a k).f:=by
    rw [Ref₀.farEq]
    exact hO₁o.mem_nhdsSet.mpr hK₁O
  have hOW₀:O₀∩Y⊆W₀:=fun z hz=>⟨hz.1,fun hK=>hz.2.2 (mem_iUnion.2 ⟨Ref₀.near,hK⟩)⟩
  have hOW₁:O₁∩Y⊆W₁:=fun z hz=>⟨hz.1,fun hK=>hz.2.2 (mem_iUnion.2 ⟨Ref₀.far,hK⟩)⟩
  let T₀':EndTransport B₀'.P (P (a k).e) id B₀'.h (h (a k).e):=by rw [Ref₀.nearEq];exact T₀
  let T₁':EndTransport B₁'.P (P (a k).f) id B₁'.h (h (a k).f):=by rw [Ref₀.farEq];exact T₁
  obtain ⟨ε,hε,hεlow⟩:=actual_end_transport_uniform_low T₁' (h (a k).f/2) (half_pos ((HT).af (a k).f).h_pos)
  have hLow:∃ε>0,∀z∈S B₁'.h,z.im<ε→T₁'.T z∈S (h (a k).f/2):=
    ⟨ε,hε,fun z hz hzi=>⟨(T₁'.m hz).1,hεlow z hz hzi⟩⟩
  have hp0:(Ω∩W₀).Nonempty:=by
    obtain ⟨τ,hτ,hLow₀⟩:=((HT).af (a k).e).low O₀ hO₀
    obtain ⟨_,_,_,vlo,_⟩:=actual_H4_proper_marked_limits HT (a k) Ref₀.ζ
    have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),((actualProperPath Ref₀.ζ).extend t).im<τ:=
      ((continuous_im.tendsto _).comp (vlo.mono_right nhdsWithin_le_nhds)).eventually (gt_mem_nhds (by simpa using hτ))
    obtain ⟨t,ht,hτ'⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and hEv).exists
    let v:I:=⟨t,ht.1.le,ht.2.le⟩
    have hMem:Ref₀.ξs v∈O₀:=by
      rw [←Ref₀.trace v ht]
      exact hLow₀ _ (Ref₀.ζ.interior v ht) (by rw [Path.extend_apply _ v.2] at hτ'; exact hτ')
    exact ⟨_,hStar₀ v ht,hOW₀ ⟨hMem,hΩY' (hStar₀ v ht)⟩⟩
  have hp1:(Ω∩W₁).Nonempty:=by
    obtain ⟨τ,hτ,hLow₁⟩:=((HT).af (a k).f).low O₁ hO₁
    obtain ⟨v,_,_,_,vhi⟩:=actual_H4_proper_marked_limits HT (a k) Ref₀.ζ
    have hEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),
        ((a k).T ((actualProperPath Ref₀.ζ).extend t)).im<τ:=
      ((continuous_im.tendsto _).comp (vhi.mono_right nhdsWithin_le_nhds)).eventually (gt_mem_nhds (by simpa using hτ))
    obtain ⟨t,ht,hτ'⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).and hEv).exists
    let v:I:=⟨t,ht.1.le,ht.2.le⟩
    have hMem:Ref₀.ξs v∈O₁:=by
      rw [←Ref₀.trace v ht,←(a k).L.c _ (Ref₀.ζ.interior v ht)]
      exact hLow₁ _ ((a k).L.m (Ref₀.ζ.interior v ht)) (by rw [Path.extend_apply _ v.2] at hτ'; exact hτ')
    exact ⟨_,hStar₀ v ht,hOW₁ ⟨hMem,hΩY' (hStar₀ v ht)⟩⟩
  obtain ⟨uₛ,huₛ⟩:=hp0
  obtain ⟨vₛ,hvₛ⟩:=hp1
  have he:=actual_H4_proper_refs_one_star_section HT (a k) hΩs.isPathConnected.isConnected.isPreconnected
    B₀'.chart.af B₁'.chart.af T₀' T₁' hW₀o hW₀Y' hW₁o hW₁Y' hC₀' hC₁'
    hO₀ hOW₀ hO₁ hOW₁ B₀'.fibers B₁'.fibers (hLow)
    Ref₀.ζ Ref₁.ζ Ref₀.ξs Ref₁.ξs hStar₀ hStar₁ Lc Lm Lp L'c L'm L'p hL₀ hL₁ huₛ hvₛ
  have hL₁':∀t∈Ioo (0:I) 1,L (Ref₁.ξs t)=Ref₁.ζ.path t:=
    fun t ht=>(he (hStar₁ t ht)).trans (hL₁ t ht)
  obtain ⟨ζ₀,hPin₀,hNear₀,hFar₀⟩:=actual_H4_complete_selected_beta_reference HT (a k)
    B₀'.chart.af B₁'.chart.af B₀'.exteriorPair B₁'.exteriorPair RB₀ RB₁ hW₀o hW₁o hW₀Y' hW₁Y'
    (fun _ hz=>hz.2) (fun _ hz=>hz.2) hK₀c hK₁c hC₀' hC₁' B₀'.fibers B₁'.fibers T₀' T₁'
    hO₀ hOW₀ hO₁ hOW₁ Ref₀.ζ Ref₀.ξs hStar₀ hΩo Lc Lm Lp hL₀ hu hv hCenter Γ₀ Λ₀ hΓ₀ hΛ₀
  obtain ⟨ζ₁,hPin₁,hNear₁,hFar₁⟩:=actual_H4_complete_selected_beta_reference HT (a k)
    B₀'.chart.af B₁'.chart.af B₀'.exteriorPair B₁'.exteriorPair RB₀ RB₁ hW₀o hW₁o hW₀Y' hW₁Y'
    (fun _ hz=>hz.2) (fun _ hz=>hz.2) hK₀c hK₁c hC₀' hC₁' B₀'.fibers B₁'.fibers T₀' T₁'
    hO₀ hOW₀ hO₁ hOW₁ Ref₁.ζ Ref₁.ξs hStar₁ hΩo Lc Lm Lp hL₁' hu hv hCenter Γ₁ Λ₁ hΓ₁ hΛ₁
  have hNear:∀z∈Ω∩W₀,L z∈T₀'.T '' S B₀'.h:=by
    intro z hz
    obtain ⟨v₀,hv₀,_,_,_,_,hzL,_⟩:=actual_H4_proper_star_corners HT (a k) hW₀o hW₁o hW₀Y' hW₁Y'
      hC₀' hC₁' B₀'.chart.af B₁'.chart.af T₀' T₁' hO₀ hOW₀ hO₁ hOW₁ Ref₀.ζ Ref₀.ξs
      hStar₀ Lc Lm Lp hL₀ hz hvₛ
    exact ⟨v₀,hv₀,hzL⟩
  have hFar:∀z∈Ω∩W₁,L z∈((a k).T'∘T₁'.T) '' S B₁'.h:=by
    intro z hz
    obtain ⟨_,_,v₁,hv₁,_,_,_,hzL⟩:=actual_H4_proper_star_corners HT (a k) hW₀o hW₁o hW₀Y' hW₁Y'
      hC₀' hC₁' B₀'.chart.af B₁'.chart.af T₀' T₁' hO₀ hOW₀ hO₁ hOW₁ Ref₀.ζ Ref₀.ξs
      hStar₀ Lc Lm Lp hL₀ huₛ hz
    refine ⟨v₁,hv₁,?_⟩
    change (a k).T' (T₁'.T v₁)=L z
    rw [hzL,(a k).L.l _ (Lm hz.1)]
  refine ⟨L,Lc,Lm,Lp,hL₀,hL₁',B₀',B₁',T₀',T₁',hNear,hFar,ζ₀,ζ₁,hPin₀,hPin₁,hNear₀,hNear₁,?_,?_⟩
  · intro t ht
    by_cases ht1:t=1
    · rw [ht1,H4farHalf_one,hPin₀,Λ₀.target]
      exact Lp _ hCenter
    · exact hFar₀ t ⟨ht,lt_of_le_of_ne t.2.2 ht1⟩
  · intro t ht
    by_cases ht1:t=1
    · rw [ht1,H4farHalf_one,hPin₁,Λ₁.target]
      exact Lp _ hCenter
    · exact hFar₁ t ⟨ht,lt_of_le_of_ne t.2.2 ht1⟩

end GeneralMultibrot.ActualALMeasuredSelection
