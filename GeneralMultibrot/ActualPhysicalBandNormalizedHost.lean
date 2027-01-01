/- Transport literal physical reservoirs through the genuine common
holomorphic old-host section. Each normalized reservoir contains its
actual compact petal and entire physical band, and avoids every
other actual normalized small flower. The chart is unchanged. -/
module
public import GeneralMultibrot.ActualPhaseARawBandReservoirs
public import GeneralMultibrot.ActualPhaseAHostSection
public import GeneralMultibrot.ActualUnivalentImageFullRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000

theorem actual_physical_band_image_reservoir {q:ℕ}{Ω W R:Set ℂ}{Q T:Fin q→Set ℂ}
    (j:Fin q)(hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWΩ:W⊆Ω)
    (hQW:Q j⊆W)(hRW:R⊆W)(hTΩ:∀k,T k⊆Ω)(hDis:∀k≠j,Disjoint W (T k))
    {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g Ω)(hgi:InjOn g Ω)(hgm:MapsTo g Ω (ball 0 1)):
    IsOpen (g ''W)∧IsSimplyConnected (g ''W)∧IsBounded (g ''W)∧
      g ''Q j⊆g ''W∧g ''R⊆g ''W∧
      (g ''W\g ''T j⊆physicalDomain (ball (0:ℂ) 1) (fun k=>g ''T k))∧
      g ''(W\T j)⊆physicalDomain (ball (0:ℂ) 1) (fun k=>g ''T k):=by
  have hWo':IsOpen (g ''W):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hWo
    (hgd.mono hWΩ) (hgi.mono hWΩ)
  have hWs':IsSimplyConnected (g ''W):=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hWo hWs
    (hgd.mono hWΩ) (hgi.mono hWΩ)
  have hWb:IsBounded (g ''W):=Bornology.IsBounded.subset Metric.isBounded_ball (image_subset_iff.2 (fun _ hz=>hgm (hWΩ hz)))
  have hMain:g ''W\g ''T j⊆physicalDomain (ball (0:ℂ) 1) (fun k=>g ''T k):=by
    rintro z ⟨⟨u,hu,rfl⟩,hn⟩
    refine ⟨hgm (hWΩ hu),?_⟩
    intro h
    obtain ⟨k,v,hv,he⟩:=mem_iUnion.1 h
    by_cases hk:k=j
    · exact hn (hk ▸ ⟨v,hv,he⟩)
    · have e:v=u:=hgi (hTΩ k hv) (hWΩ hu) he
      exact disjoint_left.1 (hDis k hk) hu (e ▸ hv)
  refine ⟨hWo',hWs',hWb,image_mono hQW,image_mono hRW,hMain,?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact hMain ⟨mem_image_of_mem _ hu.1,by
    rintro ⟨v,hv,he⟩
    have e:v=u:=hgi (hTΩ j hv) (hWΩ hu.1) he
    exact hu.2 (e ▸ hv)⟩

theorem actual_host_section_child_images {q:ℕ}{Ω K:Set ℂ}
    {Y:Set ℂ}(B:FilledEnd Y K){b:ℂ}(D:DiskCoordinates B.D b)
    {g:ℂ→ℂ}{Q T:Fin q→Set ℂ}
    (hQK:∀j,Q j⊆K)(hTQ:∀j,T j⊆Q j)
    (hg:∀z∈K,g z=D.ψ (B.H z)):
    (∀j,g ''Q j=D.ψ ''(B.H ''Q j))∧
      (∀j,g ''T j=D.ψ ''(B.H ''T j)):=by
  constructor
  · intro j
    rw[image_image]
    exact image_congr (fun x hx=>hg x (hQK j hx))
  · intro j
    rw[image_image]
    exact image_congr (fun x hx=>hg x (hQK j (hTQ j hx)))

end GeneralMultibrot.ActualNormalizedFilledEnd
