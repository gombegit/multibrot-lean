/- The true original thin bush decomposes into actual selected
inverse petals. Two fat neighbor hit sets occupy distinct marked
outside sectors of that bush. This provides the sewn registry
neighbor certificate, with NO assumed per-curve attachment or
ordinary label separation. -/
module
public import GeneralMultibrot.ActualDLSewnObstacleFromPhysical
public import GeneralMultibrot.ActualDLSewnFatThinRegistry
public import GeneralMultibrot.ActualDLThinPetalExcursion
public import GeneralMultibrot.ActualDLDisjointAttachmentSectors
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLSewnObstacleFromPhysical
open GeneralMultibrot.ActualDLThinPetalExcursion GeneralMultibrot.ActualDLDisjointAttachmentSectors
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLSewnThinNeighborGeometry
set_option maxHeartbeats 2000000

/-- Actual whole-thin neighboring fat hit sets give the genuine
sewn standard-petal contact selection for ANY points in the two
whole fat obstacles. The finite thin constituent family is the
actual physical inverse-petal union, not hypothetical sectors. -/
theorem actual_sewn_thin_neighbor_registry {d:ℕ}{hd:2≤d}{c a:ℂ}(hc:c∈multibrotSet d)
    {Y K T W:Set ℂ}(A:FilledEnd Y K)
    (hT:IsCompact T)(hTp:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)(hTK:T⊆K)
    (hW:IsCompact W)(hWp:IsPreconnected W)(hWT:W⊆T)
    {M:ℝ}{Dmax m:ℕ}{ι κ:Type*}[Finite κ](Z:ι→SewnStandardObstacleData A.D M Dmax m)
    (F:Fin 4→ι)(Q:κ→Set ℂ)(j:κ→ι)
    (hQ:∀i,IsCompact (Q i)∧IsConnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)
    (hUnion:W=⋃i,Q i)(hAtt:∀i,AttachedMarked hd c a (Q i))
    (hZK:∀i,(Z (j i)).K=A.H ''Q i)(hZT:∀i,(Z (j i)).T=A.H ''T)
    (left right:Fin 4){P₁ P₂:Set ℂ}
    (hZL:(Z (F left)).K=A.H ''P₁)(hZR:(Z (F right)).K=A.H ''P₂)
    (hL:P₁⊆T)(hR:P₂⊆T)
    (R S:RaySector hd c)(hx:R.x∈W)(hy:S.x∈W)(hne:R.x≠S.x)
    (hDis:Disjoint W R.reg)(hDis':Disjoint W S.reg)
    (hClose:closure R.reg∩W={R.x})(hClose':closure S.reg∩W={S.x})
    (hSide:P₁⊆R.reg)(hSide':P₂⊆S.reg):
    Nonempty (SewnThinNeighborRegistryData Z F (A.H ''W)):=by
  refine ⟨⟨left,right,?_⟩⟩
  intro p hp q hq
  obtain ⟨p₀,hp₀,rfl⟩:=hZL ▸ hp
  obtain ⟨q₀,hq₀,rfl⟩:=hZR ▸ hq
  have hpR:=hSide hp₀
  have hqS:=hSide' hq₀
  have hD:Disjoint R.reg S.reg:=actual_disjoint_open_sectors_at_distinct_vertices hd hc hne
    R.AB R.B1 S.AB S.B1 R.Al R.Bl S.Al S.Bl
    (fun h=>disjoint_left.1 hDis hy h) (fun h=>disjoint_left.1 hDis' hx h)
  have hpT:p₀∈T\W:=⟨hL hp₀,fun h=>disjoint_left.1 hDis h hpR⟩
  have hqT:q₀∈T\W:=⟨hR hq₀,fun h=>disjoint_left.1 hDis' h hqS⟩
  obtain ⟨i,R',S',_,hNe,hxQ,hyQ,hpR',hqS',hDisR,hDisS,hClR,hClS⟩:=
    actual_one_petal_distinct_excursion_contacts hc hT hTp hTG hW hWp hWT Q (fun i=>(hQ i).1)
      hUnion hAtt R S hx hy hne hDis hDis' hClose hClose' hpT hqT hpR hqS
  have hQW:Q i⊆W:=fun z hz=>hUnion.symm ▸ mem_iUnion.2 ⟨i,hz⟩
  have hQT:Q i⊆T:=hQW.trans hWT
  have hpQ:p₀∈T\Q i:=⟨hpT.1,fun h=>hpT.2 (hQW h)⟩
  have hqQ:q₀∈T\Q i:=⟨hqT.1,fun h=>hqT.2 (hQW h)⟩
  refine ⟨fun h=>disjoint_left.1 hD hpR ((A.H.injective h).symm ▸ hqS),j i,?_ ,?_⟩
  · rw[hZK];exact image_mono hQW
  · exact actual_sewn_obstacle_endpoints_from_physical hc A (hQ i).1 (hQ i).2.1 (hQ i).2.2.1 (hQ i).2.2.2
      hQT hTK hTG (Z (j i)) (hZK i) (hZT i) R' S' hxQ hyQ hNe hDisR hClR hDisS hClS hpQ hpR' hqQ hqS'

end GeneralMultibrot.ActualDLSewnThinNeighborGeometry
