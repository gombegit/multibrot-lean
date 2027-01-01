/- Select ONE true original Q for the actual complete old-star
dictionary, every full pulled raw characteristic cut and every
selected rank/E forward ray. The same Q gives old terminal
cells and the true finite-horizon paths g,h (no different
comparison chosen for those cells). The selected raw fibers
and E vertices are exactly paired by that Q. -/
module
public import GeneralMultibrot.ActualB13PairedOriginalFullGridRegistry
public import GeneralMultibrot.ActualB13OriginalGridWithAllOldPhases
public import GeneralMultibrot.ActualB13OriginalGridAndTerminalFamily
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualSatellitePortraitCard (actualLandedPhases)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_original_grid_common_low_cutoff {d N:ℕ}{hd:2≤d}{a b:ℂ}
    {K:LittleReturn d a N}{K':LittleReturn d b N}{ι:Type}[Finite ι]
    {B:ι→OriginalRawRankBand hd a K}{M:ℕ}(C:∀j,OriginalRankBandMate K' (B j) M):
    ∃r:ℝ,0<r∧r≤1∧∀j,r≤(B j).H/(d:ℝ)^(B j).m:=by
  classical
  letI:=Fintype.ofFinite ι
  let v:ι→ℝ:=fun j=>(B j).H/(d:ℝ)^(B j).m
  let L:=insert (1:ℝ) (Finset.univ.image v)
  have hL:L.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let r:=L.min' hL
  have hrMem:r∈L:=Finset.min'_mem _ _
  have hr:0<r:=by
    rcases Finset.mem_insert.1 hrMem with he|he
    · rw[he];norm_num
    · obtain ⟨j,hj,hj'⟩:=Finset.mem_image.1 he
      rw[←hj']
      exact div_pos (C j).hH (pow_pos (by positivity:0<(d:ℝ)) _)
  refine ⟨r,hr,Finset.min'_le L 1 (Finset.mem_insert_self _ _),fun j=>Finset.min'_le L _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩))⟩

theorem actual_original_complete_grid_and_terminal_paths {d N Q₀:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)(n:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))
    {ι κ «λ»:Type}[Finite ι][Finite κ][Finite «λ»]
    (Ma:TrueFiniteRelativeMarks A Ca ι)(Mb:TrueFiniteRelativeMarks B Cb κ)
    (hι:Nonempty ι)(hκ:Nonempty κ)(hPh:range Ma.phase=range Mb.phase)
    (hMa:range Ma.qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (n+1),phases d hd Ca.a x)
    (hMb:range Mb.qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (n+1),phases d hd Cb.a x)
    (hOld:range Ma.phase⊆eventualPhaseSet d 0 Q₀)
    (Old:Set ℂ)(hOldEnv:originalPhaseSet hd a Old⊆eventualPhaseSet d 0 Q₀)
    (hOldTwo:∀x∈Old,(actualLandedPhases d hd a x).Nontrivial)
    (L:«λ»→OriginalRawRankBand hd a A.L)
    (C:∀j,OriginalRankBandMate B.L (L j) (Ta.p (n+1)))
    (S:OriginalForwardRankSeed hd a A.L){x':ℂ}(hx':x'∈littleFill B.L)
    (hSeed:S.A∈landingAngles d hd b x')
    (hSeedA:Ja S.x=(Ta.cell (n+2)).y)(hSeedB:Jb x'=(Tb.cell (n+2)).y):
    let M:=Ta.p (n+1)
    ∃G:OriginalGridRegistry L S M,∃V:OriginalFullGrid L S M G,∃W₀:OriginalAllGrid V Old,
    Finite (OriginalGridIndex L M)∧Finite (OriginalFullGridIndex L M)∧Finite (OriginalAllGridIndex L M Old)∧
    ∃Q:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Q β∧
      (∃r>0,r≤1∧∀u:ℂ,‖u‖=1→∀t≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (range Ma.phase) Q∧exactRayMark d hd a b (range V.u) Q∧
      exactRayMark d hd a b (range W₀.u) Q∧
      (∀j∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*j))=criticalOrbit d b (N*j))∧
      (∀i,Q (G.x i)∈littleFill B.L)∧
      (∀i,G.A i∈landingAngles d hd b (Q (G.x i)))∧
      (∀i,Q (G.x i)∉positivePostcritical d b)∧
      (∀j,Q '' range (L j).R.x=range (C j).R.x)∧
      (∀i:Fin M,Q (G.x (Sum.inr i))=(criticalIter d b)^[N*i.val] x')∧
      let F₀:=Ja.symm.trans (Q.trans Jb)
      ∃U W:Fin M→Set ℂ,∃z:Fin M→ℂ,∃Dchart:∀i,DiskCoordinates (W i) (z i),
        (∀i,z i∈W i)∧(∀i,Jb (z i)=criticalOrbit d Cb.a (i.val+1))∧
        (∀i,F₀ '' U i=Jb '' W i)∧
        (∀i,(Jb '' W i)∩finitePostcritical d Cb.a M⊆{Jb (z i)})∧
        ∃g h:ℝ→ℂ,
          LandedPath (horizonPunctures d Ca.a M)ᶜ (Ja S.x) (criticalOrbit d Ca.a 1) g∧
          LandedPath (horizonPunctures d Cb.a M)ᶜ (Jb x') (criticalOrbit d Cb.a 1) h∧
          (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (U i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (Jb '' W i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Ca.a)^[i.val]∘g) I₁ (towerTerminalCell Ta (n+1) i))∧
          (∀i:Fin M,MapsTo ((criticalIter d Cb.a)^[i.val]∘h) I₁ (towerTerminalCell Tb (n+1) (Fin.cast hp i)))∧
          (∃s>0,s≤1∧(∀i,U i⊆Ja '' {z|greenPotential d a z<s})∧(∀i,W i⊆{z|greenPotential d b z<s}))∧
          ∃Extra:Set ℂ,IsCompact Extra∧∀i:Fin M,((criticalIter d Ca.a)^[i.val]∘g) '' I₁⊆Extra:=by
  intro M
  obtain ⟨hFin,⟨G⟩⟩:=actual_complete_original_grid_registry hd hN ha A.L L S M
  letI:Finite (OriginalGridIndex L M):=hFin
  obtain ⟨hFin',⟨V⟩⟩:=actual_original_registry_with_full_raw_cuts hd hN ha A.L L S G
  letI:Finite (OriginalFullGridIndex L M):=hFin'
  obtain ⟨hFin'',⟨W₀⟩⟩:=actual_original_grid_with_all_old_phases hd hQ₀ V Old hOldEnv hOldTwo
  letI:Finite (OriginalAllGridIndex L M Old):=hFin''
  letI:=Fintype.ofFinite (OriginalAllGridIndex L M Old)
  obtain ⟨r,hr,hr1,hrH⟩:=actual_original_grid_common_low_cutoff C
  obtain ⟨Q,β,hQ,hHigh,hOldRay,hExtraRay,hMarks,hTerm⟩:=
    actual_original_grid_and_terminal_family hd hN hQ₀ E hE ha hb hCut A B Ca Cb Ja Jb
      hJa hJb Ta Tb n hp Ma Mb hι hκ hPh hMa hMb hOld W₀.u W₀.m W₀.q W₀.hq W₀.grid hr hr1
  have hV:exactRayMark d hd a b (range V.u) Q:=by
    rintro u ⟨i,rfl⟩
    exact hExtraRay _ ⟨Sum.inl i,W₀.rank i⟩
  obtain ⟨hK,hRayB,hSafe,hRank,_,hForward,hRayQ⟩:=actual_paired_original_complete_registry
    hd hN ha hb C hx' hSeed G V Q hV hr hrH hHigh hMarks
  refine ⟨G,V,W₀,hFin,hFin',hFin'',Q,β,hQ,⟨r,hr,hr1,hHigh⟩,hOldRay,hV,hExtraRay,hMarks,hK,hRayB,hSafe,hRank,hForward,?_⟩
  simpa only[hSeedA,hSeedB] using hTerm

end GeneralMultibrot.ActualNormalizedFilledEnd
