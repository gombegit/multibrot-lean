/-
Actual global old/refined inverse palettes with the common
original-plane equipotential and the SAME originally chosen
lagged and earlier source charts. All geometric fields are
derived from the true physical stage cycles. The lagged full
return degree is absent from the earlier reservoir.
Source-only recovery pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLStageEarlierPhaseReservoir
public import GeneralMultibrot.ActualDLDoubleSewnRefinedCap
public import GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure CoherentDoubleSewnPalette {Y K Y' B:Set ℂ} (R:FilledEnd Y K)(A:FilledEnd Y' B)(V L:Set ℂ) where
  n:ℕ
  old:Fin n→Set ℂ
  i:Fin n
  oldDomain:Y=V\⋃j,old j
  oldCap:K=old i
  earlierDomain:Y'=V\L
  oldCompact:∀j,IsCompact (old j)
  oldConn:∀j,IsPreconnected (old j)
  oldFull:∀j,IsPreconnected (old j)ᶜ
  oldNontrivial:∀j,(old j).Nontrivial
  oldSubset:∀j,old j⊆V
  oldDisjoint:Pairwise fun j l=>Disjoint (old j) (old l)
  refinedCompact:IsCompact L
  refinedSubset:L⊆⋃j,old j
  meets:∀j,(old j∩L).Nonempty
  earlierSub:B⊆old i∩L
  C:FilledEnd ((reindexFilled oldDomain oldCap R).D\(reindexFilled oldDomain oldCap R).H ''(old i∩L))
    ((reindexFilled oldDomain oldCap R).H ''B)
  emb:DoubleEmbedding i (reindexFilled oldDomain oldCap R) C (reindexFilled earlierDomain rfl A)

/-- Stepping back the same true absolute polynomial time on
both actual palettes derives the entire coherent double sewing.
The selected old cap and earlier refined cap are exact named
components through their actual physical points. -/
theorem actual_stage_coherent_double_sewn_palette
    {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{l j:ℕ}
    (Gl:StageCyclicData T l)(Gp:StageCyclicData T j)(hlj:l≤j)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈multibrotSet d)
    (t:ℕ)(i₀:Fin (towerPeriod base T.q (l+1))) (i₁:Fin (towerPeriod base T.q (j+1)))
    {x y:ℂ}{K B:Set ℂ}
    (hx:((criticalIter d c)^[t]) x∈actualFlower Gl.R.L i₀)
    (hy:((criticalIter d c)^[t]) y∈actualFlower Gp.R.L i₁)
    (hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'actualFlower Gl.R.L i₀) x)
    (hB:B=connectedComponentIn (((criticalIter d c)^[t])⁻¹'actualFlower Gp.R.L i₁) y)
    (hBK:B⊆K)
    {Y Y':Set ℂ}(R:FilledEnd Y K)(A:FilledEnd Y' B)
    (hRY:Y=((criticalIter d c)^[t])⁻¹'flowerComplement Gl.R.L 1)
    (hAY:Y'=((criticalIter d c)^[t])⁻¹'flowerComplement Gp.R.L 1):
    Nonempty (CoherentDoubleSewnPalette R A
      (((criticalIter d c)^[t])⁻¹'{z:ℂ|greenPotential d c z<1})
      (((criticalIter d c)^[t])⁻¹'(⋃i,actualFlower Gp.R.L i))):=by
  classical
  let V:Set ℂ:={z:ℂ|greenPotential d c z<1}
  let f:=criticalIter d c
  let F:=f^[t]
  let U:=F⁻¹'V
  let Q:=actualFlower Gl.R.L
  let P:=actualFlower Gp.R.L
  let L:=F⁻¹'(⋃i,P i)
  have hQDomain:flowerComplement Gl.R.L 1=V\⋃i,Q i:=by
    ext z
    simp [flowerComplement,outer,V,Q,not_le]
  have hPDomain:flowerComplement Gp.R.L 1=V\⋃i,P i:=by
    ext z
    simp [flowerComplement,outer,V,P,not_le]
  have hNest:(⋃i,P i)⊆⋃i,Q i:=actual_stage_cyclic_union_nested hE Gl Gp hlj
  obtain ⟨iQ,hiQ⟩:=Gl.cv
  obtain ⟨iP,hiP⟩:=Gp.cv
  have hPInv:MapsTo f (⋃i,P i) (⋃i,P i):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨finRotate _ i,Gp.maps i hi⟩
  have hMeet:∀i,(Q i∩⋃j,P j).Nonempty:=actual_periodic_refined_meets_old (finRotate _) Gl.maps hPInv
    ⟨hiQ,mem_iUnion.2 ⟨iP,hiP⟩⟩ (fun i=>by
      obtain ⟨r,hr,_⟩:=GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gl.per.1 iQ i
      exact ⟨r.val,hr⟩)
  obtain ⟨m,O,a,z,hO,hOg,hOd,hOU,hLc,hLO,hOL⟩:=actual_complete_refined_preimage_palette (t:=t) hd c Q P
    Gl.compact (fun i=>⟨(Gl.nontrivial i).nonempty,Gl.conn i⟩)
    Gl.full Gl.nontrivial (fun _ _ h=>Gl.disjoint _ _ h) Gp.compact hNest hMeet
  obtain ⟨i,hi⟩:=actual_named_refined_component_in_family O Q a z
    (fun _ _ h=>Gl.disjoint _ _ h) hO hOU hx
  have hKi:K=O i:=hK.trans hi.symm
  have hYR:F⁻¹'flowerComplement Gl.R.L 1=U\⋃j,O j:=by
    rw [hQDomain,hOU]
    rfl
  have hYA:F⁻¹'flowerComplement Gp.R.L 1=U\L:=by rw [hPDomain];rfl
  let R':=reindexFilled (hRY.trans hYR) hKi R
  let A':=reindexFilled (hAY.trans hYA) rfl A
  have hU:U={z:ℂ|greenPotential d c z<1/(d:ℝ)^t}:=by
    ext z
    change (greenPotential d c (f^[t] z)<1)↔_
    rw [greenPotential_iterate d hd]
    have hdpos:0<(d:ℝ)^t:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
    rw [mem_setOf_eq,lt_div_iff₀ hdpos]
    rw [mul_comm]
  have hH:0<(1:ℝ)/(d:ℝ)^t:=div_pos one_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _)
  obtain ⟨hUo,hUs,hUb⟩:=hU.symm ▸ actual_green_sublevel_properties hd hc hH
  have hOV:∀k,O k⊆U:=by
    intro k w hw
    have hW:F w∈Q (a k):=show w ∈ F ⁻¹' Q (a k) from connectedComponentIn_subset _ _ ((hO k).2 ▸ hw)
    change greenPotential d c (F w)<1
    rw [greenPotential_zero_of_mem_filled hd (Gl.global _ hW)]
    norm_num
  have hBL:B⊆L:=by
    rw [hB]
    exact (connectedComponentIn_subset _ _).trans (preimage_mono (subset_iUnion P i₁))
  have hBO:B⊆O i:=hKi ▸ hBK
  obtain ⟨C,⟨Emb⟩⟩:=actual_double_sewn_refined_physical_context hd c P
    hUo hUs hUb (fun k=>(hOg k).1) (fun k=>(hOg k).2.1)
    (fun k=>(hOg k).2.2.1) (fun k=>(hOg k).2.2.2) hOV hOd
    Gp.compact Gp.conn Gp.full Gp.nontrivial (fun _ _ h=>Gp.disjoint _ _ h)
    (show L=F⁻¹'(⋃j,P j) from rfl) hLO hOL hy hB hBO R' A'
  exact ⟨⟨m,O,i,hRY.trans hYR,hKi,hAY.trans hYA,(fun k=>(hOg k).1),(fun k=>(hOg k).2.1),
    (fun k=>(hOg k).2.2.1),(fun k=>(hOg k).2.2.2),hOV,hOd,hLc,hLO,hOL,
    subset_inter hBO hBL,C,Emb⟩⟩

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
