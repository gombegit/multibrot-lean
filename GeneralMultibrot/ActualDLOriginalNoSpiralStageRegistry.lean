/-
Actual original no-spiral source geometry on a true selected
stage and its chosen original earlier source chart. Long
physical return s is constrained exactly by the bounded-turn
lemma (not a normalized absolute lag time): q | s,
3q+10 ≤ s < 4q+10 ≤ 10b.

All physical pieces, both pruned CV-retaining trees and the
complete global thin inverse family are constructed here.
Uniform side count and target dyadic exponent depend only
on d,b. Future width is charged only to the genuine DL
common reservoir max(old+lag,next). Source-only.
-/
module
public import GeneralMultibrot.ActualDLOriginalNoSpiralSourceRegistry
public import GeneralMultibrot.BoundedWidth
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLTwoThinChainSelection
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLPhysicalObstaclePalette
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.BoundedWidth
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_DL_long_local_time {q b:ℕ}(hq:2≤q)(hb:q≤b):
    ∃s:ℕ,q∣s∧3*q+10≤s∧s<4*q+10∧4*q+10≤10*b∧
      ∀t:ℕ,q∣t→3*q+10≤t→s≤t:=by
  obtain ⟨s,hDiv,hLo,hHi,hMin⟩:=bounded_turn_time q (by omega)
  exact ⟨s,hDiv,hLo,hHi,by omega,hMin⟩

/-- The exact long local source registry selected on an arbitrary
genuine physical stage. The physical source cap, earlier
target chart, and complete next-stage peripheral chart family
are supplied by the same actual coherent tower. -/
theorem actual_original_no_spiral_stage_registry
    {d base b:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (hb:∀j,T.q j≤b)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i)
    (s:ℕ)(hsDiv:T.q (j+2)∣s)(hsLo:3*T.q (j+2)+10≤s)
    (hsHi:s<4*T.q (j+2)+10)
    {K Ephys:Set ℂ}{x y:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gp.R.L i) x)
    (hx:((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) x∈actualFlower Gp.R.L i)
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gn.R.L k) y)
    (hBase:actualFlower Gn.R.L k⊆Ephys)(hEn:Ephys.Nonempty)(hEK:Ephys⊆K)
    (A:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (Ret:MarkedReturn A Bprev ((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) (d^(s*T.q (j+1))))
    (Bnext:∀j:Fin (towerPeriod base T.q (j+3)),FilledEnd (flowerComplement Ga.R.L 1) (actualFlower Ga.R.L j))
    {M:ℝ}(hM:0≤M)(hMprev:Bprev.h⁻¹≤M)(hMnext:(Bnext Ga.center).h⁻¹≤M):
    let p:=towerPeriod base T.q (j+2)
    let t:=p*s
    let Dmax:=degreeMax d b
    let m:=dyadicMax d b
    ∃F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R,
      ∃Tr:OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i),
      ∃Bbase:Set ℂ,Bbase=actualFlower Gn.R.L k∧
      ∃Gf:FiniteFatPrefixGeometry hd c (K∩((criticalIter d c)^[t])⁻¹'Tr.Tf) Bbase,
        (∀z∈Ephys,z∈closure ((F.fat k).W (2*T.q (j+2)+2)).S.reg→∀j,z∈closure (Gf.V j).reg)∧
        Nonempty (OriginalNoSpiralSourceRegistry A Gf M Dmax m (d^(s*T.q (j+1))) (registryMax d b)):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let u:=T.q (j+1)
  let q:=T.q (j+2)
  let r:=T.q (j+3)
  let f:=criticalIter d c
  let t:=p*s
  let er:=d^(s*u)
  let Dmax:=degreeMax d b
  let m:=dyadicMax d b
  have hu:2≤u:=(T.stage (j+1)).S.q_ge
  have hq:2≤q:=(T.stage (j+2)).S.q_ge
  have hr:2≤r:=(T.stage (j+3)).S.q_ge
  have hb2:2≤b:=hq.trans (hb _)
  have hs:4*q+10≤10*b:=by have:=hb (j+2);omega
  have hT:=actual_uniform_relative_time_bound (show 0<b by omega) (hb (j+1)) (hb (j+2)) (hb (j+3)) hsHi.le
  obtain ⟨heM,hDy⟩:=actual_relative_dyadic_bound (show 0<d by omega) hT.1
  obtain ⟨hFatM,_⟩:=actual_relative_dyadic_bound (show 0<d by omega) hT.2.1
  obtain ⟨hThinM,_⟩:=actual_relative_dyadic_bound (show 0<d by omega) hT.2.2
  have he:0<er:=by dsimp[er];positivity
  have heDy:(er:ℝ)≤2^m:=(by exact_mod_cast heM : (er:ℝ)≤Dmax).trans hDy
  have hFatDy:((d^(2*(u*q)):ℕ):ℝ)≤2^m:=by
    refine le_trans ?_ hDy
    exact_mod_cast (show d^(2*(u*q))≤Dmax by simpa only [Nat.mul_assoc] using hFatM)
  have hThinDy:((d^(2*(u*q*r)):ℕ):ℝ)≤2^m:=by
    refine le_trans ?_ hDy
    exact_mod_cast (show d^(2*(u*q*r))≤Dmax by simpa only [Nat.mul_assoc] using hThinM)
  have hSub:littleFill Gn.R.L⊆littleFill Gp.R.L:=by
    rw [Gn.fill,Gp.fill]
    exact actual_arbitrary_base_zero_nested hED T (Nat.le_succ (j+1))
  have hSub':littleFill Ga.R.L⊆littleFill Gn.R.L:=by
    rw [Ga.fill,Gn.fill]
    exact actual_arbitrary_base_zero_nested hED T (Nat.le_succ (j+2))
  obtain ⟨F⟩:=actual_original_fat_stage_packet Gp Gn hED hc
  obtain ⟨Tr⟩:=actual_original_pruned_targets Gp Gn Ga F hED hc k i hParent
  have hNest:=actual_original_pruned_nested_strips Gp Gn Ga F hED hc k i Tr
  obtain ⟨V⟩:=actual_original_thin_components Ga.R F k Tr hED hc hq hr hsDiv hsLo
    hSub' hSub hNest hE hBase hEn hEK
  obtain ⟨P⟩:=actual_original_thin_petals V hc
  obtain ⟨Gf,hGfBase,hGf,hIndices,hWindow,Df,Pf,hPf,hDf⟩:=
    actual_original_fat_obstacle_palette Gp Gn Ga F k i hParent Tr hc.1 s hsLo A Bprev hE hBase hEn hEK
      (show d^(2*(u*q))≤Dmax by simpa only [Nat.mul_assoc] using hFatM) hFatDy hM hMprev
  obtain ⟨Dn,Pn,hPn,hDn⟩:=actual_original_thin_wave_palette Gp Gn Ga F k i Tr hc s V P A Bprev
    (show d^(2*(u*q*r))≤Dmax by simpa only [Nat.mul_assoc] using hThinM) hThinDy hM hMprev
  obtain ⟨κ,hκ,J,thin,hJ,hDis,hAll,hDistinct,hNames,hBudget⟩:=
    actual_original_thin_step_three Gp Gn Ga F k i Tr hED hc.1 s hK hx V A Bprev Ret Bnext hMnext
  letI:Fintype κ:=hκ
  have hKglob:K⊆filledJuliaSet d c:=by
    intro z hz
    have hP: (f^[t]) z∈actualFlower Gp.R.L i:=connectedComponentIn_subset ((f^[t])⁻¹'actualFlower Gp.R.L i) x (hK ▸ hz)
    have hF:∀v:ℕ,MapsTo (f^[v]) (filledJuliaSet d c)ᶜ (filledJuliaSet d c)ᶜ:=by
      intro v
      apply MapsTo.iterate
      intro w hw hw'
      apply hw
      rw [←preimage_filledJuliaSet hd c]
      exact hw'
    by_contra hn
    exact hF t hn (Gp.global i hP)
  obtain ⟨i₀,hi₀⟩:=Gp.cv
  have hCV:Disjoint (flowerComplement Gp.R.L 1) (criticalValueSet d c t):=by
    refine disjoint_left.2 ?_
    intro z hz hv
    exact hz.2 (actual_periodic_union_contains_critical_values hd c (finRotate n)
      (actualFlower Gp.R.L) Gp.maps hi₀ t hv)
  have hFatIndex(l:Fin 4):Gf.t l=fatIndex q l:=by
    rw [hIndices]
    fin_cases l <;> simp [fatIndex,q]
  have hSource(l:Fin 4):Pf.source l=(F.C k).H.symm ''(F.fat k).R (fatIndex q l):=by
    rw [hPf l,hGf,hFatIndex]
  obtain ⟨Reg⟩:=actual_original_no_spiral_source_registry_from_palettes hc.1 Tr V P A Bprev Ret hx hK
    (Gp.compact i) ⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩ (Gp.full i) (Gp.nontrivial i)
    hKglob hCV he heM heDy Df Dn Pf Pn Gf hPf hSource hPn J thin
    (fun j=>(hJ j).1) hDis hDistinct hNames hBudget
  have hDpow:d^s≤Dmax:=Nat.pow_le_pow_right (by omega:0<d)
    ((show s≤s*u by have h:=Nat.mul_le_mul_left s (show 1≤u by omega);simpa only [mul_one] using h).trans hT.1)
  have hMul:r*d^s≤b*Dmax:=Nat.mul_le_mul (hb _) hDpow
  have hN:(4+2*r*d^s)*d*er≤registryMax d b:=by
    dsimp [registryMax,Dmax] at *
    have hh:(4+2*r*d^s)≤4+2*b*degreeMax d b:=by
      simpa only [Nat.mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_left 2 hMul) 4
    exact Nat.mul_le_mul (Nat.mul_le_mul_right d hh) heM
  let Reg':=Reg.enlargeCount hN
  exact ⟨F,Tr,_,hGfBase,Gf,hWindow,⟨Reg'⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
