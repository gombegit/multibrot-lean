/- Select thin disks AFTER the common metric cutoff on actual original
source end strips. Exact finite core equivalence retains every physical
label, and no smoothing or arbitrary marking is invoked. -/
module
public import GeneralMultibrot.ActualALSewnThinSetup
public import GeneralMultibrot.ActualALSewnCoreMetricSeeds
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALSewnThinCoreMatching
open GeneralMultibrot.ActualALSewnThinSetup GeneralMultibrot.ActualALSewnCoreMetricSeeds
open GeneralMultibrot.ActualALThinIslandSeparation GeneralMultibrot.ActualALSewnBufferedMarks
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnThinSourceTests
set_option maxHeartbeats 3700000
variable {d t e p τ m:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
variable {Q:ZMod p→Set ℂ}(C:∀i,IslandData (τ:=τ) D (Q i))
variable (w:target R)
variable {Kₛ:Fin m→Set ℂ}{Pₛ:Option (Fin m)→ℂ→ℂ}{hₛ:Option (Fin m)→ℝ}
variable {X:Set ℂ}{θ P:ZMod p→ℂ→ℂ}{h ρ:ZMod p→ℝ}
variable (Eₛ:Core D C≃Fin m)(hCore:∀j,(C j.1).C j.2=Kₛ (Eₛ j))
variable (Hₛ:Sys (physicalDomain A.D Kₛ) (physicalF A.D Kₛ) Pₛ hₛ)
variable (Exₛ:EndExhaustion (U:=A.D) (K:=Kₛ) Pₛ hₛ)
variable (T:Fin m→ℂ→ℂ)(k:Fin m→ℝ)
variable (hTm:∀j,MapsTo (T j) (S (hₛ (some j))) (S (k j)))
variable (hLow:∀j,∀ε>0,∃δ>0,∀z∈S (hₛ (some j)),z.im<δ→(T j z).im<ε)

include hCore Hₛ Exₛ hTm hLow in
theorem actual_thin_source_tests (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    (hQD:∀i,Q i⊆B.D)(hQc:∀i,IsCompact (Q i))(hQconn:∀i,IsPreconnected (Q i))
    (hQn:∀i,(Q i).Nontrivial)(hQDis:Pairwise (Disjoint on Q))
    (hCnt:∀i,(punctures R∩Q i).encard≤τ)
    (hConn:∀i j,IsPreconnected ((C i).C j))(hOnto:∀i j,R.G '' (C i).C j=Q i)
    (hX:∀i,X⊆(Q i)ᶜ){φ:ZMod p→ℂ→ℂ}
    (E:∀i,ExteriorPair (Q i) (φ i) (θ i))
    (U:∀i,UniversalEnd X (𝓝ˢ (Q i)) (θ i) (P i) (h i))
    (hρ:∀i,0<ρ i){δ:ℝ}(hδ:0<δ):
    ∃O:Fin m→Set ℂ,
      (∀j,IsOpen (O j))∧(∀j,Kₛ j⊆O j)∧
      (∀j,∀z∈O j∩physicalDomain A.D Kₛ,∃u∈S (hₛ (some j)),Pₛ (some j) u=z∧T j u∈S δ)∧
      ∃B₀:ThinSetup (h:=h) (ρ:=ρ) (P:=P) D C (fun i j=>O (Eₛ ⟨i,j⟩)) w,
        ∃F:Fin m≃Disk D w B₀.M,
          (∀j,F (Eₛ j)=B₀.matchDisk j)∧
          (∀j,Kₛ j⊆openDisk D w B₀.M (F j))∧
          (∀j,closedDisk D w B₀.M (F j)⊆O j)∧
          ∀j,∀z∈closedDisk D w B₀.M (F j)∩physicalDomain A.D Kₛ,
            ∃u∈S (hₛ (some j)),Pₛ (some j) u=z∧T j u∈S δ:=by
  obtain ⟨O,hOo,hKO,hSeeds⟩:=actual_core_initial_metric_buffer Hₛ Exₛ (T:=T) hTm hLow hδ
  obtain ⟨B₀⟩:=actual_buffered_thin_setup D C (fun i j=>O (Eₛ ⟨i,j⟩)) w hd hCV hQD hQc hQconn hQn hQDis hCnt
    hConn hOnto (fun i j=>hOo (Eₛ ⟨i,j⟩)) (fun i j=>hCore ⟨i,j⟩ ▸ hKO (Eₛ ⟨i,j⟩)) hX E U hρ
  let F:=Eₛ.symm.trans B₀.matchDisk
  have hF:∀j,F (Eₛ j)=B₀.matchDisk j:=by intro j;simp[F]
  have hK:∀j,Kₛ j⊆openDisk D w B₀.M (F j):=by
    intro j
    have hq:=hCore (Eₛ.symm j)
    rw[Eₛ.apply_symm_apply] at hq
    rw[←hq]
    exact B₀.coreInside (Eₛ.symm j)
  have hC:∀j,closedDisk D w B₀.M (F j)⊆O j:=by
    intro j
    have hq:=B₀.diskBuffer (Eₛ.symm j)
    simpa [F] using hq
  exact ⟨O,hOo,hKO,hSeeds,B₀,F,hF,hK,hC,fun j z hz=>hSeeds j z ⟨hC j hz.1,hz.2⟩⟩

end GeneralMultibrot.ActualALSewnThinSourceTests
