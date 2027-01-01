/- Recovery reconstruction: the original complete compact preimage
palette has a genuine shared canonical end system in the same sewn
source disk, retaining the exact physical core indices. -/
module
public import GeneralMultibrot.ActualALSewnSimultaneousMarks
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnSimultaneousMarks
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnOriginalEndSystem
set_option maxHeartbeats 2400000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
variable {Q:ZMod p→Set ℂ}(C:∀i,IslandData (τ:=τ) D (Q i))

def originalCore(k:Core D C):Set ℂ:=(C k.1).C k.2

theorem actual_original_core_disjoint (hQDis:Pairwise (Disjoint on Q)):
    Pairwise (Disjoint on (originalCore D C)):=by
  rintro ⟨i,j⟩ ⟨i',j'⟩ hn
  refine disjoint_left.2 ?_
  intro z hz hz'
  by_cases hi:i=i'
  · subst i'
    exact disjoint_left.1 ((C i).disj (fun he=>hn (Sigma.ext rfl (heq_of_eq he)))) hz hz'
  · have h1:R.G z∈Q i:=((C i).all.symm ▸ (mem_iUnion.2 ⟨j,hz⟩ : z∈⋃k,(C i).C k)).2
    have h2:R.G z∈Q i':=((C i').all.symm ▸ (mem_iUnion.2 ⟨j',hz'⟩ : z∈⋃k,(C i').C k)).2
    exact disjoint_left.1 (hQDis hi) h1 h2

/-- Literal original source labels; no thin contour or smoothing is
chosen independently of their genuine compact physical cores. -/
theorem actual_original_sewn_end_system (hp:2≤p)
    (hQDis:Pairwise (Disjoint on Q))
    (hConn:∀i j,IsPreconnected ((C i).C j))
    (hFull:∀i j,IsPreconnected ((C i).C j)ᶜ)
    (hNon:∀i j,((C i).C j).Nontrivial):
    ∃m:ℕ,∃E:Core D C≃Fin m,
      let Kₛ:=fun i=>originalCore D C (E.symm i)
      ∃Holes:PhysicalHoles A.D Kₛ,∃P:Option (Fin m)→ℂ→ℂ,∃h:Option (Fin m)→ℝ,
        Sys (physicalDomain A.D Kₛ) (physicalF A.D Kₛ) P h∧
        IsPreconnected (physicalDomain A.D Kₛ)∧EndExhaustion (U:=A.D) (K:=Kₛ) P h∧
        Turn (P none) (h none) 1∧(∀i,Turn (P (some i)) (h (some i)) (-1)):=by
  letI:∀i:ZMod p,Finite ((C i).J):=fun i=>(C i).finiteJ
  letI:Finite (Core D C):=inferInstance
  letI:Fintype (Core D C):=Fintype.ofFinite _
  let m:=Fintype.card (Core D C)
  let E:Core D C≃Fin m:=Fintype.equivFin _
  let Kₛ:=fun j=>originalCore D C (E.symm j)
  have hI:Injective (fun i:ZMod p=>(⟨i,(C i).primary⟩:Core D C)):=fun i j he=>congrArg Sigma.fst he
  have hm:2≤m:=hp.trans (by simpa only[ZMod.card] using Fintype.card_le_of_injective _ hI)
  let H:PhysicalHoles A.D Kₛ:=⟨hm,A.Dopen,
    fun j=>(C (E.symm j).1).compact (E.symm j).2,
    fun j=>(C (E.symm j).1).sub (E.symm j).2,
    fun i j hn=>actual_original_core_disjoint D C hQDis (E.symm.injective.ne hn)⟩
  obtain ⟨P,h,S,hC,Ex,hOut,hInner⟩:=actual_physical_end_system H A.Dbounded A.Dsimply
    (fun j=>hConn (E.symm j).1 (E.symm j).2) (fun j=>hFull (E.symm j).1 (E.symm j).2)
    (fun j=>hNon (E.symm j).1 (E.symm j).2)
  exact ⟨m,E,H,P,h,S,hC,Ex,hOut,hInner⟩
end GeneralMultibrot.ActualALSewnOriginalEndSystem
