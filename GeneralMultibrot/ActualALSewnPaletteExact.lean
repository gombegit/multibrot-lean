module
public import GeneralMultibrot.ActualALSewnPaletteCapImage
public import GeneralMultibrot.ActualALAllIslandDegree
public import GeneralMultibrot.PrimitivePhysicalCyclicScale
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnSimultaneousMarks
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PrimitiveMarkedContacts
namespace GeneralMultibrot.ActualALSewnIslandDataFromPalette
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {d t e p m τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable (R:MarkedReturn A B ((criticalIter d c)^[t]) e)(Reg:RegularData R)
variable (C:Fin p→Set ℂ)(D:Fin m→Set ℂ)(idx:Fin m→Fin p)
variable (hCK:∀i,C i⊆K')(hDK:∀j,D j⊆K)
variable (hCc:∀i,IsCompact (C i))(hCd:Pairwise (Disjoint on C))
variable (hDc:∀j,IsCompact (D j))(hDconn:∀j,IsPreconnected (D j))
variable (hDf:∀j,IsPreconnected (D j)ᶜ)(hDn:∀j,(D j).Nontrivial)(hDd:Pairwise (Disjoint on D))
variable (hOnto:∀j,((criticalIter d c)^[t]) '' D j=C (idx j))
variable (hAll:(⋃j,D j)=K∩((criticalIter d c)^[t])⁻¹'(⋃i,C i))
variable (hDegree:∀j w,w∈C (idx j)→w∉criticalValueSet d c t→
  {z:ℂ|z∈D j∧((criticalIter d c)^[t]) z=w}.ncard≤d^τ)
variable (hd:2≤d)
variable (prim:Fin p→Fin m)(hIdx:∀i,idx (prim i)=i)
variable (hPrim:∀i,C i⊆D (prim i))

include hCK hDK hOnto hAll hCd in theorem actual_sewn_palette_exact(i:ZMod p):
    A.D∩R.G⁻¹'(B.H '' C (phase i))=⋃j:Label idx i,A.H '' D j.val:=by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,he⟩:=hz.2
    have hCap:z∈A.C:=by
      by_contra hn
      exact (R.ann ⟨hz.1,hn⟩).2 (he ▸ (B.HC ▸ mem_image_of_mem B.H (hCK _ hw)))
    obtain ⟨v,hv,rfl⟩:=A.HC.symm ▸ hCap
    have hF:((criticalIter d c)^[t]) v=w:=by
      have hh:=R.rel _ hz.1
      rw[←he,show A.Q (A.H v)=v from A.QH (A.KV hv),show B.Q (B.H w)=w from B.QH (B.KV (hCK _ hw))] at hh
      exact hh.symm
    have hIn:v∈⋃j,D j:=hAll.symm ▸ ⟨hv,mem_iUnion.2 ⟨phase i,hF.symm ▸ hw⟩⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 hIn
    have hI:idx j=phase i:=by
      by_contra hn
      exact disjoint_left.1 (hCd hn) (hOnto j ▸ mem_image_of_mem _ hj) (hF.symm ▸ hw)
    exact mem_iUnion.2 ⟨⟨j,hI⟩,mem_image_of_mem _ hj⟩
  · intro hz
    obtain ⟨j,⟨v,hv,rfl⟩⟩:=mem_iUnion.1 hz
    refine ⟨A.CD (A.HC ▸ mem_image_of_mem _ (hDK _ hv)),?_⟩
    exact j.property ▸ ((actual_sewn_palette_image R C D idx hCK hDK hOnto j.val) ▸ mem_image_of_mem R.G (mem_image_of_mem A.H hv))
end GeneralMultibrot.ActualALSewnIslandDataFromPalette
