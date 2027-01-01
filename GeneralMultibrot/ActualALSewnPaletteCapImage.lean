module
public import GeneralMultibrot.ActualALSewnSimultaneousMarks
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

include hCK hDK hOnto in theorem actual_palette_cap_return(j:Fin m){z:ℂ}(hz:z∈D j):
    R.G (A.H z)=B.H (((criticalIter d c)^[t]) z):=by
  have hK:z∈K:=hDK j hz
  have hA:A.H z∈A.C:=A.HC ▸ mem_image_of_mem _ hK
  have hF:((criticalIter d c)^[t]) z∈K':=hCK _ (hOnto j ▸ mem_image_of_mem _ hz)
  have hB:B.H (((criticalIter d c)^[t]) z)∈B.C:=B.HC ▸ mem_image_of_mem _ hF
  apply B.Qcap.injOn (R.cap hA) hB
  rw[R.rel _ (A.CD hA),show A.Q (A.H z)=z from A.QH (A.KV hK),show B.Q (B.H (((criticalIter d c)^[t]) z))=((criticalIter d c)^[t]) z from B.QH (B.KV hF)]
include hCK hDK hOnto in theorem actual_sewn_palette_image(j:Fin m):
    R.G '' (A.H '' D j)=B.H '' C (idx j):=by
  ext z
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,hOnto j ▸ mem_image_of_mem _ hv,(actual_palette_cap_return R C D idx hCK hDK hOnto j hv).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩:=show w∈((criticalIter d c)^[t]) '' D j from hOnto j ▸ hw
    exact ⟨A.H v,mem_image_of_mem _ hv,(actual_palette_cap_return R C D idx hCK hDK hOnto j hv).trans (congrArg B.H he)⟩
abbrev Label (i:ZMod p):Type:={j:Fin m//idx j=phase i}
end GeneralMultibrot.ActualALSewnIslandDataFromPalette
