module
public import GeneralMultibrot.ActualALSewnPaletteFiber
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

include hd hCK hDK hOnto hAll hCd hDc hDconn hDd hDegree hIdx in
def islandData(i:ZMod p):IslandData (τ:=τ) Reg (B.H '' C (phase i)) where
  J:=Label idx i
  finiteJ:=inferInstance
  C:=fun j=>A.H '' D j.val
  sub:=fun j=>((image_mono (hDK j.val)).trans A.HC.le).trans A.CD
  compact:=fun j=>(hDc j.val).image A.H.continuous
  disj:=fun j k hne=>disjoint_left.2 (by
    rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact disjoint_left.1 (hDd (fun hh=>hne (Subtype.ext hh))) hu ((A.H.injective he) ▸ hv))
  all:=actual_sewn_palette_exact R C D idx hCK hDK hCd hOnto hAll i
  degree:=fun w hw j=>(actual_sewn_palette_fiber R C D idx hCK hDK hOnto hDegree hd i j hw).2
  fin:=fun w hw j=>(actual_sewn_palette_fiber R C D idx hCK hDK hOnto hDegree hd i j hw).1
  primary:=⟨prim (phase i),hIdx (phase i)⟩
  primaryConn:=(hDconn (prim (phase i))).image A.H A.H.continuous.continuousOn
  primaryOnto:=by rw[actual_sewn_palette_image R C D idx hCK hDK hOnto,hIdx]
end GeneralMultibrot.ActualALSewnIslandDataFromPalette
