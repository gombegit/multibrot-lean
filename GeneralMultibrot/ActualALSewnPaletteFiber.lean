module
public import GeneralMultibrot.ActualALSewnPaletteExact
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

include hCK hDK hOnto hDegree hd in theorem actual_sewn_palette_fiber(i:ZMod p)(j:Label idx i)
    {w:ℂ}(hw:w∈(B.H '' C (phase i))\punctures R):
    {z:ℂ|z∈A.H '' D j.val∧R.G z=w}.Finite∧
    {z:ℂ|z∈A.H '' D j.val∧R.G z=w}.ncard≤d^τ:=by
  obtain ⟨v,hv,rfl⟩:=hw.1
  have hReg:v∉criticalValueSet d c t:=fun h=>hw.2 ⟨v,⟨hCK _ hv,h⟩,rfl⟩
  have hEq:A.H '' {z:ℂ|z∈D j.val∧((criticalIter d c)^[t]) z=v}=
      {z:ℂ|z∈A.H '' D j.val∧R.G z=B.H v}:=by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨mem_image_of_mem _ hu.1,(actual_palette_cap_return R C D idx hCK hDK hOnto j.val hu.1).trans (congrArg B.H hu.2)⟩
    · rintro ⟨⟨u,hu,rfl⟩,he⟩
      exact ⟨u,⟨hu,B.H.injective ((actual_palette_cap_return R C D idx hCK hDK hOnto j.val hu).symm.trans he)⟩,rfl⟩
  rw[←hEq,Set.ncard_image_of_injective _ A.H.injective]
  have hSub:{z:ℂ|z∈D j.val∧((criticalIter d c)^[t]) z=v}⊆((criticalIter d c)^[t]) ⁻¹'{v}:=fun _ hz=>hz.2
  exact ⟨((actual_iterate_finite_fiber hd c t v).subset hSub).image A.H,
    hDegree j.val v (j.property.symm ▸ hv) hReg⟩
end GeneralMultibrot.ActualALSewnIslandDataFromPalette
