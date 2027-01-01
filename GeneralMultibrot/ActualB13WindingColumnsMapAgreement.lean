/- Agreement of homomorphisms on the actual peripheral loops,
from their winding columns and finite rank bound. This lemma
never assumes those loops freely generate the source group. -/
module
public import GeneralMultibrot.ActualB13AbelianizationWindingGeneration
public import GeneralMultibrot.ActualB13ResidualNilpotentMapAgreement
public import GeneralMultibrot.ActualB13FundamentalWindingHom
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

def actualFiniteWindingHom {O:Set ℂ}(p:O){n:ℕ}
    (x:Fin n→ℂ)(hx:∀i,x i∉O):
    FundamentalGroup O p→*Multiplicative (Fin n→ℤ) where
  toFun z:=Multiplicative.ofAdd (fun i=>Multiplicative.toAdd (actualFundamentalWindHom p (hx i) z))
  map_one':=by
    change Multiplicative.ofAdd (fun i=>Multiplicative.toAdd (actualFundamentalWindHom p (hx i) 1))=1
    simp; rfl
  map_mul':=by
    intro a b
    apply congrArg Multiplicative.ofAdd
    funext i
    exact congrArg Multiplicative.toAdd ((actualFundamentalWindHom p (hx i)).map_mul a b)

/-- The signed meridian columns are the standard integral basis,
so the PERIPHERAL subgroup's winding image is all of Z^n. -/
theorem actual_peripheral_winding_columns_surj {G:Type*}[Group G]{n:ℕ}
    (W:G→*Multiplicative (Fin n→ℤ))(m:Fin n→G)
    (hCol:∀i j,Multiplicative.toAdd (W (m i)) j=if i=j then 1 else 0):
    ∀z:Multiplicative (Fin n→ℤ),∃g∈Subgroup.closure (range m),W g=z:=by
  classical
  let S:=Subgroup.closure (range m)
  intro z
  have hM(i:Fin n):W (m i)∈S.map W:=Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (mem_range_self i))
  have hPow(i:Fin n):(W (m i))^(Multiplicative.toAdd z i)∈S.map W:=
    (S.map W).zpow_mem (hM i) _
  let y:=∏i:Fin n,(W (m i))^(Multiplicative.toAdd z i)
  have hy:y∈S.map W:=(S.map W).prod_mem (fun i _=>hPow i)
  have hEq:y=z:=by
    change Multiplicative.toAdd y = Multiplicative.toAdd z
    funext j
    simp [y, toAdd_prod, toAdd_zpow, Finset.sum_apply, zsmul_eq_mul, hCol]
  rw[hEq] at hy
  exact Subgroup.mem_map.1 hy

theorem actual_peripheral_winding_map_agreement {G H:Type*}[Group G][Group H]
    {n:ℕ}(a m:Fin n→G)(hGen:Subgroup.closure (range a)=⊤)
    (W:G→*Multiplicative (Fin n→ℤ))
    (hCol:∀i j,Multiplicative.toAdd (W (m i)) j=if i=j then 1 else 0)
    (F J:G→*H)(hM:∀i,F (m i)=J (m i))
    (hResidual:∀y:H,(∀n:ℕ,y∈(⊤:Subgroup H).lowerCentralSeries n)→y=1):
    F=J:=by
  let S:=Subgroup.closure (range m)
  have hS:=actual_winding_abelianization_generation a hGen W S
    (actual_peripheral_winding_columns_surj W m hCol)
  apply actual_hom_agreement_of_abelian_generating_subset S hS F J
  · have hE:S≤F.eqLocus J:=(Subgroup.closure_le (F.eqLocus J)).2 (by
      rintro x ⟨i,rfl⟩;exact hM i)
    exact fun x hx=>hE hx
  · exact hResidual

end GeneralMultibrot.ActualNormalizedFilledEnd
