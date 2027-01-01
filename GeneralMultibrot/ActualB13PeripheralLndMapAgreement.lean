/- Actual F/Ψ comparison on the entire finite puncture
complement from their identical full based meridian classes.
All maps descend to actual Mathlib fundamental groups, with
literal basepoint equality and exact Path.Homotopic conversion.
Residual nilpotence of the TARGET group is explicitly retained. -/
module
public import GeneralMultibrot.ActualB13WindingColumnsMapAgreement
public import GeneralMultibrot.ActualB13RankBoundIndexedGenerators
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex CategoryTheory
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

/-- A physical continuous map of complements with its actual
literal basepoint equality. -/
structure BasedComplementMap (O O':Set ℂ)(p:O)(p':O') where
  F:ℂ→ℂ
  continuous:Continuous F
  maps:MapsTo F O O'
  base:F (p:ℂ)=(p':ℂ)

namespace BasedComplementMap
variable {O O':Set ℂ}{p:O}{p':O'}(D:BasedComplementMap O O' p p')

def submap:C(O,O'):=⟨fun z=>⟨D.F z,D.maps z.2⟩,
  (D.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem submap_base:D.submap p=p':=Subtype.ext D.base

def induced:FundamentalGroup O p→*FundamentalGroup O' p':=
  FundamentalGroup.mapOfEq D.submap D.submap_base

theorem full_mapped {g:ℝ→ℂ}(G:FullPath O (p:ℂ) (p:ℂ) g):
    FullPath O' (p':ℂ) (p':ℂ) (D.F∘g):=by
  have h:=G.compOn D.continuous.continuousOn D.maps
  simpa only[D.base] using h

theorem induced_fullPath {g:ℝ→ℂ}(G:FullPath O (p:ℂ) (p:ℂ) g):
    D.induced (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (fullPathSubtype G p.2 p.2)))=
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (fullPathSubtype (D.full_mapped G) p'.2 p'.2)):=by
  unfold induced
  rw[FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
    ←Path.Homotopic.Quotient.mk_cast]
  congr 2

end BasedComplementMap

theorem actual_based_complement_induced_equal_of_meridians
    {O O':Set ℂ}{p:O}{p':O'}(F J:BasedComplementMap O O' p p')
    {n:ℕ}(hGen:Gen n O)
    (x:Fin n→ℂ)(hx:∀i,x i∉O)
    (m:Fin n→ℝ→ℂ)
    (hM:∀i,FullPath O (p:ℂ) (p:ℂ) (m i))
    (hCol:∀i j,wind (m i) (x j)=if i=j then 1 else 0)
    (hRel:∀i,Lnd O' (F.F∘m i) (J.F∘m i))
    (hResidual:∀z:FundamentalGroup O' p',
      (∀k:ℕ,z∈(⊤:Subgroup (FundamentalGroup O' p')).lowerCentralSeries k)→z=1):
    F.induced=J.induced:=by
  obtain ⟨a,ha⟩:=actual_rank_bound_indexed_generators hGen p
  let C (i:Fin n):FundamentalGroup O p:=
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (fullPathSubtype (hM i) p.2 p.2))
  let W:=actualFiniteWindingHom p x hx
  have hC:∀i j,Multiplicative.toAdd (W (C i)) j=if i=j then 1 else 0:=by
    intro i j
    have h:=actualFundamentalWindHom_fullPath p.2 (hx j) (hM i)
    change ((Multiplicative.toAdd (W (C i)) j:ℤ):ℂ)=wind (m i) (x j) at h
    rw[hCol i j] at h
    split_ifs at h⊢ with he <;> exact_mod_cast h
  have hCJ(i:Fin n):F.induced (C i)=J.induced (C i):=by
    dsimp[C]
    rw[F.induced_fullPath,J.induced_fullPath]
    have h:=actual_full_lnd_path_homotopic (F.full_mapped (hM i))
      (J.full_mapped (hM i)) p'.2 p'.2 (hRel i)
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)
  exact actual_peripheral_winding_map_agreement a C ha W hC F.induced J.induced hCJ hResidual

/-- The induced equality means literal full based path classes,
not only their abelianization or their finite sheet endpoint. -/
theorem actual_based_complement_full_loop_agreement
    {O O':Set ℂ}{p:O}{p':O'}(F J:BasedComplementMap O O' p p')
    (hEq:F.induced=J.induced)
    {g:ℝ→ℂ}(G:FullPath O (p:ℂ) (p:ℂ) g):
    Lnd O' (F.F∘g) (J.F∘g):=by
  let α:=FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (fullPathSubtype G p.2 p.2))
  have e:F.induced α=J.induced α:=congrArg (fun f=>f α) hEq
  dsimp[α] at e
  rw[F.induced_fullPath,J.induced_fullPath] at e
  have e':Path.Homotopic.Quotient.mk (fullPathSubtype (F.full_mapped G) p'.2 p'.2)=
      Path.Homotopic.Quotient.mk (fullPathSubtype (J.full_mapped G) p'.2 p'.2):=
    congrArg FundamentalGroup.toPath e
  exact actual_path_homotopic_full_lnd (F.full_mapped G) (J.full_mapped G)
    p'.2 p'.2 (Path.Homotopic.Quotient.eq.1 e')

end GeneralMultibrot.ActualNormalizedFilledEnd
