/- Recovery reconstruction of the exact compact physical palette
interface. The construction of thin marked neighborhoods remains
separate; downstream objects are rechecked when the toolchain returns. -/
module
public import GeneralMultibrot.ActualALSewnDiscreteBase
public import GeneralMultibrot.ActualALThinIslandSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualLocalMonodromy GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALSewnSimultaneousMarks
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}

structure IslandData (_D:RegularData R) (Q:Set ℂ) where
  J:Type
  [finiteJ:Finite J]
  C:J→Set ℂ
  sub:∀j,C j⊆A.D
  compact:∀j,IsCompact (C j)
  disj:Pairwise (Disjoint on C)
  all:A.D∩R.G⁻¹'Q=⋃j,C j
  degree:∀w∈Q\punctures R,∀j,{z:ℂ|z∈C j∧R.G z=w}.ncard≤d^τ
  fin:∀w∈Q\punctures R,∀j,{z:ℂ|z∈C j∧R.G z=w}.Finite
  primary:J
  primaryConn:IsPreconnected (C primary)
  primaryOnto:R.G '' C primary=Q
attribute [instance] IslandData.finiteJ

abbrev Core (D:RegularData R){Q:ZMod p→Set ℂ}(C:∀i,IslandData (τ:=τ) D (Q i)):Type:=
  Σi:ZMod p,(C i).J

variable (D:RegularData R)(w:target R){Q:ZMod p→Set ℂ}
variable (C:∀i,IslandData (τ:=τ) D (Q i))

/-- Reconstruct common-base marks after the actual open collar
neighborhoods and the physical orbit bound have been obtained.
Rank and generators are obtained from the genuine local topology;
primary sheets are actual preimages of regular points of the core. -/
theorem actual_marks_from_local_geometry (V:ZMod p→Set ℂ)
    (hVo:∀i,IsOpen (V i))(hQV:∀i,Q i⊆V i)
    (hRank:∀i,GeneralMultibrot.RouteOrder.Gen τ (localRegion R (V i)))
    (hPoint:∀i,(Q i\punctures R).Nonempty)
    (hQD:∀i,Q i⊆B.D)
    (hOrbit:∀i (x:localRegion R (V i)) (γ:Path.Homotopic.Quotient w (x:target R)),
      (x:target R).val∈Q i→∀a:Sheet w,(MulAction.orbit (commonLocal D.cover x γ) a).ncard≤d^τ):
    ∃M:LocalMarks (p:=p) (τ:=τ) D w,
      M.V=V∧(∀i,(M.x i:target R).val∈Q i)∧
      ∀i,(sheetAt D w M i (M.primary i):ℂ)∈(C i).C (C i).primary:=by
  choose v hv using hPoint
  let x:∀i,localRegion R (V i):=fun i=>⟨⟨v i,hQD i (hv i).1,(hv i).2⟩,hQV i (hv i).1⟩
  letI:=isPathConnected_iff_pathConnectedSpace.1 D.targetPath
  let γ:∀i,Path.Homotopic.Quotient w (x i:target R):=fun i=>
    Path.Homotopic.Quotient.mk ((PathConnectedSpace.joined _ _).somePath)
  choose L hL hGen hLoops using fun i=>common_generators_of_actual_rank D.cover (hRank i) (x i) (γ i)
  have hP(i:ZMod p):∃z∈(C i).C (C i).primary,R.G z=v i:=by
    have hmem : v i ∈ R.G '' (C i).C (C i).primary := by
      rw [(C i).primaryOnto]
      exact (hv i).1
    exact hmem
  choose z hz hzeq using hP
  let a:∀i,(proj R)⁻¹'{(x i:target R)}:=fun i=>
    ⟨⟨z i,(C i).sub _ (hz i),by
      change R.G (z i) ∈ target R
      rw [hzeq i]
      exact (x i:target R).property⟩,Subtype.ext (hzeq i)⟩
  let prim:ZMod p→Sheet w:=fun i=>fiberTransport D.cover (γ i).symm (a i)
  let M:LocalMarks (p:=p) (τ:=τ) D w:=
    ⟨V,hVo,x,γ,L,hL,hGen,hLoops,fun i=>hOrbit i (x i) (γ i) (hv i).1,prim⟩
  refine ⟨M,rfl,fun i=>(hv i).1,?_⟩
  intro i
  change ((fiberTransport D.cover (γ i).symm).symm (fiberTransport D.cover (γ i).symm (a i)):ℂ)∈_
  rw[Equiv.symm_apply_apply]
  exact hz i

end GeneralMultibrot.ActualALSewnSimultaneousMarks
