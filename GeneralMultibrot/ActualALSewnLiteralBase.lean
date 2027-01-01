/- Recovery reconstruction: true sewn regular discrete data inserted
into quantitative Base. Physical flow/class geometry remains explicit,
as a separate genuine measurable walk construction. -/
module
public import GeneralMultibrot.ActualALSewnThinFiberBound
public import GeneralMultibrot.PrimitiveWalkLossFullA
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory ENNReal
open scoped Classical Finset
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnThinFiberBound GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.PrimitiveLocalGeneratorIndex
open GeneralMultibrot.PrimitiveActualLocalMonodromy (commonLocal)
namespace GeneralMultibrot.ActualALSewnLiteralBase
set_option maxHeartbeats 3300000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A₀:FilledEnd Y K}{B₀:FilledEnd Y' K'}
variable {R:MarkedReturn A₀ B₀ ((criticalIter d c)^[t]) e}
variable (D:RegularData R)(w₀:target R)(M:LocalMarks (p:=p) (τ:=τ) D w₀)
variable {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)

structure ActualLeafGeometry where
  Seg:Type
  sSrc:Seg→(Disk D w₀ M)
  sTgt:Seg→Option (Disk D w₀ M)
  proj:Seg→Option A.Arc
  proj_src:∀ s α,proj s=some α→A.asrc α=ov D w₀ M (sSrc s)
  proj_tgt:∀ s α,proj s=some α→∃ Y,sTgt s=some Y∧ov D w₀ M Y=A.atgt α
  lift_card:∀Y α,{s|sSrc s=Y∧proj s=some α}.encard≤deg D w₀ M Y
  Leaf:Type
  [mLeaf:MeasurableSpace Leaf]
  μ:Measure Leaf
  [finμ:IsFiniteMeasure μ]
  noatom:∀ℓ,μ {ℓ}=0
  start:Leaf→ZMod p
  slen:Leaf→ℕ
  slen_pos:∀ℓ,0<slen ℓ
  seg:Leaf→ℕ→Seg
  seg_start:∀ℓ,sSrc (seg ℓ 0)=(fun i=>dk D w₀ M i (M.primary i)) (start ℓ)
  chain:∀ℓ j,j+1<slen ℓ→sTgt (seg ℓ j)=some (sSrc (seg ℓ (j+1)))
  trim:∀ℓ j,1≤j→j<slen ℓ→∀i,sSrc (seg ℓ j)≠(fun i=>dk D w₀ M i (M.primary i)) i
  piece:Leaf→ℕ→Set ℝ
  piece_meas:∀ℓ j,MeasurableSet (piece ℓ j)
  piece_sub:∀ℓ j,piece ℓ j⊆Ioo 0 1
  piece_disj:∀ℓ j j',j<slen ℓ→j'<slen ℓ→j≠j'→Disjoint (piece ℓ j) (piece ℓ j')
  UN:Type
  [mUN:MeasurableSpace UN]
  AN:Measure UN
  flow:Flow μ AN (ENNReal.ofReal κ)
  end_metric:∀(Y:Disk D w₀ M)(F:Finset A.Arc),(∀α∈F,A.asrc α=ov D w₀ M Y)→
    ∃ρ:UN→ℝ≥0∞,Measurable ρ∧
    ∫⁻ y,ρ y^2 ∂AN≤ENNReal.ofReal (deg D w₀ M Y*(A.lw (ov D w₀ M Y)-∑α∈F,A.X α+2*#F+2))∧
    ∀ℓ j,j<slen ℓ→sSrc (seg ℓ j)=Y→(∀α∈F,proj (seg ℓ j)≠some α)→1≤flow.len ρ ℓ (piece ℓ j)

attribute [instance] ActualLeafGeometry.mLeaf ActualLeafGeometry.finμ ActualLeafGeometry.mUN

def actual_base {Dmax:ℕ}(hD:d^τ≤Dmax)(G:ActualLeafGeometry D w₀ M A):
    Base p τ Dmax κ w Wout Cerr:=by
  let L:=M.L
  letI:Finite (Sheet w₀):=(D.fiberFinite w₀).to_subtype
  refine {
    toArcs:=A
    Sheet:=Sheet w₀
    finSheet:=inferInstance
    nc:=nc L
    idx:=idx L
    card_idx:=card_idx_actual L M.rank
    loop:=loop L
    MonGroup:=monodromyGroup D.cover w₀
    loop_mem:=fun k hk=>loop_mem_global L _ M.loops hk
    trans:=actual_global_trans D w₀
    Disk:=Disk D w₀ M
    ov:=ov D w₀ M
    dk:=dk D w₀ M
    over_dk:=over_dk D w₀ M
    dk_surj:=dk_surj D w₀ M
    dk_eq:=?_
    deg:=deg D w₀ M
    deg_le:=fun I=>(ActualALSewnDiscreteBase.deg_le D w₀ M I).trans hD
    comp_deg:=?_
    prim:=fun i=>dk D w₀ M i (M.primary i)
    over_prim:=fun _=>rfl
    Seg:=G.Seg
    sSrc:=G.sSrc
    sTgt:=G.sTgt
    proj:=G.proj
    proj_src:=G.proj_src
    proj_tgt:=G.proj_tgt
    lift_card:=G.lift_card
    Leaf:=G.Leaf
    mLeaf:=G.mLeaf
    μ:=G.μ
    finμ:=G.finμ
    noatom:=G.noatom
    start:=G.start
    slen:=G.slen
    slen_pos:=G.slen_pos
    seg:=G.seg
    seg_start:=G.seg_start
    chain:=G.chain
    trim:=G.trim
    piece:=G.piece
    piece_meas:=G.piece_meas
    piece_sub:=G.piece_sub
    piece_disj:=G.piece_disj
    UN:=G.UN
    mUN:=G.mUN
    AN:=G.AN
    flow:=G.flow
    end_metric:=G.end_metric }
  · intro i a b
    rw[local_image,M.gen]
    exact dk_eq D w₀ M i a b
  · intro i a
    rw[local_image,M.gen]
    exact (actual_degree_at_mark D w₀ M i a).symm

theorem actual_base_local_group {Dmax:ℕ}(hD:d^τ≤Dmax)(G:ActualLeafGeometry D w₀ M A)(i:ZMod p):
    (actual_base D w₀ M A hD G).H i=commonLocal D.cover (M.x i) (M.γ i):=by
  change Subgroup.closure (loop M.L '' {k|k<nc M.L∧idx M.L k=i})=_
  rw[local_image]
  exact M.gen i
end GeneralMultibrot.ActualALSewnLiteralBase
