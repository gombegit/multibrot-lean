/- Reindexing one chosen moved family keeps its literal P,D,R,u,g,
all pointwise/Joint estimates and all reference analytic charts. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction (tanRestrict)
namespace GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
set_option autoImplicit false

def reindex_common_moved_family {d:ℕ}{hd:2≤d}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}
    {q₀:Tan d X}{S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (M:CommonMovedFamily hd S labels)(φ:ℕ→ℕ)(hφ:StrictMono φ):
    CommonMovedFamily hd S (labels∘φ):=by
  let reindex:ℕ × Tan d (cap d y H S.s)→ℕ × Tan d (cap d y H S.s):=fun k=>(φ k.1,k.2)
  have hIdx:Tendsto reindex (atTop×ˢ𝓝 (tanRestrict S.sub q₀)) (atTop×ˢ𝓝 (tanRestrict S.sub q₀)):=
    (hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  exact {
    pbase:=M.pbase∘φ,R:=M.R∘φ,βR:=M.βR∘φ,G:=M.G,D:=M.D∘reindex,u:=M.u∘reindex,
    baseLim:=M.baseLim.comp hφ.tendsto_atTop,
    RJ:=fun z=>(M.RJ z).at (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd,
    RI:=fun z=>(M.RI z).at (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd,
    G0:=M.G0,GExt:=M.GExt,baseData:=fun j=>M.baseData (φ j),
    Dsmall:=fun ε hε=>hIdx.eventually (M.Dsmall ε hε),uLim:=M.uLim.comp hIdx,
    r:=M.r,Bound:=M.Bound,rPos:=M.rPos,BoundPos:=M.BoundPos,room:=M.room,
    g:=M.g∘φ,ana:=fun j=>M.ana (φ j),bounded:=fun j=>M.bounded (φ j),
    pointwise:=fun q hq=>(M.pointwise q hq).comp hφ.tendsto_atTop,
    joint:=fun j q hq v hv ht=>M.joint (φ j) q hq v hv ht,
    data:=fun j q hq=>M.data (φ j) q hq}
end GeneralMultibrot.ActualPrimitiveReindexCommonMovedFamily
