/-  The actual physical Side size and diameter data are exactly
what the uniform normalized PieceQc theorem needs. Affine
normalization does not modify any based mark or path lift. -/
module
public import GeneralMultibrot.ActualB14PieceQcUniformActualRoundAtlas
public import GeneralMultibrot.ActualB14PieceQcAffineConjugation
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4300000

structure PhysicalPieceInput (ι:Type*)[Fintype ι](r R C:ℝ) where
  atlas:RoundAtlas ι r
  data:MarkedRegion (ι:=Option ι) r
  region:data.O=pieDomain atlas.A atlas.B r
  collar:data.φ=pieCollar atlas.A atlas.B
  p0:data.p 0=data.φ none 1
  ub:∀i,dd 0 (data.u i)≤C
  x:ℂ
  s:ℝ
  spos:0<s
  size:∀z,‖atlas.A z‖<r→‖z-x‖<R*s
  bigA:s/R≤diam {z:ℂ|‖atlas.A z‖=1}
  bigB:∀i,s/R≤diam {z:ℂ|‖atlas.B i z‖=1}

def PhysicalPieceInput.affineChart {ι:Type*}[Fintype ι]{r R C:ℝ}(P:PhysicalPieceInput ι r R C):ExactAffineChart:=
  actual_side_normalizer_affine P.x P.spos

/-- The same actual piece in affine normalized coordinates. -/
def PhysicalPieceInput.normalize {ι:Type*}[Fintype ι]{r R C:ℝ}(hR:0<R)(P:PhysicalPieceInput ι r R C):
    PieceInput ι r R C (1/R):=by
  let H:=P.affineChart.e
  let A:=H.symm.trans P.atlas.A
  let B:=fun i=>H.symm.trans (P.atlas.B i)
  let hGeom:=actual_pie_normalized_inputs
    P.atlas.A P.atlas.B P.x P.spos hR P.atlas.nest P.atlas.sib P.atlas.dA P.atlas.dB P.size P.bigA P.bigB
  let hDom:=hGeom.1
  let hφ:=hGeom.2.1
  let hNest:=hGeom.2.2.1
  let hSib:=hGeom.2.2.2.1
  let hHolA:=hGeom.2.2.2.2.1
  let hHolB:=hGeom.2.2.2.2.2.1
  let hSize:=hGeom.2.2.2.2.2.2.1
  let hBigA:=hGeom.2.2.2.2.2.2.2.1
  let hBigB:=hGeom.2.2.2.2.2.2.2.2
  let Q:RoundAtlas ι r:=⟨A,B,hNest,hSib,hHolA,hHolB⟩
  refine {atlas:=Q,data:=P.data.affine P.affineChart,region:=?_,collar:=?_,p0:=?_,ub:=P.ub, size:=hSize,bigA:=hBigA,bigB:=hBigB,srange:=le_rfl}
  · change H '' P.data.O=pieDomain A B r
    rw[P.region];exact hDom.symm
  · funext i w
    change H (P.data.φ i w)=pieCollar A B i w
    rw[P.collar];exact (hφ i w).symm
  · change H (P.data.p 0)=H (P.data.φ none 1)
    rw[P.p0]

/-- Physical comparisons with the actual original universal
cover pins, with one common constant per fixed finite hole count. -/
theorem actual_uniform_pieceqc_physical {ι:Type*}[Fintype ι]{r R C:ℝ}
    (hr:1<r)(hR:0<R)(hC:0≤C):∃K:ℝ,∀(P Q:PhysicalPieceInput ι r R C),
    (∃N:ℝ,∃H:RelativeMap P.data.toRegion Q.data.toRegion N,∀i,H.L (P.data.u i)=Q.data.u i)→
    ∃H:RelativeMap P.data.toRegion Q.data.toRegion K,∀i,H.L (P.data.u i)=Q.data.u i:=by
  obtain ⟨K,hK⟩:=actual_uniform_pieceqc_on_round_atlas (ι:=ι) hr hR hC (one_div_pos.2 hR)
  refine ⟨K,?_⟩
  intro P Q hEx
  obtain ⟨N,H,hMark⟩:=hEx
  have hNorm:∃D:RelativeMap (P.normalize hR).data.toRegion (Q.normalize hR).data.toRegion N,
      ∀i,D.L ((P.normalize hR).data.u i)=(Q.normalize hR).data.u i:=
    ⟨H.affine P.affineChart Q.affineChart,hMark⟩
  obtain ⟨D,hD⟩:=hK (P.normalize hR) (Q.normalize hR) ⟨N,hNorm⟩
  obtain ⟨E,hE⟩:=actual_denormalize_relative_map P.affineChart Q.affineChart D
  exact ⟨E,fun i=>by rw[hE];exact hD i⟩

end GeneralMultibrot.ActualB14PieceQc
