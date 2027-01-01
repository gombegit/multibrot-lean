/- Literal actual compact finer representative and raw-middle interval. -/
module
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
@[expose] public section
noncomputable section
open Set Topology unitInterval
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
namespace GeneralMultibrot.ActualPrimitiveRawConcDeform
structure Piece {S:Type*}[TopologicalSpace S] where
  a:C(I,S)
  l:I
  r:I
  lpos:0<(l:ℝ)
  rlt:(r:ℝ)<1
  lr:l<r
def Piece.raw {S:Type*}[TopologicalSpace S](p:Piece (S:=S)):C(I,S):=restrictPath p.a p.l p.r
end GeneralMultibrot.ActualPrimitiveRawConcDeform
