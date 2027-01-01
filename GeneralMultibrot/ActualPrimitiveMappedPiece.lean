/- Literal Piece from a mapped raw block: the middle interval
is exactly [1/3,2/3], not an independently reparametrized arc.
The true physical inverse map is applied to the same raw family. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalConcMap
public import GeneralMultibrot.ActualPrimitiveConcPiece
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
public import GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitivePhysicalConcMap
namespace GeneralMultibrot.ActualPrimitiveMappedPiece
set_option maxHeartbeats 1400000

def leftThird:I:=⟨1/3,by norm_num,by norm_num⟩
def rightThird:I:=⟨2/3,by norm_num,by norm_num⟩
def piece(a:C(I,ℂ)):Piece (S:=ℂ):=
  ⟨a,leftThird,rightThird,by norm_num [leftThird],by norm_num [rightThird],by norm_num [leftThird,rightThird]⟩

theorem actual_piece_raw_eq {X:Set ℂ}{f:ℂ→ℂ}(hf:ContinuousOn f X)
    (a γ:C(I,ℂ))(hγ:∀t,γ t∈X)
    (hRaw:∀u:I,a (clos (middleAt u))=f (γ u)):
    (piece a).raw=mapPath hf γ:=by
  ext u
  rw [mapPath_apply hf γ hγ]
  change a (lerpParam leftThird rightThird u)=f (γ u)
  have he:lerpParam leftThird rightThird u=clos (middleAt u):=by
    apply Subtype.ext
    change (1-(u:ℝ))*(1/3)+(u:ℝ)*(2/3)=(1+(u:ℝ))/3
    ring
  rw [he,hRaw]
end GeneralMultibrot.ActualPrimitiveMappedPiece
#print axioms GeneralMultibrot.ActualPrimitiveMappedPiece.actual_piece_raw_eq
