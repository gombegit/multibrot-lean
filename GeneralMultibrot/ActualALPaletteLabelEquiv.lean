/- Every physical fine component keeps its original finite index;
   the regrouping by the phase is a literal equivalence. -/
module
public import GeneralMultibrot.PrimitivePhysicalCyclicScale
@[expose] public section
noncomputable section
open GeneralMultibrot.PrimitivePhysicalCyclicScale
namespace GeneralMultibrot.ActualALPaletteLabelEquiv
variable {m p:ℕ}[NeZero p]
def paletteLabelEquiv (idx:Fin m→Fin p) :
    (Σ i:ZMod p,{j:Fin m // idx j=phase i})≃Fin m where
  toFun j:=j.2.val
  invFun j:=⟨ZMod.finEquiv p (idx j),⟨j,(ZMod.finEquiv p).symm_apply_apply (idx j) |>.symm⟩⟩
  left_inv j:=by
    obtain ⟨i,j,hj⟩:=j
    have hi:ZMod.finEquiv p (idx j)=i:=by rw[hj];exact (ZMod.finEquiv p).apply_symm_apply i
    subst i
    rfl
  right_inv _:=rfl

end GeneralMultibrot.ActualALPaletteLabelEquiv
