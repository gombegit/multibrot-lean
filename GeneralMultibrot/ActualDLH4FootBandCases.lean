/- The one true aligned real foot interval gives exactly the
geometry's signed spiral inequalities, or its bounded-turn
non-spiral condition, without replacing integer degree-one
real marks by an affine approximation. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalFootBand
@[expose] public section
open Set
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_foot_band_signed_cases {a b x y:ℝ}(hW:b-a≤1)
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)
    (hCase:(-18≤a∧b≤18)∨17<a∨b< -17):
    (|x|≤18∧|y|≤18)∨(17<x∧y≤x+1)∨(x< -17∧x-1≤y):=by
  rcases hCase with h|h|h
  · exact Or.inl ⟨abs_le.2 ⟨by linarith [hx.1,h.1],by linarith [hx.2,h.2]⟩,
      abs_le.2 ⟨by linarith [hy.1,h.1],by linarith [hy.2,h.2]⟩⟩
  · exact Or.inr (Or.inl ⟨h.trans hx.1,by linarith [hy.2,hx.1]⟩)
  · exact Or.inr (Or.inr ⟨hx.2.trans h,by linarith [hx.2,hy.1]⟩)

end GeneralMultibrot.ActualDLRealAttachment
