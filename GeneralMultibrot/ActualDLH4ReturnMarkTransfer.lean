/- Any actual selected canonical/new sewn real pair whose marks
agree in the common physical fine annulus has EXACT same return
mark after the one fixed integer offset of the chosen true return
square. Apply to the reference and every actual good leaf, not
merely a centered absolute value comparison. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalReturnBand
@[expose] public section
open Set Function
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_return_mark_transfer {a b s t f g r:ℝ→ℝ}
    (ha:StrictMono a)(hb:Surjective b)(hAlign:∀x:ℝ,a (f x)=t (b x))
    {j:ℤ}(hRet:∀z:ℝ,r (f z)=s (g (b z))+j)
    {u v:ℝ}(hMark:a u=t v):r u=s (g v)+j:=by
  obtain ⟨z,hz⟩:=hb v
  have he:f z=u:=ha.injective (by rw [hAlign,hz,hMark])
  rw [←he,hRet,hz]

end GeneralMultibrot.ActualDLRealAttachment
