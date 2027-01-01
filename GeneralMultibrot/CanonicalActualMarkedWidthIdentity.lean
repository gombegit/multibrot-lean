/-
Private all-degree Multibrot. Canonical side rectangle width is uniquely
determined by its genuine pair of marked half-plane intervals. This
lets the actual sewn width inequality compare independent real source
and target rectangle constructions without choosing convenient widths.
-/
module
public import GeneralMultibrot.CanonicalMarkedOverflowWidth
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualMarkedWidthIdentity

/-- Same marks, same actual conformal rectangle width, even with
independently constructed conformal charts. -/
theorem actual_same_marked_HP_width {W V:ℝ}{A B:Set ℝ}{F G P Q:ℂ→ℂ}
    (H:FullMarkedHPRectangle W A B F G)(K:FullMarkedHPRectangle V A B P Q):W=V:=by
  have comp (x:ℝ):Tendsto (id:ℂ→ℂ) (𝓝[upperHP] (x:ℂ)) (𝓝 (x:ℂ)):=nhdsWithin_le_nhds
  exact le_antisymm
    (actual_marked_HP_monotone (T:=id) H K differentiableOn_id (mapsTo_id _) (fun x hx=>⟨x,hx,comp x⟩) (fun x hx=>⟨x,hx,comp x⟩))
    (actual_marked_HP_monotone (T:=id) K H differentiableOn_id (mapsTo_id _) (fun x hx=>⟨x,hx,comp x⟩) (fun x hx=>⟨x,hx,comp x⟩))

/-- The transported marked half-plane interval (whether the lower
coordinate or the actual far coordinate) is precisely the one formed
from the transported real endpoints. -/
theorem actual_marked_transport_image {P Q J:ℂ→ℂ}{h k:ℝ}
    (T:EndTransport P Q J h k)(F:ℝ→ℝ)(a b:ℝ):
    (F∘T.k) '' Ioo a b=F '' Ioo (T.k a) (T.k b):=by
  rw [image_comp,T.kc.image_Ioo_of_strictMono T.km]

end GeneralMultibrot.CanonicalActualMarkedWidthIdentity
