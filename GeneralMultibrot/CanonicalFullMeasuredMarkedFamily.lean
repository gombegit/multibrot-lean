/-
Private general-degree Multibrot. Construct the entire measured
canonical diagram using the genuine full forward marked coordinates.
All physical rectangle maps retain their exact central embedding,
disjointness and intrinsic widths, and both ideal sides have full
within-rectangle approach. This supplies the actual hPoint needed
for the S4 whole-sheet count and AL metric transfer, not a schematic
boundary extension.
-/
module
public import GeneralMultibrot.CanonicalFullMarkedFlower
public import GeneralMultibrot.CanonicalMeasuredMarkedFamily

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1600000

theorem actual_full_measured_marked_family {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){m:ℕ}(a:Fin m→Arc P h)(hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j)):
    ∃D:MeasuredCanonicalFamily H a,∃M:∀i,FullMarkedFlower H (a i),
      (∀i,D.R i=(M i).M.R)∧
      (∀i x,x∈Ioo 0 (D.X i)→∀O∈N (a i).e,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
      ∀i x,x∈Ioo 0 (D.X i)→∀O∈N (a i).f,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I):=by
  let M:∀i,FullMarkedFlower H (a i):=fun i=>Classical.choice (exists_full_marked_flower H (a i))
  obtain ⟨D,hR⟩:=actual_measured_family_with_chosen_rectangles H a hneq (fun i=>(M i).M.R)
  have hX:∀i,D.X i=max 0 ((M i).M.R.W-2):=fun i=>by rw [D.width_eq,hR]
  have hq:∀i,D.q i=(fun z=>P (a i).e ((M i).M.R.Φ (z+1))):=by
    intro i;funext z;rw [D.chart_eq,hR]
  refine ⟨D,M,hR,?_,?_⟩
  · intro i x hx O hO
    rw [hX i,hq i]
    exact full_marked_trimmed_physical_low (M i) (hX i ▸ hx) hO
  · intro i x hx O hO
    rw [hX i,hq i]
    exact full_marked_trimmed_physical_high (M i) (hX i ▸ hx) hO

end GeneralMultibrot.CanonicalIdeal
