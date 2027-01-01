/- At the repeated closing index of a genuine reverse cycle, retain
the exact selected child lift while re-indexing its type along the
literal child-index equality. No new access is chosen. -/
module
public import GeneralMultibrot.ActualSelectedChildAxisData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def actual_selected_child_axis_reindex {d q r:ℕ}{hd:2≤d}
    {c:ℂ}{a:Fin q→ℂ}{Y:Set ℂ}{K:Fin q→Set ℂ}{T:Fin q→Fin r→Set ℂ}
    {δ C₀ mOuter HOuter:ℝ}
    (M:∀j:Fin q,ActualNextOuterAxisData hd c (a j) Y (K j) (T j) δ C₀ mOuter HOuter)
    {h:Fin q→ℝ}{H C:ℝ}{R:Fin q→ℂ→ℂ}
    (J:∀j:Fin q,ActualNextAxisLink (M j) (h j) H C (R j))
    {i j:Fin q}(e:i=j){θ:ℝ}{γ:ℝ→ℂ}
    (A:ActualSelectedChildAxisData (M i) (J i) θ γ):
    ActualSelectedChildAxisData (M j) (J j) θ γ:=e ▸ A

@[simp] theorem actual_selected_child_axis_reindex_B {d q r:ℕ}{hd:2≤d}
    {c:ℂ}{a:Fin q→ℂ}{Y:Set ℂ}{K:Fin q→Set ℂ}{T:Fin q→Fin r→Set ℂ}
    {δ C₀ mOuter HOuter:ℝ}
    (M:∀j:Fin q,ActualNextOuterAxisData hd c (a j) Y (K j) (T j) δ C₀ mOuter HOuter)
    {h:Fin q→ℝ}{H C:ℝ}{R:Fin q→ℂ→ℂ}
    (J:∀j:Fin q,ActualNextAxisLink (M j) (h j) H C (R j))
    {i j:Fin q}(e:i=j){θ:ℝ}{γ:ℝ→ℂ}
    (A:ActualSelectedChildAxisData (M i) (J i) θ γ):
    (actual_selected_child_axis_reindex M J e A).B=A.B:=by cases e;rfl

def actual_lifted_end_height_reindex {p P:ℂ→ℂ}{h h':ℝ}(e:h=h')
    (L:ActualLiftedEnd p P h):ActualLiftedEnd p P h':=e ▸ L

@[simp] theorem actual_lifted_end_height_reindex_T {p P:ℂ→ℂ}{h h':ℝ}(e:h=h')
    (L:ActualLiftedEnd p P h):(actual_lifted_end_height_reindex e L).T=L.T:=by cases e;rfl

@[simp] theorem actual_lifted_end_height_reindex_T' {p P:ℂ→ℂ}{h h':ℝ}(e:h=h')
    (L:ActualLiftedEnd p P h):(actual_lifted_end_height_reindex e L).T'=L.T':=by cases e;rfl

end GeneralMultibrot.ActualNormalizedFilledEnd
