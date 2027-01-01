/- Reconstructed topological marked-end interface after workspace loss.
Literal compact ends, not point access or local connectivity. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootStage
@[expose] public section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitiveMarkedCollapse
set_option autoImplicit false

def EndTo (K L:Set ℂ)(f:ℂ→ℂ):Prop :=
  ∀V:Set ℂ,IsOpen V→L⊆V→∃U:Set ℂ,IsOpen U∧K⊆U∧MapsTo f (U\K) V

theorem endTo_id(K:Set ℂ):EndTo K K id:=by
  intro V hV hKV
  exact ⟨V,hV,hKV,fun _ hz=>hz.1⟩

theorem endTo_comp {K L M:Set ℂ}{f g:ℂ→ℂ}
    (hf:EndTo K L f)(hg:EndTo L M g)(hAvoid:MapsTo f Kᶜ Lᶜ):
    EndTo K M (g∘f):=by
  intro V hVo hMV
  obtain ⟨W,hWo,hLW,hgW⟩:=hg V hVo hMV
  obtain ⟨U,hUo,hKU,hfU⟩:=hf W hWo hLW
  exact ⟨U,hUo,hKU,fun z hz=>hgW ⟨hfU hz,hAvoid hz.2⟩⟩

end GeneralMultibrot.ActualPrimitiveMarkedCollapse
