/- B13 proper-end classes and the actual B10 full fixed-end
physical class are exactly compatible when the terminal point
is not removed. Same literal cat, Pth and disk projection. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.ActualB10PathHomotopyClass
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 1500000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_B10_same_class_is_landed {O:Set ℂ}{g h:ℝ→ℂ}
    (S:SameClass O g h):Lnd O g h:=by
  obtain ⟨H,Hc,Hm,HE,HF⟩:=S
  exact ⟨H,Hc,Hm.mono_left (prod_mono_right landed_sub),HE,HF⟩

theorem actual_landed_class_is_B10_same_class {O:Set ℂ}{g h:ℝ→ℂ}
    (S:Lnd O g h)(hEnd:g 1∈O):SameClass O g h:=S.full_square hEnd

theorem actual_full_path_iff_B10_pth {O:Set ℂ}{a b:ℂ}{g:ℝ→ℂ}:
    FullPath O a b g↔Pth O a b g:=Iff.rfl

theorem actual_join_eq_B10_cat (g h:ℝ→ℂ):
    join g h=GeneralMultibrot.UnboundedNoWinding.cat g h:=rfl

end GeneralMultibrot.ActualB13LandedPathClass
