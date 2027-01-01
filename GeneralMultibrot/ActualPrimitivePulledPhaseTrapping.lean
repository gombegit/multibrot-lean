/- Exact physical phase trapping from properly pulled open collars.
No global injectivity of the return, no hypothetical equality of
the original and virtual little fills is used. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.Monoid
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric
namespace GeneralMultibrot.ActualPrimitivePulledPhaseTrapping

theorem actual_pulled_phase_trapping {F:ℂ→ℂ}(hF:Continuous F)
    {p i:ℕ}(hip:i≤p){U V W:Set ℂ}(hU:IsPreconnected U)
    (hW:IsOpen W)(hV:IsOpen V)
    (hMark:∃z∈U,F^[i] z∈W)
    (hReturn:MapsTo (F^[p]) U V)
    (hFront:∀z∈frontier W,F^[p-i] z∉V):
    F^[i] ''U⊆W:=by
  let A:=F^[i] ''U
  have hA:IsPreconnected A:=hU.image _ (hF.iterate i).continuousOn
  have hAvoid:Disjoint A (frontier W):=by
    apply disjoint_left.2
    rintro _ ⟨z,hz,rfl⟩ hfr
    have h:=hFront _ hfr
    rw[←iterate_add_apply,Nat.sub_add_cancel hip] at h
    exact h (hReturn hz)
  obtain ⟨z,hz,hzW⟩:=hMark
  have hCov:A⊆W∪(closure W)ᶜ:=by
    intro x hx
    by_cases hxW:x∈W
    · exact Or.inl hxW
    · exact Or.inr (fun h=>disjoint_left.1 hAvoid hx (hW.frontier_eq.symm▸⟨h,hxW⟩))
  intro w hw
  by_contra hn
  have hwout:w∈(closure W)ᶜ:=fun h=>disjoint_left.1 hAvoid hw (hW.frontier_eq.symm▸⟨h,hn⟩)
  obtain ⟨v,hv,hvw⟩:=hA W (closure W)ᶜ hW isClosed_closure.isOpen_compl hCov
    ⟨F^[i] z,mem_image_of_mem _ hz,hzW⟩ ⟨w,hw,hwout⟩
  exact hvw.2 (subset_closure hvw.1)

end GeneralMultibrot.ActualPrimitivePulledPhaseTrapping
