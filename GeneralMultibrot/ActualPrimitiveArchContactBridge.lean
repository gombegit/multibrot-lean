/- The exact boundary predicate of the literal actual source Arch
coincides with its physical frontier-contact predicate, including
the outer complementary island. This is the interface from
actual Sard contacts to genuine finite RouteOrder.Wk. -/
module
public import GeneralMultibrot.ActualPrimitiveGoodLeaves
public import GeneralMultibrot.ActualFiniteContactWalkPassages
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.ActualPrimitiveGoodLeaves
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualPrimitiveArchContactBridge
set_option maxHeartbeats 2000000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

theorem actual_arch_boundary_contact_iff (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)(z:ℂ):
    let A:=actual_source_arch (τ:=τ) O hd hc hO hJ hClosed hSub
    (∃I,z∈A.isle I∧z∉A.intr I)↔sourceContact (τ:=τ) O z:=by
  intro A
  let V:=F₀ ⁻¹' O.U
  have hVo:IsOpen V:=O.Uopen.preimage (iterate_holo d c N₀).continuous
  have hYo(Y:M.level N₀):IsOpen Y.val:=by
    obtain ⟨i,x,hx,hY⟩:=Y.property;rw [hY];exact (M.pre_open hd N₀ i).connectedComponentIn
  constructor
  · rintro ⟨(_|Y),hz,hz'⟩
    · right
      change z∈Vᶜ at hz
      change z∉(closure V)ᶜ at hz'
      rw [frontier,hVo.interior_eq]
      exact ⟨not_not.mp hz',hz⟩
    · left
      refine ⟨Y,?_⟩
      rw [frontier,(hYo Y).interior_eq]
      exact ⟨hz,hz'⟩
  · rintro (⟨Y,hY⟩|hV)
    · refine ⟨some Y,?_⟩
      rw [frontier,(hYo Y).interior_eq] at hY
      exact hY
    · refine ⟨none,?_⟩
      rw [frontier,hVo.interior_eq] at hV
      exact ⟨hV.2,not_not_intro hV.1⟩

/-- The actual Arch finite boundary-contact premise, derived for every
good physical leaf, on any compact subinterval of its real height. -/
theorem actual_arch_finite_contacts (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U){γ:ℝ→ℂ}
    (hf:{y∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) O (γ y)}.Finite)
    {a b:ℝ}(ha:0<a)(hb:b<1):
    (boundaryContacts (actual_source_arch (τ:=τ) O hd hc hO hJ hClosed hSub) γ a b).Finite:=by
  apply hf.subset
  rintro y ⟨hy,hY⟩
  exact ⟨⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩,(actual_arch_boundary_contact_iff (τ:=τ) O hd hc hO hJ hClosed hSub (γ y)).1 hY⟩

end GeneralMultibrot.ActualPrimitiveArchContactBridge
