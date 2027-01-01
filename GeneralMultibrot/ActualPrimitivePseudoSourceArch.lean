/- Literal true closed Arch of the full corrected finite source,
with precise outer complementary island. Unlike the polynomial case,
the outer source need not itself be a Green equipotential. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoClosedComponents
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoClosedComponents
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualPrimitivePseudoSourceArch
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
local notation "F"=>(criticalIter d c∘φ)
local notation "G"=>F^[n]

def actual_pseudo_source_arch (O:Outer M)(hd:2≤d)
    (hReg:interior (closure O.U)=O.U)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U):Arch ℂ (Option (M.level n)):=by
  let V:=G⁻¹'O.U
  have hF:Continuous G:=(iterate_proper (c:=c) (φ:=φ) hd n).continuous
  have hFo:IsOpenMap G:=iterate_open (c:=c) (φ:=φ) hd n
  have hVo:IsOpen V:=O.Uopen.preimage hF
  have hVr:interior (closure V)=V:=by
    change interior (closure (G⁻¹'O.U))=G⁻¹'O.U
    rw[←hFo.preimage_closure_eq_closure_preimage hF,
      ←hFo.preimage_interior_eq_interior_preimage hF,hReg]
  have hBound(Y:M.level n):closure Y.val⊆V:=by
    obtain ⟨i,x,hx,hY⟩:=Y.property
    have hMap:MapsTo G Y.val (M.B i):=by rw[hY];exact connectedComponentIn_subset _ _
    exact fun z hz=>hSub i ((hMap.closure hF) hz)
  let I:Option (M.level n)→Set ℂ:=fun a=>match a with|none=>Vᶜ|some Y=>closure Y.val
  let U:Option (M.level n)→Set ℂ:=fun a=>match a with|none=>(closure V)ᶜ|some Y=>Y.val
  haveI:=M.actual_level_finite hd n
  refine ⟨I,U,univ,inferInstance,?_,?_,?_,?_,?_⟩
  · rintro (_|Y)
    · exact hVo.isClosed_compl
    · exact isClosed_closure
  · rintro (_|Y)
    · exact isClosed_closure.isOpen_compl
    · exact (M.level_geometry hd n Y).1
  · rintro (_|A) (_|B) z hz hz'
    · rfl
    · exact False.elim (hz (hBound B hz'))
    · exact False.elim (hz' (hBound A hz))
    · congr 1
      by_contra hne
      exact disjoint_left.1 (actual_pseudo_level_closed_disjoint hd hJ hClosed hne) hz hz'
  · rintro (_|Y)
    · exact compl_subset_compl.mpr subset_closure
    · exact subset_closure
  · rintro (_|Y)
    · change Vᶜ⊆closure ((closure V)ᶜ)
      rw[closure_compl,hVr]
    · exact subset_rfl
end GeneralMultibrot.ActualPrimitivePseudoSourceArch
