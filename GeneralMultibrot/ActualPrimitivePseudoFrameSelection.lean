/- Actual finite source sheet census is nonempty and admits one
literal complete Fin label, yielding the same measured regular
Galois frame. No abstract global sheet number is chosen. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
namespace GeneralMultibrot.ActualPrimitivePseudoFrameSelection
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "x₀"=>commonPoint (τ:=τ) O

include hd in
theorem actual_sheet_label_exists:
    ∃m:ℕ,Nonempty (Fin (m+1)≃↥(Sheet (τ:=τ) O)):=by
  letI:PathConnectedSpace X₀:=XpathConnected (τ:=τ) O
  letI:PathConnectedSpace E₀:=EpathConnected (τ:=τ) O hd
  let z:E₀:=Classical.choice inferInstance
  let γ:=PathConnectedSpace.somePath (π₀ z) x₀
  let hp:=covered (τ:=τ) O hd
  obtain ⟨L,hL,hL0⟩:=hp.exists_path_lifts γ.toContinuousMap z γ.source
  have hz:π₀ (L 1)=x₀:=(congrFun hL 1).trans γ.target
  letI:Nonempty ↥(Sheet (τ:=τ) O):=⟨⟨L 1,hz⟩⟩
  letI:Finite ↥(Sheet (τ:=τ) O):=sheet_finite (τ:=τ) O hd
  letI:Fintype ↥(Sheet (τ:=τ) O):=Fintype.ofFinite _
  let m:=Fintype.card ↥(Sheet (τ:=τ) O)-1
  have hpos:0<Fintype.card ↥(Sheet (τ:=τ) O):=Fintype.card_pos
  have hm:Fintype.card ↥(Sheet (τ:=τ) O)=m+1:=by exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos.ne')).symm
  exact ⟨m,⟨(Fintype.equivFinOfCardEq hm).symm⟩⟩

theorem actual_pseudo_measured_galois_frame_exists:
    ∃m:ℕ,∃u:Fin (m+1)≃↥(Sheet (τ:=τ) O),Nonempty (FrameData O hd u):=by
  obtain ⟨m,⟨u⟩⟩:=actual_sheet_label_exists (τ:=τ) O hd
  exact ⟨m,u,actual_pseudo_galois_frame_data O hd u⟩
end GeneralMultibrot.ActualPrimitivePseudoFrameSelection
