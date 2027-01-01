/- Actual countable indexed local trivializations of the true finite
regular-frame factor. The label count is precisely its actual
stabilizer degree and no extra synthetic copy is introduced. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCountableCharts
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePseudoFiniteCoverFactorProper
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts
namespace GeneralMultibrot.ActualPrimitivePseudoFrameChart
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=m) u
variable (A:FrameData O hd u)

include A in
theorem actual_frame_projection_proper:IsProperMap g₀:=
  actual_finite_cover_proper A.projCover A.frameFin

include A in
theorem actual_frame_factor_charts:
    ∃T:ℕ→Chart f₀ (factDegree O hd u),∀z:E₀,∃k,z∈(T k).U:=by
  letI:PathConnectedSpace E₀:=EpathConnected (τ:=τ) O hd
  exact countable_numbered_chart_cover f₀ (factDegree O hd u) A.Fcov A.factorFin A.factorDegree

end GeneralMultibrot.ActualPrimitivePseudoFrameChart
