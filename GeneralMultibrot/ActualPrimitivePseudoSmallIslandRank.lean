/- Actual fine physical upper island has true local group degree and
fundamental group rank at most |H_i| τ; the full Galois group is not
used in place of a local fiber budget. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
public import GeneralMultibrot.ActualPrimitivePseudoFrameChart
public import GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoFrameDeck GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameChart
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
namespace GeneralMultibrot.ActualPrimitivePseudoSmallIslandRank
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
local notation "H₀"=>localGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]
variable (A:FrameData O hd u)

theorem actual_fine_isl_local_fiber_bound (i:ZMod p)(g:G₀):
    ((isl O hd u i g).2.val∩g₀⁻¹'{(localPoint (τ:=τ) O i:X₀)}).encard≤Nat.card ↥(H₀ i):=by
  letI:Finite ↥(Sheet (τ:=τ) O):=Finite.of_equiv (Fin (m+1)) u
  letI:Finite ↥(H₀ i):=inferInstance
  let t:=fiberTransport (projection_cover (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u) (localPath (τ:=τ) O i).symm
  let e:G₀≃↥(g₀⁻¹'{(localPoint (τ:=τ) O i:X₀)}):=(baseRegEquiv (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u).trans t.symm
  apply component_coset_fiber_bound G₀ (H₀ i) g e
  intro g' hg'
  have hM:(e g').val=marked O hd u i g':=rfl
  have hg'' : marked O hd u i g' ∈ (isl O hd u i g).2.val := hg'
  have hI:isl O hd u i g=isl O hd u i g':=
    (atPoint_eq O u i (marked_mem O hd u i g) (marked_mem O hd u i g')).2 hg''
  exact (actual_fine_isl_eq O hd u i g g').1 hI

include A in
theorem actual_fine_isl_fiber_bound (i:ZMod p)(g:G₀)(x:X₀):
    ((isl O hd u i g).2.val∩g₀⁻¹'{x}).encard≤Nat.card ↥(H₀ i):=by
  letI:PathConnectedSpace (C (τ:=τ) O i):=(localRank (τ:=τ) O i).1
  exact component_fiber_bound A.projCover (localPoint (τ:=τ) O i).property
    (actual_fine_isl_local_fiber_bound O hd u i g) x

include A in
theorem actual_fine_isl_rank (i:ZMod p)(g:G₀):
    Gen (Nat.card ↥(H₀ i)*τ) ((isl O hd u i g).2.val):=
  actual_component_rank A.projCover (Copen (τ:=τ) O i)
    (actual_frame_projection_proper O hd u A) A.frameFin (marked_mem O hd u i g)
    (localRank (τ:=τ) O i) (actual_fine_isl_fiber_bound O hd u A i g)
end GeneralMultibrot.ActualPrimitivePseudoSmallIslandRank
