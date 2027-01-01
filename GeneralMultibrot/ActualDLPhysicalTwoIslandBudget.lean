/-
Final Step3 physical budget of the actual prefixes. The two
local peripheral source charts and each true local physical
cover certify the literal smooth crossing families. No artificial
scalar width assumptions, and no cost depending on how many
other inverse islands happen to occur.
-/
module
public import GeneralMultibrot.ActualDLTwoIslandPrefixes

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- True actual local physical finite-fiber covering data for one
designated source island. The target/end heights are the actual
FilledEnd heights; this is not a family-width field. -/
structure IslandLocalCover (Y K:Set ℂ)(D:ℕ)(M:ℝ) where
  Y':Set ℂ
  K':Set ℂ
  X:Set ℂ
  A:FilledEnd Y K
  B:FilledEnd Y' K'
  yOpen:IsOpen Y
  yAvoid:Y⊆Kᶜ
  kCompact:IsCompact K
  kConn:IsPreconnected K
  kFull:IsPreconnected Kᶜ
  kNontriv:K.Nontrivial
  xOpen:IsOpen X
  yX:Y⊆X
  kX:K⊆X
  f:ℂ→ℂ
  fc:ContinuousOn f X
  fcap:MapsTo f K K'
  fd:DifferentiableOn ℂ f Y
  fn:∀z∈Y,deriv f z≠0
  fm:MapsTo f Y Y'
  cov:IsCoveringMap fm.restrict
  fibers:∀w∈Y',({z:ℂ|z∈Y∧f z=w}:Set ℂ).Finite∧
    {z:ℂ|z∈Y∧f z=w}.ncard≤D
  bound:B.h⁻¹≤M

/-- The actual family crossing estimate is proved, not a field. -/
theorem IslandLocalCover.different_island_width {Y K:Set ℂ}{D:ℕ}{M:ℝ}
    (G:IslandLocalCover Y K D M):
    width volume (differentIslandFamily Y K)≤ENNReal.ofReal ((D:ℝ)*M):=
  actual_local_filled_crossing_budget G.A G.B G.yOpen G.yAvoid G.kCompact G.kConn G.kFull G.kNontriv
    G.xOpen G.yX G.kX G.fc G.fcap G.fd G.fn G.fm G.cov G.fibers G.bound _ (fun γ hγ=>hγ)

/-- Physical Step3 cost 2·D·M from the two fixed actual fine islands
and their actual physical local return charts and finite fibers. -/
theorem actual_two_fixed_island_physical_prefix_budget
    {ι:Type*}[Finite ι]{U:Set ℂ}(K:ι→Set ℂ)(hK:∀i,IsClosed (K i))
    (hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      Continuous g∧MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      ∃u∈Icc (0:ℝ) 1,∃v∈Icc (0:ℝ) 1,g u∈K i∧g v∈K j)
    {D:ℕ}{M:ℝ}(hM:0≤M)
    (G₀:IslandLocalCover (U\⋃k,K k) (K i) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K j) D M):
    width volume Γ≤ENNReal.ofReal (2*(D:ℝ)*M):=by
  have hDM:0≤(D:ℝ)*M:=mul_nonneg (Nat.cast_nonneg D) hM
  have h:=actual_two_island_prefix_family_budget K hK hDis hne Γ hΓ hDM hDM
    G₀.different_island_width G₁.different_island_width
  convert h using 2 <;> ring

end GeneralMultibrot.ActualDLRealAttachment
