/-
Strengthen the actual sewn contour lift already constructed by
covering uniqueness. The same complete inverse lifts have C¹ real
parameters; their analytic annular source is not changed.
-/
module
public import GeneralMultibrot.ActualALSewnContourLifts
public import GeneralMultibrot.ActualALSewnEscapeArch
public import GeneralMultibrot.ActualALAnalyticContourStrict
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.ActualFilledFineObstacles GeneralMultibrot.ActualALSewnContourLifts
open GeneralMultibrot.ActualALSewnEscapeArch GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALAnalyticContourStrict
namespace GeneralMultibrot.ActualALSewnAnnularContourStrict
set_option maxHeartbeats 2500000
set_option Elab.async false

/-- Exact same true degree-d sewn covering and target annular
horizontal contour, with all inverse lifts and the stronger C¹
parameter conclusion. -/
theorem actual_sewn_annular_contour_lifts_contDiff
    {d t e:ℕ}{c:ℂ}
    {Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
    (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    {X:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h r:ℝ}
    (U:AF X N P h)(hr:0<r)(hrh:r<h)
    (hAvoid:∀u:ℝ,P ((u:ℂ)+(r:ℂ)*I)∈target R):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀i u,ContDiffAt ℝ 1 (Q i) u)∧
      (∀i u,Q i u∈A.D∧R.G (Q i u)=P ((u:ℂ)+(r:ℂ)*I))∧
      ∀(u:ℝ) (z:ℂ),z∈A.D→R.G z=P ((u:ℂ)+(r:ℂ)*I)→∃i,Q i u=z:=by
  let C:ℝ→ℂ:=fun u=>P ((u:ℂ)+(r:ℂ)*I)
  obtain ⟨m,Q,hDiff,hQ,hAll⟩:=actual_sewn_contour_lifts D hd hCV C
    (actual_target_contour_diff U hr hrh) hAvoid
  have hExact:B.D∩B.Q ⁻¹'criticalValueSet d c t=punctures R:=
    exact_fine_obstacle_in_filled_chart B.CD B.HC (fun z hz=>B.QH (B.KV hz)) B.exterior hCV
  refine ⟨m,Q,?_,hQ,hAll⟩
  intro i u
  have hQD:Q i u∈A.D:=(hQ i u).1
  have hAvoid':B.Q (R.G (Q i u))∉criticalValueSet d c t:=by
    intro h
    have hMem:R.G (Q i u)∈B.D∩B.Q⁻¹'criticalValueSet d c t:=⟨R.maps hQD,h⟩
    rw [hExact,(hQ i u).2] at hMem
    exact (hAvoid u).2 hMem
  have hReg:=noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen
    A.Qdiff B.Qdiff R.diff R.maps A.Qregular R.rel hQD hAvoid'
  have hG:AnalyticAt ℂ R.G (Q i u):=(R.diff.analyticOnNhd A.Dopen) _ hQD
  have hS:(u:ℂ)+(r:ℂ)*I∈S h:=by simp [S,hr,hrh]
  have hP:AnalyticAt ℂ P ((u:ℂ)+(r:ℂ)*I):=U.diff.analyticAt ((isOpen_S h).mem_nhds hS)
  exact actual_lifted_analytic_contour_contDiffAt R.G P (Q i) r u
    hG hReg hP (hDiff i u).continuousAt (fun v=>(hQ i v).2)

end GeneralMultibrot.ActualALSewnAnnularContourStrict
