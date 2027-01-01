/- The marked filled return agrees with the literal physical
polynomial return in a neighborhood of the chosen cap point. This
is local analytic branch uniqueness, and applies to genuine nearby
external rays even though they are not in either compact cap. -/
module
public import GeneralMultibrot.ActualFilledPairChildCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_marked_return_physical_germ {d:ℕ}{Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    {F:ℂ→ℂ}(hF:Continuous F)(R:MarkedReturn A B F d)
    {a:ℂ}(ha:a∈K)(hFa:F a∈K'):
    ∀ᶠ w in 𝓝 a, w∈A.V∧F w∈B.V∧R.G (A.H w)=B.H (F w):=by
  have haV:a∈A.V:=A.KV ha
  have hFaV:F a∈B.V:=B.KV hFa
  have haD:A.H a∈A.D:=A.CD (A.HC ▸ mem_image_of_mem _ ha)
  have hFaD:B.H (F a)∈B.D:=B.CD (B.HC ▸ mem_image_of_mem _ hFa)
  have hEq:R.G (A.H a)=B.H (F a):=actual_marked_return_cap_point A B R ha hFa
  have hQstrict:HasStrictDerivAt B.Q (deriv B.Q (B.H (F a))) (B.H (F a)):=
    (B.Qdiff.analyticAt (B.Dopen.mem_nhds hFaD)).hasStrictDerivAt
  let G:OpenPartialHomeomorph ℂ ℂ:=
    (hQstrict.hasStrictFDerivAt_equiv (B.Qregular _ hFaD)).toOpenPartialHomeomorph B.Q
  have haG:B.H (F a)∈G.source:=
    (hQstrict.hasStrictFDerivAt_equiv (B.Qregular _ hFaD)).mem_toOpenPartialHomeomorph_source
  have hRcont:ContinuousAt (fun w=>R.G (A.H w)) a:=
    (R.diff.continuousOn.continuousAt (A.Dopen.mem_nhds haD)).comp A.H.continuous.continuousAt
  have hHcont:ContinuousAt (fun w=>B.H (F w)) a:=(B.H.continuous.comp hF).continuousAt
  have hAev:∀ᶠ w in 𝓝 a,w∈A.V:=A.Vjordan.isOpen.mem_nhds haV
  have hBev:∀ᶠ w in 𝓝 a,F w∈B.V:=hF.continuousAt (B.Vjordan.isOpen.mem_nhds hFaV)
  have hRev:∀ᶠ w in 𝓝 a,R.G (A.H w)∈G.source:=hRcont (G.open_source.mem_nhds (show R.G (A.H a)∈G.source by rwa[hEq]))
  have hHev:∀ᶠ w in 𝓝 a,B.H (F w)∈G.source:=hHcont (G.open_source.mem_nhds haG)
  filter_upwards[hAev,hBev,hRev,hHev] with w hw hFw hR hH
  refine ⟨hw,hFw,G.injOn hR hH ?_⟩
  have hRel:=R.rel (A.H w) ((A.HV (mem_image_of_mem _ hw)))
  have hA:A.Q (A.H w)=w:=A.QH hw
  have hB:B.Q (B.H (F w))=F w:=B.QH hFw
  change B.Q (R.G (A.H w))=B.Q (B.H (F w))
  rw[hA] at hRel
  rw[hB]
  exact hRel

end GeneralMultibrot.ActualNormalizedFilledEnd
