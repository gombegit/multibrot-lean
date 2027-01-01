/- The physically meaningful induction invariant: closure of true
landed unit phases of a little fill cannot contain a ray with a
periodic landing outside that fill.  No assumption of general
continuity of landing and no statement about non-landed impressions. -/
module
public import GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
public import GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint
public import GeneralMultibrot.ActualGlobalInitialTracked
public import GeneralMultibrot.ActualEventualMarkedSurvivorTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
namespace GeneralMultibrot.ActualPeriodicLandingClosureInvariant

def PeriodicLandingClosed {d:ℕ}(hd:2≤d)(c:ℂ)(K:Set ℂ):Prop:=
  ∀{p:ℕ}{w u:ℂ},0<p→((criticalIter d c)^[p]) w=w→
    ∀{E:Set ℂ},(∀v∈E,‖v‖=1)→
      (∀v∈E,∃z∈K,Tendsto
        (rayPt (fun t=>globalChi d hd t.1 t.2) c v) (𝓝[>]0) (𝓝 z))→
      u∈closure E→Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) c u) (𝓝[>]0) (𝓝 w)→w∈K

theorem actual_global_periodic_landing_closed {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    PeriodicLandingClosed hd c (filledJuliaSet d c):=by
  intro p w u hp hw E hE hEK hu hLand
  have hU:‖u‖=1:=closure_minimal (show E⊆{z:ℂ|‖z‖=1} from hE)
    (isClosed_eq continuous_norm continuous_const) hu
  exact (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hU hLand)

/-- Literal exchange of the two already chosen physical tracked returns;
no new normalization or ray marking is selected. -/
def reverseStrong {d n:ℕ}{hd:2≤d}{a b:ℂ}(S:StrongPairedReturn d hd a b n):
    StrongPairedReturn d hd b a n:=
  ⟨⟨S.base.hn,S.base.right,S.base.left,eventualMarkTransfer_periodic S.backward⟩,
    S.backward,S.forward⟩

def reverseMarking {d n m:ℕ}{hd:2≤d}{a b x y:ℂ}
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m):
    PairedPuzzleMarking (reverseStrong S) Cb Ca y x m where
  X:=M.X
  Fin:=M.Fin
  Xleft:=M.Xright
  Xright:=M.Xleft
  za:=M.zb
  zb:=M.za
  qa:=M.qb
  qb:=M.qa
  unit:=M.unit
  qaUnit:=M.qbUnit
  qbUnit:=M.qaUnit
  qaInj:=M.qbInj
  qbInj:=M.qaInj
  qaRange:=M.qbRange
  qbRange:=M.qaRange
  zaK:=M.zbK
  zbK:=M.zaK
  zaRet:=M.zbRet
  zbRet:=M.zaRet
  zaLand:=M.zbLand
  zbLand:=M.zaLand
  qaLand:=M.qbLand
  qbLand:=M.qaLand
  qaLim:=M.qbLim
  qbLim:=M.qaLim
  stars:=fun i j=>(M.stars i j).symm
  two:=fun i=>by
    obtain ⟨j,hji,he⟩:=M.two i
    exact ⟨j,hji,(M.stars j i).1 he⟩
  awayA:=M.awayB
  awayB:=M.awayA

end GeneralMultibrot.ActualPeriodicLandingClosureInvariant
