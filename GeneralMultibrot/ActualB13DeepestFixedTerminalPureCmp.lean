/- SOURCE ONLY. Pure terminal comparison at the deepest
chosen finite stage using the SAME actual original connector
and ONE normalized patch F. Keeps its exact trace alignment.
No cancellation of a possibly different exterior high arm. -/
module
public import GeneralMultibrot.ActualB13FixedTerminalViaDeepRankComparison
public import GeneralMultibrot.ActualB13FixedTerminalForwardClass
public import GeneralMultibrot.ActualB13AllDepthOriginalTerminalPaths
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4500000

theorem actual_deepest_fixed_terminal_pure_Cmp
    {d:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}
    (ha:a₀∈RepellingInfinite d)(hb:b₀∈RepellingInfinite d)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd a₀ bound Ba)(Tb:Tower hd b₀ bound Bb)
    (Ja Jb Q F:ℂ≃ₜℂ)(n:ℕ)(hp:Ta.p (n+1)=Tb.p (n+1))
    (Ga:FixedModelTerminalAt Ta n)(Gb:FixedModelTerminalAt Tb n)
    {r:ℝ}(P:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q n hp r)
    (hF:∀k∈Icc (1:ℕ) (Ta.p (n+1)),F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k)
    (hSeed:∀i:Fin (Ta.p (n+1)),
      F ((criticalIter d a₀)^[i.val] (Ta.cell (n+2)).y)=
        (criticalIter d b₀)^[i.val] (Tb.cell (n+2)).y)
    (hFix:∀i:Fin (Ta.p (n+1)),EqOn F (Ja.symm.trans (Q.trans Jb))
      (((criticalIter d a₀)^[i.val]∘P.g) '' I₁)):
    ∀i:Fin (Ta.p (n+1)),Lnd (finitePostcritical d b₀ (Ta.p (n+1)))ᶜ
      (F∘(criticalIter d a₀)^[i.val]∘Ga.g)
      ((criticalIter d b₀)^[i.val]∘Gb.g):=by
  let M:=Ta.p (n+1)
  let F₀:=Ja.symm.trans (Q.trans Jb)
  have hGa:=actual_fixed_terminal_forward_class Ta ha n Ga.proper P.properG Ga.cells P.fixedG
  have hBProper:LandedPath (horizonPunctures d b₀ (Tb.p (n+1)))ᶜ ((Tb.cell (n+2)).y)
      (criticalOrbit d b₀ 1) P.h:=by rw[←hp];exact P.properH
  have hBCells:∀i:Fin (Tb.p (n+1)),MapsTo ((criticalIter d b₀)^[i.val]∘P.h) I₁ (towerTerminalCell Tb (n+1) i):=by
    intro i;simpa using P.fixedH (Fin.cast hp.symm i)
  have hGb:=actual_fixed_terminal_forward_class Tb hb n Gb.proper hBProper Gb.cells hBCells
  have hMap:=actual_direct_finite_postcritical_complement_transport F hF
  intro i
  let u:ℝ→ℂ:=(criticalIter d a₀)^[i.val]∘P.g
  let v:ℝ→ℂ:=(criticalIter d b₀)^[i.val]∘P.h
  let x:ℂ:=(criticalIter d a₀)^[i.val] (Ta.cell (n+2)).y
  let y:ℂ:=(criticalIter d b₀)^[i.val] (Tb.cell (n+2)).y
  let aMark:=criticalOrbit d a₀ (i.val+1)
  let bMark:=criticalOrbit d b₀ (i.val+1)
  have hGu:LandedPath (P.U i\{aMark}) x aMark u:=
    actual_forward_connector_landed_in_single_cell P.properG i (P.pathG i)
  have hHv:LandedPath ((Jb '' P.V i)\{bMark}) y bMark v:=
    actual_forward_connector_landed_in_single_cell P.properH i (P.pathH i)
  have hFₓ:F₀ x=y:=by
    have h:=hFix i (show x∈u '' I₁ from ⟨0,zI,hGu.2.2.1⟩)
    exact h.symm.trans (hSeed i)
  have hFm:F₀ aMark=bMark:=by
    have h:=hFix i (show aMark∈u '' I₁ from ⟨1,oI,hGu.2.2.2⟩)
    exact h.symm.trans (hF _ ⟨by omega,by have:=i.isLt;omega⟩)
  have hPatch:EqOn (F∘u) (F₀∘u) I₁:=fun t ht=>hFix i ⟨t,ht,rfl⟩
  have hFGu:LandedPath ((Jb '' P.V i)\{bMark}) y bMark (F∘u):=by
    refine ⟨F.continuous.comp_continuousOn hGu.1,?_,?_,?_⟩
    · intro t ht
      rw[hPatch (landed_sub ht)]
      have he:=hGu.2.1 ht
      refine ⟨P.cell i ▸ mem_image_of_mem F₀ he.1,?_⟩
      intro hBad
      exact he.2 (mem_singleton_iff.2 (F₀.injective ((mem_singleton_iff.1 hBad).trans hFm.symm)))
    · rw[hPatch zI];change F₀ (u 0)=y;rw[hGu.2.2.1,hFₓ]
    · rw[hPatch oI];change F₀ (u 1)=bMark;rw[hGu.2.2.2,hFm]
  have hC:=actual_transported_one_mark_disk_class (P.Dchart i) (P.hz i) Jb (P.sole i)
      (by simpa[P.mark i] using hFGu) (by simpa[P.mark i] using hHv)
  have hGb':Lnd (finitePostcritical d b₀ M)ᶜ
      ((criticalIter d b₀)^[i.val]∘Gb.g) v:=by
    simpa[M,hp,v] using hGb (Fin.cast hp i)
  exact (((hGa i).comp F.continuous hMap).trans hC).trans hGb'.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
