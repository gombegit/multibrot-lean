/- Recenter the genuine wake at any point of the same actual connected
multiplier disk image, especially its exact center. -/
module
public import GeneralMultibrot.ParamRayCharacteristicOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full Par Wk cut wake rayG rayG_notMem)
variable [Deg:CuspDegree]
set_option maxHeartbeats 700000

theorem actual_wake_recenter {C Λ:ℝ}{X:Full C Λ}{Φ:ℂ→ℂ}{α β:ℝ}{a c:ℂ}
    (P:Par X Φ α β)(W:Wk X Φ α β a)(hc:c∈X.Y.ψ '' ball 0 1):
    Wk X Φ α β c:=by
  let S:=X.Y.ψ '' ball (0:ℂ) 1
  let T:=(cut Φ α β (X.Y.ψ 1))ᶜ
  have hPre:IsPreconnected S:=((convex_ball (0:ℂ) 1).isPreconnected.image X.Y.ψ W.cont)
  have hSub:S⊆T:=by
    intro z hz hzCut
    rcases hzCut with (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|hr
    · exact rayG_notMem P.ext α hu (W.sub hz)
    · exact rayG_notMem P.ext β hu (W.sub hz)
    · exact W.root ((show z=X.Y.ψ 1 from hr) ▸ hz)
  have he:c∈connectedComponentIn T a:=hPre.subset_connectedComponentIn W.mem hSub hc
  have hEq: wake Φ α β (X.Y.ψ 1) a=wake Φ α β (X.Y.ψ 1) c:=connectedComponentIn_eq he
  exact ⟨W.cont,W.sub,hc,W.root,fun x hx G hG=>by rw [←hEq];exact W.out x hx G hG⟩

end GeneralMultibrot.ActualSibling21
