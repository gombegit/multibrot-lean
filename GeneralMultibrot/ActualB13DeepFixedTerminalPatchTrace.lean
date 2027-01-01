/- Source-only. The terminal trace is in the original fixed Green-cap
where the one calibrated F agrees with the original chart transport.
Seed equality follows from the same F high-arm class, not from a
newly selected comparison map. -/
module
public import GeneralMultibrot.ActualB13AllDepthOriginalTerminalPaths
public import GeneralMultibrot.ActualB13HighArmPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_deep_fixed_terminal_patch_trace
    {d:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    {Ta:Tower hd a₀ bound Ba}{Tb:Tower hd b₀ bound Bb}
    (Ja Jb Q F:ℂ≃ₜℂ)(n:ℕ)(hp:Ta.p (n+1)=Tb.p (n+1))
    {r W:ℝ}(P:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q n hp r)
    (hrW:r≤W)
    (hPatch:EqOn F (Jb∘Q∘Ja.symm) (Ja ''physicalGreenCap d a W)):
    ∀i:Fin (Ta.p (n+1)),EqOn F (Ja.symm.trans (Q.trans Jb))
      (((criticalIter d a₀)^[i.val]∘P.g) '' Icc (0:ℝ) 1):=by
  intro i z hz
  obtain ⟨t,ht,rfl⟩:=hz
  obtain ⟨w,hw,he⟩:=P.lowA i (P.pathG i ht)
  exact hPatch ⟨w,hw.le.trans hrW,he⟩

theorem actual_high_arm_class_forces_seed {d M:ℕ}{hd:2≤d}
    {a₀ b₀ x y:ℂ}{δ A₀ A:ℝ}
    (F:ℂ≃ₜℂ)
    (h:Lnd (finitePostcritical d b₀ M)ᶜ
      (F∘highPhysicalArm hd a₀ x δ A₀ A)
      (highPhysicalArm hd b₀ y δ A₀ A)):
    F x=y:=by
  simpa[Function.comp_apply,highPhysicalArm] using h.ends.2

end GeneralMultibrot.ActualNormalizedFilledEnd
