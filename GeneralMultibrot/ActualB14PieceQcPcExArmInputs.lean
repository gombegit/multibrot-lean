/-  Convert the actual varying-start Side classes to the one-common-
outer-arm PcEx classes on a fixed physical parent. The precise
τ or σ remains in the relative marked access. -/
module
public import GeneralMultibrot.ActualB14PieceQcStepTerminalClass
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3000000

theorem actual_pcEx_common_outer_arm_class {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q x y z a p' q' x' y' z' a':ℂ}
    {ω₀ ω r τ v ω₀' ω' r' τ' v':ℝ→ℂ}
    (W₀:FullPath O p x ω₀)(W:FullPath O q x ω)(R:FullPath O x y r)(T:FullPath O y z τ)(Z:LandedPath O z a v)
    (W₀':FullPath V p' x' ω₀')(W':FullPath V q' x' ω')(R':FullPath V x' y' r')(T':FullPath V y' z' τ')(Z':LandedPath V z' a' v')
    (hW:Lnd V (F∘join ω₀ (reversePath ω)) (join ω₀' (reversePath ω')))
    (hWhole:Lnd V (F∘join ω (join r (join τ v))) (join ω' (join r' (join τ' v')))):
    Lnd V (F∘join (join ω₀ r) (join τ v)) (join (join ω₀' r') (join τ' v')):=by
  have G:=actual_prefix_landed_path R (actual_prefix_landed_path T Z)
  have G':=actual_prefix_landed_path R' (actual_prefix_landed_path T' Z')
  have h:=actual_change_outer_arm_same_F hF hMap W₀ W G W₀' W' G' hW hWhole
  have hA:=(actual_landed_concat_assoc W₀ R (actual_prefix_landed_path T Z)).comp hF hMap
  have hB:=actual_landed_concat_assoc W₀' R' (actual_prefix_landed_path T' Z')
  exact hA.trans (h.trans hB.symm)

/-- Terminal σ sees the same exact one-common-arm PcEx comparison;
its defining Side.last supplies the chain comparison directly. -/
theorem actual_pcEx_common_terminal_sigma_class {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q x y z a p' q' x' y' z' a':ℂ}
    {ω₀ ω r σ v E ω₀' ω' r' σ' v' E':ℝ→ℂ}
    (W₀:FullPath O p x ω₀)(W:FullPath O q x ω)(R:FullPath O x y r)(T:FullPath O y z σ)(Z:LandedPath O z a v)
    (W₀':FullPath V p' x' ω₀')(W':FullPath V q' x' ω')(R':FullPath V x' y' r')(T':FullPath V y' z' σ')(Z':LandedPath V z' a' v')
    (hW:Lnd V (F∘join ω₀ (reversePath ω)) (join ω₀' (reversePath ω')))
    (hLast:Lnd O (join ω (join r (join σ v))) E)
    (hLast':Lnd V (join ω' (join r' (join σ' v'))) E')
    (hE:Lnd V (F∘E) E'):
    Lnd V (F∘join (join ω₀ r) (join σ v)) (join (join ω₀' r') (join σ' v')):=
  actual_pcEx_common_outer_arm_class hF hMap W₀ W R T Z W₀' W' R' T' Z' hW
    ((hLast.comp hF hMap).trans (hE.trans hLast'.symm))

end GeneralMultibrot.ActualB14PieceQc
