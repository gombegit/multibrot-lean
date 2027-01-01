/- Actual ordinary external levels are quantitatively transported
by a holomorphic map sending one full continuum into another.
A maximum-modulus argument is performed on a strict superlevel
whose closure stays off both continua; no LC of either is needed. -/
module
public import GeneralMultibrot.ActualOrdinaryExteriorNorm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_exterior_power_comparison {A B:Set ℂ}{φA θA φB θB:ℂ → ℂ}
    (hA:IsCompact A)(hB:IsCompact B)(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {F:ℂ → ℂ}(hF:Differentiable ℂ F)(hMap:MapsTo F A B)
    {R:ℝ}(hR:1<R)(hAn:A.Nonempty){m:ℕ}
    (hBound:∀z:ℂ,ordinaryNorm A θA z≤R → ordinaryNorm B θB (F z)≤R^m):
    ∀z:ℂ,ordinaryNorm A θA z≤R → 
      ordinaryNorm B θB (F z)≤ordinaryNorm A θA z^m:=by
  let u:=ordinaryNorm A θA
  let v:=ordinaryNorm B θB ∘ F
  let g:ℂ → ℝ:=fun z=>v z/(u z)^m
  let H:ℂ → ℂ:=fun z=>θB (F z)/(θA z)^m
  have hu:Continuous u:=ordinaryNorm_continuous hA EA
  have hv:Continuous v:=(ordinaryNorm_continuous hB EB).comp hF.continuous
  have hu1:∀z:ℂ,1≤u z:=ordinaryNorm_ge_one EA
  have huv:∀z:ℂ,0<(u z)^m:=fun z=>pow_pos (zero_lt_one.trans_le (hu1 z)) m
  have hg:Continuous g:=hv.div (hu.pow m) fun z=>(huv z).ne'
  intro z hz
  by_contra! h
  change u z ^ m<v z at h
  have hzG:1<g z:=(lt_div_iff₀ (huv z)).2 (by simpa using h)
  let t:=(1+g z)/2
  have ht1:1<t:=by dsimp[t];linarith
  have htz:t<g z:=by dsimp[t];linarith
  let W: Set ℂ:={w|u w<R}∩{w|t<g w}
  have hW:IsOpen W:=(isOpen_lt hu continuous_const).inter (isOpen_lt continuous_const hg)
  have hEq:∀w:ℂ,u w=R → g w≤1:=by
    intro w hw
    apply (div_le_one (huv w)).2
    rw [hw]
    exact hBound w hw.le
  have hzW:z∈W:=by
    refine ⟨lt_of_le_of_ne hz ?_,htz⟩
    intro he
    exact (not_le.2 hzG) (hEq z he)
  have hCl:closure W⊆{w|u w≤R}∩{w|t≤g w}:=
    closure_minimal (fun w (hw:w∈W)=>by
      change u w<R ∧ t<g w at hw
      change u w≤R ∧ t≤g w
      exact ⟨hw.1.le,hw.2.le⟩)
      ((isClosed_le hu continuous_const).inter (isClosed_le continuous_const hg))
  have hStrict:∀w∈closure W,u w<R:=by
    intro w hw
    have hh:=hCl hw
    apply lt_of_le_of_ne hh.1
    intro he
    exact (not_le.2 ht1) (hh.2.trans (hEq w he))
  have hOutside:∀w∈closure W,w∉A∧F w∉B:=by
    intro w hw
    have hgt:1<g w:=ht1.trans_le (hCl hw).2
    have hBnot:F w∉B:=by
      intro hwB
      have hv':v w=1:=if_pos hwB
      have hU:1≤(u w)^m:=one_le_pow₀ (hu1 w)
      have hgLe:g w≤1:=(div_le_one (huv w)).2 (hv' ▸ hU)
      exact (not_le.2 hgt) hgLe
    exact ⟨fun h=>hBnot (hMap h),hBnot⟩
  have hNorm:∀w∈closure W,‖H w‖=g w:=by
    intro w hw
    obtain ⟨hwA,hwB⟩:=hOutside w hw
    simp [H,g,u,v,ordinaryNorm,hwA,hwB,norm_div,norm_pow]
  have hDiff:∀w∈closure W,DifferentiableAt ℂ H w:=by
    intro w hw
    obtain ⟨hwA,hwB⟩:=hOutside w hw
    have hθA:=EA.theta_diff.differentiableAt (hA.isClosed.isOpen_compl.mem_nhds hwA)
    have hθB:=EB.theta_diff.differentiableAt (hB.isClosed.isOpen_compl.mem_nhds hwB)
    exact (hθB.comp w (hF w)).div (hθA.pow _) (pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans (EA.theta_maps hwA))))
  have hd:DiffContOnCl ℂ H W:=⟨fun w hw=>(hDiff w (subset_closure hw)).differentiableWithinAt,
    fun w hw=>(hDiff w hw).continuousAt.continuousWithinAt⟩
  have hWb:IsBounded W:=(ordinaryNorm_closed_sublevel_bounded hA EA hAn.choose_spec hR.le).subset
    (fun w (hw:w∈W)=>show ordinaryNorm A θA w≤R from (show u w<R from hw.1).le)
  have hFront:∀w∈frontier W,‖H w‖≤t:=by
    intro w hw
    rw [hW.frontier_eq] at hw
    rw [hNorm w hw.1]
    exact not_lt.1 (fun hh=>hw.2 ⟨hStrict w hw.1,hh⟩)
  have hMax:=Complex.norm_le_of_forall_mem_frontier_norm_le hWb hd hFront (subset_closure hzW)
  rw [hNorm z (subset_closure hzW)] at hMax
  exact (not_le.2 htz) hMax

end GeneralMultibrot.ActualCircleEnergySeparation
