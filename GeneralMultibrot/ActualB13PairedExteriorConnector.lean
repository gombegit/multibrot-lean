/- A patched homeomorphism which agrees with the actual
comparison on the target-filled-set preimage has exactly that
same preimage. Thus an honest connector outside one sufficiently
large source disk lies in BOTH dynamical exterior domains after
transport. No global image of a little continuum is assumed. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_homeo_preimage_preserved {K:Set ℂ}(F G:ℂ≃ₜℂ)
    (hEq:EqOn F G (G ⁻¹' K)):F ⁻¹' K=G ⁻¹' K:=by
  ext z
  constructor
  · intro hz
    let w:=G.symm (F z)
    have hw:w∈G ⁻¹' K:=by change G w∈K;simpa[w] using hz
    have h:F w=F z:=by rw[hEq hw];simp[w]
    exact F.injective h ▸ hw
  · intro hz
    change F z∈K
    rw[hEq hz]
    exact hz

theorem actual_paired_outside_connector {K K':Set ℂ}(F G:ℂ≃ₜℂ)
    (hEq:EqOn F G (G ⁻¹' K')){R:ℝ}
    (hK:K⊆closedBall (0:ℂ) R)(hG:G ⁻¹' K'⊆closedBall (0:ℂ) R)
    {x y:ℂ}(hx:R<‖x‖)(hy:R<‖y‖):
    ∃Γ:ℝ→ℂ,FullPath Kᶜ x y Γ∧FullPath K'ᶜ (F x) (F y) (F∘Γ):=by
  have hH:=actual_homeo_preimage_preserved F G hEq
  have hR:=TauCeti.isPathConnected_compl_closedBall (by simp[Complex.rank_real_complex]) (0:ℂ) R
  obtain ⟨γ,hγ⟩:=hR.joinedIn x (by simpa[mem_closedBall_zero_iff] using hx)
    y (by simpa[mem_closedBall_zero_iff] using hy)
  have hm:MapsTo γ.extend (Icc (0:ℝ) 1) (closedBall (0:ℂ) R)ᶜ:=by
    intro t ht
    rw[Path.extend_apply _ ht]
    exact hγ ⟨t,ht⟩
  have hMap:MapsTo F (closedBall (0:ℂ) R)ᶜ K'ᶜ:=by
    intro z hz he
    have H:z∈F ⁻¹' K':=he
    rw[hH] at H
    exact hz (hG H)
  refine ⟨γ.extend,⟨γ.continuous_extend.continuousOn,hm.mono_right
    (compl_subset_compl.2 hK),γ.extend_zero,γ.extend_one⟩,?_⟩
  exact ⟨F.continuous.comp_continuousOn γ.continuous_extend.continuousOn,hMap.comp hm,
    congrArg F γ.extend_zero,congrArg F γ.extend_one⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
