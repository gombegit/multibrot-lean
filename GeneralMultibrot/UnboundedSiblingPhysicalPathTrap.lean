/- Physical inverse-orbit trapping along a connected internal
access segment. This is the local continuation mechanism for the
moving true periodic boundary point; no global boundary continuity. -/
module
public import GeneralMultibrot.UnboundedActualSiblingBoundaryMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingPhysicalPathTrap
set_option maxHeartbeats 2000000

theorem inverse_segment_trap {S:Set ℂ} {A ψ F:ℂ→ℂ} {γ:ℝ→ℂ}
    {z:ℂ} {R:ℝ} (hR:0<R) (hAm:MapsTo A S S) (hAc:ContinuousOn A S)
    (hψ:ContinuousOn ψ S) (hγ:ContinuousOn γ (Icc 0 1)) (hγm:MapsTo γ (Icc 0 1) S)
    (hEnd:γ 1=A (γ 0))
    (hSemi:∀ w∈S,F (ψ (A w))=ψ w)
    (hExpand:∀ w∈sphere z R,R<dist (F w) z)
    (hFirst:∀ u∈Icc (0:ℝ) 1,dist (ψ (γ u)) z<R):
    ∀ n:ℕ,∀ u∈Icc (0:ℝ) 1,dist (ψ (A^[n] (γ u))) z<R := by
  have hm(n:ℕ):MapsTo (A^[n]) S S:=hAm.iterate n
  have hc(n:ℕ):ContinuousOn (A^[n]) S:=hAc.iterate hAm n
  have hCont(n:ℕ):ContinuousOn (fun u=>dist (ψ (A^[n] (γ u))) z) (Icc (0:ℝ) 1):=
    by simpa [dist_eq_norm,Function.comp_def] using
      ((((hψ.comp (hc n) (hm n)).comp hγ hγm).sub continuousOn_const).norm)
  intro n
  induction n with
  | zero=>intro u hu;simpa using hFirst u hu
  | succ n ih=>
    have hInit:dist (ψ (A^[n+1] (γ 0))) z<R:=by
      rw [iterate_succ_apply,←hEnd]
      exact ih 1 (by simp)
    intro u hu
    by_contra! hbad
    obtain ⟨v,hv,he⟩:=intermediate_value_Icc hu.1
      ((hCont (n+1)).mono (Icc_subset_Icc le_rfl hu.2))
      (show R∈Icc (dist (ψ (A^[n+1] (γ 0))) z) (dist (ψ (A^[n+1] (γ u))) z) from ⟨hInit.le,hbad⟩)
    have hvI:v∈Icc (0:ℝ) 1:=⟨hv.1,hv.2.trans hu.2⟩
    have hSphere:(ψ (A^[n+1] (γ v)))∈sphere z R:=mem_sphere.2 he
    have hContr:=hExpand _ hSphere
    rw [iterate_succ_apply',hSemi _ (hm n (hγm hvI))] at hContr
    exact (not_lt_of_ge (ih v hvI).le) hContr

theorem inverse_segment_converges {S:Set ℂ} {A ψ F:ℂ→ℂ} {γ:ℝ→ℂ}
    {z:ℂ} {R ℓ:ℝ} (hR:0<R) (hℓ:1<ℓ) (hAm:MapsTo A S S) (hAc:ContinuousOn A S)
    (hψ:ContinuousOn ψ S) (hγ:ContinuousOn γ (Icc 0 1)) (hγm:MapsTo γ (Icc 0 1) S)
    (hEnd:γ 1=A (γ 0))
    (hSemi:∀ w∈S,F (ψ (A w))=ψ w)
    (hExpand:∀ w∈closedBall z R,ℓ*dist w z≤dist (F w) z)
    (hFirst:∀ u∈Icc (0:ℝ) 1,dist (ψ (γ u)) z<R):
    Tendsto (fun n:ℕ=>ψ (A^[n] (γ 0))) atTop (𝓝 z) := by
  have hℓ0:0<ℓ:=zero_lt_one.trans hℓ
  have hEdge:∀w∈sphere z R,R<dist (F w) z:=by
    intro w hw
    have he:=mem_sphere.1 hw
    have hp:=hExpand w (sphere_subset_closedBall hw)
    rw [he] at hp
    exact (lt_mul_of_one_lt_left hR hℓ).trans_le hp
  have hTrap:=inverse_segment_trap hR hAm hAc hψ hγ hγm hEnd hSemi hEdge hFirst
  have hγ0:γ 0∈S:=hγm (by simp)
  have hUpper(n:ℕ):dist (ψ (A^[n] (γ 0))) z≤R/ℓ^n:=by
    induction n with
    | zero=>simpa using (hFirst 0 (by simp)).le
    | succ n ih=>
      have hNext:=hExpand (ψ (A^[n+1] (γ 0))) (mem_closedBall.2 (hTrap _ 0 (by simp)).le)
      rw [iterate_succ_apply',hSemi _ ((hAm.iterate n) hγ0)] at hNext
      rw [iterate_succ_apply',pow_succ,←div_div]
      exact (le_div_iff₀ hℓ0).2 (by linarith)
  have hLim:Tendsto (fun n:ℕ=>R/ℓ^n) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,←inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity:0≤ℓ⁻¹) (inv_lt_one_of_one_lt₀ hℓ)).const_mul R
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _=>dist_nonneg) hUpper hLim)

end GeneralMultibrot.UnboundedSiblingPhysicalPathTrap
