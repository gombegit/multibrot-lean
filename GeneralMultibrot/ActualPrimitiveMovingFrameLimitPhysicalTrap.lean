/- The filled Julia continuum need NOT vary lower-semicontinuously.
For actual moving fitted frames the Julia frontier does have lower
approximation. Inverse QC compactness therefore places the limit
frontier in the same closed physical trap. Fullness of the enclosing
open Q, not filled-interior continuity, puts the whole limiting
core inside Q. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveFrontierFilledLower
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveFrontierFilledLower
open GeneralMultibrot.ActualPrimitiveWeakModelChart
namespace GeneralMultibrot.ActualPrimitiveMovingFrameLimitPhysicalTrap
set_option maxHeartbeats 5000000

theorem actual_moving_label_inverse_limit_frontier_in_trap
    {ι:Type*}{l:Filter ι}[NeBot l]{d:ℕ}(hd:2≤d)
    {a:ι→ℂ}{y:ℂ}(hy:y≠0)(ha:∀j,a j∈multibrotSet d)
    (hLim:Tendsto a l (𝓝 y))
    {J:ι→ℂ≃ₜℂ}{H:ℂ≃ₜℂ}
    (hInv:∀z:ℂ,Tendsto (fun p:ι × ℂ=>(J p.1).symm p.2)
      (l×ˢ𝓝 z) (𝓝 (H.symm z)))
    {C:Set ℂ}(hC:IsClosed C)
    (hTrap:∀ᶠ j in l,(J j).symm ''filledJuliaSet d (a j)⊆C):
    frontier (H.symm ''filledJuliaSet d y)⊆C:=by
  rw[←H.symm.image_frontier]
  rintro _ ⟨z,hz,rfl⟩
  by_contra hout
  have hEv:∀ᶠ p : ι × ℂ in (l ×ˢ 𝓝 z),(J p.1).symm p.2∉C:=
    (hInv z).eventually (hC.isOpen_compl.mem_nhds hout)
  obtain ⟨s,hs,t,ht,hRect⟩:=Filter.mem_prod_iff.1 hEv
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.1 ht
  have hs' : ∀ᶠ j in l, j ∈ s := hs
  obtain ⟨j,⟨hj,hT⟩,hNear⟩:=((hs'.and hTrap).and
    (actual_julia_frontier_lower_filled hd hy ha hLim hz hr)).exists
  obtain ⟨w,hw,hwB⟩:=hNear
  exact (hRect (show (j,w)∈s×ˢt from ⟨hj,hBall hwB⟩)) (hT (mem_image_of_mem (J j).symm hw))

theorem actual_compact_set_inside_bounded_full_open_of_frontier
    {K Q:Set ℂ}(hK:IsCompact K)(hQ:IsOpen Q)(hQb:IsBounded Q)
    (hQf:IsPreconnected Qᶜ)(hFr:frontier K⊆Q):K⊆Q:=by
  obtain ⟨B,hB⟩:=isBounded_iff_forall_norm_le.1 (hQb.union hK.isBounded)
  let w:ℂ:=(max B 0+1:ℝ)
  have hw:w∉Q∪K:=by
    intro hw
    have hh:=hB w hw
    dsimp[w] at hh
    rw[Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hh
    linarith[le_max_left B 0]
  have hwQ:w∈Qᶜ:=fun h=>hw (Or.inl h)
  have hwK:w∈Kᶜ:=fun h=>hw (Or.inr h)
  have hIncl:Qᶜ⊆Kᶜ:=by
    apply hQf.subset_of_closure_inter_subset hK.isClosed.isOpen_compl ⟨w,hwQ,hwK⟩
    intro z hz
    by_contra hOut
    have hzFr:z∈frontier K:=by
      rw[←frontier_compl]
      exact ⟨hz.1,fun h=>hOut (interior_subset h)⟩
    exact hz.2 (hFr hzFr)
  intro z hz
  by_contra h
  exact hIncl h hz

theorem actual_moving_label_limit_core_in_same_Q
    {ι:Type*}{l:Filter ι}[NeBot l]{d:ℕ}(hd:2≤d)
    {a:ι→ℂ}{y:ℂ}(hy:y≠0)(ha:∀j,a j∈multibrotSet d)
    (hLim:Tendsto a l (𝓝 y))
    {J:ι→ℂ≃ₜℂ}{H:ℂ≃ₜℂ}
    (hInv:∀z:ℂ,Tendsto (fun p:ι × ℂ=>(J p.1).symm p.2)
      (l×ˢ𝓝 z) (𝓝 (H.symm z)))
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (hTrap:∀ᶠ j in l,(J j).symm ''filledJuliaSet d (a j)⊆closure X.W):
    H.symm ''filledJuliaSet d y⊆X.Q:=by
  have hK:IsCompact (H.symm ''filledJuliaSet d y):=(isCompact_filledJuliaSet hd y).image H.symm.continuous
  have hQf:IsPreconnected X.Qᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier
    X.Qopen X.QJordan.isConnected.isPreconnected
  exact actual_compact_set_inside_bounded_full_open_of_frontier hK X.Qopen
    (X.Qcompact.isBounded.subset subset_closure) hQf
    ((actual_moving_label_inverse_limit_frontier_in_trap hd hy ha hLim hInv isClosed_closure hTrap).trans X.WQ)

end GeneralMultibrot.ActualPrimitiveMovingFrameLimitPhysicalTrap
