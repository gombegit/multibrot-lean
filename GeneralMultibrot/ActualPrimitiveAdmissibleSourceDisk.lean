/- Actual admissible preimage source is a bounded full simply
connected disk even when the parameter escapes. The proof uses the
genuine open polynomial and full target, not original little-fill
connectedness. The topological argument is a narrowed form of
ActualPreimageFullness.open_preimage_component_full. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
public import GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
namespace GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
set_option maxHeartbeats 3200000

/-- A bounded component of the inverse of a bounded full open
domain under a genuine continuous open map is full. -/
theorem actual_open_preimage_component_full {F:ℂ→ℂ}(hF:Continuous F)(hFo:IsOpenMap F)
    {V:Set ℂ}(hVo:IsOpen V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    {a:ℂ}(hUb:IsBounded (connectedComponentIn (F⁻¹'V) a)):
    IsPreconnected (connectedComponentIn (F⁻¹'V) a)ᶜ:=by
  let U:=connectedComponentIn (F⁻¹'V) a
  have hUo:IsOpen U:=(hVo.preimage hF).connectedComponentIn
  have hUm:MapsTo F U V:=connectedComponentIn_subset _ _
  have hVhu:TauCeti.filledHull V=V:=TauCeti.filledHull_eq_self hVf
    (fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hVb.union hb))
  have hNo:∀x∉U,¬IsBounded (connectedComponentIn Uᶜ x):=by
    intro x hx hHb
    let H:=connectedComponentIn Uᶜ x
    have hHc:IsCompact H:=isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn hHb
    obtain ⟨O,hOo,hHO,hOc,hFr⟩:=hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hHc
    have hxO:x∈O:=hHO (mem_connectedComponentIn hx)
    have hfrU:frontier O⊆U:=fun z hz=>by
      by_contra hn
      exact disjoint_left.1 hFr hz hn
    have hCl:closure (F ''O)⊆F ''closure O∪∅:=by
      rw[union_empty]
      exact closure_minimal (image_mono subset_closure) (hOc.image hF).isClosed
    have hFr':frontier (F ''O)⊆F ''frontier O:=by
      simpa using TauCeti.frontier_image_subset_of_closure_subset hFo hCl
    have hFb:IsBounded (F ''O):=(hOc.image hF).isBounded.subset (image_mono subset_closure)
    have hMapFr:MapsTo F (frontier O) V:=fun z hz=>hUm (hfrU hz)
    have hImg:=TauCeti.subset_filledHull_of_frontier_subset hFb (hFr'.trans hMapFr.image_subset)
    rw[hVhu] at hImg
    have hOm:MapsTo F O V:=fun z hz=>hImg (mem_image_of_mem _ hz)
    let W:=connectedComponentIn O x
    have hxW:x∈W:=mem_connectedComponentIn hxO
    have hWO:W⊆O:=connectedComponentIn_subset _ _
    have hWb:IsBounded W:=hOc.isBounded.subset (hWO.trans subset_closure)
    have hWne:W≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he▸hWb)
    obtain ⟨q,hq⟩:=nonempty_frontier_iff.mpr ⟨⟨x,hxW⟩,hWne⟩
    have hqO:q∉O:=TauCeti.frontier_connectedComponentIn_subset_compl hOo x hq
    have hqFr: q∈frontier O:=by
      rw[hOo.frontier_eq]
      exact ⟨closure_mono hWO hq.1,hqO⟩
    have hqU:=hfrU hqFr
    obtain ⟨y,hyU,hyW⟩:=mem_closure_iff.mp hq.1 U hUo hqU
    have hWsub:W⊆F⁻¹'V:=fun z hz=>hOm (hWO hz)
    have hC:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hyW hWsub
    rw[←connectedComponentIn_eq hyU] at hC
    exact hx (hC hxW)
  have hHull:TauCeti.filledHull U=U:=by
    apply subset_antisymm _ TauCeti.subset_filledHull
    intro z hz
    by_contra hn
    exact hNo z hn (TauCeti.mem_filledHull_iff.mp hz)
  change IsPreconnected Uᶜ
  rw[←hHull]
  exact (TauCeti.isConnected_compl_filledHull (by simp[Complex.rank_real_complex]) hUb).isPreconnected

/-- Escape inequality bounds each actual inverse image independently
of whether the original parameter lies in M. -/
theorem actual_polynomial_preimage_bounded {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)
    {V:Set ℂ}(hV:IsBounded V):IsBounded (((criticalIter d c)^[n])⁻¹'V):=by
  obtain ⟨R,hR⟩:=hV.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨max (max 2 ‖c‖) R,?_⟩
  intro z hz
  by_contra h
  have hz0:max (max 2 ‖c‖) R<‖z‖:=lt_of_not_ge h
  have hc:‖c‖≤‖z‖:=(le_max_right 2 ‖c‖).trans ((le_max_left _ _).trans hz0.le)
  have h2:(1:ℝ)+1≤‖z‖:=by
    have h' := (le_max_left (2:ℝ) ‖c‖).trans ((le_max_left _ _).trans hz0.le)
    linarith
  have he := escape hd (r:=1) le_rfl hc h2 n
  simp only[one_pow,one_mul] at he
  exact (not_lt_of_ge (hR _ hz)) ((le_max_right _ _).trans_lt (hz0.trans_le he))

theorem actual_admissible_source_disk {d p:ℕ}(hd:2≤d){c:ℂ}
    (D:AdmissibleSource d p c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ):
    IsBounded D.E∧IsPreconnected D.Eᶜ∧IsSimplyConnected D.E∧Nonempty (ℂ≃ₜ↥D.E):=by
  let f:=criticalIter d c
  have hf:Continuous f:=by unfold f criticalIter;fun_prop
  have hEb:IsBounded D.E:=(actual_polynomial_preimage_bounded hd c p hVb).subset D.ret
  have hEf:IsPreconnected D.Eᶜ:=by
    rw[hE]
    exact actual_open_preimage_component_full (hf.iterate p) (actual_polynomial_iterate_open hd c p)
      D.openV hVb hVf (hE▸hEb)
  have hEconn:IsPreconnected D.E:=hE.symm▸isPreconnected_connectedComponentIn
  have hEH:TauCeti.filledHull D.E=D.E:=TauCeti.filledHull_eq_self hEf
    (fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hEb.union hb))
  have hES:IsSimplyConnected D.E:=TauCeti.isSimplyConnected_of_filledHull_subset D.openE
    ⟨⟨0,D.zero⟩,hEconn⟩ hEH.le
  have hProper:D.E≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he▸hEb)
  obtain ⟨Q,hQ,hQd,-⟩:=TauCeti.riemannMapping D.openE hES hProper
  exact ⟨hEb,hEf,hES,⟨Homeomorph.unitBall.trans (hQd.toHomeomorphOfBijOn D.openE hQ).symm⟩⟩

end GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
