/- Actual inverse Jordan geometry for the corrected map
F = (z↦z^d+c) ∘ φ. Each connected fine inverse disk is treated
separately. The entire outer inverse is Jordan when all actual
finite critical values are inside. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePowerInverseJordan
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.ActualPrimitivePseudoClosedComponents
public import GeneralMultibrot.ActualPrimitivePseudoSourceContours
@[expose] public section
noncomputable section
open Set Function Topology Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitivePseudoClosedComponents
open GeneralMultibrot.ActualPrimitivePowerInverseJordan GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoInverseJordan
set_option maxHeartbeats 4500000

theorem jordan_homeomorph_image (φ:ℂ≃ₜℂ){U:Set ℂ}(hU:TauCeti.IsJordanDomain U):
    TauCeti.IsJordanDomain (φ '' U):=by
  refine ⟨φ.isOpenMap _ hU.isOpen,hU.isConnected.image φ φ.continuous.continuousOn,?_,?_⟩
  · exact (hU.isBounded.isCompact_closure.image φ.continuous).isBounded.subset
      (image_mono subset_closure)
  · rw[←φ.image_frontier]
    exact hU.isJordanCurve_frontier.image_homeomorph φ

/-- One corrected step preserves the actual Jordan component over
a boundary-regular disk even when φ is only a homeomorphism. -/
theorem actual_pseudo_step_inverse_jordan {d:ℕ}(hd:0<d){c:ℂ}(φ:ℂ≃ₜℂ)
    {U:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hc:c∉frontier U)
    (x:ℂ)(hx:(criticalIter d c∘φ) x∈U):
    TauCeti.IsJordanDomain (connectedComponentIn ((criticalIter d c∘φ)⁻¹'U) x):=by
  let A:=(fun z:ℂ=>z^d+c)⁻¹'U
  have hAx:φ x∈A:=hx
  have hJ:=actual_power_inverse_jordan_component hd hU hc (φ x) hAx
  have hEq:φ.symm '' A=(criticalIter d c∘φ)⁻¹'U:=by
    ext z;constructor
    · rintro ⟨u,hu,rfl⟩
      change (φ (φ.symm u))^d+c∈U
      rw[φ.apply_symm_apply]
      exact hu
    · intro hz
      exact ⟨φ z,hz,φ.symm_apply_apply z⟩
  have hMap:=φ.symm.image_connectedComponentIn hAx
  rw[hEq,φ.symm_apply_apply] at hMap
  exact hMap ▸ jordan_homeomorph_image φ.symm hJ

/-- The actual frontier of any component of an open preimage is
mapped into the actual original target frontier, not just closure. -/
theorem actual_open_component_frontier_map {g:ℂ→ℂ}(hg:Continuous g){U:Set ℂ}(hU:IsOpen U)
    (x:ℂ){z:ℂ}(hz:z∈frontier (connectedComponentIn (g⁻¹'U) x)):
    g z∈frontier U:=by
  let V:=connectedComponentIn (g⁻¹'U) x
  have hG:MapsTo g V U:=connectedComponentIn_subset _ _
  have hCl:g z∈closure U:=(hG.closure hg) (frontier_subset_closure hz)
  have hOff:z∉g⁻¹'U:=TauCeti.frontier_connectedComponentIn_subset_compl (hU.preimage hg) x hz
  rw[hU.frontier_eq]
  exact ⟨hCl,hOff⟩

/-- All actual iterate inverse connected components have Jordan
frontier whenever the target frontier avoids the finite actual
critical values. No derivative size, uniform exponent, or global
complex structure is assumed. -/
theorem actual_pseudo_iterate_inverse_jordan {d n:ℕ}(hd:0<d){c:ℂ}{φ:ℂ≃ₜℂ}
    (hφ0:φ 0=0){U:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (hReg:Disjoint (actualPseudoValues (criticalIter d c∘φ) n) (frontier U))
    (x:ℂ)(hx:((criticalIter d c∘φ)^[n]) x∈U):
    TauCeti.IsJordanDomain (connectedComponentIn (((criticalIter d c∘φ)^[n])⁻¹'U) x):=by
  let F:=criticalIter d c∘φ
  have hF0:F 0=c:=by
    change (φ 0)^d+c=c
    rw[hφ0,zero_pow (Nat.ne_of_gt hd),zero_add]
  have hF:Continuous F:=by
    simpa only[iterate_one] using (actual_pseudo_iterate_proper hd c φ 1).continuous
  induction n generalizing x with
  | zero=>
    change x∈U at hx
    change TauCeti.IsJordanDomain (connectedComponentIn U x)
    have he:connectedComponentIn U x=U:=
      (connectedComponentIn_subset _ _).antisymm (hU.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl)
    exact he.symm ▸ hU
  | succ n ih=>
    have hReg':Disjoint (actualPseudoValues F n) (frontier U):=hReg.mono_left
      (by rintro _ ⟨i,hi,rfl⟩;exact ⟨i,⟨hi.1,hi.2.trans (Nat.le_succ _)⟩,rfl⟩)
    have hx':F^[n] (F x)∈U:=by
      simpa only[iterate_succ_apply] using hx
    let V:=connectedComponentIn (F^[n]⁻¹'U) (F x)
    have hJV:TauCeti.IsJordanDomain V:=ih hReg' (F x) hx'
    have hc:c∉frontier V:=by
      intro hc'
      have hFc:F^[n] c∈frontier U:=
        actual_open_component_frontier_map (hF.iterate n) hU.isOpen (F x) hc'
      have hv:F^[n] c∈actualPseudoValues F (n+1):=by
        rw[←hF0,←iterate_succ_apply]
        exact ⟨n+1,⟨by omega,le_rfl⟩,rfl⟩
      exact disjoint_left.1 hReg hv hFc
    have hxV:F x∈V:=mem_connectedComponentIn hx'
    let W:=connectedComponentIn (F⁻¹'V) x
    have hJW:TauCeti.IsJordanDomain W:=actual_pseudo_step_inverse_jordan hd φ hJV hc x hxV
    have he:connectedComponentIn (F^[n+1]⁻¹'U) x=W:=by
      apply subset_antisymm
      · have hMap:MapsTo F (connectedComponentIn (F^[n+1]⁻¹'U) x) (F^[n]⁻¹'U):=by
          intro z hz
          have hh:=connectedComponentIn_subset _ _ hz
          change F^[n+1] z∈U at hh
          change F^[n] (F z)∈U
          rw[iterate_succ_apply] at hh
          exact hh
        have hImg:IsPreconnected (F '' connectedComponentIn (F^[n+1]⁻¹'U) x):=
          isPreconnected_connectedComponentIn.image _ hF.continuousOn
        have hImgV:F '' connectedComponentIn (F^[n+1]⁻¹'U) x⊆V:=
          hImg.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
            hMap.image_subset
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
          (fun z hz=>hImgV (mem_image_of_mem _ hz))
      · have hW:W⊆F^[n+1]⁻¹'U:=by
          intro z hz
          have he:=connectedComponentIn_subset _ _ hz
          have hh:=connectedComponentIn_subset _ _ he
          change F^[n] (F z)∈U at hh
          change F^[n+1] z∈U
          rw[iterate_succ_apply]
          exact hh
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxV) hW
    exact he.symm ▸ hJW

/-- Actual full outer domain: all finitely many physical critical
values belong to the interior, so the entire inverse is ONE
connected Jordan domain. -/
theorem actual_pseudo_outer_inverse_jordan {d n:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}
    (hφ0:φ 0=0){U:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    (hValues:actualPseudoValues (criticalIter d c∘φ) n⊆U):
    TauCeti.IsJordanDomain (((criticalIter d c∘φ)^[n])⁻¹'U):=by
  let F:=criticalIter d c∘φ
  have hFull:IsPreconnected Uᶜ:=GeneralMultibrot.CanonicalFullContinuum.bounded_simplyConnected_full hU.isOpen hU.isSimplyConnected hU.isBounded
  obtain ⟨hO,hConn,hB,hFu⟩:=actual_pseudo_full_preimage_geometry hd hφ0 hU.isOpen hU.isConnected hU.isBounded hFull n hValues
  obtain ⟨x,hx⟩:=hConn.nonempty
  have hReg:Disjoint (actualPseudoValues F n) (frontier U):=by
    apply disjoint_left.2
    intro z hz hFr
    rw[hU.isOpen.frontier_eq] at hFr
    exact hFr.2 (hValues hz)
  have he:connectedComponentIn (F^[n]⁻¹'U) x=(F^[n]⁻¹'U):=
    (connectedComponentIn_subset _ _).antisymm (hConn.isPreconnected.subset_connectedComponentIn hx subset_rfl)
  exact he ▸ actual_pseudo_iterate_inverse_jordan (by omega:0<d) hφ0 hU hReg x hx

/-- The selected fine inverse disk is Jordan. Only the relevant
target phase boundary must avoid all actual finite critical values;
no whole-preimage connectedness is asserted for fine holes. -/
theorem actual_pseudo_fine_inverse_jordan {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
    (hd:0<d)(M:PseudoMarked d p c φ)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hReg:∀i,Disjoint (actualPseudoValues (criticalIter d c∘φ) n) (frontier (M.B i)))
    (Y:M.level n):TauCeti.IsJordanDomain Y.val:=by
  obtain ⟨i,x,hx,hY⟩:=Y.property
  rw[hY]
  exact actual_pseudo_iterate_inverse_jordan hd M.φ0 (hJ i) (hReg i) x hx

/-- Exact actual fine placement: the central regular-boundary
theorem already derives avoidance from disjoint closed marked
neighborhoods and true orbit membership in the phase cores. -/
theorem actual_pseudo_marked_fine_inverse_jordan {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
    (hd:0<d)(M:PseudoMarked d p c φ)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (Y:M.level n):TauCeti.IsJordanDomain Y.val:=by
  apply actual_pseudo_fine_inverse_jordan hd M hJ _ Y
  intro i
  exact disjoint_left.2 fun z hz hFr=>actual_pseudo_level_frontier_regular (M:=M) (n:=n) hClosed i z hFr hz

/-- Exact actual outer placement: all the finitely many physically
corrected orbit values lie in the genuine phase cores, and these
are contained in the chosen outer Jordan disk. -/
theorem actual_pseudo_marked_outer_inverse_jordan {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
    (hd:2≤d)(M:PseudoMarked d p c φ){U:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hK:∀i,M.K i⊆U):
    TauCeti.IsJordanDomain (((criticalIter d c∘φ)^[n])⁻¹'U):=by
  apply actual_pseudo_outer_inverse_jordan hd M.φ0 hU
  rintro _ ⟨i,hi,rfl⟩
  apply hK (i:ZMod p)
  simpa only[zero_add] using M.core_iter i 0 M.zero
end GeneralMultibrot.ActualPrimitivePseudoInverseJordan
