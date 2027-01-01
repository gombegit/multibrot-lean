/- A genuine connected hybrid core already inside an actual marked
little return equals its entire little fill. Every target in the
specified core has all d actual preimages there by model conjugacy,
and the true marked-return degree leaves no additional inverse sheet.
The existing annular separator then excludes any additional trapped orbit. -/
module
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
public import GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualLittleFillEquality
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveLinkedHybridCoreEquality
set_option maxHeartbeats 3000000

theorem actual_little_fill_eq_from_hybrid_core {d p:ℕ}(hd:2≤d)(hp:0<p){c y:ℂ}
    (R:MarkedReturnData d p c){K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)
    (hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hKU:K⊆R.L.U)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d y)
    (hConj:∀z∈K,J ((criticalIter d c)^[p] z)=criticalIter d y (J z)):
    littleFill R.L=K:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  have hKV:K⊆R.L.V:=hKU.trans (subset_closure.trans R.L.closureIn)
  have hInv:MapsTo F K K:=by
    intro z hz
    have hJz:J z∈filledJuliaSet d y:=hJ ▸ mem_image_of_mem J hz
    have hJF:J (F z)∈filledJuliaSet d y:=by rw[hConj z hz];change J z∈(criticalIter d y)⁻¹'filledJuliaSet d y;rw[preimage_filledJuliaSet hd];exact hJz
    obtain ⟨w,hw,he⟩:=hJ.symm ▸ hJF
    exact J.injective he ▸ hw
  have hFy:J (F 0)=y:=by rw[hConj 0 hK0,hJ0,criticalIter_zero (by omega:d>0)]
  have hF0:F 0∈R.L.V:=hKV (hInv hK0)
  have hFull:R.L.U∩F⁻¹'K=K:=by
    refine subset_antisymm ?_ (fun z hz=>⟨hKU hz,hInv hz⟩)
    rintro z ⟨hz,hw⟩
    let w:=F z
    by_cases he:w=F 0
    · have hUnique:=critical_return_fiber_unique hd c hp R.L.Vopen R.bounded R.full hF0 (R.component ▸ R.skip)
      exact (hUnique z (R.component ▸ hz) he).symm ▸ hK0
    · have hJw:J w≠y:=fun e=>he (J.injective (e.trans hFy.symm))
      let A:Set ℂ:={v|criticalIter d y v=J w}
      let B:Set ℂ:={v|v∈R.L.U∧F v=w}
      let E:=J.symm ''A
      have hAJ:A⊆filledJuliaSet d y:=by
        intro v hv
        rw [←preimage_filledJuliaSet hd y]
        change criticalIter d y v∈filledJuliaSet d y
        rw[hv,←hJ]
        exact mem_image_of_mem _ hw
      have hEK:E⊆K:=by
        rintro _ ⟨v,hv,rfl⟩
        obtain ⟨q,hq,eq⟩:=hJ.symm ▸ hAJ hv
        have he:J.symm v=q:=by rw[←eq,J.symm_apply_apply]
        exact he.symm ▸ hq
      have hEB:E⊆B:=by
        rintro _ ⟨v,hv,rfl⟩
        have hKz:=hEK (mem_image_of_mem _ hv)
        refine ⟨hKU hKz,J.injective ?_⟩
        rw[hConj _ hKz,J.apply_symm_apply]
        exact hv
      have hAc:A.ncard=d:=by
        rw[Set.ncard_ofPred]
        exact criticalIter_fiber_natCard d (by omega) y (J w) hJw
      have hEc:E.ncard=d:=by
        rw[show E=J.symm ''A from rfl,Set.ncard_image_of_injective _ J.symm.injective,hAc]
      have hBc:B.ncard=d:=by
        change {v|v∈R.L.U∧(criticalIter d c)^[p] v=w}.ncard=d
        rw[Set.ncard_ofPred,R.component]
        exact critical_return_fiber_natCard hd c hp R.L.Vopen R.connected R.bounded R.full hF0
          (R.component ▸ R.skip) (hKV hw) he
      have hBfin:B.Finite:=finite_of_ncard_ne_zero (by rw[hBc];omega)
      have hEB':E=B:=eq_of_subset_of_ncard_le hEB (by rw[hEc,hBc]) hBfin
      exact hEK (hEB'.symm ▸ (show z∈B from ⟨hz,rfl⟩))
  have hVsc:=actual_full_target_simplyConnected R.L.Vopen R.connected R.bounded R.full ⟨0,hKV hK0⟩
  obtain ⟨h,hCont,hZero,hOne,hStrict,hLoc⟩:=actual_single_hole_separator R.L.Vopen hVsc R.bounded hK hKc hKf hKn hKV
  exact little_fill_eq_of_annular_separator R.L hK.isClosed ⟨0,hK0⟩ hKU hInv hFull
    ⟨hCont,hZero,hOne,hStrict,hLoc⟩
end GeneralMultibrot.ActualPrimitiveLinkedHybridCoreEquality
