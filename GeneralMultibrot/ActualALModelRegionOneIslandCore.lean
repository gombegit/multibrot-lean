/- Actual one-island-per-region reconstruction. Repeated genuine
inverse host components retain exactly one connected compact inverse
of the same periodic flower, even through the critical branch. The
only critical-entry input is proved below from actual critical orbit
containment in the entire disjoint flower family. Source pending check. -/
module
public import GeneralMultibrot.ActualOldCellInverseIsland
public import GeneralMultibrot.ActualFineIslandComponentChain

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldCellInverseIsland GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALModelRegionOneIsland
set_option maxHeartbeats 3000000

/-- The positive critical orbit never lies in the host outside the
chosen actual compact bush. In each inverse step the critical case
therefore has a unique critical preimage in the inverse compact;
all other cases are actual univalent inverse-cell maps. -/
theorem actual_model_region_one_island {d:ℕ}(hd:2≤d)(a:ℂ)
    {V B:Set ℂ}(hVo:IsOpen V)(hVc:IsPreconnected V)(hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)
    (hB:IsCompact B)(hBc:IsConnected B)(hBV:B⊆V)
    (hCrit:∀r:ℕ,0<r→criticalOrbit d a r∈V→criticalOrbit d a r∈B):
    ∀(t:ℕ)(x:ℂ),((criticalIter d a)^[t]) x∈V→
      let U:=connectedComponentIn (((criticalIter d a)^[t])⁻¹'V) x
      let P:=U∩((criticalIter d a)^[t])⁻¹'B
      ∃w∈P,IsCompact P∧IsConnected P∧P=connectedComponentIn (((criticalIter d a)^[t])⁻¹'B) w:=by
  let f:=criticalIter d a
  have hf:Continuous f:=by simpa only[iterate_one] using return_continuous d a 1
  intro t
  induction t with
  | zero=>
    intro x hx
    change x∈V at hx
    have hU:connectedComponentIn V x=V:=
      (connectedComponentIn_subset _ _).antisymm (hVc.subset_connectedComponentIn hx subset_rfl)
    obtain ⟨w,hw⟩:=hBc.nonempty
    have hK:connectedComponentIn B w=B:=
      (connectedComponentIn_subset _ _).antisymm (hBc.isPreconnected.subset_connectedComponentIn hw subset_rfl)
    simpa only[iterate_zero,id_eq,preimage_id,hU,inter_eq_right.2 hBV] using
      (show ∃w∈B,IsCompact B∧IsConnected B∧B=connectedComponentIn B w from ⟨w,hw,hB,hBc,hK.symm⟩)
  | succ t ih=>
    intro x hx
    have hx':f^[t] (f x)∈V:=by simpa only[iterate_succ_apply] using hx
    let V':=connectedComponentIn ((f^[t])⁻¹'V) (f x)
    let B':=V'∩(f^[t])⁻¹'B
    obtain ⟨u,hu,hB'c,hB'conn,hB'eq⟩:=ih (f x) hx'
    let U':=connectedComponentIn (f⁻¹'V') x
    let P':=U'∩f⁻¹'B'
    have hV'o:IsOpen V':=(hVo.preimage (return_continuous d a t)).connectedComponentIn
    have hV'c:IsPreconnected V':=isPreconnected_connectedComponentIn
    have hV'b:IsBounded V':=(iterate_preimage_bounded hd a t hVb).subset (connectedComponentIn_subset _ _)
    have hV'f:IsPreconnected V'ᶜ:=actual_return_source_full hd hVo hVb hVf
    have hfX:f x∈V':=mem_connectedComponentIn hx'
    have hB'V':B'⊆V':=inter_subset_left
    have hStep:∃w∈P',IsCompact P'∧IsConnected P'∧P'=connectedComponentIn (f⁻¹'B') w:=by
      by_cases hc:a∈V'
      · have hcV' : a∈(f^[t])⁻¹'V:=connectedComponentIn_subset ((f^[t])⁻¹'V) (f x) hc
        have hcV:f^[t] a∈V:=hcV'
        have he:criticalOrbit d a (t+1)=f^[t] a:=by
          change f^[t+1] 0=f^[t] a
          have hzero:f 0=a:=criticalIter_zero (by omega:0<d) a
          rw[iterate_succ_apply,hzero]
        have hcB:a∈B':=⟨hc,by change f^[t] a∈B;rw[←he];exact hCrit _ (by omega) (he.symm ▸ hcV)⟩
        have h0:f 0=a:=criticalIter_zero (by omega:0<d) a
        obtain ⟨hC,hKc,hKconn,hK⟩:=critical_inverse_cell_island hd a hV'o hV'c hB'c
          hB'conn.isPreconnected hB'V' hcB
        have hU':U'=f⁻¹'V':=(connectedComponentIn_eq (hC.symm ▸ hfX)).symm.trans hC
        have hP':P'=f⁻¹'B':=by dsimp[P'];rw[hU',inter_eq_right.2 (preimage_mono hB'V')]
        rw[hP']
        exact ⟨0,by change f 0∈B';rw[h0];exact hcB,hKc,hKconn,hK⟩
      · obtain ⟨_,w,hw,hPc,hPconn,hP⟩:=noncritical_inverse_cell_island hd a hV'o hV'c hV'b hV'f hc
          hB'c hB'conn hB'V' hfX
        exact ⟨w,hw,hPc,hPconn,hP⟩
    obtain ⟨w,hw,hPc,hPconn,hP⟩:=hStep
    let U:=connectedComponentIn ((f^[t+1])⁻¹'V) x
    let P:=U∩(f^[t+1])⁻¹'B
    have hU:U=U':=by
      simpa only[U,U',V',iterate_succ] using actual_inverse_component_compose (G:=f^[t]) hf hx'
    have he:P=P':=by
      change U∩(f^[t+1])⁻¹'B=U'∩f⁻¹'B'
      rw[hU,iterate_succ,preimage_comp]
      ext v;constructor
      · intro hv
        have hvV:v∈f⁻¹'V':=connectedComponentIn_subset (f⁻¹'V') x hv.1
        exact ⟨hv.1,hvV,hv.2⟩
      · intro hv;exact ⟨hv.1,hv.2.2⟩
    have hwB:f^[t] (f w)∈B:=hw.2.2
    have hW:f w∈connectedComponentIn ((f^[t])⁻¹'B) u:=hB'eq ▸ hw.2
    have hEq:B'=connectedComponentIn ((f^[t])⁻¹'B) (f w):=
      hB'eq.trans (connectedComponentIn_eq hW)
    have hAll:connectedComponentIn ((f^[t+1])⁻¹'B) w=P':=by
      calc
        connectedComponentIn ((f^[t+1])⁻¹'B) w=connectedComponentIn (f⁻¹'connectedComponentIn ((f^[t])⁻¹'B) (f w)) w:=by
          simpa only[iterate_succ] using actual_inverse_component_compose (G:=f^[t]) hf hwB
        _=connectedComponentIn (f⁻¹'B') w:=by rw[←hEq]
        _=P':=hP.symm
    change ∃w∈P,IsCompact P∧IsConnected P∧P=connectedComponentIn ((f^[t+1])⁻¹'B) w
    rw[he]
    exact ⟨w,hw,hPc,hPconn,hAll.symm⟩


end GeneralMultibrot.ActualALModelRegionOneIsland
