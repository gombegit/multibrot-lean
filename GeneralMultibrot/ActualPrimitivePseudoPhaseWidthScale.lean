/- Degree-dependent, period-independent actual canonical phase
width comparison for the corrected near-class cycle. We compare
each phase to the critical phase by its actual finite prefix or
suffix, so the single correction support visit costs κ only once.
No product κ^p is used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIterateExterior
public import GeneralMultibrot.ActualPrimitivePseudoCycleDegrees
public import GeneralMultibrot.ActualPrimitiveSmoothCoverQR
public import GeneralMultibrot.ActualPrimitiveMarkedHoleChart
public import GeneralMultibrot.PrimitivePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoCycleDegrees GeneralMultibrot.ActualPrimitivePseudoIterateExterior
open GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives GeneralMultibrot.ActualPrimitiveSmoothCoverQR
open GeneralMultibrot.ActualPrimitiveConfinedDegrees
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.ActualPrimitiveMarkedHoleChart
open GeneralMultibrot.PrimitivePeripheralWidth GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_pseudo_finite_phase_width_le {d p:ℕ}[NeZero p](hd:2≤d)(hp:0<p)
    {c:ℂ}(D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A O:Set ℂ}
    (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
    {n:ℕ}(hn:n≤p){i j:Fin p}{m:ℕ}(hm:0<m)
    (L:LocalDegree ((criticalIter d c∘φ)^[n]) (((criticalIter d c∘φ)^[i.val]) '' A)
      (((criticalIter d c∘φ)^[j.val]) '' A) (actualPseudoValues (criticalIter d c∘φ) n) m)
    (hMap:MapsTo ((criticalIter d c∘φ)^[n]) (((criticalIter d c∘φ)^[i.val]) '' A) (((criticalIter d c∘φ)^[j.val]) '' A))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ' θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (((criticalIter d c∘φ)^[i.val]) '' A) (φ' i) (θ i))
    (B:∀i:Fin p,UniversalEnd (physicalDomain O (fun j:Fin p=>((criticalIter d c∘φ)^[j.val]) '' A))
      (𝓝ˢ (((criticalIter d c∘φ)^[i.val]) '' A)) (θ i) (P (some i)) (h (some i))):
    1/h (some i)≤((1+ε)^2/(1-2*ε))*(m:ℝ)*(1/h (some j)):=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let Y:=physicalDomain O K
  let X:=(F^[n])⁻¹'Y
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  have hκ:0<κ:=div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  obtain ⟨hXo,hXb,hXc,hXY,hAvoid,hNear⟩:=actual_pseudo_iterate_exterior hd T hφ0 hOo hOb hOc hOf hKO hPre hAllFull n
  have hYK:Y⊆(K i)ᶜ:=fun z hz hK=>hz.2 (mem_iUnion.2 ⟨i,hK⟩)
  obtain ⟨R,k,U,_⟩:=actual_marked_hole_chart (E i) (T.compact i) (T.full i)
    hXo hXb hXc (hXY.trans hYK) (hNear i)
  have hIncl:1/h (some i)≤1/k:=same_hole_width_inclusion (E i) (hXY.trans hYK) hYK hXY U (B i)
  have hF:Continuous (F^[n]):=(actual_pseudo_iterate_proper (by omega:0<d) c φ n).continuous
  obtain ⟨hFc,hFd⟩:=actual_pseudo_smooth_noncritical_derivatives hd hp D hC hCE hq hφ hφ0 hOff hε hε2 hSmall n hn
  have hReg:∀z∈X,∀r<n,F^[r] z≠0:=by
    intro z hz r hr he
    have hV:F^[n] z∈actualPseudoValues F n:=by
      refine ⟨n-r,⟨by omega,by omega⟩,?_⟩
      change F^[n-r] 0=F^[n] z
      rw[←he,←iterate_add_apply,Nat.sub_add_cancel hr.le]
    exact disjoint_left.1 hAvoid hz hV
  have hY:IsOpen Y:=(hOo.sdiff (isCompact_iUnion T.compact).isClosed)
  have hCov:IsCoveringMap ((show MapsTo (F^[n]) X Y from fun z hz=>hz).restrict):=by
    apply IsCoveringMapOn.isCoveringMap_restrictPreimage
    exact (actual_pseudo_regular_cover (by omega:0<d) hφQC hφ0 n).mono
      (fun z hz hv=>disjoint_left.1 hAvoid hz hv)
  have hQR:∀z∈X,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt (F^[n]) (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ):=
    fun z hz=>hFd z (hReg z hz)
  have hW:=actual_smooth_confined_degree_width hκ U (B j) hXo hY hF hFc.contDiffOn
    (fun z hz=>hz) rfl hQR hCov hMap hAvoid hm L
  have hBound:1/k≤κ*(m:ℝ)*(1/h (some j)):=by
    have hk:=U.af.h_pos
    have hh:0<h (some j):=(B j).af.h_pos
    rw[show κ*(m:ℝ)*(1/h (some j))=κ*(m:ℝ)/h (some j) by ring]
    exact (div_le_div_iff₀ hk hh).2 (by simpa[one_mul] using hW.1)
  exact hIncl.trans hBound

theorem actual_periodPhase_val {p:ℕ}[NeZero p](i:Fin p):periodPhase p i.val=i:=by
  apply Fin.ext
  rw[show (periodPhase p i.val).val=(phase (i.val:ZMod p):Fin p).val from rfl,
    GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val,ZMod.val_natCast_of_lt i.isLt]

theorem actual_pseudo_all_phase_width_scale {d p:ℕ}[NeZero p](hd:2≤d)(hp:0<p)
    {c:ℂ}(D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A O:Set ℂ}
    (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ' θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (((criticalIter d c∘φ)^[i.val]) '' A) (φ' i) (θ i))
    (B:∀i:Fin p,UniversalEnd (physicalDomain O (fun j:Fin p=>((criticalIter d c∘φ)^[j.val]) '' A))
      (𝓝ˢ (((criticalIter d c∘φ)^[i.val]) '' A)) (θ i) (P (some i)) (h (some i))):
    let κ:ℝ:=(1+ε)^2/(1-2*ε)
    ∀i:Fin p,(1/h (some (phase (0:ZMod p))))/(κ*(d:ℝ))≤1/h (some i)∧
      1/h (some i)≤κ*(1/h (some (phase (0:ZMod p)))):=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  have hκ:1≤κ:=by dsimp[κ];rw[le_div_iff₀ (by linarith)];nlinarith
  have hκ0:0<κ:=zero_lt_one.trans_le hκ
  have hd1:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d by omega)
  have hd0:0<(d:ℝ):=zero_lt_one.trans_le hd1
  change ∀ i : Fin p, (1/h (some (phase (0:ZMod p))))/(κ*(d:ℝ))≤1/h (some i) ∧
    1/h (some i)≤κ*(1/h (some (phase (0:ZMod p))))
  intro i
  by_cases hi:i=phase (0:ZMod p)
  · subst i
    have hPos:0<1/h (some (phase (0:ZMod p))):=one_div_pos.2 (B (phase (0:ZMod p))).af.h_pos
    refine ⟨div_le_self hPos.le (by nlinarith [mul_le_mul hκ hd1 zero_le_one hκ0.le]),?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hκ hPos.le]
  have hi0 : 0 < i.val := by
    by_contra! h
    apply hi
    apply Fin.ext
    rw[GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val,ZMod.val_zero]
    omega
  have hiEq:periodPhase p i.val=i:=actual_periodPhase_val i
  have hpEq:periodPhase p p=phase (0:ZMod p):=by simp[periodPhase]
  have hzEq:periodPhase p 0=phase (0:ZMod p):=actual_periodPhase_zero
  obtain ⟨Lo⟩:=actual_pseudo_critical_start_degree T hd hφ0 i.val hi0 i.isLt.le
  have hLo:LocalDegree (F^[i.val]) (K (phase (0:ZMod p))) (K i) (actualPseudoValues F i.val) d:=by
    unfold cyclicCore at Lo
    rw[hzEq,hiEq] at Lo
    exact Lo
  have hMapo:MapsTo (F^[i.val]) (K (phase (0:ZMod p))) (K i):=by
    have hM:=actual_pseudo_cyclic_iterate_map T 0 i.val
    simpa only[Nat.zero_add,cyclicCore,hzEq,hiEq] using hM
  have hLower:=actual_pseudo_finite_phase_width_le hd hp D T hφQC hφ0 hC hCE hq hφ hOff hε hε2 hSmall
    hOo hOb hOc hOf hKO hPre hAllFull i.isLt.le (by omega:0<d) hLo hMapo E B
  obtain ⟨Lr⟩:=actual_pseudo_regular_suffix_degree T hd hφ0 i.val (p-i.val) hi0 (by omega)
  have hLr:LocalDegree (F^[p-i.val]) (K i) (K (phase (0:ZMod p))) (actualPseudoValues F (p-i.val)) 1:=by
    unfold cyclicCore at Lr
    rw[hiEq,Nat.add_sub_of_le i.isLt.le,hpEq] at Lr
    exact Lr
  have hMapr:MapsTo (F^[p-i.val]) (K i) (K (phase (0:ZMod p))):=by
    have hM:=actual_pseudo_cyclic_iterate_map T i.val (p-i.val)
    simpa only[cyclicCore,hiEq,Nat.add_sub_of_le i.isLt.le,hpEq] using hM
  have hUpper:=actual_pseudo_finite_phase_width_le hd hp D T hφQC hφ0 hC hCE hq hφ hOff hε hε2 hSmall
    hOo hOb hOc hOf hKO hPre hAllFull (Nat.sub_le p _) (by omega:0<1) hLr hMapr E B
  refine ⟨(div_le_iff₀ (mul_pos hκ0 hd0)).2 (by simpa[κ,mul_comm,mul_left_comm,mul_assoc] using hLower),?_⟩
  simpa[κ] using hUpper
end GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale
