/- Instantiate the actual three-level value-sector geometry twice:
the whole characteristic band in Q0, and each literal affine raw
channel with all q true forward physical phase bands. These include
internal channels in any degree, not just the binary edge channels. -/
module
public import GeneralMultibrot.ActualCharacteristicPhysicalBand
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualRawStripNesting
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

theorem actual_PhaseA_full_value_band_reservoir {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lmid⊆littleFill Lold)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid):
    let f:=criticalIter d c
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q j₀⊆W∧
      physicalRayBand hd c 1 N.A N.B⊆W∧W⊆Ω∧(∀k≠j₀,Disjoint W (T k)):=by
  intro f i₀ j₀ Ω Q T
  let R:=physicalRayBand hd c 1 N.A N.B
  have hL:=actual_phase_A_value_sector_reservoir hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  obtain ⟨_,hAY⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have hA: N.y∈Q j₀:=by simpa[i₀,j₀,Q,f] using hAY
  exact hL j₀ 0 rfl (actual_physical_ray_band_preconnected hd hc.1 _ _ _)
    (actual_physical_ray_band_height hd hc.1)
    (by intro z hz;simpa only[mul_zero,iterate_zero,id_eq] using
      (actual_physical_ray_band_in_closed_sector hd hc.1 N.gap.2.2.1 N.gapWidth N.gap.1 N.gap.2.1 (H:=1) hz))
    N.y hA (actual_physical_ray_band_landing hd one_pos N.gap.1 ⟨le_rfl,N.gap.2.2.1.le⟩)

theorem actual_PhaseA_all_raw_phase_band_reservoirs {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lmid⊆littleFill Lold)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid)
    {U V θ:ℝ}{k:ℤ}(hU:(d:ℝ)^(p*q)*U=N.A+k)(hV:(d:ℝ)^(p*q)*V=N.B+k)
    {v:ℂ}(hv:v∈criticalIter d c '' littleFill Lmid)(hθ:θ∈landingAngles d hd c v)(hθI:θ∈Icc U V):
    let f:=criticalIter d c
    let i₀:Fin p:=⟨0,hy.1⟩
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    let R:=fun j:Fin q=>physicalRayBand hd c ((d:ℝ)^(p*j.val)/(d:ℝ)^(p*q))
      ((d:ℝ)^(p*j.val)*U) ((d:ℝ)^(p*j.val)*V)
    ∀j:Fin q,∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q j⊆W∧
      R j⊆W∧W⊆Ω∧(∀k≠j,Disjoint W (T k)):=by
  intro f i₀ Ω Q T R j
  let j₀:Fin q:=⟨0,by omega⟩
  let n:=q-j.val
  have hSum:n+j.val=q:=by dsimp[n];have:=j.isLt;omega
  have hCycle:((childSuccessor hq)^[n]) j=j₀:=by
    apply Fin.ext
    rw[childSuccessor_iterate_val]
    change (j.val+n)%q=0
    rw[Nat.add_comm,hSum,Nat.mod_self]
  have hStart:((childSuccessor hq)^[j.val]) j₀=j:=by
    apply Fin.ext
    rw[childSuccessor_iterate_val]
    change (0+j.val)%q=j.val
    rw[zero_add,Nat.mod_eq_of_lt j.isLt]
  have hRet:f^[p*q] '' littleFill Lmid=littleFill Lmid:=
    actual_return_image_little_fill hd Lmid G.Ueq G.Vconn G.Vbounded G.zero
  have hv0:v∈Q j₀:=by simpa[Q,j₀,i₀,f] using hv
  let vj:=f^[p*j.val] v
  have hvj:vj∈Q j:=hStart ▸ actual_phase_A_petal_iterate_maps hq Lmid hRet i₀ j₀ j.val hv0
  have hD:0<(d:ℝ)^(p*q):=by positivity
  have hDj:0<(d:ℝ)^(p*j.val):=by positivity
  have hH:0<(d:ℝ)^(p*j.val)/(d:ℝ)^(p*q):=div_pos hDj hD
  have hH1:(d:ℝ)^(p*j.val)/(d:ℝ)^(p*q)≤1:=(div_le_one hD).2
    (pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega)) (Nat.mul_le_mul_left _ j.isLt.le))
  have hDmul:(d:ℝ)^(p*n)*(d:ℝ)^(p*j.val)=(d:ℝ)^(p*q):=by rw[←pow_add,←Nat.mul_add,hSum]
  have hPush:MapsTo (f^[p*n]) (R j) (inside hd c N.y N.A N.B∪cut hd c N.y N.A N.B):=
    actual_physical_raw_band_return hd hc.1 N.gap.2.2.1 N.gapWidth N.gap.1 N.gap.2.1
      (by rw[←mul_assoc,hDmul,hU]) (by rw[←mul_assoc,hDmul,hV])
  have hVjL:(d:ℝ)^(p*j.val)*θ∈landingAngles d hd c vj:=actual_ray_shift_lands (k:=p*j.val) hd hc.1 hθ
  have hVjR:vj∈closure (R j):=actual_physical_ray_band_landing hd hH hVjL
    ⟨mul_le_mul_of_nonneg_left hθI.1 hDj.le,mul_le_mul_of_nonneg_left hθI.2 hDj.le⟩
  exact actual_phase_A_value_sector_reservoir hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub
    hyN Nnext hSubNext j n hCycle (actual_physical_ray_band_preconnected hd hc.1 _ _ _)
    (fun z hz=>let hh:=actual_physical_ray_band_height hd hc.1 z hz;⟨hh.1,hh.2.trans_le hH1⟩)
    hPush vj hvj hVjR

end GeneralMultibrot.ActualNormalizedFilledEnd
