/- SPDX-License-Identifier: Apache-2.0
True moving unit-circle boundary coordinates of a physically marked
ray and exact periodic/nonfixed transfer to degree-d finite returns.
A compact closed graph gives continuity of the actual selected mark. -/
module
public import GeneralMultibrot.SatelliteFixedClosedChart
public import GeneralMultibrot.SatelliteActualFarCut

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteBoundaryReturn
open GeneralMultibrot.SatelliteFixedClosedChart GeneralMultibrot.SatelliteDiskReturnFarAnalytic
namespace GeneralMultibrot.SatelliteClosedBoundaryMarks
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_boundary_coordinate {α:Type*} [TopologicalSpace α]
    {U:α→Set ℂ} (hUo:∀ s,IsOpen (U s))
    {Ψ:α→ℂ→ℂ}
    (hΨC:Continuous (fun p:α × closedBall (0:ℂ) 1=>Ψ p.1 p.2))
    (hΨB:∀ s,BijOn (Ψ s) (closedBall 0 1) (closure (U s)))
    (hΨO:∀ s,BijOn (Ψ s) (ball 0 1) (U s))
    {x:α→ℂ} (hx:Continuous x) (hX:∀ s,x s∈frontier (U s)):
    ∃ u:α→ℂ,Continuous u ∧ ∀ s,‖u s‖=1∧x s=Ψ s (u s) := by
  have hEx(s:α):∃ w:closedBall (0:ℂ) 1,Ψ s w=x s:=by
    obtain ⟨w,hw,hEq⟩:=(hΨB s).surjOn (hX s).1
    exact ⟨⟨w,hw⟩,hEq⟩
  choose v hv using hEx
  letI:CompactSpace (closedBall (0:ℂ) 1):=isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hG : v.graph={p:α × closedBall (0:ℂ) 1|Ψ p.1 p.2=x p.1}:=by
    ext p
    constructor
    · intro hp
      have hp':v p.1=p.2:=by simpa [Function.graph] using hp
      change Ψ p.1 p.2.val=x p.1
      rw [←hp'];exact hv _
    · intro hp
      have hp':Ψ p.1 p.2.val=x p.1:=hp
      have he:(v p.1).val=p.2.val:=(hΨB p.1).injOn (v p.1).2 p.2.2 ((hv p.1).trans hp'.symm)
      have he':v p.1=p.2:=Subtype.ext he
      simpa [Function.graph] using he'
  have hVC:Continuous v:=by
    apply continuous_of_isClosed_graph
    rw [hG]
    exact isClosed_eq hΨC (hx.comp continuous_fst)
  refine ⟨fun s=>(v s).val,continuous_subtype_val.comp hVC,?_⟩
  intro s
  have hn:‖(v s).val‖≤1:=mem_closedBall_zero_iff.1 (v s).2
  refine ⟨eq_of_le_of_not_lt hn (fun h=>?_),(hv s).symm⟩
  have hMem:Ψ s (v s).val∈U s:=(hΨO s).mapsTo (mem_ball_zero_iff.2 h)
  rw [hv] at hMem
  exact (hX s).2 (by rwa [(hUo s).interior_eq])

theorem actual_boundary_mark_period {d n k m:ℕ}(hd:0<d){c ξ:ℂ}(hξ:‖ξ‖=1)
    {t:ℝ}(ht:0≤t)(ht':t<1){Ψ:ℂ→ℂ}
    (hJ:GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ψ)
    (hRet:∀ w∈closedBall (0:ℂ) 1,(criticalIter d c)^[n] (Ψ w)=Ψ (diskPhase d ξ t w))
    {u x:ℂ}(hu:‖u‖=1)(hx:x=Ψ u)
    (hP:(criticalIter d c)^[m] x=x)(hN:(criticalIter d c)^[n*k] x≠x):
    (diskPhase d ξ t)^[m] u=u ∧ (diskPhase d ξ t)^[k] u≠u := by
  let B:=diskPhase d ξ t
  let F:=(criticalIter d c)^[n]
  have hMaps:=diskPhase_closed_maps hd hξ ht ht'
  have huC:u∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hu.le
  have hI(j:ℕ):F^[j] (Ψ u)=Ψ (B^[j] u):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',iterate_succ_apply',ih];exact hRet _ (hMaps.iterate j huC)
  have hFix:F^[m] (Ψ u)=Ψ u:=by
    change ((criticalIter d c)^[n])^[m] (Ψ u)=Ψ u
    rw [←iterate_mul,Nat.mul_comm,iterate_mul,←hx]
    exact (show IsFixedPt ((criticalIter d c)^[m]) x from hP).iterate n
  refine ⟨hJ.inj (hMaps.iterate m huC) huC ((hI m).symm.trans hFix),?_⟩
  intro he
  have h:=hI k
  rw [he] at h
  change ((criticalIter d c)^[n])^[k] (Ψ u)=Ψ u at h
  rw [←iterate_mul,←hx] at h
  exact hN h

lemma positive_disk_minus_one_fixed {d:ℕ} (hd:0<d) {t:ℝ}(ht:0≤t)(ht':t<1):
    diskPhase d 1 t (-1)=-1:=by
  unfold diskPhase complexDiskReturn
  rw [one_mul]
  have hN:(1+(t:ℂ))≠0:=by exact_mod_cast (show 1+t≠0 by linarith)
  have h1:((t:ℂ)-(-1))/(1-(t:ℂ)*(-1))=1:=by
    rw [div_eq_iff (by simpa using hN)];ring
  simp only [h1,one_pow,mul_one]
  have hT:1-(t:ℂ)^d≠0:=by
    intro h
    have h': t^d=1:=by exact_mod_cast (sub_eq_zero.1 h).symm
    exact (pow_lt_one₀ ht ht' hd.ne').ne h'
  rw [div_eq_iff hT]
  ring

lemma positive_cut_avoids {d:ℕ}(hd:0<d){q:ℝ}(hq:0<q)(hQ:q<1)
    {u:ℂ}(hu:‖u‖=1)(hN:diskPhase d 1 (radius q) u≠u):
    u≠-1 ∧ stageChi q u≠1 := by
  have ht:=radius_in q hq hQ
  have hminus:diskPhase d 1 (radius q) (-1)=-1:=positive_disk_minus_one_fixed hd ht.1.le ht.2
  have hU:u≠-1:=by intro he;exact hN (by rw [he,hminus])
  refine ⟨hU,?_⟩
  intro h
  have hh:=GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ.le hu.le
  change GeneralMultibrot.ActualMotionQuasisymmetry.chi q u=1 at h
  rw [h] at hh
  have h1:stageChi q 1=-1:=by
    unfold stageChi GeneralMultibrot.ActualMotionQuasisymmetry.chi
    apply (div_eq_iff (GeneralMultibrot.ActualMotionQuasisymmetry.chi_den_ne hq hQ.le (by norm_num))).2
    ring
  exact hU (hh.symm.trans h1)

end
end GeneralMultibrot.SatelliteClosedBoundaryMarks
