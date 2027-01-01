/-
Private general-degree Multibrot.
Exactly one of the d distinct actual roots of every old-star point is
again in the complete old star system; the other d−1 roots are not.
The result is pointwise on physical curves, not merely the angle count.
-/
module
public import GeneralMultibrot.ActualOldStarPullback

@[expose] public section
open Set Filter Topology Metric Complex Function GeneralMultibrot
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarPullback
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualMarkedRaySheet GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open Classical
noncomputable section
namespace GeneralMultibrot.ActualOldStarFiber
set_option maxHeartbeats 1800000

/-- Global physical old-star restriction is injective when the actual
polynomial permutes its vertices and they avoid the critical value. -/
theorem old_cut_injOn {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:BijOn (criticalIter d c) X X) (hcX:c∉X) :
    InjOn (criticalIter d c) (oldCuts d hd c X) := by
  intro z hz w hw he
  obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
  obtain ⟨y,hy,hwy⟩:=mem_iUnion₂.1 hw
  obtain ⟨u,hu,hzu⟩:=mem_iUnion₂.1 hzx
  obtain ⟨v,hv,hwv⟩:=mem_iUnion₂.1 hwy
  have hXK (x:ℂ) {u:ℂ} (hu:u∈phases d hd c x):x∈filledJuliaSet d c:=
    (isClosed_filledJuliaSet hd c).frontier_subset
      (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  have hGz (z:ℂ):greenPotential d c (criticalIter d c z)=(d:ℝ)*greenPotential d c z:=
    greenPotential_step d hd c z
  have hdR:0<(d:ℝ):=by positivity
  have hG:greenPotential d c z=greenPotential d c w := by
    have e:=congrArg (greenPotential d c) he
    rw [hGz,hGz] at e
    exact mul_left_cancel₀ hdR.ne' e
  rcases hzu with hz'|⟨s,hs,hz'⟩ <;> rcases hwv with hw'|⟨t,ht,hw'⟩
  · exact (show z=x from hz').trans
      ((hX.injOn hx hy (by rw [←show z=x from hz',←show w=y from hw'];exact he)).trans (show w=y from hw').symm)
  · rw [show z=x from hz',←hw',greenPotential_zero_of_mem_filled hd (hXK x hu),ray_green hd (globalChart d hd) hc hv.1 ht] at hG
    exact (ht.ne' hG.symm).elim
  · rw [show w=y from hw',←hz',greenPotential_zero_of_mem_filled hd (hXK y hv),ray_green hd (globalChart d hd) hc hu.1 hs] at hG
    exact (hs.ne' hG).elim
  · have hst:s=t:=by rw [←hz',←hw',ray_green hd (globalChart d hd) hc hu.1 hs,
        ray_green hd (globalChart d hd) hc hv.1 ht] at hG;exact hG
    subst t
    have he':rayPt (chi d hd) c (u^d) ((d:ℝ)*s)=rayPt (chi d hd) c (v^d) ((d:ℝ)*s):=by
      rw [←map_ray hd (globalChart d hd) hc hu.1 hs,←map_ray hd (globalChart d hd) hc hv.1 hs,hz',hw']
      exact he
    have hφ:=congrArg (globalPhi d hd c) he'
    have hds:0<(d:ℝ)*s:=mul_pos hdR hs
    rw [ray_phi hd (globalChart d hd) hc (by simp [norm_pow,hu.1]) hds,
      ray_phi hd (globalChart d hd) hc (by simp [norm_pow,hv.1]) hds] at hφ
    have huv:u^d=v^d:=mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hφ
    have hU:=one_step_phase_lands hd hc hu
    have hV:=one_step_phase_lands hd hc hv
    have hxy:criticalIter d c x=criticalIter d c y:=
      tendsto_nhds_unique hU.2 (huv.symm ▸ hV.2)
    have hxy':x=y:=hX.injOn hx hy hxy
    have hxc:criticalIter d c x≠c:=fun e=>hcX (e ▸ hX.mapsTo hx)
    have hReg:criticalIter d c x∉criticalValueSet d c 1:=by
      intro h
      obtain ⟨j,hj,hj'⟩:=h
      have hj1:j=1:=le_antisymm hj.2 hj.1
      subst j
      rw [criticalOrbit_one_of_pos (by omega:0<d)] at hj'
      exact hxc hj'.symm
    have huv':u=v:=by
      by_contra hn
      have e:=distinct_iterate_lifted_landings hd (globalChart d hd) hc hu.1 hv.1 1
        (by simpa [pow_one] using huv) hn hReg (z:=x) (z':=y)
        (by simp) (by simpa using hxy.symm) hu.2 hv.2
      exact e hxy'
    rw [←hz',←hw',huv']

/-- Exact physical surjectivity and injection of the complete old
system: exactly one inverse point belongs to the old rays for every
point of an old ray (including its actual landing vertex). -/
theorem unique_old_star_preimage {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:BijOn (criticalIter d c) X X) (hcX:c∉X)
    {w:ℂ} (hw:w∈oldCuts d hd c X) :
    ∃! z:ℂ,z∈oldCuts d hd c X∧criticalIter d c z=w := by
  obtain ⟨y,hy,hwS⟩:=mem_iUnion₂.1 hw
  obtain ⟨v,hv,hwR⟩:=mem_iUnion₂.1 hwS
  obtain ⟨e,he,u,hu,_⟩:=unique_old_inverse_ray hd hc hX hy (fun h=>hcX (h ▸ hy)) hv
  have hInj:=old_cut_injOn hd hc hX hcX
  have huP:=he u
  let z0:ℂ:=(e u:ℂ)
  have hz0F:criticalIter d c z0=y:=(e u).2
  have hex:∃ z∈oldCuts d hd c X,criticalIter d c z=w:=by
    rcases hwR with h|⟨t,ht,he'⟩
    · exact ⟨z0,mem_iUnion₂.2 ⟨z0,hu,star_center_mem ⟨u,huP⟩⟩,hz0F.trans h.symm⟩
    · let s:=t/(d:ℝ)
      have hdR:0<(d:ℝ):=by positivity
      have hs:0<s:=div_pos ht hdR
      let z:=rayPt (chi d hd) c u s
      refine ⟨z,mem_iUnion₂.2 ⟨z0,hu,mem_iUnion₂.2 ⟨u,huP,Or.inr ⟨s,hs,rfl⟩⟩⟩,?_⟩
      have hh:=map_ray hd (globalChart d hd) hc huP.1 hs
      rw [u.2,show (d:ℝ)*s=t by dsimp [s];field_simp] at hh
      exact hh.trans he'
  obtain ⟨z,hz,hzw⟩:=hex
  exact ⟨z,⟨hz,hzw⟩,fun z' hz'=>hInj hz'.1 hz (hz'.2.trans hzw.symm)⟩

/-- The same exact unique inverse inside the corresponding truncated
old system: if the target height is below H, the source height is
strictly below H/d. -/
theorem unique_old_star_preimage_truncated {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:BijOn (criticalIter d c) X X) (hcX:c∉X)
    {w:ℂ} (hw:w∈oldCuts d hd c X) {H:ℝ} (hH:greenPotential d c w<H) :
    ∃! z:ℂ,(z∈oldCuts d hd c X∧greenPotential d c z<H/(d:ℝ))∧criticalIter d c z=w := by
  obtain ⟨z,hz,hu⟩:=unique_old_star_preimage hd hc hX hcX hw
  have hG:=greenPotential_step d hd c z
  rw [hz.2] at hG
  have hlt:greenPotential d c z<H/(d:ℝ):=(lt_div_iff₀ (by positivity:0<(d:ℝ))).2 (by rw [mul_comm,←hG];exact hH)
  exact ⟨z,⟨⟨hz.1,hlt⟩,hz.2⟩,fun z' hz'=>hu z' ⟨hz'.1.1,hz'.2⟩⟩

end GeneralMultibrot.ActualOldStarFiber
