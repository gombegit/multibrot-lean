/- Each true phase angle family is infinite once one actual fixed-
return access supplies the regular intrinsic preimage roots. Exact
physical single-step angle image identities and surjective actual
return fill propagate infinitude to EVERY positive phase. -/
module
public import GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment
public import GeneralMultibrot.ActualPrimitiveRegularRootCoverage
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSRelativeCircleOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPrimitivePhaseAngledCycle
namespace GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite
set_option maxHeartbeats 1600000

theorem actual_root_coverage_infinite {d:ℕ}(hd:2≤d)
    {v:ℂ}(hv:‖v‖=1){S:Set ℂ}
    {R:ℂ→ℝ→ℂ}(hRoots:∀m:ℕ,∀z:ℂ,z^(d^m)=v→∃r∈S,
      Tendsto (R r) (𝓝[>]0) (𝓝 z)):S.Infinite:=by
  obtain ⟨θ,hθ,hΘ⟩:=actual_angle_in_one_turn hv 0
  obtain ⟨a,ha,ha1,haP⟩:∃a:ℝ,0<a∧a≤1∧phaseAngle a=v:=by
    by_cases he:θ=0
    · refine ⟨1,one_pos,le_rfl,?_⟩
      have h0:phaseAngle 0=v:=he ▸ hΘ
      exact (by simpa only[zero_add,Int.cast_one] using (phaseAngle_add_int 0 (1:ℤ)).trans h0)
    · exact ⟨θ,lt_of_le_of_ne hθ.1 (Ne.symm he),by linarith[hθ.2],hΘ⟩
  let q:ℕ→ℝ:=fun m=>a/(d:ℝ)^(m+1)
  have hDR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD:0<(d:ℝ):=zero_lt_one.trans hDR
  have hq (m:ℕ):q m∈Ico (0:ℝ) 1:=by
    refine ⟨(div_pos ha (pow_pos hD _)).le,?_⟩
    apply (div_lt_iff₀ (pow_pos hD _)).2
    simpa only[one_mul] using ha1.trans_lt (one_lt_pow₀ hDR (by omega:m+1≠0))
  have hqi:Injective q:=by
    intro m n he
    have hEq:(d:ℝ)^(m+1)=(d:ℝ)^(n+1):=by
      dsimp[q] at he
      have hCross: a*(d:ℝ)^(n+1)=a*(d:ℝ)^(m+1):=
        (div_eq_div_iff (pow_pos hD _).ne' (pow_pos hD _).ne').mp he
      exact (mul_left_cancel₀ ha.ne' hCross).symm
    have hN: m+1=n+1:=(pow_right_strictMono₀ hDR).injective hEq
    omega
  have hPhaseInj:Injective (fun m=>phaseAngle (q m)):=fun m n he=>
    hqi (actual_unique_angle_one_turn (a:=0) (by simpa using hq m) (by simpa using hq n) he)
  have hPow(m:ℕ):(phaseAngle (q m))^(d^(m+1))=v:=by
    rw[←phaseAngle_pow,←haP]
    congr 1
    push_cast
    dsimp[q]
    field_simp [(pow_pos hD (m+1)).ne']
  choose r hr hL using fun m=>hRoots (m+1) _ (hPow m)
  have hInj:Injective r:=by
    intro m n he
    exact hPhaseInj (tendsto_nhds_unique (he ▸ hL m) (hL n))
  exact infinite_of_injective_forall_mem hInj hr

theorem actual_eventual_angle_iterate_image {d:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d)(K:Set ℂ)(j:ℕ):
    (fun u:ℂ=>u^(d^j)) ''actualEventualAnglesAt (c:=c) hd K=
      actualEventualAnglesAt (c:=c) hd ((criticalIter d c)^[j] '' K):=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw[show (fun u:ℂ=>u^(d^(j+1)))=(fun u:ℂ=>u^d)∘(fun u:ℂ=>u^(d^j)) by
      funext u;simp only[Function.comp_apply,pow_succ (d:ℕ),pow_mul],image_comp,ih,
      actual_eventual_angle_single_step_image hd hc,
      show (criticalIter d c)^[j+1] ''K=(criticalIter d c) ''((criticalIter d c)^[j] ''K) by
        rw[iterate_succ',image_comp]]

theorem actual_all_closed_phase_angle_families_infinite {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(hc:c∈multibrotSet d)(T:TrackedReturn d hd c p)
    (hI:(actualEventualAnglesAt (c:=c) hd (littleFill T.L)).Infinite)
    (i:ℕ)(hi:i<p):
    (closure (actualEventualAnglesAt (c:=c) hd ((criticalIter d c)^[i] ''littleFill T.L))).Infinite:=by
  apply Set.Infinite.mono subset_closure
  intro hf
  have hIm: (criticalIter d c)^[p-i] ''((criticalIter d c)^[i] ''littleFill T.L)=littleFill T.L:=by
    rw[image_image]
    change ((criticalIter d c)^[p-i] ∘ (criticalIter d c)^[i]) '' littleFill T.L = _
    rw[←iterate_add,Nat.sub_add_cancel hi.le]
    exact actual_return_image_little_fill hd T.L T.hU T.hVc T.hVb T.h0
  have hF:=hf.image (fun u:ℂ=>u^(d^(p-i)))
  rw[actual_eventual_angle_iterate_image hd hc _ _,hIm] at hF
  exact hI hF

end GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite
