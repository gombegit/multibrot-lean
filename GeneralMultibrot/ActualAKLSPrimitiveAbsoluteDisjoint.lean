/- True primitive relative disjointness upgrades to absolute disjointness
in a nested tracked return, even after earlier satellite stages.
A hypothetical inherited touching point would have an old fixed-return
ray and hence contradict the new primitive model's disjoint phases. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveBetaCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualAKLSPrimitiveAbsoluteDisjoint
set_option maxHeartbeats 3500000

theorem actual_primitive_absolute_little_phases_disjoint {d p s:ℕ}(hd:2≤d)(hs:2≤s)
    {c:ℂ}(hc:c∈multibrotSet d){T:TrackedReturn d hd c p}(hp:0<p)(C:ModelChart T)
    (N:LittleReturn d C.a s)(L:LittleReturn d c (p*s))
    (hNest:littleFill L⊆littleFill T.L)(hImg:C.J '' littleFill L=littleFill N)
    (hPri:∀i<s,∀j<s,i≠j→Disjoint ((criticalIter d C.a)^[i] '' littleFill N)
      ((criticalIter d C.a)^[j] '' littleFill N)):
    ∀i<p*s,∀j<p*s,i≠j→Disjoint ((criticalIter d c)^[i] '' littleFill L)
      ((criticalIter d c)^[j] '' littleFill L):=by
  let f:=criticalIter d c
  let K:=littleFill L
  have hBase(k:ℕ)(hk:0<k)(hkN:k<p*s):Disjoint K (f^[k] '' K):=by
    apply disjoint_left.2
    intro z hz hzI
    have hzM:C.J z∈littleFill N:=hImg ▸ mem_image_of_mem C.J hz
    have hz0:C.J z∈(criticalIter d C.a)^[0] '' littleFill N:=by simpa using hzM
    by_cases hmod:k%p=0
    · let j:=k/p
      have hkj:k=p*j:=by
        have e:=Nat.mod_add_div k p
        rw [hmod,zero_add] at e
        exact e.symm
      have hj:0<j:=Nat.pos_of_ne_zero (fun h=>hk.ne' (by simpa [h] using hkj))
      have hjs:j<s:=by
        by_contra! h
        apply not_le_of_gt hkN
        rw [hkj]
        exact Nat.mul_le_mul_left p h
      obtain ⟨w,hw,he⟩:=hzI
      have hwM:C.J w∈littleFill N:=hImg ▸ mem_image_of_mem C.J hw
      have hC:=actual_old_fill_iterate_conjugacy C (hNest hw) j
      rw [←iterate_mul,←hkj,he] at hC
      exact disjoint_left.1 (hPri 0 (by omega) j hjs hj.ne) hz0 ⟨C.J w,hwM,hC.symm⟩
    · have hzOld:z∈littleFill T.L:=hNest hz
      have hzO:z∈f^[k] '' littleFill T.L:=image_mono hNest hzI
      rw [actual_little_phase_image_mod hd T.L T.hU T.hVc T.hVb T.h0] at hzO
      obtain ⟨u,hu,hUp,hU⟩:=T.hMarks (k%p) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt k hp) z ⟨hzOld,hzO⟩
      have hUP:u^(d^p)=u:=by simpa using hUp
      have e:=image_ray_lands hd (globalChart d hd) hc hu p hU
      rw [hUP] at e
      have hZ:f^[p] z=z:=tendsto_nhds_unique e hU
      have hC:=actual_old_fill_iterate_conjugacy C hzOld 1
      rw [iterate_one,iterate_one,hZ] at hC
      exact disjoint_left.1 (hPri 0 (by omega) 1 (by omega) (by omega)) hz0 ⟨C.J z,hzM,hC.symm⟩
  have hPair(i j:ℕ)(hi:i<p*s)(hj:j<p*s)(hij:i<j):Disjoint (f^[i] '' K) (f^[j] '' K):=by
    apply disjoint_left.2
    rintro z ⟨u,hu,he⟩ ⟨v,hv,he'⟩
    have h1:f^[p*s-i] z=f^[p*s] u:=by
      rw [←he,←iterate_add_apply,Nat.sub_add_cancel hi.le]
    have h2:f^[p*s-i] z=f^[j-i] (f^[p*s] v):=by
      rw [←he',←iterate_add_apply,←iterate_add_apply,show p*s-i+j=j-i+p*s by omega]
    have hKu:f^[p*s] u∈K:=littleFill_return_invariant L hu
    have hKv:f^[p*s] v∈K:=littleFill_return_invariant L hv
    exact disjoint_left.1 (hBase (j-i) (by omega) (by omega)) hKu
      ⟨f^[p*s] v,hKv,h2.symm.trans h1⟩
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact hPair i j hi hj h
  · exact (hPair j i hj hi h).symm

end GeneralMultibrot.ActualAKLSPrimitiveAbsoluteDisjoint
