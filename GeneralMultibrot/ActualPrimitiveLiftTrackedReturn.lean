/-
A genuine primitive branch in the actual normalized chart produces a
true tracked nested return of physical period n*s. Old intersection
accesses persist; all nonzero multiples of n are eliminated by actual
model primitive phase disjointness. No tuning or assumed mark match.
-/
module
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualPairedPrimitiveNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridLiftLittleReturn
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
namespace GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
set_option maxHeartbeats 4000000

/-- All relative iterates conjugate on the true old filled return. -/
theorem actual_old_fill_iterate_conjugacy {d n:ℕ} {hd:2≤d} {c:ℂ}
    {T:TrackedReturn d hd c n} (C:ModelChart T) {z:ℂ} (hz:z∈littleFill T.L)
    (j:ℕ):
    C.J (((criticalIter d c)^[n])^[j] z)=(criticalIter d C.a)^[j] (C.J z):=by
  have hK:∀i:ℕ,((criticalIter d c)^[n])^[i] z∈littleFill T.L:=by
    intro i
    induction i with
    | zero=>exact hz
    | succ i ih=>rw [iterate_succ_apply'];exact littleFill_return_invariant T.L ih
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iterate_succ_apply',iterate_succ_apply',C.Conj _ (C.KV (hK j)),ih]

/-- Genuine primitive extension lifts through the actual old
normalization, including new tracked marked intersections. -/
theorem actual_lift_primitive_tracked_return {d n s:ℕ} (hd:2≤d) (hn:0 < n) (hs:0 < s)
    {c:ℂ} (T:TrackedReturn d hd c n) (C:ModelChart T) (N:LittleReturn d C.a s)
    (hNU:N.U=connectedComponentIn (((criticalIter d C.a)^[s]) ⁻¹' N.V) 0)
    (hN0:(0:ℂ)∈littleFill N)
    (hNC:IsPreconnected N.V) (hNB:Bornology.IsBounded N.V) (hNF:IsPreconnected N.Vᶜ)
    (hSkip:∀z∈N.U,∀i:ℕ,0 < i→i < s→(criticalIter d C.a)^[i] z≠0)
    (hCap:∀j≤s,((criticalIter d C.a)^[j]) '' N.V⊆C.J '' C.V0)
    (hPrim:∀i < s,∀j < s,i≠j → Disjoint ((criticalIter d C.a)^[i] '' littleFill N)
      ((criticalIter d C.a)^[j] '' littleFill N)):
    ∃Tnew:TrackedReturn d hd c (n*s),littleFill Tnew.L⊆littleFill T.L∧
      C.J '' littleFill Tnew.L=littleFill N∧Tnew.L.U⊆C.V0∧Tnew.L.V⊆C.V0:=by
  obtain ⟨Lnew,hU0,hV0,_,_,hNewU,hNewC,hNewB,hNewF,hNewS,hNew0,hNest,hImg⟩:=
    actual_lift_model_little_return hd hn hs T.L N C.Vo C.VU (C.KV T.h0) C.Jc C.Ji C.J0
      C.OpenJ C.Conj T.hSkip hNU hN0 hNC hNB hNF hSkip hCap
  have hMarks:markedIntersectionInvariant hd c (n*s) (littleFill Lnew):=by
    intro i hi hilt z hz
    have hzOld:z∈littleFill T.L:=hNest hz.1
    have hOut:z∈(criticalIter d c)^[i] '' littleFill T.L:=image_mono hNest hz.2
    by_cases hmod:i%n=0
    · let j:=i/n
      have hij:i=n*j:=by
        have e:=Nat.mod_add_div i n
        rw [hmod,zero_add] at e
        exact e.symm
      have hj:0 < j:=Nat.pos_of_ne_zero (fun hj0=>hi.ne' (by simpa [hj0] using hij))
      have hjs:j < s:=by
        by_contra h
        have e:=Nat.mul_le_mul_left n (show s≤j by omega)
        omega
      obtain ⟨w,hw,he⟩:=hz.2
      have hzM:C.J z∈littleFill N:=hImg ▸ mem_image_of_mem C.J hz.1
      have hwM:C.J w∈littleFill N:=hImg ▸ mem_image_of_mem C.J hw
      have hCJ:C.J z=(criticalIter d C.a)^[j] (C.J w):=by
        rw [←he,hij,iterate_mul]
        exact actual_old_fill_iterate_conjugacy C (hNest hw) j
      have hzI:C.J z∈(criticalIter d C.a)^[0] '' littleFill N:=by simpa using hzM
      exact False.elim (disjoint_left.1 (hPrim 0 hs j hjs hj.ne) hzI ⟨C.J w,hwM,hCJ.symm⟩)
    · have hM:=actual_little_phase_image_mod hd T.L T.hU T.hVc T.hVb T.h0 i
      rw [hM] at hOut
      exact marked_return_access_lifts_multiple (q:=s) hd
        (T.hMarks (i%n) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt i hn) z ⟨hzOld,hOut⟩)
  exact ⟨⟨Lnew,hNewU,hNewC,hNewB,hNewF,hNewS,hNew0,hMarks⟩,hNest,hImg,hU0,hV0⟩

end GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
