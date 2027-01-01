/-
Two genuine unbroken periodic external rays of the same return
period cannot coincide at positive physical height unless their
circle directions are equal. Applicable also to escaping parameters.
-/
module
public import GeneralMultibrot.UnbrokenPeriodicRay
public import GeneralMultibrot.ActualDynamicalBoettcher

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualPeriodicRayPositivePhase
set_option maxHeartbeats 1200000

/-- Equality at a positive height forces equality of physical
periodic phases, by iterating both actual rays to the high chart. -/
theorem actualPeriodicRay_phase_eq_at_positive_height {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1) (hPu:u^(d^n)=u) (hPv:v^(d^n)=v)
    (hAu:PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    (hAv:PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c v)
    {t:ℝ} (ht:0<t)
    (he:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n t=
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c v n t):u=v:=by
  let C:=globalChart d hd
  let χ:=fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let D:ℝ:=(d:ℝ)^n
  have hD:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hD0:0<D:=zero_lt_one.trans hD
  have hAll(k:ℕ):actualPeriodicRay d χ c u n (D^k*t)=
      actualPeriodicRay d χ c v n (D^k*t):=by
    induction k with
    | zero=>simpa [χ] using he
    | succ k ih=>
      have hPos:0<D^k*t:=mul_pos (pow_pos hD0 _) ht
      have hs:=congrArg (fun z:ℂ=>(criticalIter d c)^[n] z) ih
      rw [actualPeriodicRay_shift hd C hu hn hPu hAu hPos,
        actualPeriodicRay_shift hd C hv hn hPv hAv hPos] at hs
      simpa only [D,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs
  obtain ⟨k,hk⟩:=(((tendsto_pow_atTop_atTop_of_one_lt hD).atTop_mul_const ht).eventually_gt_atTop
      (greenPotential d c 0)).exists
  have hR:=hAll k
  rw [actualPeriodicRay_eq_high hd C hu hn hPu hAu hk,
    actualPeriodicRay_eq_high hd C hv hn hPv hAv hk] at hR
  have hf:=congrArg (fun z=>globalPhi d hd c z) hR
  change globalPhi d hd c (rayPt χ c u (D^k*t))=
    globalPhi d hd c (rayPt χ c v (D^k*t)) at hf
  have huΦ:globalPhi d hd c (rayPt χ c u (D^k*t))=(Real.exp (D^k*t):ℂ)*u:=
    ray_phi_any C hu hk
  have hvΦ:globalPhi d hd c (rayPt χ c v (D^k*t))=(Real.exp (D^k*t):ℂ)*v:=
    ray_phi_any C hv hk
  rw [huΦ,hvΦ] at hf
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hf

end GeneralMultibrot.ActualPeriodicRayPositivePhase
