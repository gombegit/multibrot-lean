/-
Private general-degree Multibrot. Exact relative-child image
coordinates throughout a genuine nested pure-satellite return. The
physical residue is i+1, its normalizing old tail p−i−1, and its
relative child ℓ maps to intrinsic phase ℓ+1. In particular ℓ=0 is the
critical VALUE child, ℓ=q−1 the critical-point child. The reserved true
raw pair is the genuine iterate of the global characteristic pair,
up to unordered endpoint assignment, by actual regular accessibility.
-/
module
public import GeneralMultibrot.ActualRelativeResidueMarks
public import GeneralMultibrot.ActualPositivePhaseAttachment
public import GeneralMultibrot.ActualRawStripRelativeFiber

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeResidueMarks GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualRelativeChildChartImages
set_option maxHeartbeats 1800000

/-- Exact image of each physical relative child under the genuine
positive-residue old chart. No symbolic substitution or convention
about which end of the d-letter list is critical. -/
theorem actual_relative_child_model_image {d p q i:ℕ} (hi:i<p)
    {c a:ℂ} (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    {J:ℂ→ℂ} {V0:Set ℂ}
    (hKV:littleFill Lold⊆V0)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hImg:J '' littleFill Lnew=littleFill Lc) (ℓ:ℕ) :
    (J∘((criticalIter d c)^[p-i-1])) '' ((criticalIter d c)^[ℓ*p+i+1] '' littleFill Lnew)=
      (criticalIter d a)^[ℓ+1] '' littleFill Lc := by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  let K:=littleFill Lold
  let Knew:=littleFill Lnew
  have hFInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant Lold hz
  have hJIter (z:ℂ) (hz:z∈K) (k:ℕ):J (F^[k] z)=g^[k] (J z):=by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [iterate_succ_apply' F k z,iterate_succ_apply' g k (J z)]
      have e:J (F (F^[k] z))=g (J (F^[k] z)):=hConj _ (hKV ((hFInv.iterate k) hz))
      rw [e,ih]
  have hLen:p-i-1+(ℓ*p+i+1)=(ℓ+1)*p:=by rw [Nat.add_mul,one_mul];omega
  have hTail(z:ℂ):f^[p-i-1] (f^[ℓ*p+i+1] z)=F^[ℓ+1] z:=by
    rw [←iterate_add_apply,hLen,Nat.mul_comm (ℓ+1) p,iterate_mul]
  change (J∘f^[p-i-1]) '' (f^[ℓ*p+i+1] '' Knew)=g^[ℓ+1] '' littleFill Lc
  ext w
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨J z,?_ ,?_⟩
    · rw [←hImg];exact mem_image_of_mem J hz
    · change g^[ℓ+1] (J z)=J (f^[p-i-1] (f^[ℓ*p+i+1] z))
      rw [hTail,hJIter z (hSub hz)]
  · rintro ⟨w,hw,rfl⟩
    rw [←hImg] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    refine ⟨f^[ℓ*p+i+1] z,mem_image_of_mem _ hz,?_⟩
    change J (f^[p-i-1] (f^[ℓ*p+i+1] z))=g^[ℓ+1] (J z)
    rw [hTail,hJIter z (hSub hz)]

/-- The actual old return carries every relative child phase to the
same cyclic family, including the last residue wrap. -/
theorem actual_relative_child_phase_cycle {d p q i:ℕ} (hq:0<q)
    {c:ℂ} (Lnew:LittleReturn d c (p*q)) (j:Fin q) :
    MapsTo ((criticalIter d c)^[p])
      ((criticalIter d c)^[j.val*p+i+1] '' littleFill Lnew)
      (⋃k:Fin q,(criticalIter d c)^[k.val*p+i+1] '' littleFill Lnew) := by
  let f:=criticalIter d c
  let K:=littleFill Lnew
  rintro _ ⟨z,hz,rfl⟩
  by_cases h:j.val+1<q
  · let k:Fin q:=⟨j.val+1,h⟩
    refine mem_iUnion.2 ⟨k,z,hz,?_⟩
    change f^[(j.val+1)*p+i+1] z=f^[p] (f^[j.val*p+i+1] z)
    rw [←iterate_add_apply,Nat.add_mul,one_mul]
    congr 1
    omega
  · have he:j.val+1=q:=by have hj:=j.isLt; omega
    let k:Fin q:=⟨0,hq⟩
    refine mem_iUnion.2 ⟨k, f^[p*q] z,littleFill_return_invariant Lnew hz,?_⟩
    change f^[0*p+i+1] (f^[p*q] z)=f^[p] (f^[j.val*p+i+1] z)
    rw [zero_mul,zero_add,←iterate_add_apply,←iterate_add_apply]
    have hpq:p*q=j.val*p+p:=by
      calc
        p*q=p*(j.val+1):=congrArg (fun t:ℕ=>p*t) he.symm
        _=j.val*p+p:=by rw [Nat.mul_comm p (j.val+1),Nat.add_mul,one_mul]
    rw [hpq]
    congr 1
    omega

/-- At the distinguished value-child raw prevertex b_i, both true
boundary phase endpoints are exactly the i-th images of the true
global characteristic endpoints, unordered. The uniqueness used is
actual ray-power injectivity at a noncritical physical vertex. -/
theorem actual_reserved_raw_pair_shifted_global {d N i:ℕ} (hd:2≤d)
    (hi:i≤N) {c y:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^N)=phaseAngle B)
    {C W:Set ℂ} (M:MarkedStrip hd c (N-i) y A B H C W)
    {r:Fin d} (hr:M.x r=(criticalIter d c)^[i] y)
    (hReg:cycleMultiplier d c ((criticalIter d c)^[i] y) (N-i)≠0) :
    (phaseAngle (M.L r)=phaseAngle ((d:ℝ)^i*A)∧
      phaseAngle (M.R r)=phaseAngle ((d:ℝ)^i*B))∨
    (phaseAngle (M.L r)=phaseAngle ((d:ℝ)^i*B)∧
      phaseAngle (M.R r)=phaseAngle ((d:ℝ)^i*A)) := by
  let b:ℂ:=(criticalIter d c)^[i] y
  have hL:(M.L r)∈landingAngles d hd c b:=by
    dsimp [b]; rw [←hr]; exact (M.pair_gap r).1.1
  have hR:(M.R r)∈landingAngles d hd c b:=by
    dsimp [b]; rw [←hr]; exact (M.pair_gap r).1.2.1
  have hA':(d:ℝ)^i*A∈landingAngles d hd c b:=actual_shifted_angle_lands (k:=i) hd hc hA
  have hB':(d:ℝ)^i*B∈landingAngles d hd c b:=actual_shifted_angle_lands (k:=i) hd hc hB
  have hP (T:ℝ) (hT:(phaseAngle T)^(d^N)=phaseAngle T):
      (phaseAngle ((d:ℝ)^i*T))^(d^(N-i))=phaseAngle T:=by
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by simp,phaseAngle_pow,←pow_mul,←pow_add,show i+(N-i)=N by omega,hT]
  have hAL:=hP A hAP
  have hBL:=hP B hBP
  have hInj (P Q:ℝ) (hP:P∈landingAngles d hd c b) (hQ:Q∈landingAngles d hd c b)
      (he:(phaseAngle P)^(d^(N-i))=(phaseAngle Q)^(d^(N-i))):phaseAngle P=phaseAngle Q:=
    landing_power_injective hd (globalChart d hd) hc hReg
      (norm_phaseAngle P) (norm_phaseAngle Q) hP hQ he
  rcases M.pair_power r with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨hInj _ _ hL hA' (h1.trans hAL.symm),hInj _ _ hR hB' (h2.trans hBL.symm)⟩
  · exact Or.inr ⟨hInj _ _ hL hB' (h1.trans hBL.symm),hInj _ _ hR hA' (h2.trans hAL.symm)⟩

/-- The complete d prevertices of the actual critical child map under
the full relative p-return to the distinguished prevertex of the
actual value child, and their ray endpoint pairs map to precisely its
two marked physical angles, unordered. -/
theorem actual_critical_child_targets_reserved_value_pair {d p q i:ℕ} (hd:2≤d)
    (hp:0<p) (hq:2≤q) (hi:i<p) {c y:ℂ} (hc:c∈multibrotSet d)
    {A B H:ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(q*p))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(q*p))=phaseAngle B)
    {C0 W0 C1 W1:Set ℂ}
    (M0:MarkedStrip hd c (q*p-i) y A B H C0 W0)
    (M1:MarkedStrip hd c (q*p-((q-1)*p+i)) y A B H C1 W1)
    {r:Fin d} (hr:M0.x r=(criticalIter d c)^[i] y)
    (hReg:cycleMultiplier d c ((criticalIter d c)^[i] y) (q*p-i)≠0) :
    (∀s,(criticalIter d c)^[p] (M1.x s)=M0.x r)∧
    ∀s,((phaseAngle (M1.L s))^(d^p)=phaseAngle (M0.L r)∧
         (phaseAngle (M1.R s))^(d^p)=phaseAngle (M0.R r))∨
        ((phaseAngle (M1.L s))^(d^p)=phaseAngle (M0.R r)∧
         (phaseAngle (M1.R s))^(d^p)=phaseAngle (M0.L r)) := by
  have hiN:i≤q*p:=
    hi.le.trans (by simpa using Nat.mul_le_mul_right p (show 1≤q by omega))
  obtain ⟨hV,hP⟩:=critical_child_mark_to_relative_parent_return hd hp hq hi M1 hr.symm
    (α:=(d:ℝ)^i*A) (β:=(d:ℝ)^i*B)
    (by rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by simp,phaseAngle_pow])
    (by rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by simp,phaseAngle_pow])
  have hM:=actual_reserved_raw_pair_shifted_global hd hiN hc hA hB hAP hBP M0 hr hReg
  refine ⟨hV,?_⟩
  intro s
  rcases hP s with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hM with ⟨he1,he2⟩|⟨he1,he2⟩
  · exact Or.inl ⟨h1.trans he1.symm,h2.trans he2.symm⟩
  · exact Or.inr ⟨h1.trans he2.symm,h2.trans he1.symm⟩
  · exact Or.inr ⟨h1.trans he2.symm,h2.trans he1.symm⟩
  · exact Or.inl ⟨h1.trans he1.symm,h2.trans he2.symm⟩

end GeneralMultibrot.ActualRelativeChildChartImages
