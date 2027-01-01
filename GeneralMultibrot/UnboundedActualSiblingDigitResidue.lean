/- The neighboring integer code has its actual geometric predecessor
rotation. Both endpoint assignment possibilities are retained; the
directed neighbor is computed from the internal degree-d digit. -/
module
public import GeneralMultibrot.UnboundedActualSiblingDigitSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingDigitResidue
open UnboundedActualSiblingDigitSystem UnboundedActualSiblingBranchResidue
open CenterPhaseDynamics CenterPhaseJordan ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualRayStripPullback ActualLogRayDepth PrimitiveHullInversion
set_option maxHeartbeats 2500000

private theorem physicalStrip_as_log {d:ℕ} (hd:2≤d) (c:ℂ) (s θ:ℝ):
    physicalStrip hd c (s,θ)=logRay d hd c (s+2*π*θ*I):=by
  unfold physicalStrip logRay stripExp
  congr 1;congr 1
  apply Complex.ext <;> simp [stripComplex]

/-- Actual difference of any two branch digits detects the directed
internal rotation, not an adopted external substitution word. -/
theorem Digits.code_residue {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B)
    (hc:IsCenter d c n) (D:Digits d n hd c G A B) (i j:Fin d):
    (d:ℤ)∣D.a j-D.a i-((j.val:ℤ)-(i.val:ℤ)) := by
  let r:ℝ:=1/2
  let t:ℝ:=1/2
  let z₀:=G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t)
  let ω:=phaseAngle ((((j.val:ℤ)-(i.val:ℤ)):ℝ)/d)
  have hdR:(0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
  have hr:r∈Ioc (0:ℝ) 1:=by norm_num [r]
  have ht:t∈Ioo (0:ℝ) 1:=by norm_num [t]
  have hz₀:z₀∈D.Ω:=D.inner _ ⟨pow_pos hr.1 _,pow_le_one₀ hr.1.le hr.2⟩ _ ht
  have hω:ω^d=1:=by
    dsimp [ω]
    rw [←phaseAngle_pow,mul_div_cancel₀ _ hdR.ne']
    simpa [phaseAngle] using phaseAngle_add_int 0 ((j.val:ℤ)-(i.val:ℤ))
  let z:= (r:ℂ)*phaseAngle (((i.val:ℝ)+t)/d)
  have hz:z∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,norm_phaseAngle,mul_one]
    norm_num [r]
  have hRotPoint:(r:ℂ)*phaseAngle (((j.val:ℝ)+t)/d)=ω*z:=by
    dsimp [ω,z]
    rw [mul_left_comm]
    congr 1
    unfold phaseAngle
    rw [←exp_add]
    congr 1
    push_cast
    ring
  have hAt:(criticalIter d c)^[n-1] (D.g j z₀)=ω*(criticalIter d c)^[n-1] (D.g i z₀):=by
    rw [D.internal j r hr t ht,D.internal i r hr t ht,hRotPoint]
    exact actual_center_neighbor_predecessor_rotation hd hn G hz hω
  have hRot:=actual_directed_inverse_branch_rotation hd (by omega:0<n) D.preconn
    (fun w hw h=>Set.disjoint_left.1 D.avoid hw h) (D.holo i).continuousOn (D.holo j).continuousOn
    (D.ret i) (D.ret j) hω hz₀ hAt
  let θ:ℝ:=(A+B)/2
  have hθ:θ∈Ioo A B:=by dsimp [θ];constructor <;> linarith
  have hw:physicalStrip hd c (1,θ)∈D.Ω:=D.outer ⟨(1,θ),⟨one_pos,hθ⟩,rfl⟩
  have h:=hRot _ hw
  rw [D.external i 1 one_pos θ hθ,D.external j 1 one_pos θ hθ] at h
  let ζ:ℂ:=1+2*π*θ*I
  have hζ:0<ζ.re:=by dsimp [ζ];simp [Complex.mul_re,Complex.mul_im]
  have he (l:Fin d):physicalStrip hd c (1/(d:ℝ)^n,(D.a l+θ)/(d:ℝ)^n)=
      logRay d hd c ((ζ+(D.a l:ℂ)*(2*π*I))/(d:ℂ)^n) := by
    rw [physicalStrip_as_log]
    congr 1
    dsimp [ζ]
    push_cast
    field_simp
    ring
  rw [he i,he j] at h
  exact actual_rotated_predecessor_residue (n:=n) hd (by omega) hc.mem_multibrotSet hζ
    (D.a i) (D.a j) ((j.val:ℤ)-(i.val:ℤ)) (by simpa only [ω,Int.cast_sub] using h)

/-- There are exactly two endpoint digits, and the integers are
different even if rotations cross the external angular origin. -/
theorem Digits.code_injective {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B)
    (hc:IsCenter d c n) (D:Digits d n hd c G A B) : Injective D.a := by
  intro i j h
  obtain ⟨k,hk⟩:=Digits.code_residue hn hAB hc D i j
  rw [h,sub_self,zero_sub] at hk
  have hI:(i.val:ℤ)<d:=by exact_mod_cast i.isLt
  have hJ:(j.val:ℤ)<d:=by exact_mod_cast j.isLt
  have hd0:(0:ℤ)<d:=by exact_mod_cast (show 0<d by omega)
  have hK0:-1<k:=by
    by_contra! he
    have hm:=mul_le_mul_of_nonneg_left he hd0.le
    omega
  have hK1:k<1:=by
    by_contra! he
    have hm:=mul_le_mul_of_nonneg_left he hd0.le
    omega
  have hk0:k=0:=by omega
  rw [hk0,mul_zero] at hk
  apply Fin.ext
  omega

/-- True base code on either side of the characteristic root and its
actual first internal neighbor, with nonzero residue.  The sign of
the internal step is retained instead of stipulating a quadratic
identification of the opposite mark. -/
theorem Digits.neighbor_code {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B)
    (hc:IsCenter d c n) (D:Digits d n hd c G A B)
    (hNo:∀ θ∈Ioo A B,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1))) :
    ∃ i j:Fin d,(D.a i:ℝ)/((d:ℝ)^n-1)=A ∧ D.a i<D.a j ∧
      (D.a j:ℝ)/((d:ℝ)^n-1)≤B ∧
      (i.val=0∧j.val=1∨i.val=d-1∧j.val=d-2) ∧
      ¬(d:ℤ)∣D.a j-D.a i := by
  let i₀:Fin d:=⟨0,by omega⟩
  let i₁:Fin d:=⟨1,by omega⟩
  let j₀:Fin d:=⟨d-1,by omega⟩
  let j₁:Fin d:=⟨d-2,by omega⟩
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hDen:0<(d:ℝ)^n-1:=sub_pos.2 (one_lt_pow₀ hdR (by omega))
  have hInj:=Digits.code_injective hn hAB hc D
  have hE0:=D.endpoint hn hAB hc hNo i₀ (Or.inl rfl)
  have hE1:=D.endpoint hn hAB hc hNo j₀ (Or.inr rfl)
  have hneq:D.a i₀≠D.a j₀:=by
    intro h
    have he:=congrArg Fin.val (hInj h)
    dsimp [i₀,j₀] at he
    omega
  have hAux (i j:Fin d) (he:(D.a i:ℝ)/((d:ℝ)^n-1)=A) (hne:i≠j) :
      D.a i<D.a j ∧ (D.a j:ℝ)/((d:ℝ)^n-1)≤B ∧ ¬(d:ℤ)∣D.a j-D.a i := by
    have hC:=D.closed_angle (by omega) hAB j
    have hleA:(D.a i:ℝ)/((d:ℝ)^n-1)≤(D.a j:ℝ)/((d:ℝ)^n-1):=he.le.trans hC.1
    have hle:(D.a i:ℝ)≤(D.a j:ℝ):=(div_le_div_iff_of_pos_right hDen).1 hleA
    have hlt:D.a i<D.a j:=lt_of_le_of_ne (by exact_mod_cast hle) (fun he=>hne (hInj he))
    refine ⟨hlt,hC.2,?_⟩
    intro h
    have hh:=Digits.code_residue hn hAB hc D i j
    have hDvd : (d:ℤ)∣(j.val:ℤ)-(i.val:ℤ):=by
      have hh' := dvd_sub h hh
      simpa only [sub_sub_cancel] using hh'
    obtain ⟨k,hk⟩:=hDvd
    have hI:(i.val:ℤ)<d:=by exact_mod_cast i.isLt
    have hJ:(j.val:ℤ)<d:=by exact_mod_cast j.isLt
    have hd0:(0:ℤ)<d:=by exact_mod_cast (show 0<d by omega)
    have hK0:-1<k:=by
      by_contra! he
      have hm:=mul_le_mul_of_nonneg_left he hd0.le
      omega
    have hK1:k<1:=by
      by_contra! he
      have hm:=mul_le_mul_of_nonneg_left he hd0.le
      omega
    have hk0:k=0:=by omega
    rw [hk0,mul_zero] at hk
    exact hne (Fin.ext (by omega))
  rcases hE0 with h|h
  · have hh:=hAux i₀ i₁ h (by intro he;have e:=congrArg Fin.val he;norm_num [i₀,i₁] at e)
    exact ⟨i₀,i₁,h,hh.1,hh.2.1,Or.inl ⟨rfl,rfl⟩,hh.2.2⟩
  · have h' : (D.a j₀:ℝ)/((d:ℝ)^n-1)=A:=hE1.resolve_right (fun he=>hneq (by have eqr:=h.trans he.symm; field_simp [hDen.ne'] at eqr; exact_mod_cast eqr))
    have hh:=hAux j₀ j₁ h' (by intro he;have e:=congrArg Fin.val he;dsimp [j₀,j₁] at e;omega)
    exact ⟨j₀,j₁,h',hh.1,hh.2.1,Or.inr ⟨rfl,rfl⟩,hh.2.2⟩

end GeneralMultibrot.UnboundedActualSiblingDigitResidue
