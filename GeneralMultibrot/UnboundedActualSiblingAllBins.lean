/- Actual strictly ordered d-letter system and all adjacent-bin
literal periodic words. This supports root-side assignment by an
ordered bijection of the d−1 actual sibling attachments. -/
module
public import GeneralMultibrot.UnboundedActualSiblingOneDigit
public import GeneralMultibrot.UnboundedActualPhaseRayOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedActualSiblingAllBins
open UnboundedActualSiblingWords UnboundedActualSiblingOneDigit
open UnboundedActualSiblingDigitSystem UnboundedActualSiblingDigitResidue
open UnboundedActualSiblingDigitOrientation UnboundedActualSiblingEndpointCode
open UnboundedActualPhaseRayOrder UnboundedSiblingAnglesGeneral
open CenterPhaseJordan FatouComponentCover CenterPhaseDynamics CenterContactDynamics
open ActualDynamicalRayOrder ActualRayReturnOrder ActualRayStripPullback ActualOrbitPortraitUnlink
set_option maxHeartbeats 3000000

/-- Every actual interior digit's fixed angle lies strictly between
the two characteristic endpoints, with its actual internal mark. -/
theorem actual_interior_digit_angle {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B) (hc:IsCenter d c n)
    (D:Digits d n hd c G A B) (hA:(D.a ⟨0,by omega⟩:ℝ)/((d:ℝ)^n-1)=A)
    (hB:(D.a ⟨d-1,by omega⟩:ℝ)/((d:ℝ)^n-1)=B)
    (i:Fin d) (hi:0 < i.val) (hi':i.val<d-1):
    (D.a i:ℝ)/((d:ℝ)^n-1)∈Ioo A B ∧
    Tendsto (fun t=>physicalStrip hd c (t,(D.a i:ℝ)/((d:ℝ)^n-1))) (𝓝[>]0)
      (𝓝 (G.H 1 (phaseAngle ((i.val:ℝ)/((d:ℝ)-1))))) := by
  have hC:=D.closed_angle (by omega) hAB i
  have hDen:0<(d:ℝ)^n-1:=sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega))
  have hI:=Digits.code_injective hn hAB hc D
  have hγ:(D.a i:ℝ)/((d:ℝ)^n-1)∈Ioo A B:=by
    refine ⟨lt_of_le_of_ne hC.1 ?_,lt_of_le_of_ne hC.2 ?_⟩
    · intro h
      have hEq:=h.symm.trans hA.symm
      field_simp [hDen.ne'] at hEq
      have he:=congrArg Fin.val (hI (show D.a i=D.a ⟨0,by omega⟩ by exact_mod_cast hEq))
      dsimp at he
      omega
    · intro h
      have hEq:=h.trans hB.symm
      field_simp [hDen.ne'] at hEq
      have he:=congrArg Fin.val (hI (show D.a i=D.a ⟨d-1,by omega⟩ by exact_mod_cast hEq))
      dsimp at he
      omega
  exact ⟨hγ,actual_branch_fixed_angle_landing hd hn hc G D.openΩ D.preconn D.inner D.outer
    (D.holo i) (D.maps i) (D.ret i) i.val i.isLt (D.internal i) (D.a i) (D.external i) hγ⟩

/-- Physical arc order identifies the entire degree-d code order,
not only the two endpoint digits. -/
theorem actual_digit_strictMono {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {A B:ℝ} (hn:2≤n) (hAB:A<B) (hB1:B<A+1) (hc:IsCenter d c n)
    (D:Digits d n hd c G A B)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hNo:∀ θ∈Ioo A B,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1))) :
    StrictMono D.a := by
  obtain ⟨hA,hB⟩:=actual_endpoint_digit_orientation hn hAB hB1 hc D ha hNo
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hDen:0<(d:ℝ)^n-1:=sub_pos.2 (one_lt_pow₀ hdR (by omega))
  have hI:=Digits.code_injective hn hAB hc D
  intro i j hij
  have hij':i.val<j.val:=hij
  have hCi:=D.closed_angle (by omega) hAB i
  have hCj:=D.closed_angle (by omega) hAB j
  by_cases hi:i.val=0
  · have he:i=⟨0,by omega⟩:=Fin.ext hi
    have hLo:(D.a i:ℝ)/((d:ℝ)^n-1)≤(D.a j:ℝ)/((d:ℝ)^n-1):=(he ▸ hA).le.trans hCj.1
    have hh:D.a i≤D.a j:=by exact_mod_cast (div_le_div_iff_of_pos_right hDen).1 hLo
    exact lt_of_le_of_ne hh (fun h=>hij.ne (hI h))
  by_cases hj:j.val=d-1
  · have he:j=⟨d-1,by omega⟩:=Fin.ext hj
    have hLo:(D.a i:ℝ)/((d:ℝ)^n-1)≤(D.a j:ℝ)/((d:ℝ)^n-1):=hCi.2.trans ((he ▸ hB).symm.le)
    have hh:D.a i≤D.a j:=by exact_mod_cast (div_le_div_iff_of_pos_right hDen).1 hLo
    exact lt_of_le_of_ne hh (fun h=>hij.ne (hI h))
  have hi0:0 < i.val:=by omega
  have hj0:0 < j.val:=by omega
  have hii:i.val<d-1:=by omega
  have hjj:j.val<d-1:=by omega
  obtain ⟨hγi,hLi⟩:=actual_interior_digit_angle hn hAB hc D hA hB i hi0 hii
  obtain ⟨hγj,hLj⟩:=actual_interior_digit_angle hn hAB hc D hA hB j hj0 hjj
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hUK:closure (fatouComponent d c ((criticalIter d c)^[1] 0))⊆filledJuliaSet d c:=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hd1:0<(d:ℝ)-1:=by linarith
  have hφ0:0<(i.val:ℝ)/((d:ℝ)-1):=div_pos (by exact_mod_cast hi0) hd1
  have hφij:(i.val:ℝ)/((d:ℝ)-1)<(j.val:ℝ)/((d:ℝ)-1):=(div_lt_div_iff_of_pos_right hd1).2 (by exact_mod_cast hij')
  have hφ1:(j.val:ℝ)/((d:ℝ)-1)<1:=(div_lt_one hd1).2 (by
    have he:(j.val:ℝ)+1<d:=by exact_mod_cast (show j.val+1<d by omega)
    linarith)
  have hθOrder:=actual_phase_ray_order hd hc.mem_multibrotSet C hUK hAB hB1
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using ha)
    hφ0 hφij hφ1 hγi hγj
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using hLi)
    (by simp only [landingAngles,Set.mem_ofPred_eq,←hC];simpa only [physicalStrip_eq_angle_ray] using hLj)
  exact_mod_cast (div_lt_div_iff_of_pos_right hDen).1 hθOrder

/-- Literal one-perturbed-digit arithmetic at any adjacent bin. -/
theorem one_digit_word_code {d:ℕ} (n:ℕ) (a:Fin d→ℤ) (i j:Fin d) (m l:ℕ):
    (externalCode n a (List.replicate m i++[j]++List.replicate l i):ℝ)*((d:ℝ)^n-1)=
    (a i:ℝ)*((d:ℝ)^(n*(m+1+l))-1)+((a j:ℝ)-a i)*(d:ℝ)^(n*l)*((d:ℝ)^n-1) := by
  let P:ℝ:=(d:ℝ)^n
  have ha:=external_replicate_mul n a i m
  have hb:=external_replicate_mul n a i l
  have haR:(externalCode n a (List.replicate m i):ℝ)*(P-1)=(a i:ℝ)*(P^m-1):=by
    have hh:(externalCode n a (List.replicate m i):ℝ)*((d:ℝ)^n-1)=(a i:ℝ)*((d:ℝ)^(n*m)-1):=by exact_mod_cast ha
    rw [pow_mul] at hh;exact hh
  have hbR:(externalCode n a (List.replicate l i):ℝ)*(P-1)=(a i:ℝ)*(P^l-1):=by
    have hh:(externalCode n a (List.replicate l i):ℝ)*((d:ℝ)^n-1)=(a i:ℝ)*((d:ℝ)^(n*l)-1):=by exact_mod_cast hb
    rw [pow_mul] at hh;exact hh
  simp only [external_append,List.length_replicate,externalCode,List.length_nil,Nat.mul_zero,pow_zero,mul_one,add_zero]
  push_cast
  simp only [pow_mul,List.length_singleton,pow_one]
  change (((externalCode n a (List.replicate m i):ℝ)*P+a j)*P^l+externalCode n a (List.replicate l i))*(P-1)=_
  calc
    _=(externalCode n a (List.replicate m i):ℝ)*(P-1)*P*P^l+a j*P^l*(P-1)+(externalCode n a (List.replicate l i):ℝ)*(P-1):=by ring
    _=_:=by rw [haR,hbR,pow_add,pow_succ];ring

lemma internalCode_eq_externalCode {d:ℕ} (w:List (Fin d)):
    (internalCode w:ℤ)=externalCode 1 (fun j=>(j.val:ℤ)) w := by
  induction w with
  | nil=>simp [internalCode,externalCode]
  | cons j w ih=>simp [internalCode,externalCode,ih]

end GeneralMultibrot.UnboundedActualSiblingAllBins
