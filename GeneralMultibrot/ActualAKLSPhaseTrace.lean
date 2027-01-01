/- Compact complete phase trace on a physical Koenigs fundamental
radial shell. The true calibrated slit logs identify the single
representative in the quotient closed shell, with no extra twist;
each trace point and its true phase-comparison image lie in the
corresponding open quotient band. -/
module
public import GeneralMultibrot.ActualAKLSContactGapAssignment
public import GeneralMultibrot.ActualAKLSPhysicalPhaseQuotient
public import GeneralMultibrot.ActualAKLSContactContourNesting

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSContactContourNesting GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
namespace GeneralMultibrot.ActualAKLSPhaseTrace
set_option maxHeartbeats 4500000

theorem actual_closed_shell_unique_translate {a:ℂ}(ha:a≠0)
    {D:Set ℂ}(hNest:scale a 1 (closure D)⊆D)
    {z:ℂ}(hz:z∈D\scale a 1 (closure D)){m:ℤ}
    (hm:a^m*z∈closure D\scale a 1 D):m=0:=by
  have hOne(w:ℂ)(hw:w∈closure D):a*w∈D:=hNest ⟨w,hw,by rw [zpow_one]⟩
  have hPow(w:ℂ)(hw:w∈D)(n:ℕ):a^n*w∈D:=by
    induction n with
    | zero=>simpa using hw
    | succ n ih=>rw [pow_succ',mul_assoc];exact hOne _ (subset_closure ih)
  rcases lt_trichotomy m 0 with hNeg|h0|hPos
  · let n:=(-m).toNat
    have he:(n:ℤ)=-m:=Int.toNat_of_nonneg (neg_nonneg.2 hNeg.le)
    have hn:n>0:=by omega
    have hShift:a*(a^(n-1)*(a^m*z))=z:=by
      have h:=show (n-1:ℕ)+1=n by omega
      rw [←mul_assoc,←pow_succ',h,←zpow_natCast,←mul_assoc,←zpow_add₀ ha,he,neg_add_cancel,zpow_zero,one_mul]
    have hIn:a^(n-1)*(a^m*z)∈closure D:=by
      by_cases hn1:n=1
      · simpa [hn1] using hm.1
      · have hnp:0<n-1:=by omega
        have hh:(n-1-1)+1=n-1:=by omega
        rw [←hh,pow_succ,mul_assoc]
        exact subset_closure (hPow _ (hOne _ hm.1) (n-1-1))
    exact False.elim (hz.2 ⟨_,hIn,by change a^((1:ℤ))*(a^(n-1)*(a^m*z))=z;rw [zpow_one,hShift]⟩)
  · exact h0
  · let n:=m.toNat
    have he:(n:ℤ)=m:=Int.toNat_of_nonneg hPos.le
    have hn:0<n:=by omega
    have hEq:(n-1)+1=n:=by omega
    have hIn:a^(n-1)*z∈D:=hPow z hz.1 _
    exact False.elim (hm.2 ⟨_,hIn,by change a^(1:ℤ)*(a^(n-1)*z)=a^m*z;rw [zpow_one,←mul_assoc,←pow_succ',hEq,←zpow_natCast,he]⟩)

def physicalShell (ψ:ℂ→ℂ)(v:ℂ)(K:Set ℂ)(ρ:ℝ):Set ℂ:=
  ψ '' K∩{z|ρ/‖exp v‖≤‖z‖∧‖z‖≤ρ}

def closedFundamental {d:ℕ}{hd:2≤d}{a x:ℂ}{n q:ℕ}{C:ContactCoordinate d hd a x n}
    (D:ContactFan C q):Set ℂ:=closedDisk (D.F 0)\disk (D.F q)

theorem actual_phase_trace {d:ℕ}{hd:2≤d}{a b x y:ℂ}{n q:ℕ}
    {Ca:ContactCoordinate d hd a x n}{Cb:ContactCoordinate d hd b y n}
    (Da:ContactFan Ca q)(Db:ContactFan Cb q)
    {i:ℕ}(hi:i<q){K K':Set ℂ}(hK:IsCompact K)
    {ρ:ℝ}(hρ:0<ρ){H:ℂ→ℂ}(hHK:MapsTo H (K\{x}) (K'\{y}))
    {La Lb E Q:ℂ→ℂ}
    (hLa:∀z∈K\{x},exp (La z)=Ca.ψ z)
    (hAcal:∀z∈K\{x},‖Ca.ψ z‖≤ρ→quotient Ca.v (La z)∈band Da.F i)
    (hBcal:∀z∈K\{x},‖Ca.ψ z‖≤ρ→quotient Cb.v (Lb (H z))∈band Db.F i)
    (hMatch:∀z∈K\{x},‖Ca.ψ z‖≤ρ→E (La z)=Lb (H z))
    (hQ:∀z:ℂ,exp (quotientLift Ca.v Cb.v E z)=Q (exp z)):
    let S:=physicalShell Ca.ψ Ca.v K ρ
    let W:=quotientTrace Ca.v S (closedFundamental Da)
    IsCompact W∧W⊆band Da.F i∧Q '' W⊆band Db.F i∧
      ∀z∈K\{x},Ca.ψ z∈S→quotient Ca.v (La z)∈W:=by
  let S:=physicalShell Ca.ψ Ca.v K ρ
  let A:=closedFundamental Da
  let W:=quotientTrace Ca.v S A
  have hS:IsCompact S:=(hK.image Ca.ψ.continuous).inter_right
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hS0:(0:ℂ)∉S:=by
    intro hz
    have h:=hz.2.1
    rw [norm_zero] at h
    exact (not_le_of_gt (div_pos hρ (norm_pos_iff.2 (exp_ne_zero _)))) h
  have hA:IsCompact A:=((isCompact_closedBall (0:ℂ) 1).image (Da.F 0).continuous).inter_right
    ((Da.F q).isOpenMap _ isOpen_ball).isClosed_compl
  have hzF:(0:ℂ)∈disk (Da.F q):=by
    have h:0∈scale (transverse Ca.v) 1 (disk (Da.F 0)):=⟨0,Da.F0,by simp⟩
    unfold ContactFan.F
    rw [Da.last,scaled_disk]
    exact h
  have hA0:(0:ℂ)∉A:=fun hz=>hz.2 hzF
  have hComp:IsCompact W:=actual_compact_quotient_trace Ca.vpos hS hS0 hA hA0
  have hUnique(w:ℂ)(hw:w∈W):∃z∈K\{x},Ca.ψ z∈S∧w=quotient Ca.v (La z):=by
    obtain ⟨l,hl,rfl⟩:=hw
    obtain ⟨z,hz,hzE⟩:=hl.1.1
    have hz0:z≠x:=fun he=>hS0 (by have hL:exp l∈S:=hl.1;rw [←hzE,he,Ca.ψ0] at hL;exact hL)
    have hS':Ca.ψ z∈S:=by rw [hzE];exact hl.1
    have hρZ:‖Ca.ψ z‖≤ρ:=hS'.2.2
    have hBand:=hAcal z ⟨hz,hz0⟩ hρZ
    have hFund:quotient Ca.v (La z)∈Da.A:=band_subset_fundamental hi Da.nest hBand
    have heq:exp l=exp (La z):=hzE.symm.trans (hLa z ⟨hz,hz0⟩).symm
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 heq
    have hEq:l=La z+(m:ℂ)*angularDeck:=hm
    have hq:quotient Ca.v l=transverse Ca.v^m*quotient Ca.v (La z):=by rw [hEq,quotient_int_add,mul_comm];rfl
    have hmShell:transverse Ca.v^m*quotient Ca.v (La z)∈
      closure (disk (Da.F 0))\scale (transverse Ca.v) 1 (disk (Da.F 0)):=by
      rw [←hq,closure_disk]
      change quotient Ca.v l∈closedDisk (Da.F 0)\scale (transverse Ca.v) 1 (disk (Da.F 0))
      have hLast:disk (Da.F q)=scale (transverse Ca.v) 1 (disk (Da.F 0)):=by
        unfold ContactFan.F;rw [Da.last,scaled_disk]
      rw [←hLast];exact hl.2
    have hmFund:quotient Ca.v (La z)∈disk (Da.F 0)\scale (transverse Ca.v) 1 (closure (disk (Da.F 0))):=by
      rw [closure_disk];change quotient Ca.v (La z)∈ActualAKLSContactRepDomain.fundamentalBand Ca.v (Da.F 0);rw [←Da.fundamental_eq];exact hFund
    have ha0:=norm_pos_iff.1 (transverse_norm_lt_one Ca.vpos).1
    have hNest:scale (transverse Ca.v) 1 (closure (disk (Da.F 0)))⊆disk (Da.F 0):=by
      rw [closure_disk,←Da.last_closed];exact Da.nest 0 q Da.qpos le_rfl
    have hm0:=actual_closed_shell_unique_translate ha0 hNest hmFund hmShell
    refine ⟨z,⟨hz,hz0⟩,hS',?_⟩
    rwa [hm0,zpow_zero,one_mul] at hq
  refine ⟨hComp,?_,?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,hS',he⟩:=hUnique w hw
    exact he.symm ▸ hAcal z hz hS'.2.2
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hz,hS',he⟩:=hUnique w hw
    rw [he]
    have he':exp (quotientLift Ca.v Cb.v E (angularDeck*La z/Ca.v))=Q (quotient Ca.v (La z)):=hQ _
    rw [←he']
    unfold quotientLift
    have hu:Ca.v≠0:=fun h=>by have hp:=Ca.vpos;rw [h,zero_re] at hp;exact (lt_irrefl _ hp)
    rw [show Ca.v*(angularDeck*La z/Ca.v)/angularDeck=La z by field_simp [hu,angularDeck_ne],hMatch z hz hS'.2.2]
    rw [div_mul_eq_mul_div]
    exact hBcal z hz hS'.2.2
  · intro z hz hzS
    have hBand:=hAcal z hz hzS.2.2
    have hFund:quotient Ca.v (La z)∈Da.A:=band_subset_fundamental hi Da.nest hBand
    refine ⟨La z,⟨?_,?_⟩,rfl⟩
    · change exp (La z)∈S;rw [hLa z hz];exact hzS
    exact ⟨closure_disk _ ▸ subset_closure hFund.1,fun h=>hFund.2 (closure_disk _ ▸ subset_closure h)⟩

end GeneralMultibrot.ActualAKLSPhaseTrace
