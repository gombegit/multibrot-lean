/- Raw rank cycles can repeat a true physical phase, including
different integer lifts of the same model ray. Choose exactly
ONE actual original antecedent for each distinct MODEL phase,
and unwrap those actual original angles in one common turn.
The same integer shifts the two genuine hybrid logarithm
limits. This yields the injective representative arrays
needed for a genuine common real deck, without claiming
that every original global ray has a distinct model phase. -/
module
public import GeneralMultibrot.ActualB13AllRealLogDecks
public import GeneralMultibrot.ActualB13OneTurnDeckSynchronization
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_single_turn_rank_representatives {ι:Type*}
    (i₀:ι)(A Ba Bb:ι→ℝ)
    (hPhase:∀i,phaseAngle (Ba i)=phaseAngle (Bb i))
    {La Lb:ℂ→ℂ}
    (hDa:∀z∈exteriorLogHalf,La (z+2*(Real.pi:ℂ)*I)=La z+2*(Real.pi:ℂ)*I)
    (hDb:∀z∈exteriorLogHalf,Lb (z+2*(Real.pi:ℂ)*I)=Lb z+2*(Real.pi:ℂ)*I)
    (hLa:∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Ba i:ℝ)*I)))
    (hLb:∀i,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Bb i:ℝ)*I))):
    let X:=range (phaseAngle∘Ba)
    let u₀:X:=⟨phaseAngle (Ba i₀),⟨i₀,rfl⟩⟩
    ∃rep:X→ι,∃k:X→ℤ,∃Ar Bra Brb:X→ℝ,
      (∀u:X,phaseAngle (Ba (rep u))=u.val)∧
      (∀u,Ar u=A (rep u)+k u ∧ Bra u=Ba (rep u)+k u ∧ Brb u=Bb (rep u)+k u)∧
      (∀u,Ar u∈Ico (Ar u₀) (Ar u₀+1))∧Injective Ar∧
      Injective (fun u=>phaseAngle (Bra u))∧Injective (fun u=>phaseAngle (Brb u))∧
      (∀u,phaseAngle (Bra u)=u.val∧phaseAngle (Brb u)=u.val)∧
      (∀u,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*Ar u:ℝ)*I))
        (𝓝[>]0) (𝓝 ((2*Real.pi*Bra u:ℝ)*I)))∧
      ∀u,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*Ar u:ℝ)*I))
        (𝓝[>]0) (𝓝 ((2*Real.pi*Brb u:ℝ)*I)):=by
  classical
  intro X u₀
  have H(u:X):∃i:ι,phaseAngle (Ba i)=u.val:=u.2
  choose rep hrep using H
  let k:X→ℤ:=fun u=> -⌊A (rep u)-A (rep u₀)⌋
  let Ar:X→ℝ:=fun u=>A (rep u)+k u
  let Bra:X→ℝ:=fun u=>Ba (rep u)+k u
  let Brb:X→ℝ:=fun u=>Bb (rep u)+k u
  have hAt:Ar u₀=A (rep u₀):=by simp[Ar,k]
  have hOne(u:X):Ar u∈Ico (Ar u₀) (Ar u₀+1):=by
    rw[hAt]
    have H₁:=Int.floor_le (A (rep u)-A (rep u₀))
    have H₂:=Int.lt_floor_add_one (A (rep u)-A (rep u₀))
    dsimp[Ar,k]
    push_cast
    exact ⟨by linarith,by linarith⟩
  have hPh(u:X):phaseAngle (Bra u)=u.val∧phaseAngle (Brb u)=u.val:=by
    refine ⟨?_,?_⟩
    · rw[show Bra u=Ba (rep u)+k u by rfl,phaseAngle_add_int,hrep]
    · rw[show Brb u=Bb (rep u)+k u by rfl,phaseAngle_add_int,←hPhase,hrep]
  have ha(u:X):Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*Ar u:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Bra u:ℝ)*I)):=
    actual_shared_real_log_mark_integer_shift hDa (hLa (rep u)) (k u)
  have hb(u:X):Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*Ar u:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Brb u:ℝ)*I)):=
    actual_shared_real_log_mark_integer_shift hDb (hLb (rep u)) (k u)
  refine ⟨rep,k,Ar,Bra,Brb,hrep,fun _=>⟨rfl,rfl,rfl⟩,hOne,?_,?_,?_,hPh,ha,hb⟩
  · intro u v he
    have h:=tendsto_nhds_unique (he ▸ ha u) (ha v)
    have hI:=congrArg Complex.im h
    simp only[mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero] at hI
    have hB:Bra u=Bra v:=mul_left_cancel₀ Real.two_pi_pos.ne' hI
    apply Subtype.ext
    rw[←(hPh u).1,←(hPh v).1,hB]
  · intro u v he
    exact Subtype.ext ((hPh u).1.symm.trans (he.trans (hPh v).1))
  · intro u v he
    exact Subtype.ext ((hPh u).2.symm.trans (he.trans (hPh v).2))

end GeneralMultibrot.ActualNormalizedFilledEnd
